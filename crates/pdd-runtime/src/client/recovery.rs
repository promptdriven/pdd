// Prompt: prompts/cli/native-source-recovery.prompt.md

use super::archive::{CapturedSource, SourceRecovery};
use super::{
    is_terminal_job_state, job_identity_conflicts, HttpReply, MultipartJobRequest, RuntimeClient,
    RuntimeHttpError, WaitRunOptions,
};
use serde_json::Value;
use std::collections::HashSet;
use std::ops::Deref;
use std::time::Instant;

pub struct ScopedJobReply {
    reply: HttpReply,
    recovery: Option<DependencyRetry>,
    retry_request_id: Option<String>,
}

impl ScopedJobReply {
    pub fn retry_request_id(&self) -> Option<&str> {
        self.retry_request_id.as_deref()
    }
}

impl Deref for ScopedJobReply {
    type Target = HttpReply;

    fn deref(&self) -> &Self::Target {
        &self.reply
    }
}

#[derive(Clone)]
pub(super) struct DependencyRetry {
    source: SourceRecovery,
    sent: HashSet<String>,
    body: Value,
    prefer_wait_secs: Option<u64>,
    accept_sse: bool,
}

impl std::fmt::Debug for DependencyRetry {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("DependencyRetry").finish_non_exhaustive()
    }
}

pub(crate) fn add_missing_dependencies(
    source: &SourceRecovery,
    refusal: &Value,
    sent: &HashSet<String>,
) -> bool {
    let mut added = false;
    for path in missing_dependency_paths(refusal) {
        added |= source.add_missing(path, sent);
    }
    added
}

fn missing_dependency_paths(doc: &Value) -> impl Iterator<Item = &str> {
    let arrays = [
        "/refusals",
        "/result/refusals",
        "/result/problems",
        "/result/report/problems",
        "/result/report/program/refused_prompts",
    ];
    [
        Some(doc),
        doc.get("error"),
        doc.pointer("/result/report/refusal"),
    ]
    .into_iter()
    .flatten()
    .chain(
        arrays
            .into_iter()
            .filter_map(|pointer| doc.pointer(pointer).and_then(Value::as_array))
            .flatten(),
    )
    .filter_map(|item| {
        let code = item
            .get("code")
            .or_else(|| item.get("reason_code"))
            .and_then(Value::as_str);
        let message = item
            .get("message")
            .or_else(|| item.get("reason"))
            .and_then(Value::as_str)
            .unwrap_or("");
        let appearance = [
            "Appearance mockup \"",
            "Appearance stylesheet \"",
            "Appearance style \"",
            "Appearance CSS \"",
            "Appearance asset \"",
        ]
        .into_iter()
        .find_map(|prefix| message.split_once(prefix))
        .and_then(|(_, tail)| tail.split_once('"'))
        .filter(|(_, rest)| rest.contains("missing from the upload"))
        .map(|(path, _)| path);
        if appearance.is_some() {
            return appearance;
        }
        if !code.is_some_and(|s| {
            s == "dependency-file-unreadable"
                || (s.starts_with("appearance-")
                    && (s.ends_with("-missing") || s.ends_with("-missing-file")))
        }) {
            return None;
        }
        let details = item.get("details");
        [
            details
                .and_then(|d| d.get("dependency_path"))
                .and_then(Value::as_str),
            item.get("dependency_path").and_then(Value::as_str),
            details.and_then(|d| d.get("path")).and_then(Value::as_str),
            message
                .split_once('"')
                .and_then(|(_, tail)| tail.split_once('"'))
                .map(|(path, _)| path),
            item.get("file").and_then(Value::as_str),
            item.get("path").and_then(Value::as_str),
        ]
        .into_iter()
        .flatten()
        .next()
    })
}

impl RuntimeClient {
    fn retry_dependency_upload(
        &self,
        retry: &DependencyRetry,
        command: &str,
        refusal: &Value,
    ) -> Result<Option<(String, HttpReply)>, RuntimeHttpError> {
        if !add_missing_dependencies(&retry.source, refusal, &retry.sent) {
            return Ok(None);
        }
        let mut body = retry.body.clone();
        let (Some(tar), _) = retry.source.archive_with_extras(&mut body) else {
            return Ok(None);
        };
        let id = uuid::Uuid::new_v4().to_string();
        body["requestId"] = Value::String(id.clone());
        let reply = self.post_multipart_job(
            &MultipartJobRequest {
                command,
                request_id: &id,
                request_json: &body,
                tar_bytes: &tar,
                prefer_wait_secs: retry.prefer_wait_secs,
                accept_sse: retry.accept_sse,
            },
            |_| {},
        )?;
        Ok(Some((id, reply)))
    }

    /// Attach one dependency repair to a scoped source submission. A repaired upload
    /// uses a new job ID and source hash so the runtime cannot reuse the refusal.
    pub fn post_scoped_job(
        &self,
        req: &MultipartJobRequest<'_>,
        source: &CapturedSource,
        blob_sync: bool,
        dedup: bool,
        inline_first: bool,
    ) -> Result<ScopedJobReply, RuntimeHttpError> {
        let mut body = req.request_json.clone();
        let (tar, sent) = source.recovery.archive_with_extras(&mut body);
        let reply = if let Some(tar) = tar {
            self.post_multipart_job(
                &MultipartJobRequest {
                    request_json: &body,
                    tar_bytes: &tar,
                    ..*req
                },
                |_| {},
            )
        } else {
            self.post_job_synced(
                req,
                blob_sync.then_some(source.sources()),
                dedup,
                inline_first,
                |_| {},
            )
        };
        // Live callers must register again before submitting a new job ID.
        let live = body.get("resource_setup").is_some();
        let retry = || DependencyRetry {
            source: source.recovery.clone(),
            sent,
            body,
            prefer_wait_secs: req.prefer_wait_secs,
            accept_sse: req.accept_sse,
        };
        let reply = match reply {
            Ok(reply) => reply,
            Err(mut err) => {
                if !live && err.interrupted_job_id().is_some() {
                    err.dependency_retry = Some(Box::new(retry()));
                }
                return Err(err);
            }
        };
        let mut scoped = ScopedJobReply {
            reply,
            recovery: None,
            retry_request_id: None,
        };
        if live {
            return Ok(scoped);
        }
        let retry = retry();
        if let Some(doc) = scoped
            .json()
            .filter(|doc| !job_identity_conflicts(doc, req.request_id, Some(req.command)))
        {
            if matches!(scoped.status(), 400 | 422)
                || doc
                    .get("state")
                    .and_then(Value::as_str)
                    .map_or_else(|| doc.get("error").is_some(), is_terminal_job_state)
            {
                if let Some((id, reply)) = self.retry_dependency_upload(&retry, req.command, doc)? {
                    scoped.reply = reply;
                    scoped.retry_request_id = Some(id);
                }
            } else {
                scoped.recovery = Some(retry);
            }
        }
        Ok(scoped)
    }

    pub fn wait_for_scoped_job<F>(
        &self,
        request_id: &str,
        expected_command: &str,
        initial_reply: &ScopedJobReply,
        opts: WaitRunOptions,
        mut on_progress: F,
    ) -> Result<Value, RuntimeHttpError>
    where
        F: FnMut(&str, Option<&Value>),
    {
        let actual_id = initial_reply.retry_request_id().unwrap_or(request_id);
        let doc = self.wait_for_run_reply(
            actual_id,
            expected_command,
            initial_reply,
            opts,
            &mut on_progress,
        )?;
        self.finish_scoped_job(
            initial_reply.retry_request_id(),
            expected_command,
            doc,
            initial_reply.recovery.as_ref(),
            opts,
            on_progress,
        )
    }

    pub(crate) fn recover_scoped_job(
        &self,
        mut interruption: RuntimeHttpError,
        command: &str,
        opts: WaitRunOptions,
    ) -> Result<Value, RuntimeHttpError> {
        let Some(id) = interruption.interrupted_job_id() else {
            return Err(interruption);
        };
        let doc = match self.wait_for_run_checked(
            id,
            Some(command),
            None,
            opts.deadline,
            opts.poll_ms,
            opts.use_wait_prefer,
            false,
            |_, _| {},
        ) {
            Ok(doc) => doc,
            Err(err) if err.code() == "run-not-found" => {
                interruption
                    .message
                    .push_str(&format!(" {}", err.message()));
                return Err(interruption);
            }
            Err(err) => return Err(err),
        };
        self.finish_scoped_job(
            Some(id),
            command,
            doc,
            interruption.dependency_retry.as_deref(),
            opts,
            |_, _| {},
        )
    }

    fn finish_scoped_job<F>(
        &self,
        id: Option<&str>,
        command: &str,
        mut doc: Value,
        recovery: Option<&DependencyRetry>,
        opts: WaitRunOptions,
        on_progress: F,
    ) -> Result<Value, RuntimeHttpError>
    where
        F: FnMut(&str, Option<&Value>),
    {
        let mut repaired_id = None;
        if let Some(retry) = recovery.filter(|_| {
            opts.deadline
                .is_none_or(|deadline| Instant::now() < deadline)
        }) {
            if let Some((replacement, reply)) =
                self.retry_dependency_upload(retry, command, &doc)?
            {
                doc = self.wait_for_run_reply(&replacement, command, &reply, opts, on_progress)?;
                repaired_id = Some(replacement);
            }
        }
        if let (Some(id), Some(job)) = (repaired_id.as_deref().or(id), doc.as_object_mut()) {
            job.entry("requestId")
                .or_insert_with(|| Value::String(id.to_owned()));
        }
        Ok(doc)
    }
}
