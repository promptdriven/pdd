// Prompt: prompts/autopilot/rust-job-control.prompt.md

use pdd_infra::fs_safe::{assert_safe_private_dir, read_bounded_utf8, write_atomic_private};
use std::fs;
use std::path::{Path, PathBuf};
use uuid::Uuid;

pub struct JobControl {
    dir: PathBuf,
    id: Uuid,
}

impl JobControl {
    pub(crate) fn start(state_root: &Path) -> Result<Self, String> {
        let id = Uuid::new_v4();
        let dir = state_root.join("jobs").join(id.simple().to_string());
        let dir = assert_safe_private_dir(&dir, true, None, "Autopilot job")?;
        let job = Self { dir, id };
        job.record_activity();
        Ok(job)
    }

    pub(crate) fn id(&self) -> Uuid {
        self.id
    }

    pub(crate) fn record_activity(&self) {
        let now = chrono::Utc::now().to_rfc3339();
        let _ = write_atomic_private(&self.dir.join("activity"), now.as_bytes(), 0o700, 0o600);
    }

    pub(crate) fn stopped(&self) -> bool {
        self.dir.join("stop").is_file()
    }

    pub(crate) fn request_stop(state_root: &Path, id: Uuid) -> Result<(), String> {
        let path = state_root
            .join("jobs")
            .join(id.simple().to_string())
            .join("stop");
        let mut options = fs::OpenOptions::new();
        options.write(true).create_new(true);
        pdd_infra::fs_safe::open_options_mode(&mut options, 0o600);
        match options.open(path) {
            Ok(_) => Ok(()),
            Err(err) if err.kind() == std::io::ErrorKind::AlreadyExists => Ok(()),
            Err(err) => Err(format!("Cannot request job stop: {err}")),
        }
    }

    pub(crate) fn status(state_root: &Path, id: Uuid) -> (Option<String>, bool) {
        let dir = state_root.join("jobs").join(id.simple().to_string());
        (
            read_bounded_utf8(&dir.join("activity"), 128, true).ok(),
            dir.join("stop").is_file(),
        )
    }
}

impl Drop for JobControl {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.dir);
    }
}

#[cfg(all(test, unix))]
mod tests {
    use super::*;
    use crate::providers::{run_process, ProcessLimits};
    use std::collections::BTreeMap;
    use std::thread;
    use std::time::{Duration, Instant};

    #[test]
    fn job_activity_advances_and_stop_is_scoped_to_one_group() {
        let temp = tempfile::tempdir().unwrap();
        let first = JobControl::start(temp.path()).unwrap();
        let second = JobControl::start(temp.path()).unwrap();
        let initial = JobControl::status(temp.path(), first.id()).0;
        let env = BTreeMap::from([("PATH".into(), "/usr/bin:/bin".into())]);
        let command = [
            "-c".into(),
            "while :; do printf 'working\\n'; sleep 0.05; done".into(),
        ];
        let run = |job| {
            run_process(
                "/bin/sh",
                &command,
                temp.path(),
                &env,
                "",
                ProcessLimits {
                    timeout_ms: Some(8000),
                    grace_ms: 100,
                    ..ProcessLimits::default()
                },
                Some(job),
            )
        };
        thread::scope(|scope| {
            let stopped = scope.spawn(|| run(&first));
            let unaffected = scope.spawn(|| run(&second));
            let limit = Instant::now() + Duration::from_secs(4);
            while JobControl::status(temp.path(), first.id()).0 == initial && Instant::now() < limit
            {
                thread::sleep(Duration::from_millis(25));
            }
            assert_ne!(JobControl::status(temp.path(), first.id()).0, initial);
            JobControl::request_stop(temp.path(), first.id()).unwrap();
            let result = stopped.join().unwrap();
            assert!(result.aborted);
            assert!(!unaffected.is_finished());
            assert!(!second.stopped());
            JobControl::request_stop(temp.path(), second.id()).unwrap();
            assert!(unaffected.join().unwrap().aborted);
        });
    }
}
