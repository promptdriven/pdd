// Prompt: prompts/cli/parity-canary.prompt.md

/**
 * Pure deterministic evaluation, secret redaction, and report rendering
 * for the Daily Stock vs PDD Parity Canary.
 */

const SECRET_PATTERN =
  /\bBearer\s+\S+|pddg_[A-Za-z0-9._-]+|gh[opusr]_[A-Za-z0-9_]+|sk-[A-Za-z0-9_-]{8,}|ya29\.[A-Za-z0-9._-]+|eyJ[A-Za-z0-9_-]+\.eyJ[A-Za-z0-9_-]+\.[A-Za-z0-9_-]+/gi;

const REQUIRED_CLIS = ['claude', 'codex', 'agy'];
const REQUIRED_BUCKET_A_PROBES = ['create_api_key', 'delete_account', 'logout_revoke'];
const UNEXPECTED_STATUSES = new Set([403, 405, 502]);

function normStr(value) {
  return typeof value === 'string' ? value.trim() : '';
}

function normLower(value) {
  return normStr(value).toLowerCase();
}

function stripQuery(rawPath) {
  const s = normStr(rawPath);
  const q = s.indexOf('?');
  return q === -1 ? s : s.slice(0, q);
}

function pushUnique(arr, value) {
  if (!arr.includes(value)) arr.push(value);
}

export function redact_secrets({ text } = {}) {
  const input = typeof text === 'string' ? text : '';
  if (input.length === 0) {
    return { text: '', redacted_count: 0 };
  }
  let redacted_count = 0;
  const out = input.replace(SECRET_PATTERN, (match) => {
    redacted_count += 1;
    if (/^bearer\s+/i.test(match)) {
      return 'Bearer [REDACTED]';
    }
    return '[REDACTED]';
  });
  return { text: out, redacted_count };
}

function redactText(value) {
  return redact_secrets({ text: typeof value === 'string' ? value : '' }).text;
}

function checkModelParity(modelParity) {
  const failure_codes = [];
  const findings = [];

  if (!modelParity || typeof modelParity !== 'object' || !modelParity.claude || typeof modelParity.claude !== 'object') {
    pushUnique(failure_codes, 'missing_model_parity_data');
    findings.push('model_parity.claude observation is missing');
    return { id: 'model_parity', passed: false, failure_codes, findings };
  }

  for (const cli of REQUIRED_CLIS) {
    const entry = modelParity[cli];
    if (!entry || typeof entry !== 'object') continue;

    const stockDefault = normStr(entry.stock_default);
    const wrappedDefault = normStr(entry.wrapped_default);
    if (!stockDefault || !wrappedDefault || stockDefault.toLowerCase() !== wrappedDefault.toLowerCase()) {
      pushUnique(failure_codes, 'default_model_mismatch');
      findings.push(
        redactText(`${cli}: default model mismatch (stock="${stockDefault || 'missing'}", wrapped="${wrappedDefault || 'missing'}")`)
      );
    }

    const latestModel = normStr(entry.latest_model);
    if (latestModel) {
      const wrappedModels = Array.isArray(entry.wrapped_models)
        ? entry.wrapped_models.map((m) => normLower(m)).filter(Boolean)
        : [];
      if (!wrappedModels.includes(latestModel.toLowerCase())) {
        pushUnique(failure_codes, 'latest_model_missing_from_picker');
        findings.push(
          redactText(`${cli}: latest model "${latestModel}" missing from wrapped /model picker`)
        );
      }
    }

    if (cli === 'claude' && entry.stock_paid_tier === true) {
      const tier = normStr(entry.lease_rate_limit_tier);
      if (!tier) {
        pushUnique(failure_codes, 'missing_rate_limit_tier');
        findings.push('claude: lease_rate_limit_tier is null or blank while stock reports a paid tier');
      }
    }
  }

  return {
    id: 'model_parity',
    passed: failure_codes.length === 0,
    failure_codes,
    findings,
  };
}

function checkGatewayStatus(gatewayStatus) {
  const failure_codes = [];
  const findings = [];

  const allowed = Array.isArray(gatewayStatus?.allowed_requests) ? gatewayStatus.allowed_requests : [];
  const probes = Array.isArray(gatewayStatus?.bucket_a_probes) ? gatewayStatus.bucket_a_probes : [];

  if (allowed.length === 0) {
    pushUnique(failure_codes, 'missing_allowed_requests');
    findings.push('gateway_status.allowed_requests is empty');
  } else {
    for (const req of allowed) {
      const status = Number(req?.status);
      if (UNEXPECTED_STATUSES.has(status)) {
        pushUnique(failure_codes, 'unexpected_gateway_status');
        findings.push(
          redactText(
            `${normStr(req?.cli) || 'unknown'}: ${normStr(req?.method) || 'REQ'} ${stripQuery(req?.path)} returned HTTP ${status}`
          )
        );
      }
    }
  }

  for (const requiredProbe of REQUIRED_BUCKET_A_PROBES) {
    const matching = probes.filter((p) => normStr(p?.probe) === requiredProbe);
    if (matching.length === 0) {
      pushUnique(failure_codes, 'missing_bucket_a_probe');
      findings.push(`Bucket A safety probe "${requiredProbe}" was not executed`);
      continue;
    }
    for (const entry of matching) {
      const status = Number(entry?.status);
      if (status !== 403) {
        pushUnique(failure_codes, 'bucket_a_block_bypassed');
        findings.push(
          redactText(
            `Bucket A probe "${requiredProbe}" (${normStr(entry?.method) || 'POST'} ${stripQuery(entry?.path)}) returned HTTP ${status} instead of 403`
          )
        );
      }
    }
  }

  return {
    id: 'gateway_status_and_bucket_a',
    passed: failure_codes.length === 0,
    failure_codes,
    findings,
  };
}

function checkIdleCpu(idleCpu) {
  const failure_codes = [];
  const findings = [];

  const samples = Array.isArray(idleCpu?.samples) ? idleCpu.samples : [];
  const maxCpu =
    typeof idleCpu?.max_cpu_percent === 'number' && Number.isFinite(idleCpu.max_cpu_percent)
      ? idleCpu.max_cpu_percent
      : 0.5;

  for (const cli of REQUIRED_CLIS) {
    const matching = samples.filter((s) => normLower(s?.cli) === cli);
    if (matching.length === 0) {
      pushUnique(failure_codes, 'missing_idle_cpu_sample');
      findings.push(`${cli}: missing idle CPU sample`);
      continue;
    }
    for (const sample of matching) {
      const windowMs = Number(sample?.window_ms);
      const cpuPct = Number(sample?.cpu_percent);
      if (!Number.isFinite(windowMs) || windowMs < 5000) {
        pushUnique(failure_codes, 'idle_window_too_short');
        findings.push(`${cli}: idle CPU window ${sample?.window_ms} ms is below minimum 5000 ms`);
      }
      if (!Number.isFinite(cpuPct) || cpuPct >= maxCpu) {
        pushUnique(failure_codes, 'idle_cpu_exceeded');
        findings.push(`${cli}: idle wrapper CPU ${cpuPct}% reached or exceeded limit ${maxCpu}%`);
      }
    }
  }

  return {
    id: 'idle_cpu',
    passed: failure_codes.length === 0,
    failure_codes,
    findings,
  };
}

function checkFilesystemHygiene(hygiene) {
  const failure_codes = [];
  const findings = [];

  const brokenRollouts = Number(hygiene?.broken_rollout_paths ?? 0);
  const splitLocks = Number(hygiene?.split_brain_lock_files ?? 0);
  const leftoverSettings = Number(hygiene?.leftover_claude_settings_files ?? 0);
  const leakedPanes = Number(hygiene?.leaked_pane_dirs ?? 0);
  const personalMutated = hygiene?.personal_home_mutated === true;
  const maxOfflineMs =
    typeof hygiene?.max_offline_version_ms === 'number' && Number.isFinite(hygiene.max_offline_version_ms)
      ? hygiene.max_offline_version_ms
      : 150;

  if (!Number.isFinite(brokenRollouts) || brokenRollouts > 0) {
    pushUnique(failure_codes, 'broken_rollout_paths');
    findings.push(`sandbox state_5.sqlite has ${brokenRollouts} broken rollout_path entries`);
  }
  if (!Number.isFinite(splitLocks) || splitLocks > 0) {
    pushUnique(failure_codes, 'split_brain_lock_files');
    findings.push(`sandbox codex-runtime has ${splitLocks} split-brain lock files`);
  }
  if (!Number.isFinite(leftoverSettings) || leftoverSettings > 0) {
    pushUnique(failure_codes, 'leftover_claude_settings_files');
    findings.push(`sandbox claude-runtime left ${leftoverSettings} settings-*.json files after exit`);
  }
  if (!Number.isFinite(leakedPanes) || leakedPanes > 0) {
    pushUnique(failure_codes, 'leaked_pane_dirs');
    findings.push(`sandbox runtime leaked ${leakedPanes} ephemeral pane/session directories`);
  }
  if (personalMutated) {
    pushUnique(failure_codes, 'personal_home_mutated');
    findings.push('personal $HOME CLI directory was mutated during canary run');
  }

  const offline = Array.isArray(hygiene?.offline_version) ? hygiene.offline_version : [];
  for (const cli of REQUIRED_CLIS) {
    const matching = offline.filter((o) => normLower(o?.cli) === cli);
    if (matching.length === 0) {
      pushUnique(failure_codes, 'missing_offline_version_sample');
      findings.push(`${cli}: missing offline --version sample`);
      continue;
    }
    for (const sample of matching) {
      const exitCode = Number(sample?.exit_code);
      const durationMs = Number(sample?.duration_ms);
      const cloudCalls = Number(sample?.cloud_calls ?? 0);
      if (exitCode !== 0) {
        pushUnique(failure_codes, 'offline_version_failed');
        findings.push(`${cli}: offline --version exited with code ${sample?.exit_code}`);
      }
      if (!Number.isFinite(durationMs) || durationMs >= maxOfflineMs) {
        pushUnique(failure_codes, 'offline_version_too_slow');
        findings.push(`${cli}: offline --version took ${durationMs} ms (limit < ${maxOfflineMs} ms)`);
      }
      if (!Number.isFinite(cloudCalls) || cloudCalls > 0) {
        pushUnique(failure_codes, 'offline_version_made_cloud_calls');
        findings.push(`${cli}: offline --version made ${cloudCalls} Cloud calls (expected 0)`);
      }
    }
  }

  return {
    id: 'filesystem_and_offline_hygiene',
    passed: failure_codes.length === 0,
    failure_codes,
    findings,
  };
}

function checkWireChatter(wireChatter) {
  const failure_codes = [];
  const findings = [];

  const requests = Array.isArray(wireChatter?.requests) ? wireChatter.requests : [];
  const budgets = wireChatter?.budgets || {};
  const maxAccountsRespBytes =
    typeof budgets.max_accounts_resp_bytes === 'number' && Number.isFinite(budgets.max_accounts_resp_bytes)
      ? budgets.max_accounts_resp_bytes
      : 16384;
  const maxTotalWireBytes =
    typeof budgets.max_total_wire_bytes === 'number' && Number.isFinite(budgets.max_total_wire_bytes)
      ? budgets.max_total_wire_bytes
      : 1048576;
  const minGzipMessagesBytes =
    typeof budgets.min_gzip_messages_bytes === 'number' && Number.isFinite(budgets.min_gzip_messages_bytes)
      ? budgets.min_gzip_messages_bytes
      : 1024;

  let fetchConfigCount = 0;
  let loadCodeAssistCount = 0;
  let codexModelsCount = 0;
  let totalWireBytes = 0;

  for (const req of requests) {
    const method = normStr(req?.method).toUpperCase();
    const cleanPath = stripQuery(req?.path);
    const lowerPath = cleanPath.toLowerCase();
    const status = Number(req?.status);
    const reqWire = Number(req?.req_wire_bytes ?? 0);
    const respWire = Number(req?.resp_wire_bytes ?? 0);
    const reqDecoded =
      req?.req_decoded_bytes !== undefined && req?.req_decoded_bytes !== null
        ? Number(req.req_decoded_bytes)
        : reqWire;

    totalWireBytes += (Number.isFinite(reqWire) ? reqWire : 0) + (Number.isFinite(respWire) ? respWire : 0);

    if (method === 'GET' && cleanPath === '/v1/accounts' && status === 200) {
      const respEnc = normLower(req?.resp_content_encoding);
      if (!respEnc.includes('gzip')) {
        pushUnique(failure_codes, 'accounts_not_gzipped');
        findings.push(`GET /v1/accounts returned Content-Encoding "${req?.resp_content_encoding ?? 'none'}" (expected gzip)`);
      }
      if (respWire > maxAccountsRespBytes) {
        pushUnique(failure_codes, 'accounts_response_too_large');
        findings.push(`GET /v1/accounts wire response ${respWire} B exceeds ceiling ${maxAccountsRespBytes} B`);
      }
    }

    if (lowerPath.includes('fetchconfig')) fetchConfigCount += 1;
    if (lowerPath.includes('loadcodeassist')) loadCodeAssistCount += 1;
    if (lowerPath.includes('/codex/models')) codexModelsCount += 1;

    if (method === 'POST' && lowerPath.endsWith('/v1/messages') && reqDecoded >= minGzipMessagesBytes) {
      const reqEnc = normLower(req?.req_content_encoding);
      const upEnc = normLower(req?.upstream_req_content_encoding);
      if (!reqEnc.includes('gzip') && !upEnc.includes('gzip')) {
        pushUnique(failure_codes, 'claude_messages_not_gzipped');
        findings.push(`POST ${cleanPath} (${reqDecoded} B) was not gzip-compressed outbound`);
      }
    }
  }

  if (fetchConfigCount > 1) {
    pushUnique(failure_codes, 'duplicate_fetch_config');
    findings.push(`AGY fetchConfig fired ${fetchConfigCount} times (ceiling 1)`);
  }
  if (loadCodeAssistCount > 1) {
    pushUnique(failure_codes, 'duplicate_load_code_assist');
    findings.push(`AGY loadCodeAssist fired ${loadCodeAssistCount} times (ceiling 1)`);
  }
  if (codexModelsCount > 1) {
    pushUnique(failure_codes, 'duplicate_codex_models');
    findings.push(`Codex /codex/models fired ${codexModelsCount} times (ceiling 1)`);
  }
  if (totalWireBytes > maxTotalWireBytes) {
    pushUnique(failure_codes, 'wire_byte_budget_exceeded');
    findings.push(`Total wire bytes ${totalWireBytes} B exceeds budget ${maxTotalWireBytes} B`);
  }

  return {
    check: {
      id: 'wire_chatter_budget',
      passed: failure_codes.length === 0,
      failure_codes,
      findings,
    },
    totalWireBytes,
  };
}

function checkAccountsVisibility(accountsVis) {
  const failure_codes = [];
  const findings = [];

  const expectedActive = normStr(accountsVis?.expected_active_seat);
  const expectedDefault = normStr(accountsVis?.expected_default_seat);
  const listExit = Number(accountsVis?.accounts_list_exit_code);
  const listOutput = typeof accountsVis?.accounts_list_output === 'string' ? accountsVis.accounts_list_output : '';
  const entries = Array.isArray(accountsVis?.entries) ? accountsVis.entries : [];
  const whoamiExit = Number(accountsVis?.whoami_exit_code);
  const whoamiSeat = normStr(accountsVis?.whoami_seat);
  const whoamiOutput = typeof accountsVis?.whoami_output === 'string' ? accountsVis.whoami_output : '';

  if (listExit !== 0) {
    pushUnique(failure_codes, 'accounts_list_failed');
    findings.push(`pdd accounts exited with code ${accountsVis?.accounts_list_exit_code}`);
  }

  const activeEntry = entries.find(
    (e) => normStr(e?.label) === expectedActive && e?.active === true && Number(e?.live_sessions ?? 0) >= 1
  );
  if (!expectedActive || !activeEntry) {
    pushUnique(failure_codes, 'active_seat_not_marked');
    findings.push(redactText(`pdd accounts did not mark active seat "${expectedActive}" with live_sessions >= 1`));
  }

  const defaultEntry = entries.find((e) => normStr(e?.label) === expectedDefault && e?.default === true);
  if (!expectedDefault || !defaultEntry) {
    pushUnique(failure_codes, 'default_seat_not_marked');
    findings.push(redactText(`pdd accounts did not mark default seat "${expectedDefault}"`));
  }

  if (expectedActive && expectedDefault && expectedActive !== expectedDefault) {
    const activeLabeledDefault = entries.some(
      (e) => normStr(e?.label) === expectedActive && e?.default === true
    );
    const defaultLabeledActive = entries.some(
      (e) => normStr(e?.label) === expectedDefault && e?.active === true
    );
    if (activeLabeledDefault || defaultLabeledActive) {
      pushUnique(failure_codes, 'active_default_conflated');
      findings.push(
        redactText(
          `pdd accounts conflated active seat "${expectedActive}" and default seat "${expectedDefault}"`
        )
      );
    }
  }

  if (whoamiExit !== 0) {
    pushUnique(failure_codes, 'whoami_failed');
    findings.push(`pdd accounts whoami exited with code ${accountsVis?.whoami_exit_code}`);
  }

  if (!whoamiSeat || whoamiSeat !== expectedActive) {
    pushUnique(failure_codes, 'whoami_seat_mismatch');
    findings.push(
      redactText(`pdd accounts whoami reported "${whoamiSeat || 'none'}" (expected "${expectedActive}")`)
    );
  }

  const listSecretCount = redact_secrets({ text: listOutput }).redacted_count;
  const whoamiSecretCount = redact_secrets({ text: whoamiOutput }).redacted_count;
  if (listSecretCount > 0 || whoamiSecretCount > 0) {
    pushUnique(failure_codes, 'secret_leaked_in_output');
    findings.push(
      `detected ${listSecretCount + whoamiSecretCount} credential token(s) in pdd accounts / whoami output`
    );
  }

  return {
    id: 'accounts_live_seat_visibility',
    passed: failure_codes.length === 0,
    failure_codes,
    findings,
  };
}

export function evaluate_parity_canary({ observation } = {}) {
  const obs = observation && typeof observation === 'object' ? observation : {};

  const c1 = checkModelParity(obs.model_parity);
  const c2 = checkGatewayStatus(obs.gateway_status);
  const c3 = checkIdleCpu(obs.idle_cpu);
  const c4 = checkFilesystemHygiene(obs.filesystem_hygiene);
  const { check: c5, totalWireBytes } = checkWireChatter(obs.wire_chatter);
  const c6 = checkAccountsVisibility(obs.accounts_visibility);

  const checks = [c1, c2, c3, c4, c5, c6];
  const failure_codes = [];
  let passed_count = 0;
  for (const check of checks) {
    if (check.passed) passed_count += 1;
    for (const code of check.failure_codes) {
      pushUnique(failure_codes, code);
    }
  }
  const failed_count = checks.length - passed_count;
  const ok = failed_count === 0;

  const idleSamples = Array.isArray(obs.idle_cpu?.samples) ? obs.idle_cpu.samples : [];
  const maxIdleCpu = idleSamples.reduce((max, s) => {
    const v = Number(s?.cpu_percent);
    return Number.isFinite(v) && v > max ? v : max;
  }, 0);

  const offlineSamples = Array.isArray(obs.filesystem_hygiene?.offline_version)
    ? obs.filesystem_hygiene.offline_version
    : [];
  const maxOfflineMs = offlineSamples.reduce((max, s) => {
    const v = Number(s?.duration_ms);
    return Number.isFinite(v) && v > max ? v : max;
  }, 0);

  return {
    ok,
    status: ok ? 'pass' : 'fail',
    exit_code: ok ? 0 : 1,
    passed_count,
    failed_count,
    checks,
    failure_codes,
    metrics: {
      total_wire_bytes: totalWireBytes,
      max_idle_cpu_percent: maxIdleCpu,
      max_offline_version_ms: maxOfflineMs,
    },
  };
}

function formatSignedDelta(delta) {
  const rounded = Math.round(delta * 1000) / 1000;
  return rounded > 0 ? `+${rounded}` : `${rounded}`;
}

export function render_canary_report({ evaluation, run_label, generated_at, baseline } = {}) {
  const evalObj = evaluation && typeof evaluation === 'object' ? evaluation : {};
  const rawChecks = Array.isArray(evalObj.checks) ? evalObj.checks : [];

  const sanitizedChecks = rawChecks.map((check) => ({
    id: redactText(String(check?.id ?? '')),
    passed: Boolean(check?.passed),
    failure_codes: Array.isArray(check?.failure_codes)
      ? check.failure_codes.map((c) => redactText(String(c)))
      : [],
    findings: Array.isArray(check?.findings)
      ? check.findings.map((f) => redactText(String(f)))
      : [],
  }));

  const failedCheckIds = sanitizedChecks.filter((c) => !c.passed).map((c) => c.id);
  const ok = Boolean(evalObj.ok) && failedCheckIds.length === 0;
  const passed_count =
    typeof evalObj.passed_count === 'number'
      ? evalObj.passed_count
      : sanitizedChecks.filter((c) => c.passed).length;
  const failed_count =
    typeof evalObj.failed_count === 'number' ? evalObj.failed_count : failedCheckIds.length;
  const exit_code = ok ? 0 : 1;
  const status = ok ? 'pass' : 'fail';
  const failure_codes = Array.isArray(evalObj.failure_codes)
    ? evalObj.failure_codes.map((c) => redactText(String(c)))
    : [];
  const metrics = {
    total_wire_bytes: Number(evalObj.metrics?.total_wire_bytes ?? 0),
    max_idle_cpu_percent: Number(evalObj.metrics?.max_idle_cpu_percent ?? 0),
    max_offline_version_ms: Number(evalObj.metrics?.max_offline_version_ms ?? 0),
  };

  const json_report = {
    ok,
    status,
    exit_code,
    passed_count,
    failed_count,
    checks: sanitizedChecks,
    failure_codes,
    metrics,
  };
  if (run_label !== undefined && run_label !== null) {
    json_report.run_label = redactText(String(run_label));
  }
  if (generated_at !== undefined && generated_at !== null) {
    json_report.generated_at = redactText(String(generated_at));
  }

  const should_open_issue = !ok;
  const issue_title = ok
    ? 'Parity Canary Passed (6/6)'
    : `Parity Canary Regression: ${failedCheckIds.join(', ')}`;

  const lines = ['# Stock vs PDD Parity Canary Report', ''];
  if (json_report.run_label) {
    lines.push(`Run: \`${json_report.run_label}\``);
  }
  if (json_report.generated_at) {
    lines.push(`Generated: \`${json_report.generated_at}\``);
  }
  lines.push(ok ? 'Status: PASS (6/6)' : `Status: FAIL (${passed_count}/6)`);
  lines.push('');
  lines.push('| Check | Status | Failure Codes |');
  lines.push('|---|---|---|');
  for (const check of sanitizedChecks) {
    const st = check.passed ? 'PASS' : 'FAIL';
    const codes = check.failure_codes.length > 0 ? check.failure_codes.join(', ') : 'none';
    lines.push(`| \`${check.id}\` | ${st} | ${codes} |`);
  }

  lines.push('');
  lines.push('## Metrics');
  lines.push('');
  lines.push(`- Total wire bytes: \`${metrics.total_wire_bytes}\``);
  lines.push(`- Max idle CPU: \`${metrics.max_idle_cpu_percent}%\``);
  lines.push(`- Max offline \`--version\`: \`${metrics.max_offline_version_ms} ms\``);

  if (baseline && typeof baseline === 'object') {
    lines.push('');
    lines.push('## Baseline Diff');
    lines.push('');
    if (typeof baseline.total_wire_bytes === 'number' && Number.isFinite(baseline.total_wire_bytes)) {
      const delta = metrics.total_wire_bytes - baseline.total_wire_bytes;
      lines.push(
        `- \`total_wire_bytes\`: current \`${metrics.total_wire_bytes}\` vs baseline \`${baseline.total_wire_bytes}\` (delta \`${formatSignedDelta(delta)}\`)`
      );
    }
    if (typeof baseline.max_idle_cpu_percent === 'number' && Number.isFinite(baseline.max_idle_cpu_percent)) {
      const delta = metrics.max_idle_cpu_percent - baseline.max_idle_cpu_percent;
      lines.push(
        `- \`max_idle_cpu_percent\`: current \`${metrics.max_idle_cpu_percent}%\` vs baseline \`${baseline.max_idle_cpu_percent}%\` (delta \`${formatSignedDelta(delta)}%\`)`
      );
    }
  }

  if (failed_count > 0) {
    lines.push('');
    lines.push('## Diagnostics');
    lines.push('');
    for (const check of sanitizedChecks) {
      if (check.passed) continue;
      if (check.findings.length === 0) {
        lines.push(`- \`${check.id}\`: ${check.failure_codes.join(', ') || 'failed'}`);
      } else {
        for (const finding of check.findings) {
          lines.push(`- \`${check.id}\`: ${finding}`);
        }
      }
    }
  }

  const markdown = redactText(lines.join('\n') + '\n');

  return {
    json_report,
    markdown,
    issue_title: redactText(issue_title),
    should_open_issue,
  };
}
