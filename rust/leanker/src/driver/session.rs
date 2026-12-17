// SPDX-License-Identifier: BSD-2-Clause

use std::collections::BTreeMap;
use std::sync::Mutex;

use super::VerifierSession;

static NAMED_SESSIONS: Mutex<Option<(u64, BTreeMap<u64, VerifierSession>)>> = Mutex::new(None);

pub(super) fn open(session: VerifierSession) -> Result<String, String> {
    let mut state = NAMED_SESSIONS
        .lock()
        .map_err(|_| "session registry poisoned".to_owned())?;
    let (next, sessions) = state.get_or_insert_with(|| (1, BTreeMap::new()));
    let id = *next;
    *next = next
        .checked_add(1)
        .ok_or_else(|| "session handle exhausted".to_owned())?;
    sessions.insert(id, session);
    Ok(format!("{{\"ok\":true,\"session_id\":{id}}}"))
}

pub(super) fn close(id: Option<u64>) -> Result<String, String> {
    let id = id.ok_or_else(|| "session_close requires session_id".to_owned())?;
    let mut state = NAMED_SESSIONS
        .lock()
        .map_err(|_| "session registry poisoned".to_owned())?;
    let found = state
        .as_mut()
        .and_then(|(_, sessions)| sessions.remove(&id));
    found
        .map(|_| "{\"ok\":true}".to_owned())
        .ok_or_else(|| "unknown session handle".to_owned())
}

pub(super) fn take(id: u64) -> Result<VerifierSession, String> {
    NAMED_SESSIONS
        .lock()
        .map_err(|_| "session registry poisoned".to_owned())?
        .as_mut()
        .and_then(|(_, sessions)| sessions.remove(&id))
        .ok_or_else(|| format!("unknown session handle {id}"))
}

pub(super) fn restore(id: u64, session: VerifierSession) {
    if let Ok(mut sessions) = NAMED_SESSIONS.lock()
        && let Some((_, map)) = sessions.as_mut()
    {
        map.insert(id, session);
    }
}

pub(super) fn validate_allowed_axioms(
    session_allowed: Option<&Vec<String>>,
    req_allowed: Option<&Vec<String>>,
    env_axioms: &[String],
    run_axioms: &[String],
) -> Result<(), String> {
    for policy in [session_allowed, req_allowed].into_iter().flatten() {
        for axiom in env_axioms.iter().chain(run_axioms) {
            if !policy.contains(axiom) {
                return Err(format!("policy_violation: unpermitted axiom {axiom}"));
            }
        }
    }
    Ok(())
}

pub(super) fn json_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

pub(super) fn fmt_str_array(items: &[String]) -> String {
    format!(
        "[{}]",
        items
            .iter()
            .map(|s| json_str(s))
            .collect::<Vec<_>>()
            .join(",")
    )
}
