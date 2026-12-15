// Prompt: prompts/cli/prove.prompt.md

//! Defer termination while a command owns disposable resources. The handler only
//! records a signal. Normal control flow can then reap children and run destructors.

use std::sync::{
    atomic::{AtomicI32, Ordering},
    Mutex,
};

static SIGNAL: AtomicI32 = AtomicI32::new(0);
static HANDLERS: Mutex<(usize, [libc::sigaction; 2])> =
    Mutex::new((0, unsafe { std::mem::zeroed() }));
const SIGNALS: [i32; 2] = [libc::SIGINT, libc::SIGTERM];

extern "C" fn notify(signal: i32) {
    SIGNAL.store(signal, Ordering::Relaxed);
}

pub(crate) struct Guard(());

impl Guard {
    pub(crate) fn install() -> std::io::Result<Self> {
        let mut state = HANDLERS.lock().unwrap_or_else(|e| e.into_inner());
        if state.0 == 0 {
            SIGNAL.store(0, Ordering::Relaxed);
            // SAFETY: sigaction receives initialized storage and the callback only
            // writes a lock-free atomic. The mutex serializes install and restore.
            unsafe {
                let mut action: libc::sigaction = std::mem::zeroed();
                action.sa_sigaction = notify as *const () as libc::sighandler_t;
                libc::sigemptyset(&mut action.sa_mask);
                action.sa_flags = libc::SA_RESTART;
                for (i, signal) in SIGNALS.into_iter().enumerate() {
                    if libc::sigaction(signal, &action, &mut state.1[i]) != 0 {
                        let err = std::io::Error::last_os_error();
                        if i > 0 {
                            libc::sigaction(SIGNALS[0], &state.1[0], std::ptr::null_mut());
                        }
                        return Err(err);
                    }
                }
            }
        }
        state.0 += 1;
        Ok(Self(()))
    }
}

impl Drop for Guard {
    fn drop(&mut self) {
        let mut state = HANDLERS.lock().unwrap_or_else(|e| e.into_inner());
        state.0 -= 1;
        if state.0 == 0 {
            for (signal, old) in SIGNALS.into_iter().zip(&state.1) {
                // SAFETY: the saved actions outlive both restoration calls.
                unsafe {
                    libc::sigaction(signal, old, std::ptr::null_mut());
                }
            }
            SIGNAL.store(0, Ordering::Relaxed);
        }
    }
}

pub(crate) fn pending() -> Option<i32> {
    let sig = SIGNAL.load(Ordering::Relaxed);
    (sig != 0).then_some(sig)
}
