// Prompt: prompts/cli/login-pool.prompt.md

//! Cross-platform PTY runner (`#[cfg(unix)]` native POSIX PTY; `#[cfg(not(unix))]` direct stdio fallback).

#[cfg(unix)]
mod unix_impl {
    // Pure native Rust POSIX PTY supervisor & raw-TTY bridge (zero Python/Node delegation).
    //
    // Uses standard POSIX `posix_openpt`/`grantpt`/`unlockpt`, `TIOCSWINSZ`/`TIOCGWINSZ`,
    // `TIOCSCTTY`, `termios` raw mode with RAII restore, self-pipe `SIGWINCH`/`SIGINT`/`SIGTERM`/`SIGHUP`
    // forwarding, process-group `killpg`, and `poll(2)`.

    use std::collections::BTreeMap;

    #[cfg(target_os = "linux")]
    type IoctlReq = libc::Ioctl;
    #[cfg(not(target_os = "linux"))]
    type IoctlReq = libc::c_ulong;
    use std::ffi::CString;
    use std::io::{self, Write};
    use std::os::unix::io::RawFd;
    use std::os::unix::process::{CommandExt, ExitStatusExt};
    use std::path::Path;
    use std::process::{Child, Command, Stdio};
    use std::sync::atomic::{AtomicI32, Ordering};
    use std::thread;
    use std::time::{Duration, Instant};

    static SIGNAL_PIPE_WRITE_FD: AtomicI32 = AtomicI32::new(-1);

    extern "C" fn handle_pty_signal(sig: libc::c_int) {
        let fd = SIGNAL_PIPE_WRITE_FD.load(Ordering::Relaxed);
        if fd >= 0 {
            let byte = (sig as u8).to_ne_bytes();
            unsafe {
                let _ = libc::write(fd, byte.as_ptr().cast(), 1);
            }
        }
    }

    struct OwnedFd(RawFd);

    impl OwnedFd {
        fn fd(&self) -> RawFd {
            self.0
        }
    }

    impl Drop for OwnedFd {
        fn drop(&mut self) {
            if self.0 >= 0 {
                unsafe {
                    libc::close(self.0);
                }
                self.0 = -1;
            }
        }
    }

    struct RawTermGuard {
        fd: RawFd,
        orig: libc::termios,
        active: bool,
    }

    impl RawTermGuard {
        fn enter_if_tty(fd: RawFd) -> Option<Self> {
            if unsafe { libc::isatty(fd) } != 1 {
                return None;
            }
            let mut orig: libc::termios = unsafe { std::mem::zeroed() };
            if unsafe { libc::tcgetattr(fd, &mut orig) } != 0 {
                return None;
            }
            let mut raw = orig;
            unsafe {
                libc::cfmakeraw(&mut raw);
            }
            if unsafe { libc::tcsetattr(fd, libc::TCSANOW, &raw) } != 0 {
                return None;
            }
            Some(Self {
                fd,
                orig,
                active: true,
            })
        }

        fn restore(&mut self) {
            if self.active {
                self.active = false;
                unsafe {
                    libc::tcsetattr(self.fd, libc::TCSANOW, &self.orig);
                }
            }
        }
    }

    impl Drop for RawTermGuard {
        fn drop(&mut self) {
            self.restore();
        }
    }

    struct SignalHookGuard {
        read_fd: OwnedFd,
        write_fd: OwnedFd,
        prev_winch: libc::sigaction,
        prev_int: libc::sigaction,
        prev_term: libc::sigaction,
        prev_hup: libc::sigaction,
    }

    impl SignalHookGuard {
        fn install() -> io::Result<Self> {
            let mut fds = [0 as RawFd; 2];
            if unsafe { libc::pipe(fds.as_mut_ptr()) } != 0 {
                return Err(io::Error::last_os_error());
            }
            for fd in fds {
                unsafe {
                    let flags = libc::fcntl(fd, libc::F_GETFL);
                    libc::fcntl(fd, libc::F_SETFL, flags | libc::O_NONBLOCK);
                    let fd_flags = libc::fcntl(fd, libc::F_GETFD);
                    libc::fcntl(fd, libc::F_SETFD, fd_flags | libc::FD_CLOEXEC);
                }
            }
            SIGNAL_PIPE_WRITE_FD.store(fds[1], Ordering::SeqCst);

            let mut sa: libc::sigaction = unsafe { std::mem::zeroed() };
            sa.sa_sigaction = handle_pty_signal as *const () as usize;
            sa.sa_flags = libc::SA_RESTART;
            unsafe { libc::sigemptyset(&mut sa.sa_mask) };

            let mut prev_winch: libc::sigaction = unsafe { std::mem::zeroed() };
            let mut prev_int: libc::sigaction = unsafe { std::mem::zeroed() };
            let mut prev_term: libc::sigaction = unsafe { std::mem::zeroed() };
            let mut prev_hup: libc::sigaction = unsafe { std::mem::zeroed() };

            unsafe {
                libc::sigaction(libc::SIGWINCH, &sa, &mut prev_winch);
                libc::sigaction(libc::SIGINT, &sa, &mut prev_int);
                libc::sigaction(libc::SIGTERM, &sa, &mut prev_term);
                libc::sigaction(libc::SIGHUP, &sa, &mut prev_hup);
            }

            Ok(Self {
                read_fd: OwnedFd(fds[0]),
                write_fd: OwnedFd(fds[1]),
                prev_winch,
                prev_int,
                prev_term,
                prev_hup,
            })
        }

        fn read_fd(&self) -> RawFd {
            self.read_fd.fd()
        }
    }

    impl Drop for SignalHookGuard {
        fn drop(&mut self) {
            SIGNAL_PIPE_WRITE_FD.store(-1, Ordering::SeqCst);
            let _ = self.write_fd.fd();
            unsafe {
                libc::sigaction(libc::SIGWINCH, &self.prev_winch, std::ptr::null_mut());
                libc::sigaction(libc::SIGINT, &self.prev_int, std::ptr::null_mut());
                libc::sigaction(libc::SIGTERM, &self.prev_term, std::ptr::null_mut());
                libc::sigaction(libc::SIGHUP, &self.prev_hup, std::ptr::null_mut());
            }
        }
    }

    #[cfg(target_os = "macos")]
    fn pty_slave_name(master: RawFd) -> io::Result<CString> {
        let mut name_buf = [0 as libc::c_char; 256];
        let rc = unsafe {
            libc::ioctl(
                master,
                libc::TIOCPTYGNAME as libc::c_ulong,
                name_buf.as_mut_ptr(),
            )
        };
        if rc == 0 {
            let slave_path = unsafe { std::ffi::CStr::from_ptr(name_buf.as_ptr()) };
            if !slave_path.to_bytes().is_empty() {
                return CString::new(slave_path.to_bytes())
                    .map_err(|_| io::Error::new(io::ErrorKind::InvalidInput, "invalid ptsname"));
            }
        }
        static PTSNAME_LOCK: std::sync::Mutex<()> = std::sync::Mutex::new(());
        let _guard = PTSNAME_LOCK
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner());
        let ptr = unsafe { libc::ptsname(master) };
        if ptr.is_null() {
            return Err(io::Error::last_os_error());
        }
        let slave_path = unsafe { std::ffi::CStr::from_ptr(ptr) };
        CString::new(slave_path.to_bytes())
            .map_err(|_| io::Error::new(io::ErrorKind::InvalidInput, "invalid ptsname"))
    }

    #[cfg(not(target_os = "macos"))]
    fn pty_slave_name(master: RawFd) -> io::Result<CString> {
        let mut name_buf = [0 as libc::c_char; 256];
        let rc = unsafe { libc::ptsname_r(master, name_buf.as_mut_ptr(), name_buf.len()) };
        if rc != 0 {
            return Err(io::Error::from_raw_os_error(rc));
        }
        let slave_path = unsafe { std::ffi::CStr::from_ptr(name_buf.as_ptr()) };
        CString::new(slave_path.to_bytes())
            .map_err(|_| io::Error::new(io::ErrorKind::InvalidInput, "invalid ptsname"))
    }

    /// Open a POSIX PTY master/slave pair without requiring `-lutil`.
    pub fn open_pty_pair(rows: u16, cols: u16) -> io::Result<(RawFd, RawFd)> {
        let master = unsafe { libc::posix_openpt(libc::O_RDWR | libc::O_NOCTTY) };
        if master < 0 {
            return Err(io::Error::last_os_error());
        }
        let master_guard = OwnedFd(master);
        unsafe {
            let fd_flags = libc::fcntl(master, libc::F_GETFD);
            libc::fcntl(master, libc::F_SETFD, fd_flags | libc::FD_CLOEXEC);
            if libc::grantpt(master) != 0 || libc::unlockpt(master) != 0 {
                return Err(io::Error::last_os_error());
            }
        }

        let c_path = pty_slave_name(master)?;
        let slave = unsafe { libc::open(c_path.as_ptr(), libc::O_RDWR | libc::O_NOCTTY) };
        if slave < 0 {
            return Err(io::Error::last_os_error());
        }
        let ws = libc::winsize {
            ws_row: rows.max(1),
            ws_col: cols.max(1),
            ws_xpixel: 0,
            ws_ypixel: 0,
        };
        unsafe {
            libc::ioctl(slave, libc::TIOCSWINSZ, &ws);
        }

        let raw_master = master_guard.0;
        std::mem::forget(master_guard);
        Ok((raw_master, slave))
    }

    pub fn query_tty_winsize(fd: RawFd) -> (u16, u16) {
        let mut ws: libc::winsize = unsafe { std::mem::zeroed() };
        if unsafe { libc::ioctl(fd, libc::TIOCGWINSZ, &mut ws) } == 0
            && ws.ws_row > 0
            && ws.ws_col > 0
        {
            (ws.ws_row, ws.ws_col)
        } else {
            (24, 80)
        }
    }

    pub fn set_pty_winsize(fd: RawFd, rows: u16, cols: u16) {
        if rows == 0 || cols == 0 {
            return;
        }
        let ws = libc::winsize {
            ws_row: rows,
            ws_col: cols,
            ws_xpixel: 0,
            ws_ypixel: 0,
        };
        unsafe {
            libc::ioctl(fd, libc::TIOCSWINSZ, &ws);
        }
    }

    fn killpg_safe(pid: libc::pid_t, sig: libc::c_int) -> bool {
        if pid <= 0 {
            return false;
        }
        if unsafe { libc::kill(-pid, sig) } == 0 {
            return true;
        }
        unsafe { libc::kill(pid, sig) == 0 }
    }

    fn terminate_child_group(child: &mut Child) {
        let pid = child.id() as libc::pid_t;
        if !killpg_safe(pid, libc::SIGTERM) {
            return;
        }
        let deadline = Instant::now() + Duration::from_millis(500);
        while Instant::now() < deadline {
            if let Ok(Some(_)) = child.try_wait() {
                return;
            }
            thread::sleep(Duration::from_millis(20));
        }
        let _ = killpg_safe(pid, libc::SIGKILL);
    }

    #[derive(Debug, Clone)]
    pub struct PtyRunOutcome {
        exit_code: i32,
        signal: Option<String>,
        aborted_by_parent_signal: Option<String>,
    }

    impl PtyRunOutcome {
        pub fn exit_code(&self) -> i32 {
            self.exit_code
        }

        pub fn signal(&self) -> Option<&str> {
            self.signal.as_deref()
        }

        pub fn aborted_by_parent_signal(&self) -> Option<&str> {
            self.aborted_by_parent_signal.as_deref()
        }
    }

    pub struct PtyRunRequest<'a> {
        pub command: &'a str,
        pub args: &'a [String],
        pub cwd: &'a Path,
        pub env: &'a BTreeMap<String, String>,
        pub forward_stdout: bool,
        pub settle_ms: u64,
    }

    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub enum PtyReadAction {
        Bytes(usize),
        Retry,
        EofOrError,
    }

    pub fn is_transient_pty_errno(errno: Option<i32>) -> bool {
        errno.is_some_and(|e| e == libc::EINTR || e == libc::EAGAIN || e == libc::EWOULDBLOCK)
    }

    pub fn classify_pty_read_result(n: isize, errno: Option<i32>) -> PtyReadAction {
        if n > 0 {
            PtyReadAction::Bytes(n as usize)
        } else if n < 0 && is_transient_pty_errno(errno) {
            PtyReadAction::Retry
        } else {
            PtyReadAction::EofOrError
        }
    }

    fn signal_name_from_num(sig: libc::c_int) -> String {
        match sig {
            libc::SIGINT => "SIGINT".to_string(),
            libc::SIGTERM => "SIGTERM".to_string(),
            libc::SIGHUP => "SIGHUP".to_string(),
            libc::SIGKILL => "SIGKILL".to_string(),
            other => format!("SIG{other}"),
        }
    }

    fn exit_code_from_status(
        status: Option<std::process::ExitStatus>,
        parent_sig: Option<&str>,
    ) -> (i32, Option<String>) {
        if let Some(sig) = parent_sig {
            let code = match sig {
                "SIGINT" => 130,
                "SIGTERM" => 143,
                "SIGHUP" => 129,
                _ => 1,
            };
            return (code, Some(sig.to_string()));
        }
        match status {
            Some(st) => {
                if let Some(code) = st.code() {
                    (code, None)
                } else if let Some(sig) = st.signal() {
                    (128 + sig, Some(signal_name_from_num(sig)))
                } else {
                    (1, None)
                }
            }
            None => (1, None),
        }
    }

    /// Run an interactive command attached to a native POSIX PTY, forwarding stdin/stdout,
    /// `SIGWINCH` window resizes, `SIGINT`/`SIGTERM`/`SIGHUP`, and honoring a periodic
    /// `poll_hook` (e.g. structured rollout monitor) that returns `true` to abort/rotate.
    pub fn run_command_in_pty<FOut, FPoll>(
        req: &PtyRunRequest<'_>,
        mut on_output: FOut,
        mut should_abort: FPoll,
    ) -> io::Result<PtyRunOutcome>
    where
        FOut: FnMut(&[u8]),
        FPoll: FnMut() -> bool,
    {
        let (init_rows, init_cols) = query_tty_winsize(libc::STDOUT_FILENO);
        let (master_raw, slave_raw) = open_pty_pair(init_rows, init_cols)?;
        let master_fd = OwnedFd(master_raw);
        let slave_fd = OwnedFd(slave_raw);

        let mut cmd = Command::new(req.command);
        cmd.args(req.args)
            .current_dir(req.cwd)
            .env_clear()
            .envs(req.env)
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(Stdio::null());

        let sfd = slave_fd.fd();
        unsafe {
            cmd.pre_exec(move || {
                if libc::setsid() < 0 {
                    return Err(io::Error::last_os_error());
                }
                let _ = libc::ioctl(sfd, libc::TIOCSCTTY as IoctlReq, 0);
                if libc::dup2(sfd, 0) < 0 || libc::dup2(sfd, 1) < 0 || libc::dup2(sfd, 2) < 0 {
                    return Err(io::Error::last_os_error());
                }
                if sfd > 2 {
                    libc::close(sfd);
                }
                Ok(())
            });
        }

        let mut child = cmd.spawn()?;
        drop(slave_fd);

        let child_pid = child.id() as libc::pid_t;
        let sig_guard = SignalHookGuard::install()?;
        let mut raw_guard = RawTermGuard::enter_if_tty(libc::STDIN_FILENO);

        let mut aborted_by_parent: Option<String> = None;
        let mut abort_deadline: Option<Instant> = None;
        let mut buf = [0u8; 16_384];
        let mut stdout_handle = io::stdout();
        let mut stdin_open = true;

        loop {
            if let Some(dl) = abort_deadline {
                if Instant::now() >= dl {
                    terminate_child_group(&mut child);
                    break;
                }
            } else if should_abort() {
                if req.settle_ms == 0 {
                    terminate_child_group(&mut child);
                    break;
                }
                abort_deadline = Some(Instant::now() + Duration::from_millis(req.settle_ms));
            }

            let mut pfds = [
                libc::pollfd {
                    fd: master_fd.fd(),
                    events: libc::POLLIN,
                    revents: 0,
                },
                libc::pollfd {
                    fd: sig_guard.read_fd(),
                    events: libc::POLLIN,
                    revents: 0,
                },
                libc::pollfd {
                    fd: if stdin_open { libc::STDIN_FILENO } else { -1 },
                    events: libc::POLLIN,
                    revents: 0,
                },
            ];

            let rc = unsafe { libc::poll(pfds.as_mut_ptr(), pfds.len() as libc::nfds_t, 50) };
            if rc < 0 {
                let err = io::Error::last_os_error();
                if err.kind() == io::ErrorKind::Interrupted {
                    continue;
                }
                terminate_child_group(&mut child);
                break;
            }

            // Check signal self-pipe
            if pfds[1].revents & libc::POLLIN != 0 {
                let mut sbuf = [0u8; 32];
                let n = unsafe {
                    libc::read(sig_guard.read_fd(), sbuf.as_mut_ptr().cast(), sbuf.len())
                };
                if n > 0 {
                    for &b in &sbuf[..n as usize] {
                        let sig = b as libc::c_int;
                        match sig {
                            libc::SIGWINCH => {
                                let (r, c) = query_tty_winsize(libc::STDOUT_FILENO);
                                set_pty_winsize(master_fd.fd(), r, c);
                                let _ = killpg_safe(child_pid, libc::SIGWINCH);
                            }
                            libc::SIGINT => {
                                let _ = killpg_safe(child_pid, libc::SIGINT);
                            }
                            libc::SIGTERM | libc::SIGHUP => {
                                aborted_by_parent = Some(signal_name_from_num(sig));
                                if let Some(ref mut g) = raw_guard {
                                    g.restore();
                                }
                                terminate_child_group(&mut child);
                            }
                            _ => {}
                        }
                    }
                }
                if aborted_by_parent.is_some() {
                    break;
                }
            }

            // Read PTY master output
            if pfds[0].revents & (libc::POLLIN | libc::POLLHUP) != 0 {
                let n = unsafe { libc::read(master_fd.fd(), buf.as_mut_ptr().cast(), buf.len()) };
                match classify_pty_read_result(n, io::Error::last_os_error().raw_os_error()) {
                    PtyReadAction::Bytes(len) => {
                        let slice = &buf[..len];
                        if req.forward_stdout {
                            let _ = stdout_handle.write_all(slice);
                            let _ = stdout_handle.flush();
                        }
                        on_output(slice);
                    }
                    PtyReadAction::Retry => {}
                    PtyReadAction::EofOrError => break,
                }
            }

            // Forward stdin to PTY master
            if stdin_open && pfds[2].revents & (libc::POLLIN | libc::POLLHUP) != 0 {
                let n =
                    unsafe { libc::read(libc::STDIN_FILENO, buf.as_mut_ptr().cast(), buf.len()) };
                match classify_pty_read_result(n, io::Error::last_os_error().raw_os_error()) {
                    PtyReadAction::Retry => {}
                    PtyReadAction::EofOrError => {
                        stdin_open = false;
                    }
                    PtyReadAction::Bytes(total) => {
                        let mut written = 0usize;
                        while written < total {
                            let w = unsafe {
                                libc::write(
                                    master_fd.fd(),
                                    buf[written..total].as_ptr().cast(),
                                    total - written,
                                )
                            };
                            if w < 0 {
                                if is_transient_pty_errno(io::Error::last_os_error().raw_os_error())
                                {
                                    continue;
                                }
                                break;
                            }
                            if w == 0 {
                                break;
                            }
                            written += w as usize;
                        }
                    }
                }
            }

            if let Ok(Some(_)) = child.try_wait() {
                // Drain any buffered output from master before exiting
                loop {
                    let mut drain_pfd = libc::pollfd {
                        fd: master_fd.fd(),
                        events: libc::POLLIN,
                        revents: 0,
                    };
                    let drc = unsafe { libc::poll(&mut drain_pfd, 1, 20) };
                    if drc <= 0 || drain_pfd.revents & libc::POLLIN == 0 {
                        break;
                    }
                    let n =
                        unsafe { libc::read(master_fd.fd(), buf.as_mut_ptr().cast(), buf.len()) };
                    if n <= 0 {
                        break;
                    }
                    let slice = &buf[..n as usize];
                    if req.forward_stdout {
                        let _ = stdout_handle.write_all(slice);
                        let _ = stdout_handle.flush();
                    }
                    on_output(slice);
                }
                break;
            }
        }

        if let Some(ref mut g) = raw_guard {
            g.restore();
        }
        drop(master_fd);
        drop(sig_guard);

        let status = child.wait().ok();
        let (exit_code, signal) = exit_code_from_status(status, aborted_by_parent.as_deref());
        Ok(PtyRunOutcome {
            exit_code,
            signal,
            aborted_by_parent_signal: aborted_by_parent,
        })
    }

    /// Spawn a child process inside a native POSIX PTY and return a programmatic controller
    /// handle (master fd + child) — used for interactive testing and native PTY harnesses.
    pub struct PtyHandle {
        master: OwnedFd,
        child: Child,
    }

    impl PtyHandle {
        pub fn spawn(
            command: &str,
            args: &[String],
            cwd: &Path,
            env: &BTreeMap<String, String>,
            rows: u16,
            cols: u16,
        ) -> io::Result<Self> {
            let (master_raw, slave_raw) = open_pty_pair(rows, cols)?;
            let master = OwnedFd(master_raw);
            let slave = OwnedFd(slave_raw);

            let mut cmd = Command::new(command);
            cmd.args(args)
                .current_dir(cwd)
                .env_clear()
                .envs(env)
                .stdin(Stdio::null())
                .stdout(Stdio::null())
                .stderr(Stdio::null());

            let sfd = slave.fd();
            unsafe {
                cmd.pre_exec(move || {
                    if libc::setsid() < 0 {
                        return Err(io::Error::last_os_error());
                    }
                    let _ = libc::ioctl(sfd, libc::TIOCSCTTY as IoctlReq, 0);
                    if libc::dup2(sfd, 0) < 0 || libc::dup2(sfd, 1) < 0 || libc::dup2(sfd, 2) < 0 {
                        return Err(io::Error::last_os_error());
                    }
                    if sfd > 2 {
                        libc::close(sfd);
                    }
                    Ok(())
                });
            }
            let child = cmd.spawn()?;
            drop(slave);
            Ok(Self { master, child })
        }

        pub fn master_fd(&self) -> RawFd {
            self.master.fd()
        }

        pub fn child_pid(&self) -> u32 {
            self.child.id()
        }

        pub fn write_all(&self, data: &[u8]) -> io::Result<()> {
            let mut off = 0;
            while off < data.len() {
                let n = unsafe {
                    libc::write(
                        self.master.fd(),
                        data[off..].as_ptr().cast(),
                        data.len() - off,
                    )
                };
                if n < 0 {
                    let err = io::Error::last_os_error();
                    if is_transient_pty_errno(err.raw_os_error()) {
                        continue;
                    }
                    return Err(err);
                }
                if n == 0 {
                    return Err(io::Error::new(io::ErrorKind::WriteZero, "pty write 0"));
                }
                off += n as usize;
            }
            Ok(())
        }

        pub fn read_available(&self, timeout_ms: i32) -> io::Result<Vec<u8>> {
            let mut pfd = libc::pollfd {
                fd: self.master.fd(),
                events: libc::POLLIN,
                revents: 0,
            };
            let rc = unsafe { libc::poll(&mut pfd, 1, timeout_ms) };
            if rc <= 0 || pfd.revents & libc::POLLIN == 0 {
                return Ok(Vec::new());
            }
            let mut buf = [0u8; 8192];
            let n = unsafe { libc::read(self.master.fd(), buf.as_mut_ptr().cast(), buf.len()) };
            if n <= 0 {
                return Ok(Vec::new());
            }
            Ok(buf[..n as usize].to_vec())
        }

        pub fn resize(&self, rows: u16, cols: u16) {
            set_pty_winsize(self.master.fd(), rows, cols);
            let _ = killpg_safe(self.child.id() as libc::pid_t, libc::SIGWINCH);
        }

        pub fn signal_group(&self, sig: libc::c_int) {
            let _ = killpg_safe(self.child.id() as libc::pid_t, sig);
        }

        pub fn try_wait(&mut self) -> io::Result<Option<std::process::ExitStatus>> {
            self.child.try_wait()
        }

        pub fn wait_exit(&mut self) -> io::Result<i32> {
            let st = self.child.wait()?;
            Ok(st
                .code()
                .unwrap_or_else(|| st.signal().map(|s| 128 + s).unwrap_or(1)))
        }
    }
}

#[cfg(unix)]
pub use unix_impl::*;

#[cfg(not(unix))]
mod non_unix_impl {
    use std::collections::BTreeMap;
    use std::io;
    use std::path::Path;
    use std::process::{Command, Stdio};

    #[derive(Debug, Clone)]
    pub struct PtyRunOutcome {
        exit_code: i32,
        signal: Option<String>,
        aborted_by_parent_signal: Option<String>,
    }

    impl PtyRunOutcome {
        pub fn exit_code(&self) -> i32 {
            self.exit_code
        }

        pub fn signal(&self) -> Option<&str> {
            self.signal.as_deref()
        }

        pub fn aborted_by_parent_signal(&self) -> Option<&str> {
            self.aborted_by_parent_signal.as_deref()
        }
    }

    pub struct PtyRunRequest<'a> {
        pub command: &'a str,
        pub args: &'a [String],
        pub cwd: &'a Path,
        pub env: &'a BTreeMap<String, String>,
        pub forward_stdout: bool,
        pub settle_ms: u64,
    }

    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub enum PtyReadAction {
        Bytes(usize),
        Retry,
        EofOrError,
    }

    pub fn is_transient_pty_errno(_errno: Option<i32>) -> bool {
        false
    }

    pub fn classify_pty_read_result(n: isize, errno: Option<i32>) -> PtyReadAction {
        if n > 0 {
            PtyReadAction::Bytes(n as usize)
        } else if n < 0 && is_transient_pty_errno(errno) {
            PtyReadAction::Retry
        } else {
            PtyReadAction::EofOrError
        }
    }

    pub fn run_command_in_pty<FOut, FPoll>(
        req: &PtyRunRequest<'_>,
        mut _on_output: FOut,
        mut _should_abort: FPoll,
    ) -> io::Result<PtyRunOutcome>
    where
        FOut: FnMut(&[u8]),
        FPoll: FnMut() -> bool,
    {
        let status = Command::new(req.command)
            .args(req.args)
            .current_dir(req.cwd)
            .env_clear()
            .envs(req.env)
            .stdin(Stdio::inherit())
            .stdout(Stdio::inherit())
            .stderr(Stdio::inherit())
            .status()?;
        Ok(PtyRunOutcome {
            exit_code: status.code().unwrap_or(1),
            signal: None,
            aborted_by_parent_signal: None,
        })
    }
}

#[cfg(not(unix))]
pub use non_unix_impl::*;
