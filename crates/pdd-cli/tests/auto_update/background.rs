//! End-to-end checks for background updates on independent terminal streams.
#![cfg(any(target_os = "linux", target_os = "macos"))]

use std::fs;
use std::process::Command;

// Separate pseudo-terminals preserve stderr and stdout independently. The local
// proxy holds the worker's CONNECT open until the foreground process exits.
#[test]
fn interactive_test_returns_without_waiting_and_preserves_both_streams() {
    if pdd_infra::fs_safe::current_uid() == 0 {
        return;
    }
    let tmp = tempfile::tempdir().unwrap();
    let exe = tmp.path().join("pdd");
    fs::copy(env!("CARGO_BIN_EXE_pdd"), &exe).unwrap();
    let result=Command::new("python3").current_dir(tmp.path()).arg("-c").arg(r#"
import os, pty, socket, subprocess, time, pathlib, select, tty
lock=pathlib.Path('.pdd-update.lock')
proxy=socket.socket()
proxy.bind(('127.0.0.1',0))
proxy.listen()
proxy.settimeout(5)
env=dict(PDD_RUNTIME_CLIENT_NO_INSTALL='1',HOME=os.getcwd(),PATH='/usr/bin:/bin',HTTPS_PROXY='http://127.0.0.1:%s'%proxy.getsockname()[1])
def invoke(args, **extra):
    fds=[pty.openpty() for _ in range(3)]
    for m,s in fds: tty.setraw(s)
    proc=subprocess.Popen(['./pdd']+args,env={**env,**extra},stdin=fds[0][1],stdout=fds[1][1],stderr=fds[2][1])
    code=proc.wait(timeout=5)
    def read(fd):
        data=b''
        while select.select([fd],[],[],0)[0]: data+=os.read(fd,8192)
        return data
    result=(code,read(fds[1][0]),read(fds[2][0]))
    for pair in fds:
        for fd in pair: os.close(fd)
    return result
args=['test']
baseline=invoke(args,PDD_NO_AUTO_UPDATE='1')
assert baseline[0]!=0 and baseline[2],baseline
for flag in ['CI','PDD_AGENT_SESSION','PDD_AUTOPILOT_CONTEXT','TF_BUILD']:
    assert invoke(args,**{flag:''})==baseline
for args_off in [['test','--lf','--fresh'],['test','--offline'],['test','--help'],['status','--json'],args+['--json'],['owner','missing']]:
    invoke(args_off)
time.sleep(.15)
assert not lock.exists()
assert invoke(args)==baseline
conn,_=proxy.accept()
assert b'api.github.com' in conn.recv(1024)
assert lock.read_text().isdigit()
assert invoke(args)==baseline
manual=invoke(['update'],PDD_NO_AUTO_UPDATE='1')
assert manual[0]==1 and b'lock' in manual[2],manual
conn.close()
time.sleep(.2)
stamp=lock.read_bytes()
assert invoke(args)==baseline
time.sleep(.15)
assert lock.read_bytes()==stamp and not select.select([proxy],[],[],0)[0]
lock.write_text("0")
lock.chmod(0o400)
assert invoke(args)==baseline
assert not select.select([proxy],[],[],.2)[0]
"#).output().unwrap();
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
}
