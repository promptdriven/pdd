"""Drive the real setup command on a terminal and wait for its flushed prompt."""

import errno
import os
import pty
import select
import subprocess
import sys
import time
from pathlib import Path

binary, reply, changed_file, *args = sys.argv[1:]
question = b"Apply repository setup? [Y/n] "
master, slave = pty.openpty()
with subprocess.Popen([binary, *args], stdin=slave, stdout=slave, stderr=slave) as child:
    os.close(slave)
    transcript = bytearray()
    answered_gh_install = False
    answered_agent_install = False
    answered_mcp = False
    answered_global_ps = False
    answered_telemetry = False
    answered = False
    deadline = time.monotonic() + 30
    try:
        while True:
            remaining = deadline - time.monotonic()
            if remaining <= 0 or not select.select([master], [], [], remaining)[0]:
                raise TimeoutError("timed out waiting for setup")
            try:
                data = os.read(master, 4096)
            except OSError as exc:
                if exc.errno == errno.EIO:
                    break
                raise
            if not data:
                break
            transcript.extend(data)
            if not answered_gh_install and b"Install GitHub CLI (gh) now? [Y/n] " in transcript:
                os.write(master, b"n\n")
                answered_gh_install = True
            if not answered_agent_install and b"No coding agent CLI found. Install one now? [Y/n] " in transcript:
                os.write(master, b"n\n")
                answered_agent_install = True
            if not answered_mcp and b"? [y/N/d] " in transcript:
                os.write(master, b"n\n")
                answered_mcp = True
            if not answered_global_ps and b"Start in Prompt Space by default in " in transcript:
                os.write(master, b"n\n")
                answered_global_ps = True
            if not answered_telemetry and b"recommended: on)? [Y/n] " in transcript:
                os.write(master, b"\n")
                answered_telemetry = True
            if not answered and question in transcript:
                if changed_file:
                    Path(changed_file).write_bytes(b"Edited during preview\n")
                os.write(master, b"\x04" if reply == "EOF" else reply.encode() + b"\n")
                answered = True
    finally:
        sys.stdout.buffer.write(transcript)
        os.close(master)
        if child.poll() is None:
            try:
                child.wait(timeout=2)
            except subprocess.TimeoutExpired:
                child.kill()
    sys.exit(child.wait())
