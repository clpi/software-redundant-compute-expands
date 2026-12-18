"""A pre-loaded checker process, so checking a proof costs a fork instead of a fresh Python start.

start() forks the zygote before the caller starts any thread (a fork is only safe from a process
with one thread). The zygote compiles the checker scripts once, then waits on a pipe. For each
request it forks a worker that runs the checker script exactly as `python3 CHECKER PROB PROOF
--root ROOT` would, and reports the worker's exit code and whether it printed CHECKED. The verdict
is the checker's own; nothing here decides one.

If the zygote is unavailable or a worker ends without a verdict (killed, crashed), the caller falls
back to a fresh process, so a proof is never dropped because of this shortcut.
"""
import contextlib
import io
import os
import signal
import sys
import threading

HERE = os.path.dirname(os.path.abspath(__file__))
REASON = os.path.dirname(HERE)
CHECKERS = ("check_hyp.py", "check.py", "check_res.py", "check_gen.py")


class Zygote:
    def __init__(self, req_w, res_r, pid):
        self.req_w, self.pid = req_w, pid
        self.res = os.fdopen(res_r, "r")
        self.lock = threading.Lock()
        self.waiting = {}   # request id -> [event, worker pid, verdict]
        self.n = 0
        threading.Thread(target=self._read, daemon=True).start()

    def _read(self):
        for line in self.res:
            parts = line.rstrip("\n").split("\t")
            with self.lock:
                slot = self.waiting.get(parts[0])
            if slot is None:
                continue
            if parts[1] == "pid":
                slot[1] = int(parts[2])
            else:
                slot[2] = (int(parts[2]), parts[3] == "1")
                slot[0].set()
        with self.lock:   # the zygote is gone: wake everyone, they fall back
            for slot in self.waiting.values():
                slot[0].set()

    def check(self, checker, prob, pf, root, timeout):
        """(exit code, printed CHECKED) from the checker, or None when there is no verdict"""
        with self.lock:
            self.n += 1
            rid = str(self.n)
            slot = self.waiting[rid] = [threading.Event(), None, None]
        try:
            os.write(self.req_w, ("\t".join([rid, checker, prob, pf, root]) + "\n").encode())
        except OSError:
            return None
        ok = slot[0].wait(timeout)
        with self.lock:
            self.waiting.pop(rid, None)
        if not ok and slot[1]:
            try:
                os.kill(slot[1], signal.SIGKILL)
            except ProcessLookupError:
                pass
        return slot[2]


def _serve(req_r, res_w):
    codes = {}
    for c in CHECKERS:
        path = os.path.join(REASON, c)
        codes[c] = (compile(open(path).read(), path, "exec"), path)
    sys.path.insert(0, REASON)
    for mod in ("check_hyp", "horn"):   # what the checkers import, loaded once here
        __import__(mod)
    signal.signal(signal.SIGCHLD, signal.SIG_IGN)   # workers are reaped by the kernel
    reqs = os.fdopen(req_r, "r")
    for line in reqs:
        rid, checker, prob, pf, root = line.rstrip("\n").split("\t")
        if checker not in codes:
            os.write(res_w, f"{rid}\tdone\t2\t0\n".encode())
            continue
        pid = os.fork()
        if pid:
            os.write(res_w, f"{rid}\tpid\t{pid}\n".encode())
            continue
        code, path = codes[checker]
        sys.argv = [path, prob, pf, "--root", root]
        out = io.StringIO()
        rc = 0
        try:
            with contextlib.redirect_stdout(out):
                exec(code, {"__name__": "__main__", "__file__": path})
        except SystemExit as e:
            rc = e.code if isinstance(e.code, int) else (0 if e.code is None else 1)
        except BaseException:
            rc = 1
        os.write(res_w, f"{rid}\tdone\t{rc}\t{1 if 'CHECKED' in out.getvalue() else 0}\n".encode())
        os._exit(0)
    os._exit(0)


def start():
    """fork the zygote; call before starting any thread. Returns a Zygote, or None if fork fails."""
    req_r, req_w = os.pipe()
    res_r, res_w = os.pipe()
    try:
        pid = os.fork()
    except OSError:
        for fd in (req_r, req_w, res_r, res_w):
            os.close(fd)
        return None
    if pid == 0:
        os.close(req_w)
        os.close(res_r)
        try:
            _serve(req_r, res_w)
        finally:
            os._exit(0)
    os.close(req_r)
    os.close(res_w)
    return Zygote(req_w, res_r, pid)
