#!/usr/bin/env python3
"""testkeys.py: a test case's verdict kept, and given again while nothing it reads has changed
(QUEUE item 96), as replay.py keeps a proof's: test_prooc.py's run_cases asks it for each case.

A case's key is of
- its own text: the case as test_prooc.py holds it (a red case's name, classes, edit, exit code and
  expected text; a group, its function), followed to the end: each function by its code (not its
  line numbers), what it closes over, and every global of test_prooc.py its code names, functions
  in turn by their code; a module of this directory by its file (`case_text`);
- what it was run with: Python's version, and the environment but for names that say only where
  and how the suite runs (VOLATILE);
- every file it read, seen, not listed by hand: the case runs under strace, which writes each call
  that names a file (`traced`), of the case and of everything it starts (prove.sh, Lean, the
  compiler, each tool); the key holds each file read by its text (a file of this repository) or by
  its size and time (a file outside it: Lean's, the compiler's, Python's), each directory listed by
  its names, and each path looked up by whether it is there and what it is. What the case made
  itself (under its own TMPDIR) is not an input, as it is made from inputs; a file it copied there
  (shutil, cp) is its source, read where it is read; a .pyc read is its .py, as Python judges a
  .pyc by the .py's time, which the key does not hold.
A case whose verdict was "passed" and whose key is the same is not run again: its output is given
as it was, said "as when last run here". A case that failed keeps nothing. PROOF_CACHE=off runs
every case (a release does). No strace, or a trace not read whole: no key, the case runs as ever.

What a key does not hold (K4s, README *What a test's verdict is keyed by*): a statement of
test_prooc.py outside every case's code that changes what a case does other than through the
environment (SUITE: the suite's file is held as far as the case's code reaches); the time and size of a
file it only looked up (a program that decides by a file's time without reading it, as make does;
none here); a file read by a program not started from the case (a server); and the wall clock
(draft.py gives each try 30 s: a verdict of LEFT can depend on load, QUEUE 80).
"""
import gzip
import hashlib
import json
import marshal
import os
import re
import shutil
import stat as st
import subprocess
import sys
import types

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.realpath(os.path.join(HERE, ".."))
STORE = os.path.join(HERE, "build", "tests")
CALLS = ("openat,open,creat,newfstatat,stat,lstat,statx,access,faccessat,faccessat2,readlink,readlinkat,"
         "execve,execveat,getdents64,sendfile,copy_file_range,chdir,fchdir,clone,clone3,fork,vfork")
# what says only where and how the suite runs, not what a case does
VOLATILE = re.compile(r"^(PWD|OLDPWD|SHLVL|_|TERM|TERM_.*|COLORTERM|COLUMNS|LINES|SSH_.*|DISPLAY|XDG_SESSION_.*|"
                      r"TMPDIR|ONLY|ONLY_LEAN|TEST_JOBS|PROOF_CACHE|JUDGE_JOBS|LS_COLORS|PS1|MOTD_SHOWN|"
                      r"CLAUDE.*|INVOCATION_ID|JOURNAL_STREAM|OTEL_.*|TMUX.*|STY|WINDOW|.*_PID)$")


def on():
    # TEST_KEYS=on asks for it (since 2026-12-29; until then every run with strace on PATH was keyed):
    # tracing costs a small case more than its Lean did, and a case's key misses on any change to a
    # script of prover/; the store (replay.py, PROOF_STORE) keeps the Lean verdicts through such a change.
    return os.environ.get("TEST_KEYS") == "on" and os.environ.get("PROOF_CACHE", "on") != "off" and shutil.which("strace") is not None


# ---- a case's own text ----

def case_text(obj, globs, seen=None):
    """A text of `obj` that changes when what it would do changes (see the module's doc)."""
    seen = set() if seen is None else seen
    if isinstance(obj, (str, bytes, int, float, complex, bool, type(None), slice, type(Ellipsis))):
        return repr(obj)
    if isinstance(obj, (list, tuple)):
        return "[" + ", ".join(case_text(x, globs, seen) for x in obj) + "]"
    if isinstance(obj, dict):
        return "{" + ", ".join("%s: %s" % (case_text(k, globs, seen), case_text(v, globs, seen))
                               for k, v in sorted(obj.items(), key=lambda kv: repr(kv[0]))) + "}"
    if isinstance(obj, (set, frozenset)):
        return "{" + ", ".join(sorted(case_text(x, globs, seen) for x in obj)) + "}"
    if isinstance(obj, re.Pattern):
        return "re %r %d" % (obj.pattern, obj.flags)
    if isinstance(obj, types.ModuleType):
        f = getattr(obj, "__file__", None) or ""
        if os.path.realpath(f).startswith(HERE + os.sep):
            return "module %s %s" % (obj.__name__, hashlib.sha256(open(f, "rb").read()).hexdigest())
        return "module " + obj.__name__        # (Python's own, or a package of its: Python's version is in the key)
    if isinstance(obj, types.BuiltinFunctionType):
        return "builtin " + getattr(obj, "__qualname__", repr(obj))
    if isinstance(obj, types.FunctionType):
        if id(obj) in seen:
            return "function " + obj.__qualname__
        seen.add(id(obj))
        cells = [c.cell_contents for c in (obj.__closure__ or ()) if _full(c)]
        return "function %s(%s; defaults %s; closes over %s; attributes %s)" % (
            obj.__qualname__, code_text(obj.__code__, obj.__globals__, seen), case_text(obj.__defaults__, globs, seen),
            case_text(cells, globs, seen), case_text(dict(vars(obj)), globs, seen))
    if isinstance(obj, type) and getattr(obj, "__module__", "") in ("builtins",):
        return "type " + obj.__name__
    raise NoKey("a case holds a %s, which is not read here" % type(obj).__name__)


def _full(cell):
    try:
        cell.cell_contents
        return True
    except ValueError:
        return False


def code_text(code, globs, seen):
    parts = [code.co_code.hex(), repr(code.co_names), repr(code.co_varnames), repr(code.co_freevars),
             repr(code.co_cellvars), code.co_exceptiontable.hex() if hasattr(code, "co_exceptiontable") else ""]
    for c in code.co_consts:
        parts.append(code_text(c, globs, seen) if isinstance(c, types.CodeType) else case_text(c, globs, seen))
    for n in code.co_names:     # each global it names (an attribute's name too, where a global has it: more, never less)
        if n in globs and n not in ("failures",):     # (failures: the case's own list of what failed, empty at its start)
            parts.append("%s = %s" % (n, case_text(globs[n], globs, seen)))
    return "(" + "; ".join(parts) + ")"


def own_key(name, case, globs):
    env = sorted((k, v) for k, v in os.environ.items() if not VOLATILE.match(k))
    text = "\n".join([name, case_text(case, globs), sys.version, repr(env)])
    return hashlib.sha256(text.encode()).hexdigest()


class NoKey(Exception):
    pass


# ---- what it read ----

def traced(argv, log):
    """argv, run under strace, each call that names a file written to log."""
    return ["strace", "-f", "-qq", "-y", "--seccomp-bpf", "-e", "trace=" + CALLS, "-e", "signal=none", "-s", "4096", "-o", log] + argv


LINE = re.compile(r"^(\d+) +(.*)$")
CALL = re.compile(r"^([a-z0-9_]+)\((.*)\) += (.*)$")
FD = re.compile(r"^(?:AT_FDCWD|-?\d+)<(.*)>$")
QUOTED = re.compile(r'"((?:[^"\\]|\\.)*)"')


def _unquote(s):
    return s.encode("latin-1", "backslashreplace").decode("unicode_escape").encode("latin-1").decode("utf-8", "surrogateescape")


def _args(s):
    """The arguments of a call as strace writes them: split at the commas outside quotes, <...>, {...}, [...]."""
    out, depth, cur, q, i = [], 0, "", False, 0
    while i < len(s):
        ch = s[i]
        if q:
            cur += ch
            if ch == "\\" and i + 1 < len(s):
                cur += s[i + 1]
                i += 1
            elif ch == '"':
                q = False
        elif ch == '"':
            q, cur = True, cur + ch
        elif ch in "<{[(":
            depth, cur = depth + 1, cur + ch
        elif ch in ">}])":
            depth, cur = depth - 1, cur + ch
        elif ch == "," and depth == 0:
            out.append(cur.strip())
            cur = ""
        else:
            cur += ch
        i += 1
    if cur.strip():
        out.append(cur.strip())
    return out


def _calls(log):
    """Each call of the trace, as it is read: (pid, name, its arguments as written, its result), a call
    written in two parts (unfinished, resumed) as one. Raises NoKey where a line is not understood."""
    pending = {}
    with open(log, encoding="utf-8", errors="surrogateescape") as f:
        for raw in f:
            m = LINE.match(raw.rstrip("\n"))
            if not m:
                raise NoKey("a line of the trace not read: %r" % raw[:120])
            pid, rest = m.group(1), m.group(2)
            if rest.endswith("<unfinished ...>"):
                pending[pid] = rest[:-len("<unfinished ...>")].rstrip()
                continue
            if rest.startswith("<... "):
                head = pending.pop(pid, None)
                if head is None:
                    raise NoKey("a call resumed that did not start: %r" % raw[:120])
                rest = head + rest[rest.index("resumed>") + len("resumed>"):]
            if rest.startswith("+++") or rest.startswith("---"):
                continue
            c = CALL.match(rest)
            if not c:
                raise NoKey("a call of the trace not read: %r" % rest[:120])
            yield pid, c.group(1), c.group(2), c.group(3)


def _fd_path(a):
    f = FD.match(a)
    return f.group(1) if f else None


def reads(log, top=None):
    """What the trace says was read: {path: 'read' | 'list' | 'is' | 'absent'}, each path as first seen,
    with a copy's path taken for its source's (top: the directory the first process started in).
    Raises NoKey where a line is not understood.
    The trace is read a line at a time, twice, and what is held is the paths and the processes, not the
    calls: a case's trace may be gigabytes (QUEUE 142: 2.9 GB, held whole, was 14 GB of this process).
    The first reading is of what a call must know that the trace says later: each process's parent,
    and each file that is copied."""
    parent = {}     # (a child's first call may be written before its parent's clone returns)
    copied_from = set()
    for pid, name, args, result in _calls(log):
        if name in ("clone", "clone3", "fork", "vfork"):
            if result.split()[0].isdigit():
                parent[result.split()[0]] = pid
        elif name in ("sendfile", "copy_file_range"):
            args = _args(args)
            src = _fd_path(args[1] if name == "sendfile" else args[0])
            if src is not None:
                copied_from.add((pid, src))

    cwd = {}

    def path_of(pid, dirfd, a):
        q = QUOTED.fullmatch(a)
        if not q:
            raise NoKey("a path not read: %r" % a[:120])
        p = _unquote(q.group(1))
        if p.startswith("/"):
            return os.path.normpath(p)
        base = _fd_path(dirfd) if dirfd is not None else cwd.get(pid)
        if base is None:
            raise NoKey("a relative path with no directory known: %r" % p)
        return os.path.normpath(os.path.join(base, p)) if p else base

    copies, out = {}, {}

    def seen(pid, p, kind):
        if kind == "read" and (pid, p) in copied_from:
            kind = "is"         # (opened to be copied: what is read of it is read where the copy is)
        p = copies.get(p, p)
        out.setdefault(p, kind)
        if kind in ("read", "list") and out[p] == "is":
            out[p] = kind

    for pid, name, args, result in _calls(log):
        args = _args(args)
        for a in args[:1]:      # each AT_FDCWD<...> says the process's directory
            if a.startswith("AT_FDCWD<"):
                cwd[pid] = _fd_path(a)
        if not cwd and top:
            cwd[pid] = top
        if pid not in cwd and parent.get(pid) in cwd:
            cwd[pid] = cwd[parent[pid]]
        ok = not result.startswith("-1")
        if name in ("clone", "clone3", "fork", "vfork"):
            if ok and pid in cwd and result.split()[0].isdigit():
                cwd.setdefault(result.split()[0], cwd[pid])     # (a child starts where its parent is; with CLONE_FS, it stays so)
            continue
        absent = result.startswith("-1 ENOENT") or result.startswith("-1 ENOTDIR")
        if name in ("chdir", "fchdir"):
            if ok:
                cwd[pid] = path_of(pid, None, args[0]) if name == "chdir" else _fd_path(args[0])
            continue
        if name in ("sendfile", "copy_file_range"):
            src, dst = (_fd_path(args[1]), _fd_path(args[0])) if name == "sendfile" else (_fd_path(args[0]), _fd_path(args[2]))
            if src is None or dst is None:
                raise NoKey("a copy whose files are not said: %s" % name)
            copies[dst] = copies.get(src, src)     # (from here on, what is read of dst is read of src)
            continue
        if name == "getdents64":
            d = _fd_path(args[0])
            if d is None:
                raise NoKey("a directory listed that is not said")
            seen(pid, d, "list")
            continue
        if name in ("openat", "open", "creat"):
            p = path_of(pid, args[0] if name == "openat" else None, args[1] if name == "openat" else args[0])
            flags = args[2] if name == "openat" else (args[1] if name == "open" else "O_WRONLY|O_CREAT")
            if ok:
                r = FD.match(result.split(" ")[0])
                if r:
                    p = r.group(1)
                kind = "list" if "O_DIRECTORY" in flags else ("is" if "O_WRONLY" in flags else "read")
                seen(pid, p, kind)
            elif absent:
                seen(pid, p, "absent")
            continue
        if name in ("newfstatat", "statx", "faccessat", "faccessat2", "readlinkat", "execveat"):
            p = path_of(pid, args[0], args[1])
        elif name in ("stat", "lstat", "access", "readlink", "execve"):
            p = path_of(pid, None, args[0])
        else:
            raise NoKey("a call not read: %s" % name)
        if ok:
            seen(pid, p, "read" if name.startswith("execve") else "is")
        elif absent:
            seen(pid, p, "absent")
    return out


SUITE = os.path.join(HERE, "test_prooc.py")


def inputs(found, scratch):
    """Of what was read, what the case did not make: {path: kind}, a .pyc as its .py. Not the suite's own
    file, which the case's process runs: the case is held to its text by its own key, as far as its
    code reaches (own_key), so that a change to one case does not rerun every other."""
    out = {}
    for p, kind in found.items():
        if p == SUITE:
            continue
        if p.startswith(("/proc/", "/sys/", "/dev/", "/run/")) or p in ("/proc", "/sys", "/dev", "/run"):
            continue
        if p == scratch or p.startswith(scratch + os.sep):
            continue
        if kind == "list" and scratch.startswith(p.rstrip(os.sep) + os.sep):
            continue        # (a directory that holds the case's own, a temporary one others write too: its names are not read for the case)
        lean = toolchain()
        if lean and (p == lean or p.startswith(lean + os.sep)):
            p, kind = lean, "toolchain"     # (Lean's thousands of files, as one: its version and its program)
        if p.endswith(".pyc") and os.path.basename(os.path.dirname(p)) == "__pycache__":
            src = os.path.join(os.path.dirname(os.path.dirname(p)), os.path.basename(p).split(".")[0] + ".py")
            p, kind = src, "read"
        out.setdefault(p, kind)
        if kind in ("read", "list") and out[p] == "is":
            out[p] = kind
    return out


def toolchain():
    """The directory of the Lean that LEAN names (its bin/'s parent), resolved; or None."""
    lean = os.environ.get("LEAN")
    if not lean or not os.path.isabs(lean):
        return None
    return os.path.dirname(os.path.dirname(os.path.realpath(lean)))


def state(path, kind, memo):
    """What the key holds of `path`: its text's hash (a file of this repository read), or its size and
    time (one outside it), its names (a directory listed), what it is (looked up), or that it is not there."""
    if (path, kind) in memo:
        return memo[(path, kind)]
    try:
        s = os.stat(path)
    except OSError:
        r = "absent"
    else:
        if kind == "toolchain":
            lean = os.path.join(path, "bin", "lean")
            v = subprocess.run([lean, "--version"], capture_output=True, text=True).stdout if os.path.exists(lean) else ""
            r = "lean %s %s" % (v.strip(), state(lean, "read", memo))
        elif kind == "absent" or kind == "is":
            r = "dir" if st.S_ISDIR(s.st_mode) else "file" if st.S_ISREG(s.st_mode) else "other"
        elif kind == "list":
            r = "dir " + hashlib.sha256("\n".join(sorted(os.listdir(path))).encode("utf-8", "surrogateescape")).hexdigest() \
                if st.S_ISDIR(s.st_mode) else "not a dir"
        elif not st.S_ISREG(s.st_mode):
            r = "other"
        elif os.path.realpath(path).startswith(ROOT + os.sep):
            h = hashlib.sha256()
            with open(path, "rb") as f:
                for b in iter(lambda: f.read(1 << 20), b""):
                    h.update(b)
            r = "text " + h.hexdigest()
        else:
            r = "file %d %d" % (s.st_size, s.st_mtime_ns)
    memo[(path, kind)] = r
    return r


# ---- kept ----

def where(name):
    return os.path.join(STORE, hashlib.sha256(name.encode()).hexdigest()[:24] + ".json.gz")


def kept(name, own, memo):
    """The result kept for this case, if its key is as when it last passed here; else None."""
    if not on():
        return None
    try:
        with gzip.open(where(name), "rt") as f:
            k = json.load(f)
    except (OSError, ValueError, EOFError):
        return None
    if k.get("name") != name or k.get("own") != own:
        return None
    for p, kind, was in k["inputs"]:
        if state(p, kind, memo) != was:
            return None
    return k["result"]


def keep(name, own, found, scratch, result, before):
    """After a case passed: its key, of the state of each input as it was before the run began where
    that was taken (`before`: each file of this repository the suite started with), so that a file
    changed while the case ran makes the next key differ."""
    ins = inputs(found, scratch)
    memo = {}
    rows = []
    for p, kind in sorted(ins.items()):
        was = before.get(p) if kind == "read" and p in before else state(p, kind, memo)
        rows.append([p, kind, was])
    os.makedirs(STORE, exist_ok=True)
    tmp = where(name) + ".part.%d" % os.getpid()
    with gzip.open(tmp, "wt") as f:
        json.dump({"name": name, "own": own, "inputs": rows, "result": result}, f)
    os.replace(tmp, where(name))
    return len(rows)


def repository_texts():
    """Each file of this repository the suite starts with, by its text: {path: 'text HASH'} (not .git,
    build/ or the links to Lean and Python, which are outside it)."""
    out = {}
    for d, dirs, files in os.walk(ROOT):
        dirs[:] = [x for x in dirs if x not in (".git", "build", "__pycache__") and not os.path.islink(os.path.join(d, x))]
        for f in files:
            p = os.path.join(d, f)
            if os.path.islink(p) or not os.path.isfile(p):
                continue
            out[p] = state(p, "read", {})
    return out
