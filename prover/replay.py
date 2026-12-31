#!/usr/bin/env python3
"""replay.py: the key of each check prove.sh makes, of exactly what decides its verdict and nothing
else; so that a check whose key is as when it last passed here is not made again (prover/README.md,
"What a verdict is keyed by", says why each key is enough).

    replay.py lean --home H --lib M,... --made C,... [--own M=FILE ...] [--program] ROOT...
        the key of the kernel's verdict (and the audit's, and leanchecker's) on the modules ROOT...:
        Lean's version, the audit's rules (H/Audit.lean), the allow-list (H/allowlist.py,
        H/Parse.lean), and the text of every Lean file the roots
        import, followed to the end, each found from its `import` lines, never listed by hand. A
        module is the prover's library (one of --lib: H/M.lean), the check's own (--own), Lean's own
        (Init, Std, Lean, Lake: its version), or one another check made (gen/M.lean or proofs/M.lean,
        exactly one): that one only if it is a module of a class of --made (the classes proved before
        this one in this run of prove.sh, by allowlist.py's MODULE_OF; none: `--made ""`), and
        build/M.olean.src says it was made from the text it has now. A class not yet made in this run
        has in gen/ the text an earlier run left, and a key of that text would stand for a check
        prove.sh refuses when it makes it (the Fable review of ba540b1, finding 11).
        A file that may read the world at elaboration (include_str, #eval, IO...) makes no key;
        --program: the roots are programs run by `lean --run`, whose IO is theirs to do.
        --staged: run in a directory staged for one domain (prove.sh, `staged`), which holds the Lean text of
        that domain, the laws of what it uses, and nothing else, each compiled from the text beside it
        in this run or under a key of this kind: every module found is under the key by its text, and
        --made and the stamps are not asked (there is no other run's file there to mistake). The key
        says it is of a staged check, so none stands for a check made where more could be seen.
        --built: no key either when a file one of the roots imports has no compiled file in build/ (a
        key for the store, below: a Lean run without what it imports would say so, and that is no
        verdict on the text).
        A file is named in the key by where it is in the check, never by where the check is: a
        module of the prover's library as lib/M.lean, another as the check names it (gen/...,
        proofs/...). So the key is the same in every copy of a domain (until 2026-12-29 the library's
        files were named by H's path, and a copy's key was its own).
    replay.py stamp --home H --lib M,... M=FILE ...
        after a check passed: build/M.olean.src, the hash of the text each module of its own was
        made from, read by the key of every later check that imports it.
    replay.py cxx [--input FILE ...] -- COMPILER FLAGS... SOURCE
        the key of a run of the C++ compiled from SOURCE: the compiler's version, its flags, every
        file the compiler itself says the source includes (its -M list, system headers too), and each
        --input (a script it reads).
    replay.py kept KIND KEY --out FILE --err FILE [--olean FILE]
    replay.py keep KIND KEY STATUS --out FILE --err FILE [--olean FILE]
    replay.py kept KIND --out FILE --err FILE [--olean FILE] (and as lean: --home H ... ROOT...)
    replay.py keep KIND KEY STATUS --out FILE --err FILE [--olean FILE] (and as lean: --home H ... ROOT...)
        the store (PROOF_STORE, a directory; prover/README.md, "The store"): a verdict of a check of
        the kind KIND ("lean", "audit NAME", "leanchecker NAME") under the key KEY (of `replay.py
        lean`), kept with what the check wrote (its output, its errors, and for Lean the compiled
        file), for any run of prove.sh anywhere that makes the same key. `keep` after a check ended
        with STATUS: kept only if it is a verdict, accepted (0) or refused (1, and the output says
        the refusal as that program says one: Lean an error at a place in a file, the audit
        REFUSED); a kill, a cap, a failure to start is none, and nothing is written. Written whole
        beside its place, then renamed: two runs keeping one key leave one entry, the first.
        `kept` prints the status kept (0 or 1) and writes the files as the check did; exit 3: none
        kept. With lean's arguments in place of KEY (prove.sh's way: one start of Python a check, not
        two), `kept` takes the key itself and prints it first, then the status, or `-` for none kept
        (exit 0; exit 3: no key); and `keep` takes the key again and keeps nothing if it is not KEY
        (the text changed while the check ran). An entry that is not what its own hash, name, kind and key say is never used: CACHE
        MISTAKE on stderr, exit 5.
Each of lean, stamp and cxx prints the key, one line. Exit 3, and why on stderr, when no key can be made (an import not
found, an olean made from another text, a file of the check missing): the check is then made as ever.
Run where prove.sh runs (the domain's directory).
"""
import hashlib
import json
import os
import re
import subprocess
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from allowlist import MODULE_OF   # noqa: E402  (the modules of a class: the same list a proof's imports are held to)

TOOLCHAIN = ("Init", "Std", "Lean", "Lake")
# What lets Lean's elaboration read the world outside the file's text and its imports: a file that says
# any of it makes no key (a Diff program, run by `lean --run` on its script, is the one allowed: its
# input is in the comparison's key).
OUTSIDE = re.compile(rb"include_str|#eval|run_cmd|run_elab|run_meta|initialize|\bIO\b|System\b|getEnv|FilePath|writeModule|liftIO|BaseIO|\bEIO\b")


class NoKey(Exception):
    pass


def read(path):
    try:
        with open(path, "rb") as f:
            return f.read()
    except OSError:
        raise NoKey("%s: not there" % path)


def imports(text, path):
    """The modules a Lean file imports: its header, the lines before anything else, which Lean
    requires imports to be. Anything in the header not understood here makes no key: a key that
    missed an import would not change when that import's text does."""
    s = text.decode("utf-8")
    found = []
    i = 0
    while i < len(s):
        if s[i].isspace():
            i += 1
        elif s.startswith("--", i):
            j = s.find("\n", i)
            i = len(s) if j < 0 else j + 1
        elif s.startswith("/-", i):
            depth, i = 1, i + 2
            while depth and i < len(s):
                if s.startswith("/-", i):
                    depth, i = depth + 1, i + 2
                elif s.startswith("-/", i):
                    depth, i = depth - 1, i + 2
                else:
                    i += 1
            if depth:
                raise NoKey("%s: a comment in its header does not end" % path)
        else:
            m = re.match(r"(prelude|import)\b", s[i:])
            if not m:
                # The header ends: the first line that is not an import. The module system's header
                # (`module`, `public import`, `meta import`), a BOM, or an import past the header is
                # not read here: no key, rather than a key that misses an import.
                if re.match(r"﻿|(module|public|meta|private)\b", s[i:]) or \
                        re.search(r"^[ \t]*((public|meta|private)[ \t]+)*import\b", s[i:], re.M):
                    raise NoKey("%s: a header not read here (the module system, or an import past the header)" % path)
                return found
            if m.group(1) == "prelude":
                i += m.end()
                continue
            j = s.find("\n", i)
            line = s[i:len(s) if j < 0 else j]
            words = line.split()[1:]
            if not words or not all(re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*(\.[A-Za-z_][A-Za-z_0-9]*)*", w) for w in words):
                raise NoKey("%s: an import line not read here: %r" % (path, line))
            found.extend(words)
            i = len(s) if j < 0 else j + 1
    return found


class Lean:
    def __init__(self, home, lib, own, made=(), built=False, staged=False):
        self.home, self.lib, self.own, self.made, self.built = home, set(lib), dict(own), list(made), built
        self.staged = staged
        self.cache = {}

    def place(self, m, path):
        """How M's file is named in a key: by where it is in the check, not where the check is."""
        if m not in self.own and m in self.lib:
            return "lib/%s.lean" % m
        return path

    def source(self, m):
        """(where M's text is, and whether another check made it), or None for Lean's own."""
        if m.split(".")[0] in TOOLCHAIN:
            return None
        if m in self.own:
            return self.own[m], False
        if m in self.lib:
            return os.path.join(self.home, m + ".lean"), False
        rel = m.replace(".", "/") + ".lean"
        there = [p for p in (os.path.join("gen", rel), os.path.join("proofs", rel)) if os.path.isfile(p)]
        if len(there) != 1:
            raise NoKey("import %s: %s" % (m, "found in both gen/ and proofs/" if there else "not found in gen/, proofs/ or the prover's library"))
        return there[0], True

    def closure(self, roots):
        """Every module the roots import, followed to the end: {module: (path, text, made elsewhere)}."""
        seen, todo = {}, list(roots)
        while todo:
            m = todo.pop()
            if m in seen:
                continue
            src = self.source(m)
            if src is None:
                continue
            path, external = src
            text = read(path)
            seen[m] = (path, text, external)
            todo.extend(imports(text, path))
        return seen

    def text_hash(self, m):
        """The hash of the text M was made from: its own, and of all it imports."""
        if m not in self.cache:
            h = hashlib.sha256()
            for n, (path, text, _) in sorted(self.closure([m]).items()):
                h.update(b"== %s %s\n" % (n.encode(), self.place(n, path).encode()))
                h.update(text)
            self.cache[m] = h.hexdigest()
        return self.cache[m]

    def key(self, roots, program=False):
        lean = os.environ.get("LEAN", "lean")
        h = hashlib.sha256()
        h.update(subprocess.run([lean, "--version"], capture_output=True, check=True).stdout)
        if self.staged:
            h.update(b"== staged: in a directory of one domain's inputs alone\n")
        h.update(b"== the audit's rules\n" + read(os.path.join(self.home, "Audit.lean")))
        # what a proof file may say (QUEUE items 78 and 81), and the program that parses it for the list, by this
        # Lean (in the key above) and the library (the closure below holds what the proofs import of it)
        h.update(b"== the allow-list\n" + read(os.path.join(self.home, "allowlist.py")) + read(os.path.join(self.home, "Parse.lean")))
        # and what makes the check: the one script every run of Lean goes through (it applies the list, then the
        # seal) and the seal. A verdict kept is of a run they made: one made by another text of them is not this
        # check's (2026-12-31: with lean.sh changed to write into what a proof is checked against, a hit said
        # "accepted already" where the run refuses). So every key of before that day is of another kind, and none
        # of them is met again.
        h.update(b"== what runs it, and seals it (keys of 2026-12-31 on)\n" + read(os.path.join(self.home, "lean.sh")) + read(os.path.join(self.home, "capped.sh")))
        for n, (path, text, external) in sorted(self.closure(roots).items()):
            if not (program and n in roots) and OUTSIDE.search(text):
                raise NoKey("%s: it may read what is outside its text and imports at elaboration (%s)" % (path, OUTSIDE.search(text).group(0).decode()))
            if external and not self.staged:
                if not any(n == c + s for c in self.made for s in MODULE_OF):
                    raise NoKey("import %s: a module of no class proved before this one in this run (its text in %s may be an earlier run's)" % (n, path))
                stamp = os.path.join("build", n.replace(".", "/") + ".olean.src")
                if not os.path.isfile(stamp) or open(stamp).read().strip() != self.text_hash(n):
                    raise NoKey("build/%s.olean: not made from the text %s has now (no %s that says so)" % (n.replace(".", "/"), path, stamp))
            if self.built and n not in roots and not os.path.isfile(os.path.join("build", n.replace(".", "/") + ".olean")):
                raise NoKey("import %s: no build/%s.olean for the check to import" % (n, n.replace(".", "/")))
            h.update(b"== %s %s\n" % (n.encode(), self.place(n, path).encode()))
            h.update(text)
        return h.hexdigest()


# ---- the store: a verdict kept for every run that makes the same key ----

class Mistake(Exception):
    pass


# What each kind of check says when it refuses: a status of 1 without it is not that program's verdict
# (a file not found, an import not compiled, no room to write), and is not kept.
REFUSAL = {"lean": re.compile(rb"^[^\s:]+\.lean:\d+:\d+: error", re.M), "audit": re.compile(rb"^REFUSED: ", re.M)}


def entry(store, kind, key):
    if not re.fullmatch(r"[0-9a-f]{64}", key):
        raise SystemExit("replay.py: %r is not a key" % key)
    name = hashlib.sha256(("%s\n%s\n" % (kind, key)).encode()).hexdigest()
    return name, os.path.join(store, name[:2], name)


def keep(store, kind, key, status, out, err, olean):
    """Keeps the verdict, if it is one; says whether it did."""
    said, errs = read(out), read(err)
    refusal = REFUSAL.get(kind.split()[0])
    if status == 0:
        compiled = read(olean) if olean else b""
        if olean and not compiled:
            return False
    elif status == 1 and refusal is not None and refusal.search(said):
        compiled = b""
    else:
        return False
    name, path = entry(store, kind, key)
    if os.path.exists(path):
        return False        # (the first stays: an entry is never written over)
    head = json.dumps({"entry": name, "kind": kind, "key": key, "status": status,
                       "out": len(said), "err": len(errs), "olean": len(compiled)}, sort_keys=True).encode() + b"\n"
    body = head + said + errs + compiled
    os.makedirs(os.path.dirname(path), exist_ok=True)
    part = "%s.part.%d.%s" % (path, os.getpid(), os.urandom(4).hex())
    with open(part, "wb") as f:
        f.write(hashlib.sha256(body).hexdigest().encode() + b"\n" + body)
    os.replace(part, path)
    return True


def kept(store, kind, key, out, err, olean):
    """The status kept, its files written as the check wrote them; None: none kept."""
    name, path = entry(store, kind, key)
    try:
        with open(path, "rb") as f:
            data = f.read()
    except FileNotFoundError:
        return None
    digest, _, body = data.partition(b"\n")
    if hashlib.sha256(body).hexdigest().encode() != digest:
        raise Mistake("%s: it is not what its own hash says" % path)
    head, _, rest = body.partition(b"\n")
    try:
        h = json.loads(head)
        same = (h["entry"], h["kind"], h["key"]) == (name, kind, key)
        status, n_out, n_err, n_olean = h["status"], h["out"], h["err"], h["olean"]
    except (ValueError, KeyError, TypeError):
        raise Mistake("%s: its first line is not read" % path)
    if not same:
        raise Mistake("%s: it says it is of another check than the one asked (%s, key %s)" % (path, kind, key))
    if status not in (0, 1) or n_out + n_err + n_olean != len(rest) or (status == 1 and n_olean) or (status == 0 and bool(olean) != bool(n_olean)):
        raise Mistake("%s: what it holds is not a verdict of %s" % (path, kind))
    with open(out, "wb") as f:
        f.write(rest[:n_out])
    with open(err, "wb") as f:
        f.write(rest[n_out:n_out + n_err])
    if status == 0 and olean:
        os.makedirs(os.path.dirname(olean) or ".", exist_ok=True)
        part = "%s.part.%d" % (olean, os.getpid())
        with open(part, "wb") as f:
            f.write(rest[n_out + n_err:])
        os.replace(part, olean)
    return status


def cxx_key(command, inputs):
    h = hashlib.sha256()
    h.update(subprocess.run([command[0], "--version"], capture_output=True, check=True).stdout)
    h.update(("== flags %r\n" % command[1:]).encode())
    r = subprocess.run(command + ["-M", "-MF", "/dev/stdout", "-o", "/dev/null"], capture_output=True)
    if r.returncode != 0:
        raise NoKey("%s: its includes not listed by the compiler: %s" % (command[-1], r.stderr.decode(errors="replace").strip()[-200:]))
    files = r.stdout.decode().replace("\\\n", " ").split(":", 1)[1].split()
    for f in sorted(set(files)):
        h.update(b"== %s\n" % f.encode())
        h.update(read(f))
    for f in inputs:
        h.update(b"== input %s\n" % f.encode())
        h.update(read(f))
    return h.hexdigest()


def pairs(args):
    out = []
    for a in args:
        m, _, path = a.partition("=")
        out.append((m, path))
    return out


def main(argv):
    mode, rest = argv[0], argv[1:]
    program = "--program" in rest
    rest = [a for a in rest if a != "--program"]
    built = "--built" in rest
    rest = [a for a in rest if a != "--built"]
    staged = "--staged" in rest
    rest = [a for a in rest if a != "--staged"]
    opts = {"--home": None, "--lib": "", "--made": None, "--own": [], "--input": [], "--out": None, "--err": None, "--olean": None}
    plain, command = [], []
    i = 0
    while i < len(rest):
        a = rest[i]
        if a == "--":
            command = rest[i + 1:]
            break
        if a in opts:
            if isinstance(opts[a], list):
                opts[a].append(rest[i + 1])
            else:
                opts[a] = rest[i + 1]
            i += 2
        else:
            plain.append(a)
            i += 1
    if mode == "lean":
        if opts["--made"] is None and not staged:      # (not left to a default: a key that asked nothing of its imports' classes)
            raise SystemExit("replay.py lean: --made C,... is required (the classes proved before this one in this run)")
        made = [c for c in (opts["--made"] or "").split(",") if c]
        return Lean(opts["--home"], opts["--lib"].split(","), pairs(opts["--own"]), made, built, staged).key(plain, program)
    if mode == "stamp":
        own = pairs(plain)
        lean = Lean(opts["--home"], opts["--lib"].split(","), own)
        for m, _ in own:
            stamp = os.path.join("build", m.replace(".", "/") + ".olean.src")
            os.makedirs(os.path.dirname(stamp), exist_ok=True)
            with open(stamp, "w") as f:
                f.write(lean.text_hash(m) + "\n")
        return ""
    if mode == "cxx":
        return cxx_key(command, opts["--input"])
    if mode in ("kept", "keep"):
        store = os.environ.get("PROOF_STORE")
        if not store or not os.path.isdir(store):
            raise SystemExit("replay.py %s: PROOF_STORE is not a directory" % mode)
        if opts["--out"] is None or opts["--err"] is None:
            raise SystemExit("replay.py %s: --out FILE --err FILE" % mode)
        taken = None        # the key taken here, of lean's arguments, where they are given
        if opts["--home"] is not None:
            n = 1 if mode == "kept" else 3
            made = [c for c in (opts["--made"] or "").split(",") if c]
            taken = Lean(opts["--home"], opts["--lib"].split(","), pairs(opts["--own"]), made, built, staged).key(plain[n:])
            plain = plain[:n] + ([taken] if mode == "kept" else [])
        if len(plain) != (2 if mode == "kept" else 3):
            raise SystemExit("replay.py %s: KIND KEY%s --out FILE --err FILE [--olean FILE]" % (mode, "" if mode == "kept" else " STATUS"))
        if mode == "keep":
            if taken is None or taken == plain[1]:
                keep(store, plain[0], plain[1], int(plain[2]), opts["--out"], opts["--err"], opts["--olean"])
            return ""
        status = kept(store, plain[0], plain[1], opts["--out"], opts["--err"], opts["--olean"])
        with open(os.path.join(store, "log"), "a") as f:       # (one line a check asked for: what a run found kept, and what it made)
            f.write("%s %s\n" % ("made" if status is None else "kept", plain[0].split()[0]))
        if taken is not None:
            return "%s %s" % (taken, "-" if status is None else status)
        if status is None:
            sys.exit(3)
        return str(status)
    raise SystemExit("replay.py: lean, stamp, cxx, kept or keep")


if __name__ == "__main__":
    try:
        out = main(sys.argv[1:])
    except NoKey as e:
        print("replay.py: no key: %s" % e, file=sys.stderr)
        sys.exit(3)
    except Mistake as e:
        print("CACHE MISTAKE: the store's entry %s: not used" % e, file=sys.stderr)
        sys.exit(5)
    if out:
        print(out)
