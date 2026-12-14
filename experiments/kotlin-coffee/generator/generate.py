#!/usr/bin/env python3
"""The claim generator, the command: read each domain of src/strong (Reader.kt, the compiler's
PSI), write what is owed of it (owed.py), and run that and its claims file small (Small.kt),
keeping each domain's result by a key of everything the result rests on.

The cache (as the C++ prover's, for its reasons: "development that checks n domains for the n+1
domain is O(n^2) and it shows", the owner, 2026-11-29):
  - a domain whose key is in the cache is said PASSED, as when last checked, and is not run;
    its text is read every time, since the key is of it;
  - the key: the generator's major.minor (its files themselves, while they are not a release),
    the Kotlin and Java versions, the seed, the domain's text, what was generated of it, its
    claims file, and, of each domain it or its claims name, only that domain's ABI in a
    language-neutral form and its claims: never its code, so a change inside a used domain
    re-checks that domain alone. Trusted files it names are in the key whole;
  - a key is written only for a domain that passed in a run that ended ("done"): a failure, a
    crash, a signal, or a tool that cannot start keeps nothing;
  - keyed by what was read, never by where: no path is in a key, and the cache is a directory
    (CLAIMS_CACHE_DIR, default build/cache) that any working copy may share. Every key is kept.
  - CLAIMS_CACHE=off checks every domain again.

Usage: generate.py [seed]            check (0 all passed, 1 a failure or refusal, 2 the run broke)
       generate.py --release X.Y.Z   release the generator's files as that version
"""
import hashlib
import json
import os
import re
import subprocess
import sys
import time

import owed

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
GEN = os.path.join(HERE, "generator")
FILES = ["Reader.kt", "Small.kt", "owed.py", "generate.py"]      # the generator: what VERSION is of
LIB = os.path.join(HERE, ".pixi", "envs", "default", "libexec", "kotlin", "lib")
CP = os.pathsep.join(os.path.join(LIB, j) for j in ("kotlin-compiler.jar", "kotlin-stdlib.jar"))
OPT_IN = ["-opt-in=org.jetbrains.kotlin.config.CompilerConfiguration.Internals",
          "-opt-in=org.jetbrains.kotlin.CoreEnvironmentDeprecation",
          "-opt-in=org.jetbrains.kotlin.compiler.plugin.ExperimentalCompilerApi"]


def sha(*parts):
    h = hashlib.sha256()
    for p in parts:
        h.update(p.encode())
        h.update(b"\0")
    return h.hexdigest()


def text(path):
    with open(path) as f:
        return f.read()


def files_hash():
    return sha(*(n + "\n" + text(os.path.join(GEN, n)) for n in FILES))


def version():
    """(version, what of it is in the key). A release is VERSION's line, 'X.Y.Z sha256'; the key
    holds X.Y while the files are as released, and their hash when they are not."""
    v, released = text(os.path.join(GEN, "VERSION")).split()
    now = files_hash()
    if now == released:
        return v, "generator " + ".".join(v.split(".")[:2])
    return v + "+unreleased", "generator unreleased " + now


def release(new):
    old = text(os.path.join(GEN, "VERSION")).split()[0]
    as_ints = lambda v: tuple(int(x) for x in v.split("."))
    if as_ints(new) <= as_ints(old):
        sys.exit(f"release: {new} is not after {old}")
    with open(os.path.join(GEN, "VERSION"), "w") as f:
        f.write(f"{new} {files_hash()}\n")
    kind = "a patch: it only extends, so no domain is checked again" if as_ints(new)[:2] == as_ints(old)[:2] \
        else "a minor or major: every domain is checked again"
    print(f"released the generator {old} -> {new}, {kind}")


def tool(args, **kw):
    return subprocess.run(["pixi", "run", "--quiet"] + args, cwd=HERE, capture_output=True, text=True, **kw)


def broke(why):
    print(f"claims: BROKE: {why}; nothing is kept")
    sys.exit(2)


def read():
    jar = os.path.join(HERE, "build", f"reader-{sha(text(os.path.join(GEN, 'Reader.kt')))[:16]}.jar")
    if not os.path.exists(jar):
        os.makedirs(os.path.dirname(jar), exist_ok=True)
        r = tool(["kotlinc", "-nowarn"] + OPT_IN + ["-cp", CP, "generator/Reader.kt", "-d", jar])
        if r.returncode != 0:
            broke("the reader does not compile:\n" + r.stdout + r.stderr)
    ls = lambda d, end: sorted(os.path.join(d, f) for f in os.listdir(os.path.join(HERE, d)) if f.endswith(end))
    r = tool(["java", "-cp", jar + os.pathsep + CP, "reader.ReaderKt", "--domains"] + ls("src/strong", ".kt")
             + ["--trusted"] + ls("src/trusted", ".kt") + ["--claims"] + ls("claims", ".claims.kt"))
    if r.returncode != 0:
        broke("the reader did not run:\n" + r.stderr[-2000:])
    return json.loads(r.stdout)


def numbers(texts_literals):
    out = set()
    for lits in texts_literals:
        out |= {n for n in lits if -2**31 <= n < 2**31}
    return sorted(out)


def write(path, content):
    path = os.path.join(HERE, path)
    os.makedirs(os.path.dirname(path), exist_ok=True)
    if not os.path.exists(path) or text(path) != content:
        with open(path, "w") as f:
            f.write(content)


def where_line(msg):
    """The claims file's line, when a failure names one."""
    m = re.search(r"at (\w+\.claims\.kt):(\d+)", msg)
    if not m:
        return ""
    lines = text(os.path.join(HERE, "claims", m.group(1))).split("\n")
    return f"\n    claims/{m.group(1)}:{m.group(2)}: {lines[int(m.group(2)) - 1].strip()}"


def main():
    if sys.argv[1:2] == ["--release"]:
        return release(sys.argv[2])
    seed = sys.argv[1] if len(sys.argv) > 1 else "20261213"
    start = time.monotonic()
    v, v_key = version()
    cache = os.environ.get("CLAIMS_CACHE_DIR") or os.path.join(HERE, "build", "cache")
    use_cache = os.environ.get("CLAIMS_CACHE", "on") != "off"

    data = read()
    kt, java = data["toolchain"]["kotlin"], data["toolchain"]["java"]
    print(f"claims: generator {v}, kotlin {kt}, java {java}, seed {seed}"
          + ("" if use_cache else ", CLAIMS_CACHE=off: every domain checked again"))
    if v.endswith("+unreleased"):
        print("  (the generator's files are not its release: their hash is in every key; "
              "`generate.py --release X.Y.Z` releases them)")
    try:
        made = owed.generate(data)
    except owed.Refused as e:
        print(f"claims: REFUSED: {e}")
        sys.exit(1)

    decls = {d["name"]: d for d in data["domains"]}
    trusted = {t["name"]: t for t in data["trusted"]}
    claims = {}
    for c in data["claims"]:
        name = c["file"].removesuffix(".claims.kt")
        if name not in made or "kotlin" not in made[name]:
            print(f"claims: REFUSED: claims/{c['file']} is of no domain checked here")
            sys.exit(1)
        if c["functions"] != [f"claimsOf{name}"]:
            print(f"claims: REFUSED: claims/{c['file']} holds one function, claimsOf{name}(); it holds {c['functions']}")
            sys.exit(1)
        claims[name] = c

    def interface(u):
        """What a user may see of u: its ABI, language-neutral, and its claims. Not its code."""
        if u in trusted:
            return "trusted\n" + trusted[u]["text"]
        return "\n".join(made[u]["neutral"]) + "\n== claims\n" + (claims[u]["text"] if u in claims else "(none)")

    for n in made:
        write(f"gen/{n}.abi", "\n".join(made[n]["neutral"]) + "\n")
    checked = [n for n in made if "kotlin" in made[n]]
    keys, uses, nums = {}, {}, {}
    for n in checked:
        named = set(decls[n]["names"]) | set(claims[n]["names"] if n in claims else [])
        uses[n] = sorted((named & (set(made) | set(trusted))) - {n})
        write(f"gen/{n}Owed.kt", made[n]["kotlin"])
        write(f"gen/{n}.owed", "\n".join(made[n]["summary"]) + "\n")
        parts = [v_key, "kotlin " + kt, "java " + java, "seed " + seed,
                 "== text\n" + decls[n]["text"], "== generated\n" + made[n]["kotlin"],
                 "== claims\n" + (claims[n]["text"] if n in claims else "(none)")]
        parts += [f"== uses {u}\n" + interface(u) for u in uses[n]]
        keys[n] = sha(*parts)
        nums[n] = numbers([decls[n]["literals"], claims[n]["literals"] if n in claims else []]
                          + [[int(x) for x in re.findall(r"= (-?\d+) \w+ const", "\n".join(made[u]["neutral"]))] for u in uses[n] if u in made]
                          + [claims[u]["literals"] for u in uses[n] if u in claims])
    write("gen/Run.kt", owed.runner(checked, nums, claims))

    todo = []
    for n in checked:
        hit = use_cache and os.path.exists(os.path.join(cache, keys[n]))
        if hit:
            print(f"  PASSED {n}: as when last checked, every input the same (key {keys[n][:12]})")
        else:
            todo.append(n)

    failed = []
    if todo:
        t0 = time.monotonic()
        r = tool(["kotlinc", "-nowarn", "src/strong", "src/trusted", "generator/Small.kt", "claims", "gen",
                  "-d", "build/claims.jar"])
        if r.returncode != 0:
            print(r.stdout + r.stderr)
            print("claims: FAIL: the claims, or what was generated, do not compile against the domains; nothing is kept")
            sys.exit(1)
        t1 = time.monotonic()
        try:
            r = tool(["java", "-cp", os.path.join(HERE, "build", "claims.jar") + os.pathsep + CP, "RunKt", seed] + todo,
                     timeout=600)
        except subprocess.TimeoutExpired:
            broke("the run did not end")
        t2 = time.monotonic()
        out = r.stdout.split("\n")
        if r.returncode not in (0, 1) or "done" not in out:
            broke(f"the run ended with {r.returncode} and did not say done:\n" + (r.stdout + r.stderr)[-2000:])
        os.makedirs(cache, exist_ok=True)
        for line in out:
            m = re.match(r"(PASS|FAIL) (\w+)(.*)", line)
            if not m:
                continue
            n = m.group(2)
            if m.group(1) == "PASS":
                c = claims.get(n)
                said = (f"; claims/{n}.claims.kt: {len(c['claims'])} claims, "
                        f"{sum(x['holds'] for x in c['claims'])} holds") if c else "; no claims file"
                print(f"  PASS {n}: {m.group(3).strip()} checks; uses {', '.join(uses[n]) or 'nothing'}; "
                      f"{len(made[n]['summary'])} owed, gen/{n}.owed{said}")
                tmp = os.path.join(cache, f".{keys[n]}.{os.getpid()}")
                with open(tmp, "w") as f:
                    f.write(f"PASS {n}, {m.group(3).strip()} checks; generator {v}; kotlin {kt}; java {java}; seed {seed}\n")
                os.replace(tmp, os.path.join(cache, keys[n]))
            else:
                failed.append(n)
                print(f"  FAIL {n}{m.group(3)}{where_line(m.group(3))}")
                stale = os.path.join(cache, keys[n])
                if os.path.exists(stale):      # the same inputs passed once: the result is not a function of its key
                    os.remove(stale)
                    print(f"    (its key was in the cache, as passed: removed; a result that changes with its inputs the same is a fault to find)")
        print(f"  (compiled in {t1 - t0:.1f} s, ran {len(todo)} in {t2 - t1:.1f} s)")
    total = time.monotonic() - start
    if failed:
        print(f"claims: FAIL ({', '.join(failed)}), {total:.1f} s; a failed domain leaves no key (run small: tested, not proved)")
        sys.exit(1)
    print(f"claims: PASS ({len(checked)} domains: {len(checked) - len(todo)} from the cache, {len(todo)} checked), "
          f"{total:.1f} s (run small: tested, not proved)")


if __name__ == "__main__":
    main()
