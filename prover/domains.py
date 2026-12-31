#!/usr/bin/env python3
"""domains.py: the domains of the names a directory of from/, claims/, proofs/ and model/ holds, for the
tools that take a domain as their unit (judge.sh DOMAIN..., tools/check.sh DOMAIN..., tools/green.sh).

A domain is a namespace: the names (classes, functions, exchanges) proved as one text (prove.sh, *THE
UNIT IS THE DOMAIN*; README.md, *The unit is the domain*). Which domain a name is of is said in one
place, prove.sh's domain_of, and read here the same way (test_prooc.py, domains_agree, holds the two
together): the namespace from/NAME's first line names, `::imp` inside; a name in no namespace is a
domain of one, called by its own name; an exchange A_B is of its ends' domain.

    domains.py list                      each domain and its members: "DOMAIN: NAME NAME"
    domains.py members DOMAIN...         its members, in the order they are proved
    domains.py run DOMAIN...             what prove.sh is handed to prove them: the members, and before
                                         each every name it uses (its laws are what is seen of it)
    domains.py users DOMAIN...           the other domains that use one of these: what a change to
                                         these domains' boundary or claims reaches
    domains.py touched                   paths, one a line, on stdin (as `git diff --name-only` prints
                                         them, from the repository or from this directory): the domains
                                         whose own files are among them; and a line `*` if a path under
                                         this directory is of no name (the prover's own text reaches all)

Run in the directory (prove.sh's DOMAIN, or beside it: this file's). The names are NAMES="..." where
set, else judge.sh's CLASSES beside this file. A domain named that is none: exit 2, saying which are.
"""
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))


def names_given():
    """The names, in the order they are proved: NAMES, or judge.sh's CLASSES."""
    if os.environ.get("NAMES"):
        return os.environ["NAMES"].split()
    m = re.search(r'^CLASSES="(.*)"$', open(os.path.join(HERE, "judge.sh")).read(), re.M)
    if not m or not m.group(1).split():
        sys.exit('domains: cannot start: prover/judge.sh has no line CLASSES="..."')
    return m.group(1).split()


def from_lines(name):
    path = os.path.join("from", name)
    return open(path).read().splitlines() if os.path.isfile(path) else []


def namespace_of(name):
    """As prove.sh's domain_of: the namespace from/NAME's first line names, `::imp` inside; "" if none."""
    w = (from_lines(name) or [""])[0].split()
    if len(w) < 3 or w[1] not in ("class", "function", "vocabulary") or "::" not in w[2]:
        return ""
    q = re.sub(r"::imp(::.*)?$", "", w[2].rsplit("::", 1)[0])
    return "" if q == "imp" else q


def ends_of(name, names):
    """The two ends of an exchange NAME (A_B, its claims file of no class: as prove.sh and prove_many.py find them), or None."""
    lines = from_lines(name)
    if not os.path.isfile(os.path.join("claims", name + ".claims.cpp")) or os.path.isfile(os.path.join("model", name + ".hpp")) \
            or (lines and not lines[0].startswith(("codec ", "frames"))):
        return None
    before = names[:names.index(name)] if name in names else names
    found = None
    for a in before:
        for b in before:
            if a + "_" + b == name:
                found = a, b        # (the last such pair, as prove.sh's loop leaves it)
    return found


def domain_of(name, names):
    ends = ends_of(name, names)
    return namespace_of(ends[0] if ends else name) or name


def uses_of(name, names):
    """The names NAME uses: from/NAME's uses and codec (each word of the line, as prove.sh reads it), an
    exchange's ends, and what its claims file names beside it (gen/NAMEClaims.uses, as claims.py wrote it:
    a claim is a user too)."""
    out = [u for w in from_lines(name) if w.split()[:1] in (["uses"], ["codec"]) for u in w.split()[1:]]
    said = os.path.join("gen", name + "Claims.uses")
    if os.path.isfile(said) and os.path.isfile(os.path.join("claims", name + ".claims.cpp")):
        out += [re.sub(r"(Model|Laws)$", "", m) for m in open(said).read().split()]
    return out + list(ends_of(name, names) or ())


def files_of(name):
    """The paths, from this directory, that are NAME's own text: where a change is a change to its domain."""
    out = {os.path.join("from", name), os.path.join("model", name + ".hpp"), os.path.join("claims", name + ".claims.cpp"),
           os.path.join("declares", name)}
    out |= {os.path.join("proofs", name + s + ".lean") for s in ("Proof", "ClaimsProof", "LawsProof")}
    lines = from_lines(name)
    for i, line in enumerate(lines):
        w = line.split()
        if w and (i == 0 or w[0] in ("needs", "includes")) and w[0] not in ("codec", "frames"):
            out.add(os.path.join("sample", w[0] if i == 0 else w[1]))
    return out


def main(argv):
    if not argv or argv[0] not in ("list", "members", "run", "users", "touched"):
        sys.exit("domains: cannot start: say list, members DOMAIN..., run DOMAIN..., users DOMAIN... or touched (prover/domains.py's head)")
    names = names_given()
    of = {n: domain_of(n, names) for n in names}
    domains = list(dict.fromkeys(of[n] for n in names))
    # (a name in no namespace, called as a namespace of other names is: two domains to prove.sh, one word here)
    same = [n for n in names if of[n] == n and not namespace_of(n) and ends_of(n, names) is None and any(namespace_of(m) == n for m in names)]
    if same:
        print("domains: cannot start: %s: a name in no namespace, and a namespace of other names: two domains with one word (rename one)" % ", ".join(same))
        return 2
    what, asked = argv[0], argv[1:]
    unknown = [d for d in asked if d not in domains]
    if unknown or (what in ("members", "run", "users") and not asked):
        print("domains: cannot start: %s: the domains are: %s" % (", ".join(unknown) + ": no domain" if unknown else "no domain named", " ".join(domains)))
        return 2
    members = [n for n in names if of[n] in asked]
    if what == "list":
        for d in domains:
            print("%s: %s" % (d, " ".join(n for n in names if of[n] == d)))
    elif what == "members":
        print(" ".join(members))
    elif what == "run":
        want, todo = set(), list(members)
        while todo:
            n = todo.pop()
            if n not in want:
                want.add(n)
                todo += [u for u in uses_of(n, names) if u in of]
        print(" ".join(n for n in names if n in want))
    elif what == "users":
        print(" ".join(d for d in domains if d not in asked and any(u in members for n in names if of[n] == d for u in uses_of(n, names))))
    else:
        here = os.path.relpath(os.getcwd(), os.popen("git rev-parse --show-toplevel 2>/dev/null").read().strip() or os.getcwd())
        owner, hit, rest = {f: n for n in names for f in files_of(n)}, set(), False
        for path in sys.stdin.read().split("\n"):
            path = path.strip()
            if here != "." and path.startswith(here + "/"):
                path = path[len(here) + 1:]
            elif here != "." and path:
                continue        # (of the repository, not of this directory: no domain's, and not the prover's)
            if path in owner:
                hit.add(of[owner[path]])
            elif path.startswith("gen/"):
                g = [n for n in names if os.path.basename(path).startswith(n)]
                if g:           # (generated: its name's by the longest prefix, as tools/check.sh --consumers gives a gen/ file)
                    hit.add(of[max(g, key=len)])
                else:
                    rest = True
            elif path:
                rest = True
        print(" ".join(d for d in domains if d in hit))
        if rest:
            print("*")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))