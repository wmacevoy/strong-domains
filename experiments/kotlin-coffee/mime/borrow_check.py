#!/usr/bin/env python3
"""A mime of the prover's reader, for Kotlin: refuses what the ABI's borrow rules refuse.

Not a prover, and not a parser: it reads Kotlin text line by line, with regular expressions and a
brace count. It is here to find out which rules a Kotlin prover would need, and which of them the
text alone can carry. Each rule stands in for a C++ rule (docs/STRONG_DOMAINS.md, *Calls, handles
and threads*; REQUIREMENTS_v10, *borrow*):

  M1  state is private: a property is private, or a value read out (a getter, `private set`)
  M2  nothing out points in: a public function or property gives a value type, and says which
  M3  a lent parameter is used by its own name only: not kept, aliased, returned, cast, viewed,
      or captured by a lambda
  M4  no borrow across a suspension: a function with a lent parameter is not `suspend`
  M5  the logic touches no I/O, clock, randomness, thread or global
  M6  a domain is lent only to read: a parameter typed as a domain's class is refused (lent to
      write a domain: not yet, as the C++ `T&` of a proved class); typed as a reading interface,
      the interface says no `var`, and no override of it in a class changes anything

A trusted type (src/trusted/: the emplacer) may be lent as a window may: its interfaces are read
from the files after --trusted, and those files are not checked (they are trusted, as
trusted/subarray.h is to the C++ prover).

Usage: borrow_check.py FILE... [--trusted FILE...]   prints each refusal; exit 0 if none, 1 if any
"""
import re
import sys

VALUES = {"Int", "Long", "Short", "Byte", "Boolean", "Char", "Double", "Float", "Unit"}
CONTROL = {"if", "for", "while", "when", "catch", "else", "try", "do", "finally", "get", "set", "init"}
IO = re.compile(r"\b(println|print|readLine|System\.\w+|java\.io|java\.net|java\.time|Thread|launch|"
                r"async|GlobalScope|Random|Clock|Instant|lateinit|Volatile)\b")
ASSIGN = re.compile(r"(?<![=!<>+\-*/])=(?!=)|\+=|-=|\*=|/=|\+\+|--")


def strip_comments(text):
    text = re.sub(r"/\*.*?\*/", lambda m: "\n" * m.group(0).count("\n"), text, flags=re.S)
    return [re.sub(r"//.*", "", line) for line in text.split("\n")]


def base(t):
    return t.strip().rstrip("?").split("<")[0].split(".")[-1]


def signature(line):
    """(params {name: type}, the text after the parameter list), for a one-line `fun` head."""
    m = re.search(r"\bfun\s+(?:<[^>]*>\s*)?[\w.]+\s*\(([^)]*)\)(.*)", line)
    if not m:
        return {}, ""
    ps = {}
    for p in m.group(1).split(","):
        pm = re.match(r"\s*(?:vararg\s+)?(\w+)\s*:\s*([\w.<>?]+)", p)
        if pm:
            ps[pm.group(1)] = pm.group(2)
    return ps, m.group(2)


def lambda_starts(b):
    """Where each `{` on a line opens a lambda, not a block of if/for/while/when/a function."""
    out = []
    for k, ch in enumerate(b):
        if ch != "{":
            continue
        before = b[:k].rstrip()
        if before.endswith(")"):
            level, j = 0, len(before) - 1
            while j >= 0:
                level += {")": 1, "(": -1}.get(before[j], 0)
                if level == 0:
                    break
                j -= 1
            word = re.findall(r"(\w+)\s*$", before[:j])
            if word and (word[-1] in CONTROL or re.search(r"\bfun\s+\w+\s*$", before[:j])):
                continue
            if re.search(r"\bfun\b", before):
                continue
        elif before.endswith("->") or re.search(r"\b(" + "|".join(CONTROL) + r")$", before) or before.endswith(("class", "object")) \
                or re.search(r"\b(class|interface|object)\s+\w+.*$", before):
            continue
        out.append(k)
    return out


def check(paths, trusted=()):
    files = {p: strip_comments(open(p).read()) for p in paths}
    classes, readings = set(), {}
    lendable = set()
    for p in trusted:
        for line in strip_comments(open(p).read()):
            m = re.search(r"\binterface\s+(\w+)", line)
            if m:
                lendable.add(m.group(1))
    for lines in files.values():
        for line in lines:
            m = re.search(r"\bclass\s+(\w+)", line)
            if m and "data class" not in line:
                classes.add(m.group(1))
            m = re.search(r"\binterface\s+(\w+)\s*\{(.*)\}", line)
            if m:
                readings[m.group(1)] = m.group(2)
    refused = []

    def refuse(path, n, rule, why):
        refused.append(f"{path}:{n + 1}: {rule}: {why}")

    for name, body in readings.items():
        if re.search(r"\bvar\b", body):
            refuse("(interfaces)", -1, "M6", f"{name} is lent to read, and says a var")

    for path, lines in files.items():
        depth = 0
        cls = None            # (name, depth it opened at, implements a reading)
        companion = -1        # depth of an open companion object
        fn = None             # (lent {param: type}, depth it opened at, line, a reading's override)
        for n, line in enumerate(lines):
            s = line.strip()
            body = []         # the text of a function body on this line

            if IO.search(line):
                refuse(path, n, "M5", f"touches the world: `{IO.search(line).group(0)}`")
            if re.match(r"(?:\w+\s+)*object\s+\w+", s) and not s.startswith("companion"):
                refuse(path, n, "M5", "an object declaration is a global")

            cm = re.search(r"\bclass\s+(\w+)(.*)", s)
            if cm and cls is None:
                cls = (cm.group(1), depth, any(re.search(rf"\b{r}\b", cm.group(2)) for r in readings))
            if re.match(r"companion\s+object", s):
                companion = depth

            pm = re.match(r"((?:\w+\s+)*)(val|var)\s+(\w+)\s*(?::\s*([\w.<>?]+))?\s*(?:=\s*(.*))?", s)
            if pm and cls and fn is None and depth == cls[1] + 1:
                mods, kind, name, ptype, init = pm.group(1), pm.group(2), pm.group(3), pm.group(4), (pm.group(5) or "")
                if "private" not in mods and "const" not in mods:
                    vtype = ptype or ("Int" if re.match(r"-?\d+\s*$", init) else None)
                    if vtype is None or base(vtype) not in VALUES:
                        refuse(path, n, "M1", f"`{name}` is not private, and gives out a {vtype or 'reference'}")
                    elif kind == "var" and not (n + 1 < len(lines) and "private set" in lines[n + 1]):
                        refuse(path, n, "M1", f"`{name}` may be written from outside: no `private set`")
            if pm and companion >= 0 and depth > companion and pm.group(2) == "var":
                refuse(path, n, "M5", f"`{pm.group(3)}` is a var of a companion: a global")

            fm = re.search(r"\bfun\b", line)
            if fm and fn is None:
                ps, rest = signature(line)
                mods = line[: fm.start()]
                lent = {p: t for p, t in ps.items() if base(t) not in VALUES}
                if "suspend" in mods and lent:
                    refuse(path, n, "M4", f"suspend, and lent {', '.join(lent)}: a suspension lets others run on what is lent")
                result = re.match(r"\s*:\s*([\w.<>?]+)", rest)
                if "private" not in mods:
                    if result and base(result.group(1)) not in VALUES:
                        refuse(path, n, "M2", f"gives out a {result.group(1)}")
                    if not result and rest.strip().startswith("="):
                        refuse(path, n, "M2", "an expression body with no result type: say what it gives")
                for p, t in lent.items():
                    if base(t) in classes:
                        refuse(path, n, "M6", f"`{p}` is a {t}: a domain lent to write (not yet)")
                    elif base(t) not in readings and base(t) not in lendable and not base(t).endswith("Array"):
                        refuse(path, n, "M6", f"`{p}` is a {t}: not a primitive array, a reading, or a trusted type")
                head = rest[result.end():] if result else rest
                body = [head.lstrip().removeprefix("=").removeprefix("{")]
                fn = (lent, depth, bool(cls and cls[2] and "override" in mods), n)
            elif fn is not None:
                body = [line]

            if fn is not None:
                lent, _, reading_override, _ = fn
                for b in body:
                    for p in lent:
                        if re.search(rf"(?:(?<![=!<>])=|\breturn)\s*{p}\s*(?:$|[^\w\[.(])", b):
                            refuse(path, n, "M3", f"`{p}` is lent, and is kept, aliased or given back")
                        if re.search(rf"\b{p}\s+(as\??|is|!is)\b", b):
                            refuse(path, n, "M3", f"`{p}` is lent, and is cast (Kotlin's `const_cast`)")
                        if re.search(rf"\b{p}\s*\.\s*(asList|asSequence|asIterable|iterator|subList|withIndex)\b", b):
                            refuse(path, n, "M3", f"`{p}` is lent, and a view of it is made")
                        if any(re.search(rf"\b{p}\b", b[k:]) for k in lambda_starts(b)):
                            refuse(path, n, "M3", f"`{p}` is lent, and a lambda captures it")
                    if reading_override and ASSIGN.search(b):
                        refuse(path, n, "M6", "an override of a reading changes something")

            depth += line.count("{") - line.count("}")
            if fn is not None and depth <= fn[1] and (n > fn[3] or line.count("{") <= line.count("}")):
                fn = None
            if cls and depth <= cls[1] and "}" in line:
                cls = None
            if companion >= 0 and depth <= companion:
                companion = -1
    return refused


if __name__ == "__main__":
    args = sys.argv[1:]
    cut = args.index("--trusted") if "--trusted" in args else len(args)
    found = check(args[:cut], args[cut + 1:])
    for r in found:
        print("refused:", r)
    sys.exit(1 if found else 0)
