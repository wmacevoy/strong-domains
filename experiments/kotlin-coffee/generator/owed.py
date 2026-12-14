"""What was read, as data, into text: what each domain's ABI is in a language-neutral form, what is
owed of it with nobody writing it, and the Kotlin that runs that small. Decides; reads nothing but
the reader's data. (The C++ prover's owed.py and claims.py, for Kotlin, mimed.)

Owed of each public operation of a class, from every state reached by its public operations:
  it throws nothing, and leaves invariant() true;
  a query (read from its body: it assigns nothing but its locals, and calls only queries) leaves
    the state as it was;
  an IntArray it only reads (index reads, .size) is as it was lent;
  an emplacer it is lent: a refusal is final, and nothing is put after the call returns.
Of a function: for every argument, and every reading lent whatever it says, it throws nothing.
"""

VALUE = {"Int": "i32", "Boolean": "bool", "Long": "i64"}
# Calls that read and write nothing of what they are called on (Kotlin's standard library).
PURE = {"until", "downTo", "step", "all", "any", "none", "contentEquals", "minOf", "maxOf", "abs",
        "coerceIn", "coerceAtLeast", "coerceAtMost", "size"}
WALKS, STEPS, CALLS = 200, 200, 40000


class Refused(Exception):
    pass


def base(t):
    return (t or "").rstrip("?").split("<")[0].split(".")[-1]


def public(m):
    return m.get("visibility") == "public"


def operations(d):
    """The public operations of a class: its functions and the properties it gives out."""
    return [m for m in d["members"] if public(m) and m["member"] in ("fun", "val", "var") and not m.get("companion")]


def field_types(d):
    """Each field's type, declared or made by its initializer (`Credit()`)."""
    out = {}
    for m in d["members"]:
        if m["member"] in ("val", "var") and not m.get("companion"):
            t = m.get("type") or (m.get("initializer") or "").split("(")[0]
            out[m["name"]] = base(t)
    return out


def queries(domains):
    """{(domain, operation)} that are queries: the least set closed under the rule, so a call to
    anything not yet known to be one makes a caller not one."""
    classes = {d["name"]: d for d in domains if d["kind"] == "class"}
    functions = {d["name"] for d in domains if d["kind"] == "function"}
    known = set()

    def is_query(d, m, fields):
        if m["member"] != "fun":
            b = m["getter"]
            if not b["present"]:
                return True             # a property read as it is held
        else:
            b = m["body"]
        locals_ = set(b["locals"]) | {p[0] for p in m.get("params", [])}
        if any(a is None or a not in locals_ for a in b["assigns"]):
            return False
        for c in b["calls"]:
            name, on = c["name"], c.get("on")
            if name in PURE:
                continue
            if on is None:
                if (d["name"], name) in known or name in functions:
                    continue
                return False
            u = classes.get(fields.get(on))
            if u is not None:
                if (u["name"], name) in known:
                    continue
                return False
            if c.get("property") and on not in fields:
                continue                # a read of a parameter's or another type's property
            return False
        return True

    changed = True
    while changed:
        changed = False
        for d in classes.values():
            fields = field_types(d)
            for m in operations(d):
                if (d["name"], m["name"]) not in known and is_query(d, m, fields):
                    known.add((d["name"], m["name"]))
                    changed = True
    return known


def lending(d, m, name, typ, readings, trusted):
    """A parameter's kind, language-neutral, and what is owed of it: (kind, mode)."""
    t = base(typ)
    if t in VALUE:
        return VALUE[t], "value"
    if t == "IntArray":
        uses = set(m["body"]["uses"].get(name, []))
        if uses <= {"index-read", "member:size", "member:contentEquals"}:
            return "reading i32[]", "read"
        return "window i32[]", "written"
    if t in trusted:
        return "emplacer i32", "emplacer"
    if t in readings:
        return "reading " + readings[t]["of"], "stub"
    raise Refused(f"{d['name']}.{m['name']}: `{name}: {typ}` is not a value, an IntArray, a reading or a trusted type")


def result_kind(d, m):
    if m["member"] != "fun":
        t = m.get("type") or ("Int" if (m.get("initializer") or "").lstrip("-").isdigit() else None)
    else:
        t = m["result"]
        if t is None:
            if m["expressionBody"]:
                raise Refused(f"{d['name']}.{m['name']}: an expression body with no result type: say what it gives")
            return "void"
    if base(t) not in VALUE:
        raise Refused(f"{d['name']}.{m['name']}: gives a {t}: a value type, said, is what crosses the ABI")
    return VALUE[base(t)]


def readings_of(domains):
    """Each interface of the domains, as a reading: of which class (the one that implements it),
    and its members, so a stub can be made of it."""
    out = {}
    for i in domains:
        if i["kind"] != "interface":
            continue
        of = next((d["name"] for d in domains if d["kind"] == "class"
                   and any(base(s) == i["name"] for s in d["supertypes"])), i["name"])
        out[i["name"]] = {"of": of, "members": i["members"]}
    return out


def neutral(d, domains, readings, trusted, known):
    """The ABI, language-neutral: one line per public operation, sorted. Names, kinds and results;
    no parameter names and no Kotlin, so a twin in another language with the same contract reads
    the same. The kinds: i32, i64, bool, `reading X` (lent to read), `window i32[]` (lent, may be
    written), `emplacer i32` (lent to put)."""
    if d["kind"] == "interface":
        r = readings[d["name"]]
        return sorted(f"reading {r['of']}: " + op_line(d, m, readings, trusted, set(), read_only=True) for m in d["members"])
    if d["kind"] == "function":
        return [op_line(d, d, readings, trusted, known)]
    lines = [f"domain {d['name']}"]
    for m in d["members"]:
        if m.get("companion") and m.get("const") and public(m):
            lines.append(f"{d['name']}.{m['name']} = {m['initializer']} {result_kind(d, m)} const")
    for m in operations(d):
        lines.append(f"{d['name']}." + op_line(d, m, readings, trusted, known))
    return sorted(lines)


def op_line(d, m, readings, trusted, known, read_only=False):
    kinds = [lending(d, m, p[0], p[1], readings, trusted)[0] for p in m.get("params", [])]
    q = " query" if read_only or (d["name"], m["name"]) in known else ""
    return f"{m['name']}({', '.join(kinds)}) -> {result_kind(d, m)}{q}"


def check_class(d):
    inv = [m for m in d["members"] if m["name"] == "invariant" and m["member"] == "fun"]
    if not inv or not public(inv[0]) or inv[0]["params"] or inv[0]["result"] != "Boolean":
        raise Refused(f"{d['name']}: no public `fun invariant(): Boolean` (one that claims nothing says `= true`)")
    if any(not p[2] for p in d["constructor"]) or d["secondaryConstructors"]:
        raise Refused(f"{d['name']}: made with arguments (not yet: a class is made with none)")
    for m in operations(d):
        if m.get("suspend"):
            raise Refused(f"{d['name']}.{m['name']}: suspend (no borrow across a suspension; not run here)")


def arg(d, m, i, p, readings, trusted, out):
    """Kotlin that makes argument i of a call; out gets the checks to run after it."""
    kind, mode = lending(d, m, p[0], p[1], readings, trusted)
    a = f"a{i}"
    if mode == "value":
        return f"val {a} = any{base(p[1])}()", f"{p[0]} = ${a}"
    if mode in ("read", "written"):
        if mode == "read":
            out.append(f"oweUnchanged(\"{d['name']}.{m['name']}: {p[0]}\", {a}, c{i})")
        return f"val {a} = anyIntArray(); val c{i} = {a}.copyOf()", f"{p[0]} = an array of ${{{a}.size}}"
    if mode == "emplacer":
        out.append(f"oweEmplacer(\"{d['name']}.{m['name']}: {p[0]}\", {a}); lent += {a}")
        return f"val {a} = Lent(anyInt())", f"{p[0]} = an emplacer of room ${{{a}.room}}"
    r = readings[base(p[1])]
    members = []
    for k, x in enumerate(r["members"]):
        if x["member"] == "fun":
            ps = ", ".join(f"{q[0]}: {q[1]}" for q in x["params"])
            members.append(f"override fun {x['name']}({ps}): {x['result']} = v{i}_{k}")
        else:
            members.append(f"override val {x['name']}: {x['type']} = v{i}_{k}")
    vs = "; ".join(f"val v{i}_{k} = anyInt()" for k in range(len(r["members"])))
    return (f"{vs}; val {a} = object : {base(p[1])} {{ {'; '.join(members)} }}",
            f"{p[0]} = a reading saying " + ", ".join(f"${{v{i}_{k}}}" for k in range(len(r["members"]))))


def kotlin_class(d, readings, trusted, known):
    name = d["name"]
    cases = []
    for k, m in enumerate(operations(d)):
        q = "true" if (name, m["name"]) in known else "false"
        if m["member"] != "fun":
            cases.append(f"                {k} -> owe(\"{name}.{m['name']}\", d, {q}, {{ d.invariant() }}) {{ d.{m['name']} }}")
            continue
        made, said, after = [], [], []
        for i, p in enumerate(m["params"]):
            mk, sd = arg(d, m, i, p, readings, trusted, after)
            made.append(mk)
            said.append(sd)
        call = f"d.{m['name']}({', '.join(f'a{i}' for i in range(len(m['params'])))})"
        what = f"{name}.{m['name']}({', '.join(said)})"
        body = made + [f"owe(\"{what}\", d, {q}, {{ d.invariant() }}) {{ {call} }}"] + after
        cases.append(f"                {k} -> {{\n" + "".join(f"                    {s}\n" for s in body) + "                }")
    n = len(cases)
    lends = any(lending(d, m, p[0], p[1], readings, trusted)[1] == "emplacer" for m in operations(d) for p in m.get("params", []))
    after = "\n            oweNoneAfter(lent)" if lends else ""
    return f"""// Generated by generator/owed.py from {name}, as read: do not edit. What is owed of it,
// run small: {WALKS} objects, each walked {STEPS} public calls of a seeded few of its operations,\n// with arguments drawn by all<Int>()'s rule.
import small.*
import strong.*

fun owedOf{name}() {{
    repeat({WALKS}) {{
        val d = {name}()
        owe("{name}()", d, false, {{ d.invariant() }}) {{ }}
        val lent = ArrayList<Lent>()
        val ops = swarm({n})
        repeat({STEPS}) {{
            when (ops[pick(ops.size)]) {{
{chr(10).join(cases)}
            }}{after}
        }}
    }}
}}
"""


def kotlin_function(d, readings, trusted):
    made, said = [], []
    after = []
    for i, p in enumerate(d["params"]):
        mk, sd = arg(d, d, i, p, readings, trusted, after)
        made.append(mk)
        said.append(sd)
    call = f"{d['name']}({', '.join(f'a{i}' for i in range(len(d['params'])))})"
    body = made + [f"owe(\"{d['name']}({', '.join(said)})\", null, false, null) {{ {call} }}"] + after
    return f"""// Generated by generator/owed.py from {d['name']}, as read: do not edit. What is owed of it,
// run small: {CALLS} calls, every reading lent saying whatever it may.
import small.*
import strong.*

fun owedOf{d['name']}() {{
    val lent = ArrayList<Lent>()
    repeat({CALLS}) {{
{"".join(f"        {s}{chr(10)}" for s in body)}    }}
}}
"""


def summary(d, known, readings, trusted):
    """What is owed of a domain, in words, one line each: printed, and kept in gen/."""
    if d["kind"] == "function":
        return [f"{d['name']}: for every argument, and every reading whatever it says, throws nothing"]
    out = [f"{d['name']}(): a new one satisfies invariant()"]
    for m in operations(d):
        s = f"{d['name']}.{m['name']}: from every reachable state, throws nothing and leaves invariant() true"
        if (d["name"], m["name"]) in known:
            s += "; a query: leaves the state as it was"
        for p in m.get("params", []):
            kind, mode = lending(d, m, p[0], p[1], readings, trusted)
            if mode == "read":
                s += f"; {p[0]} only read: as it was lent"
            elif mode == "written":
                s += f"; {p[0]} may be written (the body passes it on): nothing owed of it here, its claims file says its frame"
            elif mode == "emplacer":
                s += f"; {p[0]} lent to put: a refusal is final, nothing put after the call"
        out.append(s)
    return out


def generate(data):
    """{domain: {"neutral": [...], "summary": [...], "kotlin": text}}, and the runner's dispatch."""
    domains = data["domains"]
    trusted = {t["name"] for t in data["trusted"] if t["kind"] == "interface"}
    readings = readings_of(domains)
    for d in domains:
        if d["kind"] not in ("class", "function", "interface"):
            raise Refused(f"{d['name']}: a top-level {d['kind']}: only classes, functions and readings are domains")
        if d["kind"] == "class":
            check_class(d)
    known = queries(domains)
    out = {}
    for d in domains:
        item = {"neutral": neutral(d, domains, readings, trusted, known)}
        if d["kind"] == "class":
            item["kotlin"] = kotlin_class(d, readings, trusted, known)
        elif d["kind"] == "function":
            item["kotlin"] = kotlin_function(d, readings, trusted)
        if "kotlin" in item:
            item["summary"] = summary(d, known, readings, trusted)
        out[d["name"]] = item
    return out


def runner(checked, numbers, claims):
    """gen/Run.kt: each domain's checks by name; its numbers are what all<Int>() draws around."""
    cases = []
    for name in checked:
        ns = ", ".join(str(n) for n in numbers[name])
        call = f"; claimsOf{name}()" if name in claims else ""
        cases.append(f"        \"{name}\" -> {{ Small.begin(\"{name}\", intArrayOf({ns})); owedOf{name}(){call} }}")
    return f"""// Generated by generator/generate.py: do not edit. Runs the domains named, each its owed checks then its claims.
import small.*

fun main(args: Array<String>) = runDomains(args) {{ name ->
    when (name) {{
{chr(10).join(cases)}
        else -> throw IllegalArgumentException("no domain " + name)
    }}
}}
"""
