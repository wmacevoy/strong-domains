"""The tree as a file (docs/QUEUE.md item 62): what the reader read of a class (cxx.Klass, its methods,
fields and nodes, and the types of cxxtypes), written to gen/C.tree, and read back, so that a stage
after the reader can be run from the file alone.

The format is JSON (the standard library's), one object per thing read:

    {"~": "Lit", "value": 3, "width": 32, ...}       a node, a type, a Klass, a Method, a Field: its
                                                     class's name, then its attributes in the order set
    {"~": "tuple", "items": [...]}  {"~": "set", "items": [...]}  {"~": "dict", "items": [[k, v], ...]}
    {"~": "ref", "to": N}           the object written before with "#": N (one object, many places:
                                    a used class, a method a call names; `is` is kept, read back)

A name in the tree carries `decl`: the declaration Clang bound it to, as "FILE:OFFSET" (the file
relative to the directory the prover runs in, the offset in bytes), not its USR: a program's own
forall.h declaring `all<>` gets the USR of the real one (docs/PROPOSAL_meaning-table.md, part 2).

Only the classes below are written or read; anything else (a Clang cursor, a function) is refused,
so that the tree never holds what a file cannot.
"""

import json

import cxx
import cxxtypes

KINDS = {c.__name__: c for c in
         [getattr(cxx, n) for n in dir(cxx)] + [getattr(cxxtypes, n) for n in dir(cxxtypes)]
         if isinstance(c, type) and c.__module__ in ("cxx", "cxxtypes")}
VERSION = 2         # 2: the class's seen_by_laws, laws_self, said and header (REQUIRED), and decls (2026-12-16)
# What the class a tree is of holds that a stage reads with no default: a tree without one is refused,
# not read as if it said nothing (the fresh review of item 62, 2026-12-16, 2).
REQUIRED = ("seen_by_laws", "laws_self", "said", "header")
# Not written: what the reader keeps for itself while it reads, which nothing after it reads. Klass.closed
# holds Clang's cursors of a closed set's base, for reading a subclass of it (reader.read_whole).
READERS_OWN = {("Klass", "closed")}


def write(k):
    """The text of gen/C.tree for the Klass k: the same k gives the same text, byte for byte."""
    seen = {}
    counts = {}

    def count(x):
        if isinstance(x, (list, tuple, set, frozenset)):
            for y in x:
                count(y)
        elif isinstance(x, dict):
            for a, b in x.items():
                count(a)
                count(b)
        elif type(x).__name__ in KINDS and KINDS[type(x).__name__] is type(x):
            counts[id(x)] = counts.get(id(x), 0) + 1
            if counts[id(x)] == 1:
                for a, v in vars(x).items():
                    if (type(x).__name__, a) not in READERS_OWN:
                        count(v)

    def out(x):
        if x is None or isinstance(x, (bool, int, str)):
            return x
        if isinstance(x, list):
            return [out(y) for y in x]
        if isinstance(x, tuple):
            return {"~": "tuple", "items": [out(y) for y in x]}
        if isinstance(x, (set, frozenset)):
            if any(not (y is None or isinstance(y, (bool, int, str))) for y in x):
                # (its items are sorted by their text, so one shared would be numbered where it may not come first)
                raise TypeError("treefile: a set holds %r: a set in the tree holds plain values only" % (x,))
            items = [out(y) for y in x]
            return {"~": "set", "items": sorted(items, key=lambda y: json.dumps(y, sort_keys=True))}
        if isinstance(x, dict):
            return {"~": "dict", "items": [[out(a), out(b)] for a, b in x.items()]}
        name = type(x).__name__
        if KINDS.get(name) is not type(x):
            raise TypeError("treefile: %r is not a thing the tree holds (%s)" % (x, name))
        if id(x) in seen:
            return {"~": "ref", "to": seen[id(x)]}
        o = {"~": name}
        if counts.get(id(x), 0) > 1:
            seen[id(x)] = len(seen)
            o["#"] = seen[id(x)]
        for a, v in vars(x).items():
            if (name, a) not in READERS_OWN:
                o[a] = out(v)
        return o

    count(k)
    return json.dumps({"tree": VERSION, "class": k.name, "klass": out(k)}, indent=1, ensure_ascii=False) + "\n"


def objects(k, own=False):
    """Every object of the tree k (a node, a type, a Klass, a Method, a Field), once each, in the order
    write() meets them: what a stage after the reader asks of the whole tree, it asks of these. With
    `own`, only those of k's own code, as its model is written of it: k and the subclasses of each
    closed set it holds values of, their fields, methods and constructors; not a class it uses, nor a
    method of one that its code calls."""
    seen, out = set(), []
    if own:
        mine = [k] + [s for z in getattr(k, "sets", ()) for s in z.subs]
        klasses = {id(x) for x in mine}
        methods = {id(m) for x in mine for m in x.methods + x.public + x.ctors + x.factories} | \
                  {id(m) for z in getattr(k, "sets", ()) for m in z.methods}

    def go(x):
        if isinstance(x, (list, tuple, set, frozenset)):
            for y in x:
                go(y)
        elif isinstance(x, dict):
            for a, b in x.items():
                go(a)
                go(b)
        elif KINDS.get(type(x).__name__) is type(x) and id(x) not in seen:
            if own and ((type(x).__name__ == "Klass" and id(x) not in klasses) or
                        (type(x).__name__ == "Method" and id(x) not in methods)):
                return
            seen.add(id(x))
            out.append(x)
            for a, v in vars(x).items():
                if (type(x).__name__, a) not in READERS_OWN:
                    go(v)

    go(k)
    return out


def read(text):
    """The Klass a text written by write() holds, its objects shared as they were."""
    doc = json.loads(text)
    if doc.get("tree") != VERSION:
        raise ValueError("treefile: not a tree of version %d" % VERSION)
    made = {}

    def back(x):
        if x is None or isinstance(x, (bool, int, str)):
            return x
        if isinstance(x, list):
            return [back(y) for y in x]
        kind = x["~"]
        if kind == "tuple":
            return tuple(back(y) for y in x["items"])
        if kind == "set":
            return {back(y) for y in x["items"]}
        if kind == "dict":
            return {back(a): back(b) for a, b in x["items"]}
        if kind == "ref":
            return made[x["to"]]
        cls = KINDS[kind]
        o = cls.__new__(cls)
        if "#" in x:
            made[x["#"]] = o
        for a, v in x.items():
            if a not in ("~", "#"):
                setattr(o, a, back(v))
        return o

    k = back(doc["klass"])
    lacks = [a for a in REQUIRED if not hasattr(k, a)]
    if lacks:
        raise ValueError("treefile: the tree of %s says no %s" % (doc.get("class"), ", ".join(lacks)))
    return k
