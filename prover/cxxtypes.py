"""What the modules of the prover share, and none of it asks Clang: the names Lean is written with,
and the types a C++ class's numbers, views and parameters are read as (the reader makes them, from
Clang's types; the writers only look at them). Three pieces of state are kept here for the reader,
as they were: USED, OPTIONS and READ; nothing after the reader reads them (docs/QUEUE.md item 62).
A fourth, NAMING, is how the file being written names each domain, set only by `naming`.
"""

import os
from contextlib import contextmanager

# REQUIREMENTS_v5 SHAPE-4: no `_checked`, no STRONG_CHECK; a throw is declared by THROWS( E, ... ) in the
# declaration. STRONG_ABI=v4 reads a program written by v4's rule (a `_checked` way in, which tests with
# STRONG_CHECK; `throws NAME: why` in its file of options), until it is written again by v5's.
ABI_V4 = os.environ.get("STRONG_ABI") == "v4"

OPTIONS = {"no_invariant": False, "buffers": {}, "outside": {}, "only": None, "defined": None, "includes": []}       # buffers: TYPE -> (its data method, its length method)
LEAN_WORDS = set("""at by do else end for from fun have if in let match mut of open return show then
where with def theorem structure class instance namespace section import variable universe example
local private Type Prop given
seal unseal abbrev axiom inductive opaque macro syntax notation infix infixl infixr prefix postfix
attribute deriving mutual partial unsafe noncomputable protected export omit include calc suffices
nomatch nofun termination_by decreasing_by repeat unless finally try catch""".split())
OWN = ("me", "me'", "fuel", "left", "r", "world", "recur")       # the model's own names: no name read may be one (reader.named)
# (the other names model.py makes, «'called», «'gave», «'outside», «'atN», «'lentN», «'FIELD», begin with a ', which no C++
# name has; what a call hands back of a name, «NAME'», ends with one)


def lean_name(name):
    """A name as Lean is written with it. A name of the model's own was refused by the reader, before
    anything was written: reaching here, it is the generator's fault, not the class's."""
    assert name not in OWN, "the reader let the model's own name '%s' through" % name
    return "«%s»" % name if name in LEAN_WORDS else name


class Int:
    """An integer type the model knows exactly: its width, and whether it is signed."""

    def __init__(self, width, signed=False, is_bool=False):
        self.width, self.signed = width, signed
        self.is_bool = is_bool          # a byte that is 0 or 1: every way to make one here gives one of them

    def lean(self):
        return "BitVec %d" % self.width


class BytesT:
    """The byte view: a parameter only. Either a `Bytes`, read by at() and size(); or a pointer to
    const bytes with the unsigned 64-bit parameter after it, its length: read by `p[i]`, and the
    length by its name. `readable` is false for `const char*`, whose bytes are signed: it is read
    through a `const unsigned char*` local made from it. `fixed` is N for a Strong::fixed<N, of>: a
    window whose length is its type, read only at an index written out below N. `bounds` is (lo, hi,
    the length's C++ type) where the length is a bounded number (a class template of two bounds,
    read by `number()`): the view is given that it has from lo to hi bytes. `written`: a window of
    bytes that may be written (`Strong::subarray<unsigned char*>`), lent for one call: its bytes are
    a value in and, written back at the caller, a new value out (Method.lent)."""
    width, signed, is_bool = None, False, False

    def __init__(self, length=None, readable=True, ctype="Bytes", fixed=None, bounds=None, written=False):
        self.length, self.readable, self.ctype, self.fixed, self.bounds = length, readable, ctype, fixed, bounds
        self.written = written

    def lean(self):
        return "Prooc.Bytes"


class GenT:
    """The type parameter of a class template, of which nothing is known but that two values of it
    may be compared by `<=`. What is proved of such a class is proved for every type and every value
    of its other parameters at once."""
    width, signed, is_bool = None, False, False

    def lean(self):
        return "T"


class TermT:
    """A Strong::Term (trusted/term.h): what an end of an exchange sends, receives and seals, read as
    Network.Term. Nothing is done to one but by term.h's functions, each read as the one of the same
    name in Network.Ops; so it is never compared, and nothing of how it is laid out is read."""
    width, signed, is_bool = None, False, False

    def lean(self):
        return "Network.Term"


class CipherT:
    """A Strong::Cipher (trusted/term.h; docs/QUEUE.md item 56, G4): a handle of the cipher, held as a
    field and only sealed and opened with. Read as the key it holds, a Network.Term; but it is never a
    term of the end's: it is not sent, paired, compared, copied or given back."""
    width, signed, is_bool = None, False, False

    def lean(self):
        return "Network.Term"


# How the file being written names each domain (docs/QUEUE.md item 62): not a fact of the program
# but which file it is (a model and what is owed see a domain through its laws; the comparison runs
# its model). Set only by `naming`, from the tree the file is written from (tree_naming), never from
# the command line:
#   laws       {domain: the state it is seen by}: `U_S` in a user, `S` in its own laws
#   seen       {class: [U, ...]}, the domains each class sees through their laws
#   parts      {class: [U, ...]}, of those, the ones it has as parts: its structure is of their states (states_of);
#              of the class the file is of, and of each class it sees by its model that has such parts
#   templates  the names of the class templates among what the class uses
#   over       {domain: [D, ...]}, of a domain seen through its laws, the domains whose values its ABI is
#              lent (abi_names): its ABI and laws are over its own state and a state of each
#   given      {class: [U, ...]}, of each other class named by its model, the domains its definitions are given a
#              state of (those it sees through their laws, as its own file says: Klass.given)
NAMING = {"laws": {}, "seen": {}, "parts": {}, "templates": set(), "over": {}, "given": {}}


@contextmanager
def naming(laws=None, seen=None, parts=None, templates=(), over=None, given=None):
    """NAMING, for what is written inside the `with`; as it was, after."""
    saved = dict(NAMING)
    NAMING.update(laws=dict(laws or {}), seen=dict(seen or {}), parts=dict(parts or {}), templates=set(templates), over=dict(over or {}),
                  given=dict(given or {}))
    try:
        yield
    finally:
        NAMING.clear()
        NAMING.update(saved)


def tree_naming(k, by_laws):
    """naming()'s arguments for a file written from the tree k: the domains it sees through their laws
    are the tree's (Klass.seen_by_laws); `by_laws`, whether they are named so (a model, what is owed)
    or by their models (the comparison)."""
    seen = list(k.seen_by_laws)
    over = {u: abi_names(uk) for u, uk in k.uses.items() if u in seen and abi_names(uk)}
    for u, ds in over.items():      # (a user of A holds the value it lends A: it names that value's domain itself)
        for d in ds:
            if d not in seen:
                raise SystemExit("prooc: REFUSED: %s uses %s, whose ABI is lent a value of %s, and does not see %s through its "
                                 "laws: say `uses %s` too (of a domain that states laws)" % (k.name, u, d, d, d))
    seen = lent_first(seen, over)
    return {"laws": {u: "%s_S" % u for u in seen} if by_laws else {}, "seen": {k.name: seen}, "over": over,
            "parts": parts_naming(k, k.uses, seen), "given": dict(getattr(k, "given", {})),
            "templates": {u for u, uk in k.uses.items() if uk.generic}}


def states_of(k, seen):
    """The states k's model is over (the rule, docs/STRONG_DOMAINS.md, *A part*): one for each domain of
    `seen` (those seen through their laws) that k has as a part, a field of that class; and for each that
    a part of k seen by its model has so, however deep, since that part's state is over it. In the order
    of `seen`, each once, however many parts are of it."""
    reached = set()
    def walk(c):
        for f in c.fields:
            if isinstance(f.type, ClassT):
                if f.type.k.name in seen:
                    reached.add(f.type.k.name)
                elif f.type.k is not c:
                    walk(f.type.k)
    walk(k)
    return [u for u in seen if u in reached]


def parts_naming(k, others, seen):
    """NAMING's parts for a file of k that names the classes `others` ({name: class}): k's states, and
    those of each other class, where it has any (a class template's are not read: Klass.lt). One seen through its
    laws is named by the state its laws are over wherever that is said (dom_type), and by its model, of its
    parts' states, where the real thing runs: the comparison's `(Depot (Rack Keg))`."""
    parts = {k.name: states_of(k, seen)}
    orders = getattr(k, "part_orders", {})
    for u, uk in others.items():     # (one seen through its laws too: where the real thing runs, the comparison, it is named by its model)
        if u != k.name and not uk.generic and states_of(uk, seen):
            # in the part's own order, as its structure takes them (Klass.part_orders, where it is not k's)
            states = states_of(uk, seen)
            parts[u] = [x for x in orders.get(u, []) if x in states] + [x for x in states if x not in orders.get(u, [])]
    return parts


def laws_var(name):
    """The state a domain is seen by, where it is seen through its laws (issue #7, step 2): `U_S` in a
    user, `S` in its own laws; None where its model is meant (NAMING's laws)."""
    return NAMING["laws"].get(name)


def dom_type(name):
    """A domain's type as a statement names it: the state its laws are over, or its model's; and a
    model that is over its parts' states (part_states) is named of them, wherever it is named:
    `(Bay Keg_S)`, by its own file, by a claim, and by a class of its domain that has it as a part."""
    states = part_states(name)
    return laws_var(name) or ("(%s %s)" % (name, " ".join(dom_type(u) for u in states)) if states else name)


def dom_op(name, op):
    """One of a domain's operations (or `Inv`, or `raw`) as a statement names it: its model's
    function, or its ABI's, of the state its laws are over."""
    v = laws_var(name)
    if v:
        return "(%s.ABI.%s (S := %s))" % (name, op, v)
    # (another class's model that is over its parts' states: handed them by name, as the class's own
    # writer hands its own, Klass.ga and claims.op; those are the names in NAMING's seen)
    # and each domain its definitions are given a state of, though no part of it is of that domain (NAMING's given)
    states = part_states(name) if name not in NAMING["seen"] else []
    states = list(dict.fromkeys(states + list(NAMING["given"].get(name, []))))
    return "(%s.%s%s)" % (name, op, "".join(" (%s_S := %s)" % (u, dom_type(u)) for u in states)) if states else "%s.%s" % (name, op)


def abi_names(k):
    """The other domains whose values k's ABI is lent (a parameter of a public method that is a value of
    another class), by name, in order: what k's ABI and laws are over, beside k's own state."""
    out = []
    for m in k.public:
        for _, t in m.params:
            if isinstance(t, ClassT) and t.k.name not in out:
                out.append(t.k.name)
    return out


def lent_first(us, over=None):
    """`us`, each domain after the domains its ABI is lent values of: a state is bound before what is over it."""
    over, out = NAMING["over"] if over is None else over, []
    def put(u):
        for d in over.get(u, []):
            if d in us and d not in out:
                put(d)
        if u not in out:
            out.append(u)
    for u in us:
        put(u)
    return out


def over_states(u):
    """The states U's ABI is over beside its own, as its ABI and laws are applied: ` D_S` for each domain it is lent values of."""
    return "".join(" %s_S" % d for d in NAMING["over"].get(u, []))


def state_kind(u):
    """What U_S is: a type; of a class template, a type of each type (`bounded_of_S T`)."""
    return "Type → Type" if u in NAMING["templates"] else "Type"


def part_states(name):
    """Of the domains a class sees through their laws, those it has as parts (fields): its structure
    is of their states."""
    return NAMING["parts"].get(name, [])


def given_binders(name):
    """What each of a class's definitions is given, where the class sees a domain U through its laws:
    the state `U_S` and its operations. Written into every definition, as a class template's type is,
    so that none depends on whether Lean finds U_S in its body."""
    return "".join(" {%s_S : %s} [%s.ABI %s_S%s]" % (u, state_kind(u), u, u, over_states(u)) for u in lent_first(NAMING["seen"].get(name, [])))


def given_args(name):
    """The state each such U is, handed to a definition of the class by name: `U_S` where it is seen
    by its laws (the model, what is owed), U's model where the real thing runs (the comparison)."""
    return "".join(" (%s_S := %s)" % (u, dom_type(u)) for u in NAMING["seen"].get(name, []))


def seen_by_laws(uses, name=None):
    """Of the domains a class uses, those it sees through their laws alone, in order; with its name,
    also each it reaches only through another (greater, Bounds through imp_greater), which is given
    to each of its definitions as well (given_binders)."""
    more = [u for u in NAMING["seen"].get(name, []) if u not in uses] if name else []
    return lent_first([u for u in list(uses) + more if NAMING["laws"].get(u) == "%s_S" % u])


def laws_binders(us):
    """`(U_S : Type) [U.ABI U_S] [U.Laws U_S]` for each domain seen through its laws."""
    return " ".join("(%s_S : %s) [%s.ABI %s_S%s] [%s.Laws %s_S%s]" % (u, state_kind(u), u, u, over_states(u), u, u, over_states(u)) for u in lent_first(us))


def owed_over_laws(structure, us, fields):
    """`structure X : Prop where` and its fields, where what is owed is owed of every state of each
    domain in `us` that keeps its laws: X.Given, of those states, and X, that it is so of every one."""
    if not us:
        return ["structure %s : Prop where" % structure] + fields
    return (["structure %s.Given %s : Prop where" % (structure, laws_binders(us))] + fields +
            ["", "/-- Owed of every implementation of %s that keeps its laws: what a user may know of it. -/" % ", ".join(us),
             "def %s : Prop := ∀ %s, %s.Given %s" % (structure, laws_binders(us), structure, " ".join("%s_S" % u for u in us))])


class ClassT:
    """A value of another class, as a parameter: a domain of its own, proved apart. What is owed of
    a method that takes one is owed only for values that satisfy that class's invariant, since its
    constructor and its methods are the only ways to make one. Here it is used by calling its const
    methods, and no other way."""
    width, signed, is_bool = None, False, False

    def __init__(self, klass, at=None, qual=None):
        self.k = klass
        self.at = at            # of a class template: (the type its T is here, the values of its parameters)
        self.qual = qual or klass.qual
        self.ga = "".join(" %d#%d" % (v % (1 << at[0].width), at[0].width) for v in at[1]) if at else ""

    def lean(self):
        return "(%s (%s))" % (dom_type(self.k.name), self.at[0].lean()) if self.at else dom_type(self.k.name)

    def inv(self, name):
        return "%s%s %s" % (dom_op(self.k.name, "Inv"), self.ga, name)

    def of(self, t):
        """A type of the class's own, as it is here: its T is the type it was given."""
        return self.at[0] if isinstance(t, GenT) else t

    def params(self, ctor=None):
        """What a constructor of the class takes, as it is here (the first, if none is named)."""
        return [(n, self.of(t)) for n, t in (ctor or self.k.ctor).params]

    def same(self, other):
        return other is not None and self.k is other.k and self.ga == other.ga


class ClosedT:
    """A value of a closed set (since 2026-12-14; docs/QUEUE.md item 45, gap k): `std::shared_ptr<const B>`,
    B a base whose subclasses are the set, read as the Lean inductive of B's name, one constructor of
    each subclass's state. What it points to is const, and is made only by `std::make_shared` of a
    subclass, in code that is proved: so it is a value, which two names may share and none can change,
    and it is never null. `name`: B's."""
    width, signed, is_bool = None, False, False

    def __init__(self, name):
        self.name = name

    def lean(self):
        return self.name


class TextT:
    """Text with a bound (since 2026-12-14; docs/QUEUE.md item 45, gap k): a std::vector of numbers or of
    wchar_t, or a std::wstring, as a field, read as a Lean List of its elements (`elem`, an Int). Its
    bound, a constant, is said by the class's invariant (`f.size() <= N`), which the reader requires."""
    width, signed, is_bool = None, False, False

    def __init__(self, elem, ctype):
        self.elem, self.ctype = elem, ctype

    def lean(self):
        return "List (%s)" % self.elem.lean()


USED = {}       # the classes used as parameters, by name: read once each

READ = {"text": b""}     # the text being read, as bytes: what a cursor's place is a place in


def convert(text, src, dst):
    """The value `text` of type src, as C++ converts it to dst."""
    if dst.is_bool and not src.is_bool:
        return "(if %s = 0#%d then 0#8 else 1#8)" % (text, src.width)
    if src.width == dst.width:
        return text
    if dst.width > src.width and src.signed:
        return "((%s).signExtend %d)" % (text, dst.width)
    return "((%s).setWidth %d)" % (text, dst.width)


def binders(m):
    world = " (world : Nat → BitVec 64)" if getattr(m, "world", False) else ""
    return world + "".join(" (%s : %s)" % (lean_name(n), t.lean()) for n, t in m.params)


def result_type(m):
    """What a method gives back, in Lean: its result; and, where it is lent something it may write
    (a `T&`, a written window), what each such parameter is when it returns, after the result, in
    the order of the parameters: a borrow is a value in and a new value out."""
    r = "Unit" if m.result is None else m.result.lean()
    lent = [t.lean() for n, t in m.params if n in getattr(m, "lent", ())]
    if lent:
        r = " × ".join([r] + lent)
    return "Prooc.Outcome (%s)" % r if m.throws or m.ends else r
