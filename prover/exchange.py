#!/usr/bin/env python3
"""Two ends of an exchange, as Network.End (prover/Network.lean; docs/PROPOSAL_protocol-claims.md):
from the trees the reader wrote of two classes, gen/A.tree and gen/B.tree (never their models' text:
docs/QUEUE.md item 62), it writes gen/A_BExchange.lean, over their models. An end is a class with a constructor and

    Strong::Term receive( const Strong::Term& got )     what it does when the network hands it a term
    Strong::Term act( const Strong::Term& given )       what it does when its user hands it a term

each giving back the one term it sends (one that tells the network nothing, such as pub( 0 ), when
it has nothing to say). What its user hands it is Network.given i, a value the network does not
know. An end that reads where what it is handed came from (docs/QUEUE.md item 56, G3) has instead

    Strong::Term receive( uint64_t from, const Strong::Term& got )

`from` the address the network hands it from (any it likes); an end of the first form ignores it. It
refuses a class without those methods of those types, and writes nothing then.

With `--codec C`, the two ends are also wire ends (Network.Wire), reading datagrams through the
codec C, a class proved earlier with a constructor of no arguments, `void load( Strong::fixed<N> )`
and `uint64_t number() const`. Each end then has

    Strong::Term take( Strong::fixed<N> head, const Strong::Term& body, Strong::subarray<unsigned char*> out )
                                                       handed a datagram (or, as receive, with
                                                       `uint64_t from` first)
    Strong::Term send( const Strong::Term& given, Strong::subarray<unsigned char*> out )
                                                       when its user hands it a term, as a wire end

with N the same for both.

With `--frames`, the two ends are ends over Strong::Frames (trusted/frames.h; prover/Frames.lean):
each is handed what a frame opened to and gives back what the wrapper seals. The wrapper asks, then
commits, so each step is two methods, a const one saying what it gives back and one taking the step:

    Strong::Term receive_gives( [uint64_t from,] const Strong::Term& got ) const
    void receive( [uint64_t from,] const Strong::Term& got )
    Strong::Term act_gives( const Strong::Term& given ) const
    void act( const Strong::Term& given )

and the step is the pair: what the first gives back of the state before, the state the second
leaves. What the generator read so is the end's inner end, and its end of terms is `Network.Frames.terms` of that,
its bytes `Network.Frames.bytes F` (proved one the other's over the wrapper once, `Frames.is`). THE
RULE, an end's bytes only through Strong::Frames: it refuses such an end that holds a key or a
handle of the cipher, or whose methods take or give a byte window (it would read or write bytes
beside the wrapper's). The codec reads a head of N bytes as C reads it (load, then number), and
any other head as none; a datagram whose head is none is not handed to the end (the step does not
happen). What a wire end sends is a datagram written by its own code (since 2026-12-14, docs/QUEUE.md
item 56, G1): the head it writes into `out`, a window of N bytes lent for the call, each 0 when lent,
and the body it gives back. That this is, read through the codec, what its end of terms sends is
owed of the exchange (Network.Codec.Is), not taken.

The frame codec the wrapper is built with is the adopter's, proved or assumed by it as any part
(Frames.lean): nothing is owed of it here.

    python exchange.py A B [--codec C | --frames] -o gen
"""
import os
import sys
from dataclasses import fields

from cxxtypes import BytesT, CipherT, Int, TermT, given_binders, naming, tree_naming
import treefile
from cxx import (Block, Call, CallStmt, Conv, Decl, FieldDo, ForLoop, Ite, LocalDo, Name, Node, OtherCall, OutCall, Paren, Ret,
                 Seq, Set, Sub, TermOp, Virtual, WhileLoop, walk)
from model import changed_in


def tree(gen, cls):
    """The end as the generator read it: gen/CLS.tree (prooc.py), the one thing read of it here."""
    path = os.path.join(gen, cls + ".tree")
    if not os.path.exists(path):
        sys.exit("exchange: refused: %s has no tree (%s): prooc.py writes it when it reads the class" % (cls, path))
    return treefile.read(open(path, encoding="utf-8").read())


def is_u64(t):
    return isinstance(t, Int) and t.width == 64 and not t.is_bool


def plain(k, laws=False):
    """Whether k's model names it by its name alone and gives its functions nothing before their own
    arguments: not a class template, and seeing no domain through its laws. With `laws` (an end of terms,
    written by `given`), it may see domains through their laws."""
    return not k.generic and (laws or not k.seen_by_laws)


def given(k):
    """How an end's model is named where it sees domains through their laws (REQ19/DOM-5): (its type, of
    the state of each it has as a part, `(A U_S)`; what each of its definitions is given, ` {U_S : Type}
    [U.ABI U_S]`; the same handed on by name, ` (U_S := U_S)`). Its name and nothing else, where it sees none.
    The end is then an end of every such state, and what is claimed of the exchange is owed of every one
    that keeps U's laws (exchange_claims.py)."""
    with naming(**tree_naming(k, by_laws=True)):
        return k.lt, given_binders(k.name), k.ga


def one_call(k, name, laws=False):
    """k's method `name`, if its model is one call of it: no fuel, no world, no throw, not ending, not
    calling itself; else None. One that says pre( ... ) is refused: its model is `none` where the pre is
    broken, which Network.Reach reads as a step not taken, while its callers here are the network and
    the end's user, which hand it anything and are proved of nothing, and the C++ runs the step (the
    Fable review of 2c30391, finding 1). So is a codec's load or number (any head the network sends)."""
    for m in k.methods:
        if m.name == name and m.pre:
            sys.exit("exchange: refused: %s's %s says pre( ... ): its callers in an exchange are the network and the "
                     "end's user, who keep no precondition; a step that breaks it would be left out of the runs, "
                     "and the C++ takes it" % (k.name, name))
        if m.name == name and plain(k, laws) and not (m.fuel or m.world or m.throws or m.ends or m.rec):
            return m
    return None


def method(k, name, addressed=False, gives=TermT, const=False):
    """Whether k has `name` taking a term (after a 64-bit address, if `addressed`), lent nothing, and
    giving back `gives` (TermT, a term; None, nothing); `const`, a const method."""
    m = one_call(k, name, laws=True)
    if m is None or m.lent or (const and not m.const):
        return False
    types = [t for _, t in m.params]
    if [isinstance(t, TermT) for t in types] != [False] * addressed + [True] or (addressed and not is_u64(types[0])):
        return False
    return (m.result is None) if gives is None else isinstance(m.result, gives)


def addressed(k):
    """Whether the end's receive takes the address first (G3), as the generator read it."""
    return method(k, "receive", True)


def has_new(k, laws=False):
    """Whether k is made by a constructor of no arguments that does not throw (its model's `new`)."""
    return plain(k, laws) and any((c.name if c else "new") == "new" and not (c and (c.params or c.throws))
                            for c in (k.ctors or ([] if k.only else [None])))


# trusted/term.h's functions a codec may call and an end may not: each is proved not sound
# (Sound.lean, `Ops.<name>_unsound`); every other the generator reads (reader.py's TERM_OPS) is a field
# of Sound.lean's `Network.Sound`, proved of every merge (frames/listed.py checks both).
CODEC_ONLY = ("secret", "secret_number")


def part_of(k, x):
    """The class of k's tree (k, a class it uses, a part's part, ...) that holds x, for what is said."""
    for u in [k] + [o for o in treefile.objects(k) if type(o).__name__ == "Klass" and o is not k]:
        if any(o is x for o in treefile.objects(u, own=True)):
            return u.name
    return k.name


# What the exchange refuses, as nodes of the tree. The model writes `Network.Ops.secret`, `.key` and
# `Prooc.Bytes` of these and of nothing else; test_prooc's refused_as_written checks, of every tree, that
# a model whose text has one is refused here too (the fresh review of item 62, 2026-12-16, 1).
def secret_in(k):
    """The first `secret` or `secret_number` k or a class it uses calls, or None."""
    return next((x for x in treefile.objects(k) if isinstance(x, TermOp) and x.name in CODEC_ONLY), None)


def key_in(k):
    """The first use of the key or a handle of the cipher in k or a class it uses, or None."""
    return next((x for x in treefile.objects(k) if (isinstance(x, TermOp) and x.name == "key") or isinstance(x, CipherT)), None)


def bytes_in(k):
    """Whether k's own code takes, gives or makes a byte window, or hands one outside (its parts may
    read bytes they are handed: they are handed none by it)."""
    return any(isinstance(x, (BytesT, Sub)) or (isinstance(x, OutCall) and x.lengths) for x in treefile.objects(k, own=True))


def keeps_secrets(k):
    """Refuse an end that, or a part of which, calls `secret` or `secret_number` (trusted/term.h): a
    codec's alone. Network.Knows relates no `pub n` to a `secret n`, so an end could send a
    user's value's number in the clear, or make a secret of a number the network chose, and the model
    would hold the network knows nothing of it (docs/reviews/2026-12-15-fresh-review-frames.md, 1).
    Every class in the end's tree is looked at: its own code and every class it uses, whole."""
    x = secret_in(k)
    if x is not None:
        m = part_of(k, x)
        sys.exit("exchange: refused: %s calls secret or secret_number%s (a codec's alone: an end "
                 "that did could send a secret's number, which the network model does not follow)"
                 % (k.name, "" if m == k.name else ", in its part " + m))


# An end's steps, by its form: what the network's runs are made of (Network.End, Network.Wire, Network.Frames).
STEPS = ("receive", "act")
WIRE_STEPS = STEPS + ("take", "send")
FRAMED_STEPS = STEPS + ("receive_gives", "act_gives")


def others_keep(k, steps):
    """Refuse an end with a public (or protected) method that is not const and not one of its steps, and that changes the
    end (model.changed_in: what the model writes `me := ...` by). What is claimed of an exchange is of runs
    of its steps alone; its user may call anything public, and a method that changes the end between steps
    makes a state no run has: a public `rewind()` setting the count back sealed one nonce twice, PROVED
    (the fresh review of QUEUE 97 to 102, F1; QUEUE 103). Held of every claim, not only the nonce's: such a
    method may leave the end as it was (`write_head`, writing only the window it is lent), or change it only by
    calling its steps (a plain end's `take`, which calls `receive`: its user may call the step itself). And
    an end with a constructor that takes something: what it makes is no run's start."""
    # Read under `only`, an end's other methods are not in its tree, and no rule here sees them: a public
    # `rewind()` left unread sealed one nonce twice, PROVED (the Fable review of 2cf947c, finding 3).
    if k.only:
        sys.exit("exchange: refused: %s is read under `only` (from/%s): an end is read whole, since what is claimed "
                 "of runs of its steps holds only if no method its user may call between them is left unread"
                 % (k.name, k.name))
    reach = reaches_cipher(k, steps)
    for m in k.methods:
        if (m.public or m.protected) and m.name not in steps and m.name in reach:
            sys.exit("exchange: refused: %s's %s, %s and not one of its steps (%s), seals or opens with the end's cipher "
                     "or key: its user may call it between steps, and what it seals is in no run (a const `stamp( n, t )` "
                     "sealed under a nonce the user names, PROVED); make it private, or leave the cipher to the steps"
                     % (k.name, m.name, "public" if m.public else "protected", ", ".join(steps)))
    # The methods that leave the end as it was but by calling its steps: found as a least fixed point, each
    # method's calls of those already found not counted (`write_head`, called by `take`, is one).
    keep, grew = set(steps), True
    while grew:
        grew = False
        for m in k.methods:
            if m.name not in keep and not changed_in([m.body], keep)[0]:
                keep.add(m.name)
                grew = True
    # One that calls a step hands it only what the end's user could: its parameters, literals, and what steps
    # gave back. The model has every order and count of the steps, `act` of any input and `receive` of any
    # term the network knows (Network.Reach), but not `receive` of one made of the end's own fields (the
    # principal's review of 6dcde06, rv103-take): none read, and no method called but those kept.
    for m in k.methods:
        if m.name in steps or m.name not in keep or not any(isinstance(x, Call) for x in walk(m.body)):
            continue
        for x in walk(m.body):
            reads = isinstance(x, Name) and x.what == "field" or getattr(x, "field", None) or \
                isinstance(x, (OtherCall, Virtual)) and getattr(x, "obj", None) is not None and \
                getattr(x.obj, "what", None) == "field" or isinstance(x, Call) and x.method.name not in keep
            if reads:
                sys.exit("exchange: refused: %s's %s calls a step (%s) and reads the end's own fields, or calls a "
                         "method that may: a run hands a step what the network knows and what the user gives, not "
                         "what is made of the end; hand the steps only parameters, literals and what steps give back"
                         % (k.name, m.name, ", ".join(steps)))
    for m in k.methods:     # (protected too: a class derived from the end calls it, the fresh review of QUEUE 103, A)
        if (m.public or m.protected) and not m.const and m.name not in keep:
            sys.exit("exchange: refused: %s's %s, %s and not const, changes the end, and is not one of its steps (%s): "
                     "what is claimed is of runs of its steps alone, and its user may call it between them (a "
                     "`rewind()` seals one nonce twice); make it leave the end as it was, or private"
                     % (k.name, m.name, "public" if m.public else "protected", ", ".join(steps)))
    # A run starts from the end as its constructor of no arguments makes it (`start`): one made by another
    # is in a state no run has (the fresh review of QUEUE 103: a receiver made keeping pub( 99 )).
    for c in k.ctors:
        if c.params:
            sys.exit("exchange: refused: %s has a constructor that takes something: a run starts from the end as its "
                     "constructor of no arguments makes it, and one made otherwise is in a state no run has" % k.name)


def reaches_cipher(k, steps):
    """The names of k's methods that seal or open (term.h's `seal`, `opened`, a cipher's `seal` and `open`),
    name a field that is a handle of the cipher, or call a method of k that does, or a method of a part
    whose class holds a key or a handle (key_in), a step's call aside: what a user may reach of the key
    other than through the steps (the Fable review of 2cf947c, finding 7: a const method lends the
    cipher, an oracle sealing any term under any nonce)."""
    cipher = {f.name for f in k.fields if isinstance(f.type, CipherT)}

    def own(m):
        for x in walk(m.body):
            if isinstance(x, TermOp) and x.name in ("seal", "opened", "opened_in", "key"):
                return True
            if isinstance(x, Name) and x.what == "field" and x.x in cipher:
                return True
            if isinstance(x, (OtherCall, FieldDo, LocalDo)) and getattr(x.klass, "k", None) is not None \
                    and key_in(x.klass.k) is not None:
                return True
        return False
    out = {m.name for m in k.methods if m.body is not None and own(m)}
    grew = True
    while grew:
        grew = False
        for m in k.methods:
            if m.name not in out and m.body is not None and any(
                    isinstance(x, Call) and x.method.name in out and x.method.name not in steps for x in walk(m.body)):
                out.add(m.name)
                grew = True
    return out


# What an end's user hands `act` (or a wire end's `send`), as it carries it: (0) not at all, (1) only inside
# what it sealed, (2) as it is. The model hands it a secret atom alone (Network.given), as a consumer's
# contract has it of a handle (prover/FINDINGS.md: "the end never reads, computes with or compares the
# handle beyond carrying it"); so the end may only carry it, and then what it does is the same whatever
# term it is handed, a run of the model with that term put for the atom (the Fable review of 2cf947c,
# finding 4: `is_pub( given )` chose a branch no run of the model takes, and a nonce was sealed twice).
INSPECT = {"first": 1, "second": 1, "is_pub": 0, "is_pair": 0, "is_secret": 0, "number": 0, "opens": 0}


def carries_only(k, m, param, act_carries=None):
    """Refuse `m` (k's act or send) if it uses its parameter `param` other than to carry it: into a local
    of the method, a pair, the plain text of a seal, what it gives back, or (send) a call of the end's
    act. What only holds it sealed may be taken apart and asked of (term.h's functions read nothing of a
    seal's plain text) but not opened. What m gives back: how it carries `param` (0, 1 or 2)."""
    rets = []

    def no(x, why):
        sys.exit("exchange: refused: %s's %s %s what its user hands it (`%s`), at %s: an end carries what it is "
                 "handed (a handle, the user's) and never reads, computes with or compares it, "
                 "since the model hands it a secret atom alone (Network.given) and its conduct must be the same for any "
                 "term" % (k.name, m.name, why, param, x.place))

    def val(e, env):
        if e is None:
            return 0
        if isinstance(e, Name):
            if e.what == "param" and e.x == param:
                return 2
            return env.get(e.x, 0) if e.what == "local" else 0
        if isinstance(e, (Paren, Conv)):
            return max([val(c, env) for c in children(e)] or [0])
        if isinstance(e, TermOp):
            v = [val(a, env) for a in e.args]
            if e.name == "pair":
                return max(v)
            if e.name == "seal":
                if v[0] or v[1]:
                    no(e, "seals with (as key or nonce)")
                return 1 if v[2] else 0
            if e.name in INSPECT:
                if 2 in v:
                    no(e, "asks %s of" % e.name)
                return INSPECT[e.name] if any(v) else 0
            if any(v):
                no(e, "hands term.h's %s" % e.name)
            return 0
        if isinstance(e, Call) and e.method.name == "act" and act_carries is not None:
            for a in e.args:
                val(a, env)
            return act_carries
        if any(val(c, env) for c in children(e)):
            no(e, "hands on, or reads,")
        return 0

    def run(s, env):
        if s is None:
            return env
        if isinstance(s, (Block, Seq)):
            for x in s.stmts:
                env = run(x, env)
            return env
        if isinstance(s, Decl):
            return dict(env, **{s.x: val(s.value, env)})
        if isinstance(s, Set):
            v = val(s.value, env)
            if isinstance(s.target, Name) and s.target.what == "local":
                return dict(env, **{s.target.x: v})
            if v:
                no(s, "keeps in its state")
            return env
        if isinstance(s, Ite):
            val(s.c, env)
            a, b = run(s.then, dict(env)), run(s.other, dict(env))
            return {x: max(a.get(x, 0), b.get(x, 0)) for x in set(a) | set(b)}
        if isinstance(s, (WhileLoop, ForLoop)):
            for _ in range(3):      # (a loop's locals, joined over its rounds: 0, 1 or 2 each, so three rounds settle it)
                inner = run(s.init, dict(env)) if isinstance(s, ForLoop) else dict(env)
                val(s.c, inner)
                after = run(getattr(s, "inc", None), run(s.body, inner))
                env = {x: max(env.get(x, 0), after.get(x, 0)) for x in set(env) | set(after)}
            return env
        if isinstance(s, Ret):
            rets.append(val(s.value, env) if s.value is not None else 0)
            return env
        if isinstance(s, CallStmt):
            val(s.call, env)
            return env
        for c in children(s):       # (any other statement: none of what it reads may carry what was handed)
            if isinstance(c, (Block, Seq)):
                run(c, dict(env))
            elif val(c, env):
                no(c, "hands on, or reads,")
        return env
    run(m.body, {})
    return max(rets or [0])


def children(n):
    """The nodes right under n (as cxx.walk finds them)."""
    out = []
    for f in fields(n):
        v = getattr(n, f.name)
        out += [x for x in (v if isinstance(v, list) else [v]) if isinstance(x, Node)]
    return out


def handed(k, name):
    """Of k's step `name`, the parameter that is what its user hands it (its first term), or None."""
    for m in k.methods:
        if m.name == name:
            ps = [p for p, t in m.params if isinstance(t, TermT)]
            return (m, ps[0]) if ps else None
    return None


def carries(k, wire=False):
    """Refuse a plain or wire end whose act (and send) reads what its user hands it (carries_only)."""
    a = handed(k, "act")
    gives = carries_only(k, *a) if a else 2
    if wire:
        s = handed(k, "send")
        if s:
            carries_only(k, *s, act_carries=gives)


def end(k):
    cls = k.name
    carries(k)
    for name in ("receive", "act"):
        if not method(k, name) and not (name == "receive" and method(k, name, True)):
            sys.exit("exchange: refused: %s has no `Strong::Term %s( const Strong::Term& )`%s (as gen/%s.tree reads it)"
                     % (cls, name, " nor `receive( uint64_t, const Strong::Term& )`" if name == "receive" else "", cls))
    if not has_new(k, laws=True):
        sys.exit("exchange: refused: %s has no constructor of no arguments" % cls)
    t, gb, ga = given(k)
    return ("""def %(lc)s%(gb)s : Network.End %(t)s where
  start := %(c)s.new%(ga)s
  receive s %(xn)s t := (%(c)s.receive%(ga)s s %(x)st).map fun r => (r.1, [r.2])
  act s i := (%(c)s.act%(ga)s s (Network.given i)).map fun r => (r.1, [r.2])
""" % {"c": cls, "lc": cls[0].lower() + cls[1:], "x": "(BitVec.ofNat 64 x) " if addressed(k) else "", "xn": "x" if addressed(k) else "_",
       "t": t, "gb": gb, "ga": ga})


def framed(k):
    """An end over Strong::Frames: its inner end, as `end` writes it, its end of terms and its bytes;
    refused if it holds a key or a handle, or has a byte window (the rule: an end's bytes only through
    Strong::Frames)."""
    cls = k.name
    if k.seen_by_laws:      # (said as what it is, not as "has no receive_gives")
        sys.exit("exchange: refused: %s, an end over Strong::Frames, sees %s through its laws: its model is given a state "
                 "of each, and an end over the wrapper is read by its name alone (not yet; a plain end and a wire end are "
                 "read so)" % (cls, ", ".join(k.seen_by_laws)))
    # The key, in the end or in any class it uses, a part's (docs/reviews/2026-12-15-codex-frames.md, 7).
    x = key_in(k)
    if x is not None:
        m = part_of(k, x)
        sys.exit("exchange: refused: %s, an end over Strong::Frames, holds the key or a handle of the cipher%s "
                 "(the rule: an end's bytes only through Strong::Frames; the key is the binding's)"
                 % (cls, "" if m == cls else ", in its part " + m))
    if bytes_in(k):
        sys.exit("exchange: refused: %s, an end over Strong::Frames, takes or gives a byte window "
                 "(the rule: an end's bytes only through Strong::Frames)" % cls)
    lc = cls[0].lower() + cls[1:]
    # Ask, then commit (trusted/frames.h): each step a const method saying what it gives back and one
    # taking it, giving back nothing; the step is the pair, what is sent asked of the state before.
    for x in (False, True):
        if method(k, "receive_gives", x, const=True) and method(k, "receive", x, None):
            break
    else:
        sys.exit("exchange: refused: %s, an end over Strong::Frames, has no `Strong::Term receive_gives( [uint64_t,] const Strong::Term& ) const`"
                 " and `void receive( [uint64_t,] const Strong::Term& )` of the same arguments (as gen/%s.tree reads it)" % (cls, cls))
    if not (method(k, "act_gives", const=True) and method(k, "act", gives=None)):
        sys.exit("exchange: refused: %s, an end over Strong::Frames, has no `Strong::Term act_gives( const Strong::Term& ) const`"
                 " and `void act( const Strong::Term& )` (as gen/%s.tree reads it)" % (cls, cls))
    if not has_new(k):
        sys.exit("exchange: refused: %s has no constructor of no arguments" % cls)
    inner = """def %(lc)sInner : Network.End %(c)s where
  start := %(c)s.new
  receive s %(xn)s t := (%(c)s.receive_gives s %(x)st).bind fun r => (%(c)s.receive s %(x)st).map fun q => (q.1, [r.2])
  act s i := (%(c)s.act_gives s (Network.given i)).bind fun r => (%(c)s.act s (Network.given i)).map fun q => (q.1, [r.2])
""" % {"c": cls, "lc": lc, "x": "(BitVec.ofNat 64 x) " if x else "", "xn": "x" if x else "_"}
    return inner + """
/-- %(c)s over the wrapper, as an end of terms: what its claims are proved of. -/
def %(lc)s : Network.End %(c)s := Network.Frames.terms %(lc)sInner

/-- %(c)s over the wrapper, as its bytes run (frames.h's `take` and `act`). -/
noncomputable def bytes%(c)s (F : Network.Frames.Spec) : Network.Frames.End %(c)s := Network.Frames.bytes F %(lc)sInner
""" % {"c": cls, "lc": lc}


def take_width(k):
    """N of the end's `take( Strong::fixed<N>, const Strong::Term&, Strong::subarray<unsigned char*> )`,
    as the generator read it; and the end has `send` as a wire end."""
    cls = k.name
    x = addressed(k)

    def wired(m, types):        # what a wire end's take or send is: the window `out` lent, a term given back
        return (m is not None and isinstance(m.result, TermT) and len(m.params) == len(types)
                and all(want(t) for want, (_, t) in zip(types, m.params)) and list(m.lent) == [m.params[-1][0]])
    window = lambda t: isinstance(t, BytesT) and t.written
    take = one_call(k, "take")
    if not wired(take, ([is_u64] if x else []) + [lambda t: isinstance(t, BytesT) and t.fixed is not None and not t.written,
                                                    lambda t: isinstance(t, TermT), window]):
        sys.exit("exchange: refused: %s has no `Strong::Term take( %sStrong::fixed<N>, const Strong::Term&, "
                 "Strong::subarray<unsigned char*> )`" % (cls, "uint64_t, " if x else ""))
    if not wired(one_call(k, "send"), [lambda t: isinstance(t, TermT), window]):
        sys.exit("exchange: refused: %s has no `Strong::Term send( const Strong::Term&, Strong::subarray<unsigned char*> )`" % cls)
    return take.params[-3][1].fixed


def codec(k, n):
    c = k.name
    load, number = one_call(k, "load"), one_call(k, "number")
    if not (has_new(k) and load is not None and not load.lent and load.result is None and len(load.params) == 1
            and isinstance(load.params[0][1], BytesT) and number is not None and not number.params and is_u64(number.result)):
        sys.exit("exchange: refused: the codec %s has no constructor of no arguments, `void load( Strong::fixed<N> )`"
                 " or `uint64_t number() const`" % c)
    return """/-- The codec, %(c)s: a head of %(n)d bytes is the number %(c)s reads it as (`load`, then `number`);
any other head is none. -/
def decode (bs : List (BitVec 8)) : Option Nat :=
  if h : bs.length = %(n)d then
    ((%(c)s.new >>= fun me => %(c)s.load me ⟨bs.toArray, by simp [h]⟩) >>= fun r => %(c)s.number r.1).map (·.2.toNat)
  else none

def codec : Network.Codec where
  decode := decode

/-- The window a wire end is lent to write the head of what it sends: %(n)d bytes, each 0. -/
def blank : Prooc.Bytes := ⟨Array.replicate %(n)d 0#8, by decide⟩
""" % {"c": c, "n": n}


def wire(k, n):
    cls = k.name
    carries(k, wire=True)
    return ("""def wire%(C)s : Network.Wire %(c)s where
  start := %(c)s.new
  receive s %(xn)s d := if h : d.1.length = %(n)d then
    (%(c)s.take s %(x)s⟨d.1.toArray, by simp [h]⟩ d.2 blank).map fun r => (r.1, [(r.2.2.bytes.toList, r.2.1)]) else none
  act s i := (%(c)s.send s (Network.given i) blank).map fun r => (r.1, [(r.2.2.bytes.toList, r.2.1)])
""" % {"c": cls, "C": cls, "n": n, "x": "(BitVec.ofNat 64 x) " if addressed(k) else "", "xn": "x" if addressed(k) else "_"})


def main():
    args = sys.argv[1:]
    c = None
    frames = "--frames" in args
    if frames:
        args.remove("--frames")
    if len(args) == 6 and args[2] == "--codec":
        c = args[3]
        args = args[:2] + args[4:]
    if len(args) != 4 or args[2] != "-o":
        sys.exit("usage: python exchange.py A B [--codec C | --frames] -o GEN")
    a, b, gen = args[0], args[1], args[3]
    ka, kb = tree(gen, a), tree(gen, b)
    keeps_secrets(ka)
    keeps_secrets(kb)
    if frames and c is not None:
        sys.exit("exchange: refused: an end over Strong::Frames and a codec: the wrapper writes the head")
    wires = ""
    if c is not None and (ka.seen_by_laws or kb.seen_by_laws):
        # (not yet: no sample has run a wire end over a part's state, and what has not run is not offered; QUEUE 159)
        sys.exit("exchange: refused: a codec (%s), and an end that sees %s through its laws: a wire end over such a state "
                 "is not read yet (an end of terms is)" % (c, ", ".join(dict.fromkeys(ka.seen_by_laws + kb.seen_by_laws))))
    if c is not None:
        n = take_width(ka)
        if take_width(kb) != n:
            sys.exit("exchange: refused: %s and %s take heads of different lengths" % (a, b))
        wires = "\n" + codec(tree(gen, c), n) + "\n" + wire(ka, n) + "\n" + wire(kb, n)
    text = """import Network
%(fimp)simport %(a)sModel
import %(b)sModel
%(imp)s
/-! GENERATED by prover/exchange.py from %(a)sModel.lean and %(b)sModel.lean. Do not edit.
The two ends of an exchange, each its class's `receive` and `act` as the generator read them, and
its constructor; what one sends is the term its method gives back.%(wiredoc)s -/

namespace %(a)s_%(b)s

%(ea)s
%(eb)s%(wires)s
end %(a)s_%(b)s
""" % {"a": a, "b": b, "ea": framed(ka) if frames else end(ka), "eb": framed(kb) if frames else end(kb),
       "fimp": "import Frames\n" if frames else "", "wires": wires,
       "imp": "" if c is None else "import %sModel\n" % c,
       "wiredoc": "" if c is None else (" As wire ends, each its `take` and `send`: what one sends\n"
                                        "is the head its method writes into the window it is lent, beside the body it gives back.")}
    for k in (ka, kb):      # (after each end is read as its form: a refusal of the form says more, and first)
        others_keep(k, FRAMED_STEPS if frames else WIRE_STEPS if c is not None else STEPS)
    out = os.path.join(gen, "%s_%sExchange.lean" % (a, b))
    with open(out, "w", encoding="utf-8") as f:
        f.write(text)
    print("exchange: wrote %s" % out)


if __name__ == "__main__":
    main()
