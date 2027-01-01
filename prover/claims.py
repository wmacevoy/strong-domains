#!/usr/bin/env python3
"""
proofs -- what is claimed of a class, written as a test that cannot be run, made what is owed.

    python3 claims.py claims/C.claims.cpp --class C -o gen [-I dir]...      writes gen/CClaimsOwed.lean

The file is C++ (model/forall.h makes it compile): each `CLAIM( name ) { ... }` is a test of the
class C that steps through every value of its loops' types, so nobody can run it. This reads it
as it would run, and writes in Lean what must be proved for every HOLDS in it to hold in every
round: `C Proof.Owed`, over the model prooc.py made of the class (gen/CModel.lean). A claims
file proves that, and is audited as any other (prove.sh).

What a loop is made into. A loop over every x cannot be followed round by round, so it is proved
by what holds from one round to the next:
  - at the loop: the class's invariant holds, and so does each "carried" condition: a conjunct of
    the HOLDS that end the loop's body which does not name the loop's own variable;
  - one statement per loop: from ANY state of which those hold, for every x, the body's HOLDS
    hold, and at its end those hold again;
  - after the loop: the state is any of which those hold, and no more is known.
So each HOLDS holds in every round, by induction on the rounds. An object made inside a loop is
new in each round, and nothing is carried. A round of a loop is a round of every loop around
it: what those say of their variables (`all<T>( a, b )`) is given in its statement too.

A proof is of a set of domains: the class whose file it is, and every domain proved before it in
the same run (prove.sh hands them on, `--with`). So it may make objects of any class of the set,
each once, and call any function of the set in a condition, or to make what a method is handed;
a statement about a loop then holds of every object made before it, each from any state its own
invariant allows. The file imports the models of the domains it uses, and no others.

It reads a subset, and refuses the rest, saying where: objects of the set's classes, each made by
`C name;` or `C name( ... );`; `for ( T x : all<T>() )` and `all<T>( a, b )` with T an unsigned
integer and a, b literals; `for ( const std::vector<unsigned char>& b : every_bytes() )`, every
sequence of bytes of every length; calls of an object's methods with arguments that are loop
variables, literals, what a const method of an object gives, or what a function
of the set gives; or a window on such bytes (`W( b.data(), b.size() )`, for a parameter that
is a Strong::subarray or a Bytes). A call says that the method ends and commits no memory error:
where its model takes `fuel`, that some number of rounds is enough; of a method or a function that
may throw, that it gives and does not throw, as a claim that is run fails where a call throws; `HOLDS( condition )`, a condition of comparisons, `&&`, `||`, `!`, `?:`, the
objects' const methods (handed numbers, as a function is), a function of the set, and `invariant()`;
and of numbers, `+ - % &` on one unsigned type of 32 bits or more (modulo 2^w, as C++ does it; `%` by
a literal that is not 0). An object may be of a class template's instance (`bounded<0, 100,
uint32_t>`): what is claimed is of that instance. `for ( D x : all<D>() )`, D a domain of the set:
every value its invariant keeps. A name declared where one of the same name is seen already (an
inner loop's `x` inside an outer `x`'s loop) is refused, and so is a number read by name that the claim
does not declare (`q::x`, a global): what is owed reads a name by its spelling.

A function of the set called as a statement of its own may be lent an object of the claim by `T&`
(`pull( t );`, REQ19/DOM-5): the claims reader reading one more form of C++, not a new word of the
claims language. After it the object is what the call gave back, and what the function gives is
dropped (cxx.CallDo's `objects`). One object lent twice to one call is refused.

A claim of every instance of a class template, `CLAIM_OF_EVERY( name, ( typename T, T A, T B ), ( uint32_t,
0, 100 ) )`, is read for every type T whose values compare and every A and B (the last is the instance
a run small takes, and is not read). It reads less: loops over all<D>() of D at the claim's own
parameters, in their order, and HOLDS of `<=`, `>=`, `==`, `!=`, `&&`, `||`, `!` and `invariant()` of
the parameters and of what const methods that take nothing and give a T give. Of a T nothing is known
but how two compare by `<=`, as in the template's own proof.

claims_reader.py reads the file into a tree (cxx.py's last section), and alone refuses; this is the
command, and writes what is owed from the tree.
"""
import argparse
import json
import os
import re
import sys

import clang.cindex as ci

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from clang_edge import configure_libclang, probe   # noqa: E402
from cxxtypes import LEAN_WORDS, abi_names, convert, dom_op, dom_type, given_args, lent_first, naming, owed_over_laws, parts_naming, seen_by_laws   # noqa: E402
import treefile   # noqa: E402


def op(name, what):
    """One of a domain's operations as a claim names it (cxxtypes.dom_op); of the class itself, where
    it sees a domain through its laws, given that domain's state."""
    given = given_args(name)
    return "(%s%s)" % (dom_op(name, what), given) if given else dom_op(name, what)
import claims_reader   # noqa: E402
from cxx import (Bin, Cmp, Conv, Lit, LNot, Logic, Name,   # noqa: E402
                 AllBytes, AllOf, Ask, AskInv, CallDo, CallFn, Choose, Do, LeavesNothing, Make, Prove, SeqByte, SeqSize, Window, walk)

# A C++ name is written as itself, or, where Lean would read it as one of its own words or as a name a
# statement names unqualified (and main() adds the set's domains), with a ' after it: no C++ name has a
# ', so no two C++ names are written alike. Every name this writer makes (fresh) has a ' and a number
# after its stem, so none is written as a C++ name either (fresh reviews of 2026-12-15).
WORDS = set("at end from to in do then else if fun let have show match with where by def theorem open".split()) | LEAN_WORDS \
    | set("True False some none Nat BitVec Type Prop LE DecidableLE Inhabited Prooc".split())


def lean(name):
    return name + "'" if name in WORDS else name


class Owed:
    """What one CLAIM (a cxx.Proof, read by claims_reader.py) owes, written: a list of (name, what it
    says, the statement). Nothing here refuses: what could not be written was not read.

    A state is what each object made so far is, at this point: {object: its name in Lean}, in the
    order made, or None before any is made. Each object's class is in `self.of`."""

    def __init__(self, proof, klass, fuelled=None, thrown=None):
        self.proof, self.C = proof, klass
        self.fuelled = {k: set(v) for k, v in (fuelled or {}).items()}     # {class or function: its methods that take fuel}
        self.thrown = {k: set(v) for k, v in (thrown or {}).items()}       # {class or function: its methods that may throw}
        self.name = proof.name
        self.owed = []                  # (name, what it says, the statement)
        self.n = 0
        self.loops = 0
        self.of = {}                    # each object: its class (the name it is proved under)
        self.around = []                # what the loops around say of their variables (`a ≤ x`, `x ≤ b`), and what a call lent a sequence gave back
        self.now = {}                   # each sequence a call was lent for writing: its name in Lean after the call
        self.inst = proof.instances or {}   # of each object of a class template: (its type T, its parameters' values)
        self.kept = {}                  # each number a changing call's result is kept as: its name in Lean (a fresh one)

    def oop(self, o, klass, what):
        """One of a class's operations, of object o: of a class template's, at o's instance."""
        ga = self.inst.get(o, ("", ""))[1]
        return "(%s%s)" % (op(klass, what), ga) if ga else op(klass, what)

    def otype(self, o, klass):
        """Object o's type: of a class template's, its instance (`(bounded_of (BitVec 32))`)."""
        return "(%s (%s))" % (dom_type(klass), self.inst[o][0]) if o in self.inst else dom_type(klass)

    def fresh(self, stem):
        """A name for one thing of this claim: unlike any other it makes (the number) and any C++ name (the ')."""
        self.n += 1
        return "%s'%d" % (stem, self.n)

    def fuel(self, klass, method):
        return method in self.fuelled.get(klass, ())

    def gave(self, klass, method, r):
        """What a call gives, as its model says it: of one that may throw, that it gave r."""
        return "Prooc.Outcome.gave %s" % r if method in self.thrown.get(klass, ()) else r

    # numbers ------------------------------------------------------------------------------------
    def number(self, e, state, gets):
        if isinstance(e, Lit):
            return "%d#%d" % (e.value, e.width)
        if isinstance(e, Name) and e.what == "object":
            return state[e.x]       # an object lent to a function of the set, read: as it is now
        if isinstance(e, Name):
            return self.kept.get(e.x, lean(e.x))
        if isinstance(e, SeqSize):
            return "(Prooc.Bytes.size %s)" % self.seq(e.x)     # how many bytes a loop's sequence has
        if isinstance(e, SeqByte):
            # a byte of it, read where the C++ reads it: owed there, that it is in it (claims_reader.cond
            # keeps the side of an `&&` or `||` that may not be read apart, with what it reads)
            v = self.fresh("v")
            gets.append(([v], "Prooc.Bytes.read %s (%s).toNat = some %s" % (self.seq(e.x), self.number(e.index, state, gets), v)))
            return v
        if isinstance(e, Ask):
            r = self.fresh("r")
            # a const method that loops takes fuel, as any method that loops does: some number of
            # rounds is enough (each its own, so that two such calls do not share one)
            fuel = self.fresh("fuel") + " " if self.fuel(e.klass, e.method) else ""
            me = state[e.obj]
            args = "".join(" (%s)" % self.argument(a, state, gets) for a in (e.args or []))
            gets.append((fuel.split() + [r], "%s %s%s%s = some (%s, %s)" % (self.oop(e.obj, e.klass, e.method), fuel, me, args, me, self.gave(e.klass, e.method, r))))
            return r
        if isinstance(e, Conv):       # a conversion, to its type's width (claims_reader.value)
            return convert(self.number(e.e, state, gets), e.src, e.dst)
        if isinstance(e, Bin):        # + - % & on one unsigned type: modulo 2^w, as C++ (claims_reader.number)
            return "(%s %s %s)" % (self.number(e.a, state, gets), {"&": "&&&"}.get(e.op, e.op), self.number(e.b, state, gets))
        if isinstance(e, CallFn):
            # a function of the set: a class with no state and one method, `call`
            args = "".join(" (%s)" % self.number(a, state, gets) for a in e.args)
            r = self.fresh("r")
            fuel = self.fresh("fuel") + " " if self.fuel(e.fn, "call") else ""
            gets.append((fuel.split() + [r], "%s %s%s%s = some (%s, %s)" % (op(e.fn, "call"), fuel, op(e.fn, "raw"), args, op(e.fn, "raw"), self.gave(e.fn, "call", r))))
            return r
        assert isinstance(e, Choose), e
        return "(if %s then %s else %s)" % (self.cond(e.c, state, gets, False), self.number(e.a, state, gets), self.number(e.b, state, gets))

    def seq(self, x):
        """A loop's sequence, by its name in Lean: after a call lent it for writing, what that gave back."""
        return self.now.get(x, lean(x))

    def argument(self, a, state, gets):
        """What a method is handed: a number; or, for a window on bytes, the bytes it is a window on.
        A number may be what a const method of an object gives: `gets` is then what says so."""
        if isinstance(a, Window):
            return self.seq(a.x)
        return self.number(a, state, gets)

    @staticmethod
    def asked(gets, text):
        """`text`, with what the const methods it names give: they run, leave the object, and give these.
        `gets`: (the names each binds, what it says), kept apart rather than read back out of the text."""
        if not gets:
            return text
        return "(∃ %s, %s ∧ %s)" % (" ".join(n for names, _ in gets for n in names), " ∧ ".join(g for _, g in gets), text)

    # conditions ---------------------------------------------------------------------------------
    def cond(self, e, state, gets, guard=True):
        """A condition. `guard`: whether the side of `&&`/`||` that C++ may leave unread may owe what it
        reads there alone. Under `!`, and in `?:`'s condition, it may not (the Fable review of
        2026-12-18, 2): `∃ v, read … = some v ∧ …` is false where the read fails, so true under `!`,
        and either way under `?:`. There what it reads is owed with the rest, wherever it stands, as
        though C++ read it always: more is owed than C++ reads, never less (write `!a || !b` for
        `!( a && b )` to keep the guard)."""
        if guard and isinstance(e, Logic) and any(isinstance(x, SeqByte) or e.op == "||" and isinstance(x, Ask) and x.method in self.thrown.get(x.klass, ())
                                                  for x in walk(e.b)):
            # the right side is read only where the left does not decide (C++): what it reads, owed there alone
            inner = []
            right = self.asked(inner, self.cond(e.b, state, inner))
            return "(%s %s %s)" % (self.cond(e.a, state, gets), "∧" if e.op == "&&" else "∨", right)
        if isinstance(e, Logic):
            return "(%s %s %s)" % (self.cond(e.a, state, gets, guard), "∧" if e.op == "&&" else "∨", self.cond(e.b, state, gets, guard))
        if isinstance(e, Cmp):
            sign = {"<=": "≤", ">=": "≥", "==": "=", "!=": "≠"}.get(e.op, e.op)
            return "(%s %s %s)" % (self.number(e.a, state, gets), sign, self.number(e.b, state, gets))
        if isinstance(e, LNot):
            return "(¬ %s)" % self.cond(e.c, state, gets, False)
        if isinstance(e, LeavesNothing):
            # what the destructor leaves of it is what it leaves of every value the invariant keeps
            o = self.fresh("other")
            d = self.oop(e.obj, e.klass, "destructor")
            return "(∀ %s : %s, %s %s → %s %s = %s %s)" % (o, self.otype(e.obj, e.klass), self.oop(e.obj, e.klass, "Inv"), o,
                                                       d, state[e.obj], d, o)
        assert isinstance(e, AskInv), e
        return "%s %s" % (self.oop(e.obj, e.klass, "Inv"), state[e.obj])

    def holds(self, e, state):
        """A condition, with what its const methods give named: they run, leave the object, and give these."""
        gets = []
        text = self.cond(e, state, gets)
        return self.asked(gets, text)

    def invs(self, state):
        """Each object's class's invariant, of it as it is."""
        return ["%s %s" % (self.oop(o, self.of[o], "Inv"), g) for o, g in state.items()]

    def binders(self, state):
        """`(g : C)` for each object of the state."""
        return " ".join("(%s : %s)" % (g, self.otype(o, self.of[o])) for o, g in state.items())

    # statements ---------------------------------------------------------------------------------
    def chain(self, stmts, state, binders, end):
        if not stmts:
            return end(state)
        s = stmts[0]
        rest = stmts[1:]
        if isinstance(s, Make):
            self.of[s.x] = s.klass
            gets = []
            args = "".join(" (%s)" % self.number(a, state, gets) for a in s.args)
            g = self.fresh(lean(s.x))
            now = dict(state or {})
            now[s.x] = g
            return self.asked(gets, "(∃ %s, %s%s = some %s ∧ %s)" % (g, self.oop(s.x, s.klass, s.ctor), args,
                                                                      g if self.gave(s.klass, s.ctor, g) == g else "(%s)" % self.gave(s.klass, s.ctor, g),
                                                                      self.chain(rest, now, binders, end)))
        if isinstance(s, Prove):
            return "(%s ∧ %s)" % (self.holds(s.c, state), self.chain(rest, state, binders, end))
        if isinstance(s, CallDo):
            # it ends with no memory error, for some fuel; after it each sequence lent is what it gave
            # back, and a loop inside the rest knows it (as what the loops around say of their variables)
            gets = []
            args = "".join(" (%s)" % self.argument(a, state, gets) for a in s.args)
            fuel = self.fresh("fuel") if self.fuel(s.fn, "call") else None
            back = [self.fresh(lean(x)) for x in s.written]
            given = [self.fresh(lean(x)) for x in s.objects]       # each object lent for writing, as the call gives it back
            dropped = [] if s.void else [self.fresh("r")]
            said = "%s %s%s%s = some (%s, (%s, %s))" % (op(s.fn, "call"), fuel + " " if fuel else "", op(s.fn, "raw"), args, op(s.fn, "raw"),
                                                        dropped[0] if dropped else "()", ", ".join(back + given))
            known = [(fuel, "Nat")] if fuel else []
            known += [(b, "Prooc.Bytes") for b in back]
            if s.objects:       # (as after a method of its own: the rest of the chain reads the object as it is now)
                state = dict(state or {}, **dict(zip(s.objects, given)))
                return self.asked(gets, "(∃ %s, %s ∧ %s)" % (" ".join([n for n, _ in known] + dropped + given), said, self.chain(rest, state, binders + known, end)))
            before, self.now = dict(self.now), dict(self.now, **dict(zip(s.written, back)))
            outer, self.around = self.around, self.around + [said]
            try:
                rest_text = self.chain(rest, state, binders + known, end)
            finally:
                self.now, self.around = before, outer
            return self.asked(gets, "(∃ %s, %s ∧ %s)" % (" ".join(n for n, _ in known), said, rest_text))
        if isinstance(s, Do):
            gets = []
            args = "".join(" (%s)" % self.argument(a, state, gets) for a in s.args)
            g = self.fresh(lean(s.obj))
            fuel = some = self.fresh("fuel") + " " if self.fuel(s.klass, s.method) else ""
            now = dict(state)
            now[s.obj] = g
            if s.void:
                return self.asked(gets, "(∃ %s%s, %s %s%s%s = some (%s, %s) ∧ %s)" % (fuel, g, self.oop(s.obj, s.klass, s.method), some, state[s.obj], args, g, self.gave(s.klass, s.method, "()"), self.chain(rest, now, binders, end)))
            r = self.fresh(lean(s.keep)) if s.keep else self.fresh("r")
            # kept: the rest of this chain reads it by this name (fresh, so it shadows nothing), and only
            # the rest of this chain (fresh review, 2026-12-15, 1)
            before_kept = dict(self.kept)
            if s.keep:
                self.kept[s.keep] = r
            try:
                rest_text = self.chain(rest, now, binders, end)
            finally:
                self.kept = before_kept
            return self.asked(gets, "(∃ %s%s %s, %s %s%s%s = some (%s, %s) ∧ %s)" % (fuel, g, r, self.oop(s.obj, s.klass, s.method), some, state[s.obj], args, g, self.gave(s.klass, s.method, r), rest_text))
        if isinstance(s, AllOf):
            # every value of a domain its invariant keeps: one statement, a law of that domain. It is a
            # loop too: a sequence its body lends for writing is, in its body and after it, any sequence
            # of the size it had (as in a loop over numbers, below; the fresh review of QUEUE items 89
            # to 95, 2026-12-18: after it, a byte was owed as written before it)
            self.of[s.x] = s.klass
            g = self.fresh(lean(s.x))
            seqs, seq_binders, seq_sizes = self.any_seqs(self.lent(s))
            before, self.now = self.now, dict(self.now, **seqs)
            try:
                said = self.chain(s.body, {s.x: g}, binders, lambda st: "True")
            finally:
                self.now = before
            law = "(∀ (%s : %s)%s, %s %s → %s%s)" % (g, self.otype(s.x, s.klass), "".join(" (%s : %s)" % b for b in seq_binders),
                                                      self.oop(s.x, s.klass, "Inv"), g, "".join(h + " → " for h in seq_sizes), said)
            if not seqs:
                return "(%s ∧ %s)" % (law, self.chain(rest, state, binders, end))
            seqs, seq_binders, seq_sizes = self.any_seqs(self.lent(s))
            self.now = dict(before, **seqs)
            try:
                return "(%s ∧ (∀ %s, %s%s))" % (law, " ".join("(%s : %s)" % b for b in seq_binders), "".join(h + " → " for h in seq_sizes),
                                                self.chain(rest, state, binders, end))
            finally:
                self.now = before
        # a loop: AllValues or AllBytes
        seq = isinstance(s, AllBytes)
        x = lean(s.x)
        within = []
        if not seq and s.bounds:
            within = ["%s ≤ %s" % (self.number(s.bounds[0], None, []), x), "%s ≤ %s" % (x, self.number(s.bounds[1], None, []))]
        if seq and s.length is not None:        # every_bytes( n ): sequences of n bytes alone
            within = ["Prooc.Bytes.size %s = %d#64" % (x, s.length)]
        self.loops += 1
        name = "%s_loop%d" % (self.name, self.loops)
        inner = binders + [(x, "Prooc.Bytes" if seq else "BitVec %d" % s.width)]
        keep = s.carried
        # a round of this loop is a round of every loop around it: what they say of their variables holds in it
        within = self.around + within
        # Each sequence made before the loop that a call in its body (at any depth) is lent for writing:
        # at each round, and after the loop, it is any sequence of the size it had before the loop (a
        # window cannot change a vector's size), as an object is any state its invariant keeps; never
        # what it was before the loop (the Fable review of 2026-12-18, 1: a byte ticked in a loop was
        # owed as ticked once, in every round).
        outer, self.around = self.around, within
        try:
            return self.loop(s, rest, state, binders, end, inner, keep, within, name, outer, self.lent(s))
        finally:
            self.around = outer

    def lent(self, s):
        """The sequences made before the loop `s` that a call in its body (at any depth) is lent for writing."""
        made_in = {n.x for b in s.body for n in walk(b) if isinstance(n, AllBytes)}
        return list(dict.fromkeys(y for b in s.body for n in walk(b) if isinstance(n, CallDo) for y in n.written
                                  if y not in made_in and y != s.x))

    def after(self, rest, state, binders, end, outer):
        """What follows a loop, said as of the loops around it alone: what this loop says of its own
        variable is not of what follows it (fresh review, 2026-12-15, 2: it was, on an unbound name)."""
        inside, self.around = self.around, outer
        try:
            return self.chain(rest, state, binders, end)
        finally:
            self.around = inside

    def any_seqs(self, lent):
        """Of each sequence `lent` names, a fresh name, its binder, and that it has the size it has now:
        what a round (or what follows the loop) knows of it."""
        names = {y: self.fresh(lean(y)) for y in lent}
        return (names, [(g, "Prooc.Bytes") for g in names.values()],
                ["Prooc.Bytes.size %s = Prooc.Bytes.size %s" % (g, self.seq(y)) for y, g in names.items()])

    def loop(self, s, rest, state, binders, end, inner, keep, within, name, outer, lent):
        seqs, seq_binders, seq_sizes = self.any_seqs(lent)
        before = self.now
        if not state:
            self.now = dict(before, **seqs)
            try:
                said = self.chain(s.body, None, inner, lambda st: "True")
            finally:
                self.now = before
            self.owed.append((name, "the loop over `%s` at line %d: in every round" % (s.x, s.line),
                              "∀ %s, %s%s" % (" ".join("(%s : %s)" % b for b in inner + seq_binders), "".join(h + " → " for h in within + seq_sizes), said)))
            if not lent:
                return self.after(rest, None, binders, end, outer)
            seqs, seq_binders, seq_sizes = self.any_seqs(lent)
            self.now = dict(before, **seqs)
            try:
                return "(∀ %s, %s%s)" % (" ".join("(%s : %s)" % b for b in seq_binders), "".join(h + " → " for h in seq_sizes),
                                         self.after(rest, None, binders, end, outer))
            finally:
                self.now = before
        # each object made before the loop is, at a round, any of which its invariant holds
        at = {o: self.fresh(lean(o)) for o in state}
        def again(st):
            return "(%s)" % " ∧ ".join(self.invs(st) + [self.holds(c, st) for c in keep])
        self.now = dict(before, **seqs)
        try:
            given = self.invs(at) + [self.holds(c, at) for c in keep] + within + seq_sizes
            said = self.chain(s.body, at, inner, again)
        finally:
            self.now = before
        self.owed.append((name, "the loop over `%s` at line %d: from any state the rounds before could leave, in every round, and it leaves such a state"
                          % (s.x, s.line),
                          "∀ %s %s, %s%s" % (" ".join("(%s : %s)" % b for b in inner + seq_binders), self.binders(at), "".join(h + " → " for h in given), said)))
        after = {o: self.fresh(lean(o)) for o in state}
        seqs, seq_binders, seq_sizes = self.any_seqs(lent)
        entry = again(state)
        if len(after) == 1 and not lent:
            (o, g), = after.items()
            every = "∀ %s : %s, " % (g, self.otype(o, self.of[o]))
        else:
            every = "∀ %s, " % " ".join([self.binders(after)] + ["(%s : %s)" % b for b in seq_binders])
        self.now = dict(before, **seqs)
        try:
            return "(%s ∧ (%s%s%s))" % (entry, every,
                                      "".join(h + " → " for h in seq_sizes + self.invs(after) + [self.holds(c, after) for c in keep]),
                                      self.after(rest, after, binders, end, outer))
        finally:
            self.now = before

    def write(self):
        whole = self.chain(self.proof.body, None, [], lambda st: "True")
        out = [(self.name, "CLAIM( %s ), up to and between its loops" % self.name, whole)] + self.owed
        if self.proof.generic:
            # a claim of every instance: each statement for every type T whose values compare, and
            # every value of its parameters, as the class template's own model is said
            T, vs = self.proof.generic
            T = lean(T)
            every = "∀ {%s : Type} [LE %s] [DecidableLE %s] [Inhabited %s]%s, " % (T, T, T, T, "".join(" (%s : %s)" % (lean(v), T) for v in vs))
            out = [(n, "%s, of every instance" % w, every + t) for n, w, t in out]
        return out


def the_one(tu, files, name, cxx, function):
    """Clang's name (USR) for the domain `name` of the set: the one definition of `cxx` (of a function,
    perhaps with its namespaces: Stats::imp::max) in the file it was read from; None where the claims
    file does not include that file (it cannot use it). A claim names it by what it is, never by its
    spelling (fresh review, 2026-12-16)."""
    if name not in files:
        raise claims_reader.Refused("%s: no file is said for it (--file %s=FILE)" % (name, name))
    here = os.path.realpath(files[name])
    want = cxx.split("::")
    kinds = (ci.CursorKind.FUNCTION_DECL, ci.CursorKind.FUNCTION_TEMPLATE) if function else \
        (ci.CursorKind.CLASS_DECL, ci.CursorKind.STRUCT_DECL, ci.CursorKind.CLASS_TEMPLATE)
    found = []
    def walk(c, spaces):
        for x in c.get_children():
            if x.kind == ci.CursorKind.NAMESPACE:
                walk(x, spaces + (x.spelling,))
            elif x.kind in kinds and x.is_definition() and x.spelling == want[-1] and x.location.file \
                    and os.path.realpath(x.location.file.name) == here and (len(want) == 1 or tuple(want[:-1]) == spaces):     # (every namespace: reader.named_as)
                found.append(x.get_usr())
    walk(tu.cursor, ())
    if not found:
        return None
    if len(found) != 1:
        raise claims_reader.Refused("%s: %d definitions of %s in %s, as the claims file includes it (one is wanted)"
                                    % (name, len(found), cxx, files[name]))
    return found[0]


def domain_spaces(spaces):
    """The namespaces that are a domain's, of those a class is named with: up to `imp`, which is inside it."""
    return tuple(spaces[:spaces.index("imp")]) if "imp" in spaces else tuple(spaces)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("source")
    ap.add_argument("--class", dest="klass", required=True)
    ap.add_argument("--named", help="the class's own name in the C++, if not the name it is proved under")
    ap.add_argument("-o", "--out", default="gen")
    ap.add_argument("-I", dest="include", action="append", default=[])
    ap.add_argument("-D", dest="define", action="append", default=[], help="a macro, as the compiler is given it (prove.sh: pre and post as nothing)")
    ap.add_argument("--std", default="c++17")
    ap.add_argument("--with", dest="also", action="append", default=[], metavar="NAME[:CXXNAME[:function]]",
                    help="a domain proved before this one, which the proof may use: a class it may make objects of, "
                         "or (`:function`) a function it may call; CXXNAME, its name in the C++ if not NAME; its model is OUT/NAMEModel.lean, its tree OUT/NAME.tree")
    ap.add_argument("--outside", action="append", default=[], metavar="NAME",
                    help="a NAME of --with that is of another domain than the class's (prove.sh): what the claims say of it is owed over its laws, never its model")
    ap.add_argument("--needed", action="append", default=[], metavar="FILE:NAME",
                    help="a constant a `needs` line of a member of the set names, and its header: the claims file may include "
                         "that header, and of it (where it is no file of the set) names those constants alone")
    ap.add_argument("--file", action="append", default=[], metavar="NAME=FILE",
                    help="the file a domain of the set (this one, or one of --with) was read from: the claims bind its "
                         "name to the one definition of it there, by Clang's name for it (its USR), never by its spelling")
    args = ap.parse_args()
    configure_libclang()
    # a C++ name spelled as a domain of the set would be read, unqualified, as that domain's namespace
    WORDS.update([args.klass] + [w.split(":")[0] for w in args.also])
    builtin = probe([os.environ.get("CC", "cc"), "-print-resource-dir"], "-resource-dir") \
        or probe([os.environ.get("CC", "cc"), "-print-file-name=include"], "-isystem")
    import subject      # (here, not above: it reads the class reader in, which a claims reader needs only for this)
    subject.OWN_LIST.add(os.path.realpath(args.source))     # (held to accepted.claims_file, by claims_reader.grammar)
    try:
        tu = subject.parse(ci.Index.create(), args.source, ["-x", "c++", "-std=" + args.std] + ["-D" + d for d in args.define] + ["-I" + d for d in args.include] + builtin,
                           options=ci.TranslationUnit.PARSE_DETAILED_PROCESSING_RECORD)     # (its macros and #includes: claims_reader.grammar;
        # every file of the program's it includes held as a class's file is, subject.parse)
    except subject.Unsupported as e:
        sys.exit("proofs: REFUSED: %s" % e)
    errors = [d for d in tu.diagnostics if d.severity >= ci.Diagnostic.Error]
    if errors:
        sys.exit("proofs: %s does not compile: %s" % (args.source, errors[0].spelling))
    def tree_of(name):
        # each domain of the set as prooc.py read it (gen/NAME.tree): which methods take fuel, which may
        # throw or end (their model gives a Prooc.Outcome), and what it sees through their laws
        path = os.path.join(args.out, "%s.tree" % name)
        if not os.path.exists(path):
            sys.exit("proofs: %s: no %s (prooc.py writes it, before the claims are read)" % (name, path))
        return treefile.read(open(path, encoding="utf-8").read())
    trees = {args.klass: tree_of(args.klass)}
    fuelled, thrown = {}, {}
    files = dict(f.split("=", 1) for f in args.file)
    classes, functions = {}, {}
    try:
        own = [(args.klass, args.named or args.klass, "function" if any(w.split(":")[0] == args.klass for w in args.also) else "class")]
        for w in args.also:
            parts = w.split(":")        # NAME[:CXXNAME[:KIND]], CXXNAME perhaps Stats::imp::max
            kind = parts[-1] if len(parts) > 1 and parts[-1] in ("class", "function") else ""
            name, cxx = parts[0], "::".join(p for p in (parts[1:-1] if kind else parts[1:]) if p) or parts[0]
            own.append((name, cxx, kind))
            if name != args.klass:
                trees[name] = tree_of(name)
        for name, k in trees.items():
            fuelled[name] = [m.name for m in k.public if m.fuel]
            # (and a constructor that may throw: an object made is owed to be given, as a call's result is: QUEUE 126)
            thrown[name] = [m.name for m in k.public if m.throws or m.ends] + [c.name for c in k.ctors if c.throws]
        needed = {}         # each header a `needs` line of a member of the set names: the names so needed (prove.sh)
        for n in args.needed:
            needed.setdefault(n.rsplit(":", 1)[0], set()).add(n.rsplit(":", 1)[1])
        claims_reader.grammar(tu, args.source, files.values(), needed,
                              domain=domain_spaces((args.named or args.klass).split("::")[:-1]))
        for name, cxx, kind in own:
            usr = the_one(tu, files, name, cxx, kind == "function")
            if usr is not None:
                (functions if kind == "function" else classes)[usr] = name
        claims_reader.no_specializations(tu, set(classes) | set(functions))
        read = claims_reader.read(tu, args.source, args.klass, classes, functions, needed)
    except claims_reader.Refused as e:
        sys.exit("proofs: REFUSED: %s" % e)
    unbound = [x.x for p in read for x in walk(p) if isinstance(x, Name) and not x.decl]
    if unbound:         # (each name is bound to the declaration C++ binds it to: docs/QUEUE.md item 62)
        sys.exit("proofs: %s: the reader left %s bound to no declaration (claims_reader's fault)" % (args.source, ", ".join(unbound)))
    laws, laws_self = list(trees[args.klass].seen_by_laws), trees[args.klass].laws_self
    # A claim that names a class or a function of another domain reasons of it as any user does: through its
    # laws alone (prover/README.md, *The unit is the domain*: the rule from outside, of a claim). One that
    # states no laws is refused here, saying why; its model is not in the directory Lean runs in.
    named = names_used(read)
    for u in args.outside:
        if u in named and u != args.klass and u not in laws:
            if not trees[u].laws_self:
                sys.exit("proofs: REFUSED: %s names %s, of another domain, which states no laws: a claim reasons of another domain "
                         "through its laws alone (put the two in one namespace if they are one domain)" % (args.source, u))
            laws.append(u)
    proofs = len(read)
    # (a domain whose ABI is lent another's values: its ABI and laws are over a state of that one too, cxxtypes.abi_names)
    over = {u: abi_names(trees[u]) for u in laws if u in trees and abi_names(trees[u])}
    for u, ds in over.items():
        for d in ds:
            if d not in laws:
                sys.exit("proofs: REFUSED: %s names %s, whose ABI is lent a value of %s, which the claims do not see through its laws" % (args.source, u, d))
    lent = abi_names(trees[args.klass])     # (of its own ABI: its laws speak of such a value by that domain's ABI, of a state of it)
    if laws_self:      # the same claims, of every state that has its operations (`S`): its laws
        with naming(laws=dict({u: "%s_S" % u for u in lent}, **{args.klass: "S"})):
            lawful = [o for p in read for o in Owed(p, args.klass, fuelled, thrown).write()]
    # a domain seen through its laws: named by its ABI, of the state U_S
    # (and each class named whose model is over its parts' states is named of them: a claim of every one, all<D>())
    seen = lent_first(list(trees[args.klass].seen_by_laws), over)
    with naming(laws={u: "%s_S" % u for u in laws}, seen={args.klass: seen}, over=over, parts=parts_naming(trees[args.klass], trees, seen)):
        owed = [o for p in read for o in Owed(p, args.klass, fuelled, thrown).write()]
        the_file(args, read, owed, laws, laws_self, lawful if laws_self else None, proofs, lent)


def names_used(read):
    """The names (as they are proved) of the classes and functions the claims read make, ask or call."""
    used = set()
    def walk(n):
        if isinstance(n, (Make, Do, Ask, AskInv, LeavesNothing)) and n.klass:
            used.add(n.klass)
        if isinstance(n, (CallFn, CallDo)):
            used.add(n.fn)
        for v in vars(n).values() if hasattr(n, "__dict__") else ():
            for x in (v if isinstance(v, list) else [v]):
                if hasattr(x, "__dict__"):
                    walk(x)
    for p in read:
        walk(p)
    return used


def the_file(args, read, owed, laws, laws_self, lawful, proofs, lent=()):
    """Writes gen/CClaimsOwed.lean and gen/CClaims.uses (and, of a class with laws, gen/CLaws.claims.part)."""
    # the domains the file uses beside its own, whose models (or laws, of another domain's) it imports, in the order given
    used = names_used(read)
    beside = [w.split(":")[0] for w in args.also if w.split(":")[0] in used and w.split(":")[0] != args.klass]
    if not owed:
        sys.exit("claims: %s has no CLAIM( name ) { ... }" % args.source)
    C = args.klass
    us = seen_by_laws(list(dict.fromkeys(laws + beside)))     # (what the class sees by laws, and what is beside it)
    L = ["import %sModel" % C] + ["import %s%s" % (u, "Laws" if u in us else "Model") for u in beside] + ["",
         "/-! GENERATED by prover/claims.py from %s. Do not edit." % os.path.basename(args.source),
         "WHAT MUST BE PROVEN for every HOLDS of that file to hold in every round of its loops, were it",
         "run: this file imports the model of %s%s, and nothing written by hand. A loop is one statement:" % (C, "".join(", and of %s" % u for u in beside)),
         "from any state the rounds before could leave (the class's invariant, and what the loop's last",
         "HOLDS say without naming its variable), every round's HOLDS hold, and it leaves such a state. -/", "",
         ]
    def says(o):        # (a loop that only holds other loops says nothing of its own)
        return re.split(", | → ", o[2])[-1] != "True" or "∃" in o[2]
    owed = [o for o in owed if says(o)]
    fields = []
    for name, what, text in owed:
        fields += ["  /-- %s. -/" % what, "  %s : %s" % (name, text)]
    L += owed_over_laws("%sClaims.Owed" % C, us, fields)
    if laws_self:
        # A claim that names another domain of the set (Jar's of {Jar, fits}) is a claim of the set,
        # not of D alone: it is proved (DClaimsProof) but is not one of D's laws, which say D's ABI alone.
        # A value its ABI is lent is of another domain, and a claim that speaks of it by that domain's ABI is one of D's laws.
        others = [w.split(":")[0] for w in args.also if w.split(":")[0] != args.klass and w.split(":")[0] not in lent]
        alone = lambda text: not any(re.search(r"(?<![\w.])%s\." % re.escape(u), text) for u in others)
        # (for laws.py, which writes them into DLaws.lean, each by its name: data, not Lean to be read back)
        part = [{"name": name, "what": what, "text": text} for name, what, text in [o for o in lawful if says(o) and alone(o[2])]]
        open(os.path.join(args.out, "%sLaws.claims.part" % C), "w").write(json.dumps(part, indent=1, ensure_ascii=False) + "\n")
    os.makedirs(args.out, exist_ok=True)
    open(os.path.join(args.out, "%sClaimsOwed.lean" % C), "w").write("\n".join(L) + "\n")
    # (each module of a domain beside C's own that the file imports, one a line: for prove.sh, which
    # holds the proof to not changing them and reads no Lean to know which they are)
    open(os.path.join(args.out, "%sClaims.uses" % C), "w").write("".join("%s%s\n" % (u, "Laws" if u in us else "Model") for u in beside))
    print("%sClaimsOwed.lean: %d statements from %d CLAIMs" % (C, len(owed), proofs))


if __name__ == "__main__":
    main()
