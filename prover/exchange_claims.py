#!/usr/bin/env python3
"""What is claimed of an exchange of two ends, read from a claims file (model/runs.h says what it
may say), into what must be proved of it: gen/A_BClaimsOwed.lean, a statement about the network's
runs (Network.Reach) of the two ends as the generator read them (gen/A_BExchange.lean, which
exchange.py writes). Every question asked of Clang, and every refusal, is here.

    python exchange_claims.py claims/A_B.claims.cpp --ends A B [--codec C] -I DIR ... -o gen

With --codec C (the ends are wire ends too, exchange.py), what is owed adds: Network.Codec.Is of
each end, and Network.Codec.Accepts of the two wire ends; with
Network.Codec.reach, every claim then holds of every run of the datagrams.

How each thing is read (and nothing else is: it is refused, saying where):

    for ( const Run<A, B>& w : runs<A, B>() ) { S }      ∀ w, Network.Reach a b w → S
    for ( const Strong::Term& t : w.LIST() ) { S }       ∀ t ∈ w.LIST, S   (seen, handed_a, ...)
    for ( const Strong::Term& t : w.known() ) { S }      ∀ t, Network.Knows w.seen t → S   (G12)
    for ( uintN_t i : all<uintN_t>() ) { S }             ∀ i : BitVec N, S
    A x;   A x = w.a();                                  x is A.new (which must be some), or w.a
    x.m( e... );   T v = x.m( e... );                    A.m x e... is some (x', v): x is x' after
    const Strong::Term v = e;                            v is e
    HOLDS( e )                                           e, which must be some, holds

and in an expression: Strong::Term's functions (trusted/term.h, as Network.Ops), ==, !=, <, <=, >,
>=, &&, ||, !, literals, the variables above, a const method of an end, w.a() and w.b(),
w.knows( t ) (Network.Knows w.seen t), w.sealed_once( k ) (Network.SealedOnce w.seen k),
has( w.LIST(), t ) (t ∈ w.LIST), and two ends of one class compared whole, `x == y`, when the
class's `operator==` is `= default` (every field the same: x = y; docs/QUEUE.md item 56, G5). And to every file's statement is added Network.Accepts of
the two ends (REQ8/PRO-2): an honest run in which an end accepts what it is handed. Each is a value that may be none (a method may commit a memory
error): HOLDS owes that it is some, and true. A method that changes an end made outside the loop it
is called in is refused: a loop here carries nothing from one round to the next.
"""
import argparse
import os
import re
import sys

import clang.cindex as ci
from clang.cindex import CursorKind as K, TypeKind as TK

from clang_edge import configure_libclang, operator_of, probe
import claims_reader   # noqa: E402
import statement
import treefile
from claims_reader import HOLDS_USR, REFERENCES, conversion, held, int_type, key, no_specializations, of_trusted, strip, trusted, width

TERM_OPS = {"pub": ["bv64"], "key": [], "pair": ["term", "term"], "first": ["term"], "second": ["term"],
            "is_pub": ["term"], "number": ["term"], "seal": ["term", "term", "term"],
            "opens": ["term", "term", "term"], "opened": ["term", "term", "term"]}
TERM_GIVES = {"is_pub": "bool", "number": "bv64", "opens": "bool"}
LISTS = ("seen", "handed_a", "handed_b", "given_a", "given_b")


class Refused(Exception):
    pass


def refuse(c, why):
    f = c.location.file
    raise Refused("%s:%d: %s" % (os.path.basename(f.name) if f else "?", c.location.line, why))


def in_file(c, name):
    d = c.referenced if c.referenced is not None else c
    f = d.location.file
    return f is not None and trusted(f.name, name)       # (by its bytes, not its name alone: claims_reader.trusted)


def same(a, b):
    return a is not None and b is not None and a == b


def lean(name):
    return "«%s»" % name


def of_end(text, tag):
    """A text of exchange.given, or of cxxtypes.laws_binders, said of ONE end's own states: every state `U_S` is
    `U_A` (the first end) or `U_B`, except where it is a definition's parameter named (`(U_S := U_A)`). The two
    ends are two programs, and nothing relates them but messages (the principal, 2026-12-31, from the codec's
    review, same-start): with one `Keg_S` over both, `Asker a; Teller t; HOLDS( a.level() == t.level() )` was
    PROVED, both made by the one `Keg.ABI.new`; no law of Keg says it, and of two kegs that each keep the laws
    it is false. So each end has a state, operations and laws of its own of every domain it sees through laws."""
    return re.sub(r"\b(\w+)_S\b(?! :=)", lambda m: "%s_%s" % (m.group(1), tag), text)


def end_of(x, name, args):
    """An end of the exchange x (exchange.py's `def name`), handed the states it is given, if any."""
    return "(%s.%s%s)" % (x, name, args) if args else "%s.%s" % (x, name)


class Claim:
    """One CLAIM, read and written at once: the statement, as Lean text."""

    def __init__(self, fn, ends, trees, named, usrs, given=None):
        # given: {end: (its model's type, what its definitions are handed by name)}, where it sees domains through
        # their laws (exchange.given: `(A U_S)`, ` (U_S := U_S)`); its name and nothing, where it sees none
        self.given = given or {e: (e, "") for e in ends}
        self.fn, self.ends, self.trees = fn, ends, trees     # ends: {C++ class name: lowercase end name}; trees: {that name: its cxx.Klass, read from gen/C.tree}
        # An end is the class it was read as, by what it is (Clang's name for its one definition, `usrs`:
        # {that name: the end}) and, in a type's spelling, by its whole C++ name (`named`: {Post::Sender: Sender}),
        # never by its last name alone: a class of that spelling in another namespace is not the end.
        self.named, self.usrs = named, usrs
        self.vars = {}      # a declaration's USR: (its Lean name, its type: term, bvN, run, or obj:C)
        self.fresh = 0
        self.runs = set()   # the USRs of the runs' variables
        self.used = set()   # the cursors read into the statement (claims_reader.key): the rest is held to NO_DROP

    def took(self, *cs, whole=False):
        """The cursors `cs` read into the statement (with all under each, if `whole`)."""
        for c in cs:
            if c is not None:
                self.used.update(key(x) for x in (c.walk_preorder() if whole else [c]))

    def took_call(self, e):
        """A call read: the call, and its callee as written (`f`, `x.m`, C++'s pointer made of `f`), the
        one child under it of what it calls; what it is called on and its arguments are read apart."""
        self.took(e)
        r = e.referenced
        for c in e.get_children():
            while c.kind == K.UNEXPOSED_EXPR and len(list(c.get_children())) == 1 and same(c.referenced, r):
                self.took(c)
                c = list(c.get_children())[0]
            if c.kind in (K.DECL_REF_EXPR, K.MEMBER_REF_EXPR) and same(c.referenced, r):
                self.took(c)

    def of(self, klass, name):
        """The model's function `name` of the end `klass`, handed the states it is given, if any."""
        return "%s.%s%s" % (klass, name, self.given[klass][1])

    def end(self, klass):
        """The end that the class at cursor `klass` is, or None."""
        return self.usrs.get(klass.get_usr()) if klass is not None else None

    def tmp(self):
        self.fresh += 1
        return "«·%d»" % self.fresh

    # types ----------------------------------------------------------------------------------------
    def type_of(self, t, c):
        s = t.get_canonical().spelling.replace("const ", "").rstrip(" &")
        if s == "Strong::Term":
            return "term"
        if s == "bool":
            return "bool"
        if s in self.named:
            return "obj:" + self.named[s]
        return "bv%d" % width(t, c)

    def lean_type(self, ty):
        return "Network.Term" if ty == "term" else "Bool" if ty == "bool" else "BitVec %s" % ty[2:]

    # expressions: each (Lean text, its type, whether the text is an Option) ------------------------
    # A value no method gave cannot fail, and is written as it is; one that may is an Option, bound.
    def bind(self, parts, make, gives_option=False):
        """Of `parts`, each (text, type, is an Option), the value `make( their values )` (an Option's
        text if `gives_option`): (its text, whether that is an Option)."""
        names, binds = [], []
        for text, _, opt in parts:
            if opt:
                v = self.tmp()
                binds.append((text, v))
                names.append(v)
            else:
                names.append(text)
        body = make(names)
        if not binds:
            return body, gives_option
        if not gives_option:
            body = "some (%s)" % body
        for text, v in reversed(binds):
            body = "(%s >>= fun %s => %s)" % (text, v, body)
        return body, True

    def prop(self, e):
        text, ty, opt = self.expr(e)
        if ty == "bool":
            return self.bind([(text, ty, opt)], lambda v: "%s = true" % v[0])
        if ty != "prop":
            refuse(e, "a HOLDS, `&&`, `||` or `!` of something that is not true or false")
        return text, opt

    def expr(self, e, want=None):
        e = strip(e)
        self.took(e)
        x = conversion(e)
        if x is not None:
            # a conversion is read only where it changes nothing a claim could tell (a bool made a bool),
            # or of a literal, as C++ converts it; else refused (docs/QUEUE.md item 69: a cast was read as
            # nothing, `static_cast<uint8_t>( x )` as x)
            dst = self.type_of(e.type, e)
            if dst == "bool" and x.type.get_canonical().kind == TK.BOOL:
                return self.expr(x, want)
            lit = strip(x)
            self.took(lit)
            if dst.startswith("bv") and lit.kind == K.INTEGER_LITERAL:
                n = int("".join(t.spelling for t in lit.get_tokens()).lower().rstrip("ul"), 0)
                return "(%d#%s)" % (n % (1 << int(dst[2:])), dst[2:]), dst, False
            if lit.kind != K.INTEGER_LITERAL or want is not None:
                # (a literal made a bool where a number is wanted, `x == (bool)5`, is 1, not 5: refused, as
                # is any conversion of a number: the review of item 69)
                refuse(e, "a conversion of `%s` to `%s`, in an exchange's claims (not yet: compare numbers of one type)"
                          % (x.type.spelling, e.type.spelling))
            e = lit     # (a literal made a bool, alone: refused below, its width unsaid)
        if e.kind == K.INTEGER_LITERAL:
            w = want or (self.type_of(e.type, e) if e.type.kind != TK.INT else None)
            if w is None or not w.startswith("bv"):
                refuse(e, "a literal whose width nothing beside it says")
            n = int("".join(t.spelling for t in e.get_tokens()).lower().rstrip("ul"), 0)
            return "(%d#%s)" % (n, w[2:]), w, False
        if e.kind == K.CXX_BOOL_LITERAL_EXPR:
            return ("True" if next(iter(e.get_tokens())).spelling == "true" else "False"), "prop", False
        if e.kind == K.DECL_REF_EXPR and e.referenced.get_usr() in self.vars:
            name, ty = self.vars[e.referenced.get_usr()]
            return name, ty, False
        if e.kind == K.UNARY_OPERATOR and next(iter(e.get_tokens())).spelling == "!":
            p = self.prop(list(e.get_children())[0])
            t, o = self.bind([(p[0], "prop", p[1])], lambda v: "¬ %s" % v[0])
            return t, "prop", o
        if e.kind == K.BINARY_OPERATOR:
            a, b = list(e.get_children())
            op = operator_of(e)
            if op in ("&&", "||"):
                pa, pb = self.prop(a), self.prop(b)
                t, o = self.bind([(pa[0], "prop", pa[1]), (pb[0], "prop", pb[1])],
                                 lambda v: "(%s %s %s)" % (v[0], "∧" if op == "&&" else "∨", v[1]))
                return t, "prop", o
            if op in ("==", "!=", "<", "<=", ">", ">="):
                return self.compare(e, op, a, b)
            refuse(e, "the operator `%s`" % op)
        if e.kind == K.CALL_EXPR:
            return self.call(e, want)
        refuse(e, "an expression this does not read (model/runs.h, exchange_claims.py's docstring)")

    def compare(self, e, op, a, b, whole=False):
        """`whole`: an end's operator== that is `= default` (G5): two ends compared whole, every field."""
        a, b = self.unwidened(a), self.unwidened(b)
        ta, tb = self.peek(a), self.peek(b)
        w = ta if ta and ta.startswith("bv") else tb if tb and tb.startswith("bv") else None
        for x in (a, b):
            if w and strip(x).kind == K.INTEGER_LITERAL and \
                    int("".join(t.spelling for t in strip(x).get_tokens()).lower().rstrip("ul"), 0) >> int(w[2:]):
                refuse(x, "a literal compared with a number of %s bits that does not hold it" % w[2:])
        xa, xb = self.expr(a, w), self.expr(b, w)
        ya = xa[1]
        if whole and ya == xb[1] and ya.startswith("obj:"):
            t, o = self.bind([xa, xb], lambda v: "(%s %s %s)" % (v[0], "=" if op == "==" else "≠", v[1]))
            return t, "prop", o
        if ya.startswith("obj:"):
            refuse(e, "an end compared whole by other than an `operator==` that is `= default`")
        if ya != xb[1] or not (ya in ("term", "bool") or ya.startswith("bv")):
            refuse(e, "a comparison of two things of different types, or of something not a term or a number")
        if ya in ("term", "bool") and op not in ("==", "!="):
            refuse(e, "`%s` of two terms" % op)
        lop = {"==": "=", "!=": "≠", "<": "<", "<=": "≤", ">": ">", ">=": "≥"}[op]
        t, o = self.bind([xa, xb], lambda v: "(%s %s %s)" % (v[0], lop, v[1]))
        return t, "prop", o

    @staticmethod
    def unwidened(e):
        """A side of a comparison without the conversions that change no value of it, which C++ makes to
        compare two numbers as one type: of an unsigned number or a bool to a type at least as wide (to an
        int, wider), and of a literal."""
        while True:
            e = strip(e)
            x = conversion(e)
            if x is None or e.type.get_canonical().kind == TK.BOOL:
                return e
            dst = int_type(e.type, e)
            if strip(x).kind == K.INTEGER_LITERAL:
                if int("".join(t.spelling for t in strip(x).get_tokens()).lower().rstrip("ul"), 0) >> (dst.width - dst.signed):
                    return e
            else:
                src = int_type(x.type, x)
                if src.signed or dst.width < src.width or (dst.signed and dst.width == src.width):
                    return e
            e = x

    def peek(self, e):
        e = strip(e)
        if e.kind == K.INTEGER_LITERAL:
            return None
        try:
            return self.type_of(e.type, e)
        except Exception:
            return None

    def operands(self, e):
        """The operands of a call, as written: of an operator method, both sides."""
        def callee(c):      # (the operator, through the decay of a function to its pointer: no value of the claim's)
            while c.kind in (K.UNEXPOSED_EXPR, K.PAREN_EXPR) and len(list(c.get_children())) == 1:
                c = list(c.get_children())[0]
            return c
        return [c for c in e.get_children()
                if not (callee(c).kind == K.DECL_REF_EXPR and callee(c).referenced is not None
                        and callee(c).referenced.kind in (K.CXX_METHOD, K.FUNCTION_DECL))]

    def on(self, e):
        """The object a method is called on, as an expression."""
        ch = list(e.get_children())
        if not ch or ch[0].kind != K.MEMBER_REF_EXPR or not list(ch[0].get_children()):
            refuse(e, "a method called on nothing this reads")
        return self.expr(list(ch[0].get_children())[0])

    def run_of(self, e):
        ch = list(e.get_children())
        o = strip(list(ch[0].get_children())[0]) if ch and ch[0].kind == K.MEMBER_REF_EXPR and list(ch[0].get_children()) else None
        if o is None or o.kind != K.DECL_REF_EXPR or o.referenced.get_usr() not in self.runs:
            refuse(e, "a run's method called on something other than a run's loop variable")
        self.took(o)
        return self.vars[o.referenced.get_usr()][0]

    def call(self, e, want):
        r = e.referenced
        if r is None:
            refuse(e, "a call of nothing this reads")
        self.took_call(e)
        if r.kind == K.FUNCTION_DECL and in_file(e, "term.h") and r.spelling in TERM_OPS:
            args = list(e.get_arguments())
            parts = [self.expr(a, t if t.startswith("bv") else None) for a, t in zip(args, TERM_OPS[r.spelling])]
            for p, t, a in zip(parts, TERM_OPS[r.spelling], args):
                if p[1] != t:
                    refuse(a, "Strong::%s given a %s where it takes a %s" % (r.spelling, p[1], t))
            name = "Network.Ops.%s" % ("«seal»" if r.spelling == "seal" else r.spelling)
            t, o = self.bind(parts, lambda v: "(%s%s)" % (name, "".join(" " + x for x in v)) if v else name)
            return t, TERM_GIVES.get(r.spelling, "term"), o
        if r.kind == K.FUNCTION_DECL and in_file(e, "runs.h") and r.spelling == "has":
            lst, t = list(e.get_arguments())
            lst = strip(lst)
            self.took(lst)
            if lst.kind != K.CALL_EXPR or lst.referenced is None or lst.referenced.spelling not in LISTS or not in_file(lst, "runs.h"):
                refuse(e, "has( list, t ) of a list that is not a run's (%s)" % ", ".join(LISTS))
            self.took_call(lst)
            w = self.run_of(lst)
            x = self.expr(t)
            if x[1] != "term":
                refuse(t, "has( list, t ) of a t that is not a term")
            tx, o = self.bind([x], lambda v: "(%s ∈ %s.%s)" % (v[0], w, lst.referenced.spelling))
            return tx, "prop", o
        if r.kind == K.CXX_METHOD and r.spelling in ("operator==", "operator!="):
            a, b = self.operands(e)
            return self.compare(e, "==" if r.spelling == "operator==" else "!=", a, b,
                                whole=self.end(r.semantic_parent) is not None and r.is_default_method())
        if r.kind == K.CXX_METHOD and in_file(e, "runs.h"):
            w = self.run_of(e)
            if r.spelling in ("a", "b"):
                return "%s.%s" % (w, r.spelling), "obj:" + self.end_class(e, r.spelling), False
            if r.spelling in ("knows", "sealed_once"):
                x = self.expr(list(e.get_arguments())[0])
                if x[1] != "term":
                    refuse(e, "w.%s( t ) of a t that is not a term" % r.spelling)
                p = "Network.Knows" if r.spelling == "knows" else "Network.SealedOnce"
                tx, o = self.bind([x], lambda v: "(%s %s.seen %s)" % (p, w, v[0]))
                return tx, "prop", o
            refuse(e, "w.%s() here: a run's list is read only in a loop over it, or in has( list, t )" % r.spelling)
        if r.kind == K.CXX_METHOD and self.end(r.semantic_parent) is not None:
            if not r.is_const_method():
                refuse(e, "in an expression, a method that is not const: call it as a statement of its own")
            o = self.on(e)
            klass = self.end(r.semantic_parent)
            if o[1] != "obj:" + klass:
                refuse(e, "a method of %s called on something else" % klass)
            self.no_fuel(e, klass, r.spelling)
            args = self.args(e, r)
            gives = self.type_of(r.result_type, e)
            tx, opt = self.bind([o] + args, lambda v: "((%s%s).map (·.2))" % (
                self.of(klass, lean(r.spelling)), "".join(" " + x for x in v)), gives_option=True)
            return tx, gives, opt
        refuse(e, "a call this does not read: of `%s`" % r.spelling)

    def end_class(self, e, which):
        k = list(self.ends)[0 if which == "a" else 1]
        return k

    def args(self, e, m):
        out = []
        for a, p in zip(e.get_arguments(), m.get_arguments()):
            ty = self.type_of(p.type, a)
            x = self.expr(a, ty if ty.startswith("bv") else None)
            if x[1] != ty:
                refuse(a, "a %s handed where %s takes a %s" % (x[1], m.spelling, ty))
            out.append(x)
        return out

    def no_fuel(self, e, klass, m):
        """Refused: a method of an end whose model is given `fuel` (it has a loop, calls itself, or calls a
        method that does), as the end's tree says (gen/C.tree)."""
        if any(x.name == m and (x.fuel or x.rec) for x in self.trees[klass].methods):
            refuse(e, "%s.%s has a loop: an end's method called in a claim may not, here" % (klass, m))

    # statements -----------------------------------------------------------------------------------
    def stmts(self, cursors, outer):
        """The statements, as one Prop's text. `outer`: the USRs of the objects made outside the
        loop these are in, which nothing here may change."""
        if not cursors:
            return "True"
        c, rest = strip(cursors[0]), cursors[1:]
        if c.kind == K.CALL_EXPR and c.referenced is not None and c.referenced.get_usr() == HOLDS_USR \
                and of_trusted(c.referenced, "HOLDS", "forall.h"):
            self.took_call(c)
            t, opt = self.prop(list(c.get_arguments())[0])
            p = "Network.Holds %s" % t if opt else t
            after = self.stmts(rest, outer)
            return p if after == "True" else "%s ∧\n  %s" % (p, after)
        if c.kind == K.CXX_FOR_RANGE_STMT:
            loop = self.loop(c, outer)
            after = self.stmts(rest, outer)
            return loop if after == "True" else "(%s) ∧\n  %s" % (loop, after)
        if c.kind == K.DECL_STMT:
            v = [x for x in c.get_children() if x.kind == K.VAR_DECL]
            if len(v) != 1:
                refuse(c, "a declaration of other than one variable")
            v = v[0]
            # (the Fable review of 2cf947c, finding 1: `Receiver& q = r;` was read as a copy; finding 2,
            # `static Sender s;`, is claims_reader.held's)
            if v.type.get_canonical().kind in REFERENCES:
                refuse(c, "a reference (`%s`): a claim's variable is a value of its own, and a reference is "
                          "another name for one" % v.type.spelling)
            self.took(c, v)
            ty = self.type_of(v.type, v)
            init = [x for x in v.get_children() if x.kind not in (K.TYPE_REF, K.NAMESPACE_REF, K.TEMPLATE_REF)]
            name = lean(v.spelling)
            if ty.startswith("obj:"):
                klass = ty[4:]
                made = strip(init[0]) if init else None
                if made is not None and made.kind == K.CALL_EXPR and made.referenced is not None and made.referenced.kind == K.CONSTRUCTOR:
                    if list(made.get_arguments()):
                        refuse(c, "an end made with arguments")
                    self.took(made)
                    self.vars[v.get_usr()] = (name, ty)
                    new = self.of(klass, "new")
                    return "Network.After %s fun %s =>\n  %s" % ("(%s)" % new if " " in new else new, name, self.stmts(rest, outer))
                x = self.expr(init[0]) if init else (None, None, True)
                if x[1] != ty or x[2]:
                    refuse(c, "an end that is not made (`%s x;`) nor a run's (`%s x = w.a();`)" % (klass, klass))
                self.vars[v.get_usr()] = (name, ty)
                return "let %s := %s;\n  %s" % (name, x[0], self.stmts(rest, outer))
            if not init:
                refuse(c, "a variable with no first value")
            call = strip(init[0])
            if call.kind == K.CALL_EXPR and call.referenced is not None and call.referenced.kind == K.CXX_METHOD \
                    and self.end(call.referenced.semantic_parent) is not None and not call.referenced.is_const_method():
                text, obj = self.changes(call, outer, name)
                self.vars[v.get_usr()] = (name, self.type_of(call.referenced.result_type, call))
                return "Network.After %s fun (%s, %s) =>\n  %s" % (text, obj, name, self.stmts(rest, outer))
            x = self.expr(init[0], ty if ty.startswith("bv") else None)
            if x[1] != ty:
                refuse(c, "a %s given a %s" % (ty, x[1]))
            self.vars[v.get_usr()] = (name, ty)
            if not x[2]:
                return "let %s := %s;\n  %s" % (name, x[0], self.stmts(rest, outer))
            return "Network.After %s fun %s =>\n  %s" % (x[0], name, self.stmts(rest, outer))
        if c.kind == K.CALL_EXPR and c.referenced is not None and c.referenced.kind == K.CXX_METHOD \
                and self.end(c.referenced.semantic_parent) is not None:
            text, obj = self.changes(c, outer, None)
            return "Network.After %s fun (%s, _) =>\n  %s" % (text, obj, self.stmts(rest, outer))
        refuse(c, "a statement this does not read (a loop, an end made, a method called, a term named, HOLDS)")

    def changes(self, c, outer, gives):
        """A method called as a statement: the model's call, as an Option's text, and the object's name."""
        r = c.referenced
        klass = self.end(r.semantic_parent)
        ch = list(c.get_children())
        o = strip(list(ch[0].get_children())[0]) if ch and ch[0].kind == K.MEMBER_REF_EXPR and list(ch[0].get_children()) else None
        if o is None or o.kind != K.DECL_REF_EXPR or o.referenced.get_usr() not in self.vars:
            refuse(c, "a method called on something other than an end made here")
        if o.referenced.get_usr() in outer:
            refuse(c, "a method that changes an end made outside the loop it is called in")
        self.took_call(c)
        self.took(o)
        self.no_fuel(c, klass, r.spelling)
        name = self.vars[o.referenced.get_usr()][0]
        args = self.args(c, r)
        text, _ = self.bind([(name, "obj", False)] + args, lambda v: "(%s%s)" % (
            self.of(klass, lean(r.spelling)), "".join(" " + x for x in v)), gives_option=True)
        return text, name

    def loop(self, s, outer):
        # (by name: a range-for's init-statement has no cursor, and is refused by its words: statement.py, QUEUE 125)
        var, over, body = statement.in_order(s, refuse, "variable", "range", "body")
        if body.kind != K.COMPOUND_STMT:
            refuse(s, "a loop that is not `for ( T x : ... ) { ... }`")
        var, body, over = [var], [body], [strip(over)]
        self.took(s, var[0], body[0], over[0], *claims_reader.ProofReader.each(var[0]))
        var, body, over = var[0], list(body[0].get_children()), over[0]
        inside = outer | {u for u, (_, t) in self.vars.items() if t.startswith("obj:")}
        name = lean(var.spelling)
        t = var.type.get_canonical().spelling
        if over.kind == K.CALL_EXPR and over.referenced is not None and over.referenced.kind == K.CONSTRUCTOR \
                and in_file(over, "runs.h") and over.type.get_canonical().spelling.startswith("runs<"):
            ends = re.match(r"runs<([\w:]+), ([\w:]+)>$", over.type.get_canonical().spelling)
            if ends is None or [self.named.get(g) for g in ends.groups()] != list(self.ends):
                refuse(s, "runs of other ends than the file's own (%s)" % ", ".join(self.ends))
            if list(over.get_arguments()):
                refuse(s, "runs<A, B>( ... ) of arguments")
            self.took(over, whole=True)
            self.vars[var.get_usr()] = (name, "run")
            self.runs.add(var.get_usr())
            a, b = self.ends.items()
            ns = "%s_%s" % (a[0], b[0])
            return "∀ %s : Network.World %s %s, Network.Reach %s %s %s →\n  %s" % (
                name, self.given[a[0]][0], self.given[b[0]][0], end_of(ns, a[1], self.given[a[0]][1]), end_of(ns, b[1], self.given[b[0]][1]),
                name, self.stmts(body, inside))
        if over.kind == K.CALL_EXPR and over.referenced is not None and over.referenced.spelling == "known" and in_file(over, "runs.h"):
            # every term the network can make of what it has seen (docs/QUEUE.md item 56, G12)
            if self.type_of(var.type, var) != "term":
                refuse(s, "a loop over w.known() whose variable is not a Strong::Term")
            self.took_call(over)
            w = self.run_of(over)
            self.vars[var.get_usr()] = (name, "term")
            return "∀ %s : Network.Term, Network.Knows %s.seen %s →\n  %s" % (name, w, name, self.stmts(body, inside))
        if over.kind == K.CALL_EXPR and over.referenced is not None and over.referenced.spelling in LISTS and in_file(over, "runs.h"):
            if self.type_of(var.type, var) != "term":
                refuse(s, "a loop over a run's list whose variable is not a Strong::Term")
            self.took_call(over)
            w = self.run_of(over)
            self.vars[var.get_usr()] = (name, "term")
            return "∀ %s ∈ %s.%s,\n  %s" % (name, w, over.referenced.spelling, self.stmts(body, inside))
        ctor = None

        def find(c):
            nonlocal ctor
            if c.kind == K.CALL_EXPR and c.referenced is not None and c.referenced.kind == K.CONSTRUCTOR and ctor is None:
                ctor = c
            for ch in c.get_children():
                find(ch)
        find(over)
        if ctor is not None and claims_reader.made_by(over) != ctor:
            refuse(s, "a loop whose range is not one all<T>(), written as itself (the review of docs/QUEUE.md item 69)")
        if ctor is not None and of_trusted(ctor.type.get_canonical().get_declaration(), "all", "forall.h") and not list(ctor.get_arguments()):
            ty = self.type_of(var.type, var)
            if not ty.startswith("bv"):
                refuse(s, "a loop over all<T>() of other than an unsigned number, in an exchange's claims (not yet: a bool)")
            self.took(over, whole=True)     # (made_by: the range is this one call of no argument, as itself)
            self.vars[var.get_usr()] = (name, ty)
            return "∀ %s : BitVec %s,\n  %s" % (name, ty[2:], self.stmts(body, inside))
        refuse(s, "a loop over something other than runs<A, B>(), a run's list, or all<T>()")

    def read(self):
        body = [c for c in self.fn.get_children() if c.kind == K.COMPOUND_STMT]
        if len(body) != 1:
            refuse(self.fn, "a CLAIM with no body")
        text = self.stmts(list(body[0].get_children()), set())
        self.took(body[0])
        held(body[0], self.used, "CLAIM( %s )" % self.fn.spelling[len("claim_"):], "owed", refuse)
        return text


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("source")
    ap.add_argument("--ends", nargs=2, required=True, metavar=("A", "B"))
    ap.add_argument("-o", "--out", default="gen")
    ap.add_argument("-I", dest="include", action="append", default=[])
    ap.add_argument("--std", default="c++20")       # (an end compared whole, `operator==` `= default`, is C++20)
    ap.add_argument("--codec", help="the ends are also wire ends, reading datagrams through this class (exchange.py)")
    ap.add_argument("--frames", action="store_true", help="the ends are ends over Strong::Frames (exchange.py --frames)")
    ap.add_argument("--file", action="append", default=[], metavar="END=FILE",
                    help="the file an end was read from: the one class of its spelling in what the claims file compiles")
    ap.add_argument("--named", action="append", default=[], metavar="END=CXXNAME",
                    help="an end's C++ name with its namespaces (Post::Sender), where it has any: else its name, at file scope")
    args = ap.parse_args()
    a, b = args.ends
    if a == b:
        sys.exit("exchange claims: REFUSED: an exchange of a class with itself")
    configure_libclang()
    builtin = probe([os.environ.get("CC", "cc"), "-print-resource-dir"], "-resource-dir") \
        or probe([os.environ.get("CC", "cc"), "-print-file-name=include"], "-isystem")
    import subject      # (here, not above: it reads the class reader in, which a claims reader needs only for this)
    subject.OWN_LIST.add(os.path.realpath(args.source))     # (held to accepted.claims_file, by claims_reader.grammar)
    try:
        tu = subject.parse(ci.Index.create(), args.source, ["-x", "c++", "-std=" + args.std] + ["-I" + d for d in args.include] + builtin,
                           options=ci.TranslationUnit.PARSE_DETAILED_PROCESSING_RECORD)     # (its macros and #includes: claims_reader.grammar;
        # every file of the program's it includes held as a class's file is, subject.parse)
    except subject.Unsupported as e:
        sys.exit("exchange claims: REFUSED: %s" % e)
    errors = [d for d in tu.diagnostics if d.severity >= ci.Diagnostic.Error]
    if errors:
        sys.exit("exchange claims: %s does not compile: %s" % (args.source, errors[0].spelling))
    files = dict(f.split("=", 1) for f in args.file)
    try:
        # (the ends' domain, whose own inside its claims may name: claims_reader.grammar)
        spaces = ([n.split("=", 1)[1] for n in args.named] or [""])[0].split("::")[:-1]
        claims_reader.grammar(tu, args.source, files.values(),
                              domain=tuple(spaces[:spaces.index("imp")] if "imp" in spaces else spaces))
    except claims_reader.Refused as e:
        sys.exit("exchange claims: REFUSED: %s" % e)
    # What is read below takes a class to be an end by its spelling (`runs<A, B>`, of classes at file
    # scope; a method's class): so the class of that spelling at file scope must be the end as it was
    # read, defined in the file it was read from (a class of the claims file's own is the grammar's)
    cxxname = dict(n.split("=", 1) for n in args.named)
    usrs = {}

    def defined(scope, want):
        """Each definition of the class named `want` (its namespaces, then its name), from `scope`."""
        if len(want) == 1:
            return [c for c in scope.get_children() if c.kind in (K.CLASS_DECL, K.STRUCT_DECL, K.CLASS_TEMPLATE)
                    and c.spelling == want[0] and c.is_definition()]
        return [d for c in scope.get_children() if c.kind == K.NAMESPACE and c.spelling == want[0] for d in defined(c, want[1:])]
    for e in (a, b):
        if cxxname.get(e, e).split("::")[-1] != e:
            sys.exit("exchange claims: REFUSED: the end %s is named %s (--named): an end's name is the last of its C++ name" % (e, cxxname[e]))
        defs = defined(tu.cursor, cxxname.get(e, e).split("::"))
        if len(defs) == 1:
            usrs[defs[0].get_usr()] = e
        if e not in files or len(defs) != 1 or not defs[0].location.file \
                or os.path.realpath(defs[0].location.file.name) != os.path.realpath(files[e]):
            sys.exit("exchange claims: REFUSED: the class %s that %s compiles is not the end as it was read (%s)"
                     % (e, args.source, files.get(e, "no --file %s=FILE said" % e)))
    ends = {a: a[0].lower() + a[1:], b: b[0].lower() + b[1:]}
    trees = {k: treefile.read(open(os.path.join(args.out, "%s.tree" % k), encoding="utf-8").read()) for k in ends}
    # An end that sees domains through their laws (REQ19/DOM-5): its model is of a state of each it has as a part, and
    # its definitions are given a state of each; what is claimed is then owed of every state of each that keeps its laws
    import exchange
    from cxxtypes import naming, owed_over_laws, tree_naming
    tag = {a: "A", b: "B"}
    given = {e: tuple(of_end(x, tag[e]) for x in exchange.given(trees[e])[::2]) for e in ends}
    us = list(dict.fromkeys(u for e in ends for u in trees[e].seen_by_laws))
    if us and args.frames:
        sys.exit("exchange claims: REFUSED: an end over Strong::Frames that sees %s through its laws (not yet)" % ", ".join(us))
    namings = [tree_naming(trees[e], by_laws=True) for e in ends]
    here = os.path.realpath(args.source)
    claims = []
    try:
        no_specializations(tu, set())
        for c in tu.cursor.get_children():
            if (c.kind == K.FUNCTION_DECL and c.is_definition() and c.spelling.startswith("claim_")
                    and c.location.file and os.path.realpath(c.location.file.name) == here):
                claims.append((c.spelling[len("claim_"):], c.location.line, Claim(c, ends, trees, {cxxname.get(e, e): e for e in ends}, usrs, given).read()))
    except (Refused, claims_reader.Refused) as e:
        sys.exit("exchange claims: REFUSED: %s" % e)
    if not claims:
        sys.exit("exchange claims: %s has no CLAIM( name ) { ... }" % args.source)
    X = "%s_%s" % (a, b)
    L = ["import %sExchange" % X, "",
         "/-! GENERATED by prover/exchange_claims.py from %s. Do not edit." % os.path.basename(args.source),
         "WHAT MUST BE PROVEN for every HOLDS of that file to hold, in every run the network can make of",
         "%s and %s as the generator read them (%sExchange.lean): this file imports those ends and" % (a, b, X),
         "Network.lean, and nothing written by hand. A value is an Option, `none` where the C++ would",
         "commit a memory error; Network.After and Network.Holds owe that it is not. -/", "",
         "set_option linter.unusedVariables false", ""]
    ea, eb = end_of(X, ends[a], given[a][1]), end_of(X, ends[b], given[b][1])
    head, L = L, []
    L += ["  /-- And with them (REQ8/PRO-2): an honest run reaches a step where an end accepts what it is",
          "  handed. Of ends that never do, every claim holds and says nothing; this refuses them. -/",
          "  «an honest run accepts» : Network.Accepts %s %s" % (ea, eb)]
    if args.codec:
        wa, wb = end_of(X, "wire" + a, given[a][1]), end_of(X, "wire" + b, given[b][1])
        L += ["  /-- And of the datagrams (Network.Codec.reach): each end, handed a datagram, does what it does",
              "  handed its term, and the datagrams it writes are, read through the codec (%s), what it sends; so" % args.codec,
              "  every claim below, of every run of the terms, holds of every run of the datagrams; -/",
              "  «%s reads datagrams through the codec» : Network.Codec.Is %s.codec %s %s" % (a, X, ea, wa),
              "  «%s reads datagrams through the codec» : Network.Codec.Is %s.codec %s %s" % (b, X, eb, wb),
              "  /-- and an honest run of the datagrams reaches a step where an end accepts one (REQ8/PRO-2). -/",
              "  «an honest run of datagrams accepts» : Network.Codec.Accepts %s.codec %s %s" % (X, wa, wb)]
    if args.frames:
        L += ["  /-- And of the bytes (Network.Frames.framed_reach, proved once): every world a run of the two ends'",
              "  frames reaches, over any wrapper that keeps the laws, a run of their terms reaches; so every claim",
              "  below holds of every run of their bytes, under the one K4 (Network.Frames.Reach). -/",
              "  «every run of the frames is a run of the terms» : ∀ (F : Network.Frames.Spec), Network.Frames.Laws F →",
              "    ∀ w, Network.Frames.Reach F (%s.bytes%s F) (%s.bytes%s F) w → Network.Reach %s.%s %s.%s w" % (X, a, X, b, X, ends[a], X, ends[b])]
    for name, line, text in claims:
        L += ["  /-- CLAIM( %s ), line %d. -/" % (name, line), "  %s :" % lean(name)]
        L += ["    " + x for x in text.split("\n")]
    if not us:
        L = head + owed_over_laws("%sClaims.Owed" % X, us, L)
    else:       # of every state of each domain each end sees through laws, each end its own (of_end)
        from cxxtypes import laws_binders
        binders = []
        for e, n in zip(ends, namings):
            with naming(over=n["over"], templates=n["templates"]):
                binders += [of_end(laws_binders(trees[e].seen_by_laws), tag[e])] if trees[e].seen_by_laws else []
        binders = " ".join(binders)
        L = (head + ["structure %sClaims.Owed.Given %s : Prop where" % (X, binders)] + L +
             ["", "/-- Owed of every implementation of %s that keeps its laws, each end with its own: what a user may know of it. -/" % ", ".join(us),
              "def %sClaims.Owed : Prop := ∀ %s, %sClaims.Owed.Given %s" % (X, binders, X, " ".join(re.findall(r"\((\w+) : ", binders)))])
    os.makedirs(args.out, exist_ok=True)
    with open(os.path.join(args.out, "%sClaimsOwed.lean" % X), "w", encoding="utf-8") as f:
        f.write("\n".join(L) + "\n")
    print("%sClaimsOwed.lean: %d claims" % (X, len(claims)))


if __name__ == "__main__":
    main()
