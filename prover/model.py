"""The model: the tree of cxx.py in, the Lean model of the class out (CModel.lean). It asks nothing
of Clang and refuses nothing: what it is given was read, and checked, by reader.py.
"""

import re

from cxx import (Byte, Call, Getter, Cmp, Compl, Conv, Count, Div, Elem, Lit, LNot, Logic, Name, NonZero,  # noqa: F401
                 OtherCall, Made, FieldDo, FnDo, LocalDo, Paren, Bin, SignedBin, Shift, Size, TermOp, Truth, Value,
                 Block, Break, CallStmt, Compound, Continue, Decl, ForLoop, Ite, Fill, Memcpy, Memset, ObjDecl, OutCall, OutDo, Ret, walk,
                 Seq, Set, Skip, Sorted, Step, Sub, Bswap, Gives, Throw, End, ViewDecl, WhileLoop, WinSet, WinPut, WinSwap, walk,
                 Every, MakeShared, TextAt, TextClear, TextElem, TextFrom, TextPush, TextSize, Virtual)
from cxxtypes import CipherT, ClassT, ClosedT, GenT, TermT, TextT, binders, convert, dom_op, lean_name, part_states, result_type, seen_by_laws, laws_var


def changed_in(nodes, but=()):
    """What statements assign: (whether the object, the names of locals and parameters). Whether the object is
    changed is what the model writes `me := ...` by: exchange.py holds an end's other methods to it (QUEUE 103),
    a call of one of the methods named in `but` (an end's steps) not counted as a change."""
    me, names = False, set()
    for top in nodes:
        if top is None:
            continue
        for x in walk(top):
            if isinstance(x, LocalDo):
                names.add(x.x)
            elif isinstance(x, FnDo):
                names.update(x.lent)
            elif isinstance(x, (WinSet, WinPut, WinSwap)):
                names.add(x.view)
            elif isinstance(x, (Set, Compound, Step)):
                if isinstance(x.target, Name) and x.target.what != "field":
                    names.add(x.target.x)
                else:
                    me = True
            if isinstance(x, Call):     # what it is lent for writing is written back (own_call: each a name, or a sub())
                names.update(a.view if isinstance(a, Sub) else a.x for (n, _), a in zip(x.method.params, x.args) if n in x.method.lent)
            if isinstance(x, (Memset, Memcpy, Fill, FieldDo, TextPush, TextClear, TextFrom)) or \
                    (isinstance(x, Call) and not x.method.const and x.method.name not in but) or \
                    (isinstance(x, OutCall) and x.contract["writes"]):
                me = True
    return me, names


class Writer:
    """A method's statements, the constructor's, or the invariant, as Lean text: the lines of a
    `do` block in Option."""

    def __init__(self, klass, in_ctor=False, method=None, plain=False):
        self.k = klass
        self.in_ctor = in_ctor
        self.plain = plain          # the invariant: a condition on the fields, which cannot fail
        self.guards = None          # in the invariant, writing a comparison that counts: its counts' ranges
        self.m = method
        self.scope = [(n, t.lean()) for n, t in method.params] if method else []   # locals a loop carries
        self.loops = []             # the loops we are inside: (tuple text, increment or None)
        self.defs = []              # the loops' and blocks' own functions, innermost first
        self.count = 0
        self.blocks = 0
        self.in_block = 0

    # ---- expressions

    def call(self, e):
        """The Lean text of a call of a method of this class: of itself, `recur`, what its step is
        handed to call (emit_model)."""
        m = e.method
        if m is self.m and m.rec:
            return "recur me%s" % "".join(" " + self.expr(a) for a in e.args)
        return "%s.%s%s%s me%s" % (self.k.name, lean_name(m.name), self.k.ga, " ‹FUEL›" if m.fuel else "",
                                   "".join(" " + self.expr(a) for a in e.args))

    def truth(self, c):
        """A condition as a value: a bool, 1 or 0."""
        text, pure = self.cond(c)
        return "(if %s then 1#8 else 0#8)" % (text if pure else "(← %s)" % text)

    def expr(self, e):
        """Lean text of an integer expression, a BitVec of its width."""
        if isinstance(e, Lit):
            return "%d#%d" % (e.value, e.width)
        if isinstance(e, Truth):
            return "1#8" if e.value else "0#8"
        if isinstance(e, Name):
            return "me.%s" % lean_name(e.x) if e.what == "field" else lean_name(e.x)
        if isinstance(e, Getter):       # its value; or, writing the laws (`said_by`), what the getter gives
            if getattr(self, "said_by", None) is not None:
                return self.said_by(e.method)
            return "(%s)" % self.expr(e.value)
        if isinstance(e, Paren):
            return "(%s)" % self.expr(e.e)
        if isinstance(e, Conv):
            return convert(self.expr(e.e), e.src, e.dst)
        if isinstance(e, Size):
            return "(Prooc.Bytes.size %s)" % lean_name(e.view)
        if isinstance(e, Byte):
            if e.whole:         # of a fixed window, below its length: there by its type
                return "(Prooc.Bytes.byte %s %d)" % (lean_name(e.view), e.lit)
            if e.lit is not None:
                return "(← Prooc.Bytes.read %s %d)" % (lean_name(e.view), e.lit)
            return "(← Prooc.Bytes.read %s (%s).toNat)" % (lean_name(e.view), self.expr(e.index))
        if isinstance(e, Elem):
            if self.plain:
                return "me.%s[%d]" % (lean_name(e.field), e.lit)
            return "(← Prooc.get me.%s %s)" % (lean_name(e.field), self.index(e))
        if isinstance(e, Count) and self.guards is not None:     # plain: its range, a condition beside it
            n = next(f.count for f in self.k.fields if f.name == e.field)
            lo, hi = self.nat(e.lo), self.nat(e.hi)
            if not (isinstance(e.lo, Lit) and isinstance(e.hi, Lit) and e.lo.value <= e.hi.value):
                self.guards.append("%s ≤ %s" % (lo, hi))
            if not (isinstance(e.hi, Lit) and e.hi.value <= n):
                self.guards.append("%s ≤ %d" % (hi, n))
            return "(BitVec.ofNat %d (Prooc.counted me.%s %s %s %s))" % (e.width, lean_name(e.field), lo, hi, self.expr(e.value))
        if isinstance(e, Count):    # none unless the range is within the array
            return "(← Prooc.count me.%s %s %s %s)" % (lean_name(e.field), self.nat(e.lo), self.nat(e.hi), self.expr(e.value))
        if isinstance(e, OtherCall):
            m = e.method
            return "((← %s%s%s %s%s)).2" % (dom_op(e.klass.k.name, lean_name(m.name)), e.klass.ga, " ‹FUEL›" if m.fuel else "",
                                              dom_op(e.klass.k.name, "raw") if e.fn else ("me." if e.field else "") + lean_name(e.obj),
                                              "".join(" " + self.expr(a) for a in e.args))
        if isinstance(e, Bswap):
            return "(Prooc.bswap %s)" % self.expr(e.e)
        if isinstance(e, Sub):      # part of a view, or of an array, handed on: none unless it is within
            at = "(%s).toNat" % self.expr(e.j) if e.j is not None else "0"
            if e.field is not None:
                return "(← Prooc.Bytes.ofArray me.%s %s (%s).toNat)" % (lean_name(e.field), at, self.expr(e.n))
            return "(← Prooc.Bytes.sub %s %s (%s).toNat)" % (lean_name(e.view), at, self.expr(e.n))
        if isinstance(e, Made):
            return "(← %s%s%s)" % (dom_op(e.klass.k.name, e.ctor.name), e.klass.ga, "".join(" " + self.expr(a) for a in e.args))
        if isinstance(e, Call):
            return "((← %s)).2" % self.call(e)
        if isinstance(e, Value):
            return self.truth(e.c)
        if isinstance(e, Div):
            if e.known:
                return "(%s %s %s)" % (self.expr(e.a), e.op, self.expr(e.b))
            return "(← Prooc.%s %s %s)" % ("div" if e.op == "/" else "mod", self.expr(e.a), self.expr(e.b))
        if isinstance(e, Shift):
            if e.amount is not None:
                return "(%s %s %d)" % (self.expr(e.a), "<<<" if e.op == "<<" else ">>>", e.amount)
            return "(← Prooc.%s %s (%s).toNat)" % ("shl" if e.op == "<<" else "shr", self.expr(e.a), self.expr(e.b))
        if isinstance(e, Bin):
            return "(%s %s %s)" % (self.expr(e.a), {"&": "&&&", "|": "|||", "^": "^^^"}.get(e.op, e.op), self.expr(e.b))
        if isinstance(e, SignedBin):
            return "(← Prooc.%s %s %s)" % ("sadd" if e.op == "+" else "ssub", self.expr(e.a), self.expr(e.b))
        if isinstance(e, OutCall):
            return "«'outside»"        # its answer, taken before the statement it stands in (hoist)
        if isinstance(e, Compl):
            return "(~~~%s)" % self.expr(e.e)
        if isinstance(e, TermOp):
            return self.term_op(e)
        if isinstance(e, TextSize):         # how many elements: a size_t
            return "(BitVec.ofNat 64 me.%s.length)" % lean_name(e.field)
        if isinstance(e, TextAt):           # none past its end
            return "(← me.%s[(%s).toNat]?)" % (lean_name(e.field), self.expr(e.index))
        if isinstance(e, TextElem):         # the element, in the invariant's loop over every one
            return "x"
        if isinstance(e, Virtual):          # the subclass's own method, of the one it is
            return "(← %s.%s %s%s)" % (e.closed, lean_name(e.method), self.expr(e.obj), "".join(" " + self.expr(a) for a in e.args))
        if isinstance(e, MakeShared):       # a value of the set: the subclass's state, made by its constructor
            return "(%s.%s (← %s.%s%s))" % (e.closed, e.sub.name, e.sub.name, e.sub.ctor.name if e.sub.ctor else "new",
                                          "".join(" " + self.expr(a) for a in e.args))
        raise TypeError("not an expression of the tree: %r" % (e,))

    def term_op(self, e):
        """A call of one of trusted/term.h's functions: Network.Ops's of the same name."""
        return "(Network.Ops.%s%s)" % (lean_name(e.name), "".join(" " + self.expr(a) for a in e.args))

    def nat(self, e):
        """A number as a Nat: a literal as it is written, else its value."""
        return str(e.value) if isinstance(e, Lit) else "(%s).toNat" % self.expr(e)

    def index(self, e):
        """An element's index, as a Nat."""
        return str(e.lit) if e.lit is not None else "(%s).toNat" % self.expr(e.index)

    def cond(self, c):
        """A condition: (text, pure). Pure text is a decidable Prop. Text that is not pure is an
        Option Bool: a condition that reads memory, kept in C++'s order, so that the right side of
        && or || is not read when the left decides."""
        if isinstance(c, Truth):
            return ("True" if c.value else "False"), True
        if isinstance(c, NonZero):
            return self.leaf("(%s ≠ 0#%d)" % (self.expr(c.e), c.width))
        if isinstance(c, TermOp):       # is_pub or opens: a Bool
            return self.leaf("(%s = true)" % self.term_op(c))
        if isinstance(c, LNot):
            text, pure = self.cond(c.c)
            return ("(¬ %s)" % text, True) if pure else ("(do pure (!(← %s)))" % text, False)
        if isinstance(c, Logic):
            (x, px), (y, py) = self.cond(c.a), self.cond(c.b)
            if px and py:
                return "(%s %s %s)" % (x, "∧" if c.op == "&&" else "∨", y), True
            x = "(pure (decide %s))" % x if px else x
            y = "(pure (decide %s))" % y if py else y
            if c.op == "&&":
                return "(do if (← %s) then %s else pure false)" % (x, y), False
            return "(do if (← %s) then pure true else %s)" % (x, y), False
        if isinstance(c, Every):
            text, pure = self.cond(c.c)
            assert pure, "the reader let through an element's condition that could fail"
            # (as `List.all`, not `∀ x ∈ l`: Lean's instance that decides the latter at run time is found
            # through `∀ x : BitVec 32`, every value of the type, and the comparison never ends; simp
            # makes one the other, `List.all_eq_true`)
            return "(me.%s.all (fun x => decide %s) = true)" % (lean_name(c.field), text), True
        if isinstance(c, Sorted):
            return "(Prooc.Sorted (· %s ·) me.%s me.%s.toNat)" % ("<" if c.op == "<" else "≤", lean_name(c.field),
                                                                  lean_name(c.count)), True
        if isinstance(c, Cmp):
            x, y = self.expr(c.a), self.expr(c.b)
            if c.op == "==":
                return self.leaf("(%s = %s)" % (x, y))
            if c.op == "!=":
                return self.leaf("(%s ≠ %s)" % (x, y))
            if c.signed:
                f = {"<": "BitVec.slt %s %s", "<=": "BitVec.sle %s %s",
                     ">": "BitVec.slt %s %s", ">=": "BitVec.sle %s %s"}[c.op]
                return self.leaf("(%s = true)" % (f % ((x, y) if c.op in ("<", "<=") else (y, x))))
            return self.leaf("(%s %s %s)" % (x, {"<": "<", "<=": "≤", ">": ">", ">=": "≥"}[c.op], y))
        raise TypeError("not a condition of the tree: %r" % (c,))

    def inv_cond(self, c):
        """The invariant's condition, as cond writes it, but a comparison that counts, in a chain of
        && and || from the top, is pure: the count is a number, and that its range is within the
        array is one more condition beside it. That says what the Option form says, there (out of
        range, the comparison is false either way, and no ! is above it to make that true), and a
        proof need not take it apart."""
        if isinstance(c, Logic):
            (x, px), (y, py) = self.inv_cond(c.a), self.inv_cond(c.b)
            if px and py:
                return "(%s %s %s)" % (x, "∧" if c.op == "&&" else "∨", y), True
            x = "(pure (decide %s))" % x if px else x
            y = "(pure (decide %s))" % y if py else y
            if c.op == "&&":
                return "(do if (← %s) then %s else pure false)" % (x, y), False
            return "(do if (← %s) then pure true else %s)" % (x, y), False
        if isinstance(c, Cmp) and any(isinstance(x, Count) for x in walk(c)):
            self.guards = []
            text, pure = self.cond(c)
            guards, self.guards = self.guards, None
            if pure:
                return "(%s)" % " ∧ ".join(guards + [text]) if guards else text, True
        return self.cond(c)

    def leaf(self, prop):
        if "←" in prop:
            return "(do pure (decide %s))" % prop, False
        return prop, True

    def if_line(self, c, negate=False):
        text, pure = self.cond(c)
        if pure:
            return "if %s%s then" % ("¬ " if negate else "", text)
        return "if %s(← %s) then" % ("!" if negate else "", text)

    def throws_at(self, e):
        """Whether a value is a call of a method that may throw: its Lean text is then an Outcome,
        unwrapped where it stands (`let .gave v := ... | return thrown`)."""
        return isinstance(e, (Call, OtherCall)) and e.method.throws

    def pass_on(self, pad, outcome, x="_"):
        """What a call threw, this throws, with the state as the call left it."""
        return "%slet .gave %s := %s | %s" % (pad, x, outcome, self.say_return(None, "thrown"))

    def say_return(self, value, outcome=None):
        if self.m.lent and value is not None:   # a borrow for writing: what each is now, after the result
            value = "(%s)" % ", ".join([value] + [lean_name(n) for n in self.m.lent])
        if self.m.throws or self.m.ends:        # what it gives back is a Prooc.Outcome
            value = "." + outcome if outcome else "(.gave %s)" % value
        return "return .ret (me, %s)" % value if self.loops else "return (me, %s)" % value

    def changed_in(self, nodes):
        return changed_in(nodes)

    def outlined(self, b):
        """Whether a branch becomes a function of its own: more than one statement, and no way out
        of it but its end. Small functions are what can be reasoned about: one large one cannot."""
        if self.in_ctor or getattr(self.k, "generic", None) or not isinstance(b, Block) or len(b.stmts) < 2:
            return False
        # nor one where the method calls itself (reader.outlined says the same)
        return not any(isinstance(x, (Break, Continue, Ret, Throw, End)) or (isinstance(x, Call) and x.method is self.m)
                       for x in walk(b))

    def outline(self, b, depth, out):
        pad = "  " * depth
        mark = len(self.scope)
        me_changed, names = self.changed_in([b])
        state = [(n, t) for n, t in self.scope if n in names]
        state_names = (["me"] if me_changed else []) + [lean_name(n) for n, _ in state]
        types = ([self.k.me_t] if me_changed else []) + [t for _, t in state]
        self.blocks += 1
        name = "%s.block%d" % (lean_name(self.m.name), self.blocks)
        binders = " (me : %s)" % self.k.me_t + "".join(" (%s : %s)" % (lean_name(n), t) for n, t in self.scope)
        args = " ".join(["me"] + [lean_name(n) for n, _ in self.scope])
        B = ["/-- A branch of `%s` (%s): what it changes. -/" % (self.m.name, b.place),
             "def %s%s (fuel : Nat)%s : Option (%s) := do" % (name, self.k.gb, binders, " × ".join(types) or "Unit"),
             "  let mut me := me"]
        B += ["  let mut %s := %s" % (lean_name(n), lean_name(n)) for n, _ in state]
        loops, self.loops = self.loops, []
        self.in_block += 1
        self.stmts(b, 1, B)
        self.in_block -= 1
        self.loops = loops
        del self.scope[mark:]
        B += ["  return (%s)" % ", ".join(state_names), ""]
        self.defs += B
        raw = (["me"] if me_changed else []) + [n for n, _ in state]
        fresh = ["«%s'»" % n for n in raw]
        # called by its whole name: a parameter or local of the method's own name (`ack( uint32_t ack )`)
        # would otherwise be read as the start of it
        out.append("%slet %s ← %s.%s%s ‹FUEL› %s" % (pad, "(%s)" % ", ".join(fresh) if fresh else "_", self.k.name, name, self.k.ga, args))
        for n, f in zip(state_names, fresh):
            out.append("%s%s := %s" % (pad, n, f))

    def branch(self, b, depth, out):
        if self.outlined(b):
            self.outline(b, depth, out)
        else:
            self.block(b, depth, out)

    def loop(self, s, depth, out, init, cond, inc, body):
        """A loop: its body as one function (a round), the loop as another (rounds until done, or
        `none` if `fuel` rounds were not enough), and here a call that takes back what it changed."""
        pad = "  " * depth
        mark = len(self.scope)
        if init is not None:
            self.stmts(init, depth, out)
        carried = [n for n, _ in self.scope]
        me_changed, names = self.changed_in([cond, body, inc])
        state = [(n, t) for n, t in self.scope if n in names]      # what the loop hands back: only what it changes
        state_names = (["me"] if me_changed else []) + [lean_name(n) for n, _ in state]
        types = ([self.k.me_t] if me_changed else []) + [t for _, t in state]
        self.count += 1
        base = "%s.%%s%d" % (lean_name(self.m.name), self.count)
        binders = " (me : %s)" % self.k.me_t + "".join(" (%s : %s)" % (lean_name(n), t) for n, t in self.scope)
        kind = "Option (Prooc.Step (%s) (%s × %s))" % (" × ".join(types) or "Unit", self.k.me_t, result_type(self.m))
        here = "(%s)" % ", ".join(state_names)
        B = ["/-- One round of a loop of `%s` (%s). -/" % (self.m.name, s.place),
             "def %s%s (fuel : Nat)%s : %s := do" % (base % "round", self.k.gb, binders, kind),
             "  let mut me := me"]
        B += ["  let mut %s := %s" % (lean_name(n), lean_name(n)) for n, _ in state]
        B += ["  " + self.if_line(cond, negate=True), "    return .done %s" % here]
        self.loops.append((here, inc))
        self.stmts(body, 1, B)
        del self.scope[len(carried):]
        if inc is not None:
            self.stmts(inc, 1, B)
        self.loops.pop()
        B += ["  return .next %s" % here, ""]
        args = " ".join(["me"] + [lean_name(n) for n in carried])
        B += ["/-- The loop: rounds until it is done; `none` if `left` rounds are not enough. (`fuel` is",
              "what a loop inside a round begins with.) -/",
              "def %s%s (fuel : Nat) (left : Nat)%s : %s :=" % (base % "loop", self.k.gb, binders, kind),
              "  match left with", "  | 0 => none", "  | left + 1 => do",
              "    match (← %s%s fuel %s) with" % (base % "round", self.k.ga, args),
              "    | .next %s => %s%s fuel left %s" % (here, base % "loop", self.k.ga, args),
              "    | .done s => pure (.done s)", "    | .ret r => pure (.ret r)", ""]
        self.defs += B
        raw = (["me"] if me_changed else []) + [n for n, _ in state]
        fresh = ["«%s'»" % n for n in raw]
        back = "(%s)" % ", ".join(fresh)
        out.append("%smatch (← %s%s fuel fuel %s) with" % (pad, base % "loop", self.k.ga, args))
        out.append("%s| .ret r => %s" % (pad, "none  -- (no return is inside this branch)" if self.in_block and not self.loops
                                         else "return .ret r" if self.loops else "return r"))
        out.append("%s| .done %s | .next %s =>" % (pad, back, back))
        for n, f in zip(state_names, fresh):
            out.append("%s  %s := %s" % (pad, n, f))
        if not fresh:
            out.append("%s  pure ()" % pad)
        del self.scope[mark:]

    # ---- statements

    def term(self, call, t, param=None):
        """A number the contract says (a literal, a parameter, or PARAM-LIT, PARAM+LIT), as an Int,
        of the call's arguments; or `size`, the length of the window handed as PARAM."""
        if t == "size":
            return "((%s).toNat : Int)" % self.expr(dict(call.lengths)[param])
        m = re.match(r"^(-?\d+)$|^(\w+)(?:([+-])(\d+))?$", t)
        if m is None:
            raise TypeError("a number in a contract that is not a literal, a parameter, or PARAM-LIT: %s" % t)
        if m.group(1) is not None:
            return "(%s : Int)" % m.group(1)
        given = {p: v for p, kind, v in call.args if kind == "int"}
        e, signed = given[m.group(2)]
        base = "(%s).toInt" % self.expr(e) if signed else "((%s).toNat : Int)" % self.expr(e)
        return "(%s %s %s)" % (base, m.group(3), m.group(4)) if m.group(3) else base

    def hoist(self, nodes, pad, out):
        """A call of a function outside the program in these: taken first, as C++ takes it before the
        comparison or assignment it stands in. `none` where what it is handed breaks its contract;
        then what it writes, and its answer, are the world's."""
        calls = [x for top in nodes if top is not None for x in walk(top) if isinstance(x, OutCall)]
        for call in calls:
            contract = call.contract
            sizes = {}
            for p, kind, place in call.args:
                if kind in ("read", "write"):
                    field, view, k = place
                    size = "(%d : Int)" % self.k.field[field].count if field else "((Prooc.Bytes.size %s).toNat : Int)" % lean_name(view)
                    off = "((%s).toNat : Int)" % self.expr(k) if k is not None else "(0 : Int)"
                    sizes[p] = (field, off, size)
            ok = []
            for p, count in contract["reads"] + contract["writes"]:
                field, off, size = sizes[p]
                n = self.term(call, count, p)
                ok.append("0 ≤ %s ∧ %s + %s ≤ %s" % (n, off, n, size))
            width, signed = call.result if call.result else (8, False)
            world = "world" if call.nth == 0 else "(Prooc.nth world %d)" % call.nth     # this call's own
            if call.result is None:
                answer = "()"
            elif contract["gives"]:
                answer = "(Prooc.pick %d %s %s %s (%s 0))" % (width, "true" if signed else "false", self.term(call, contract["gives"][0]),
                                                                self.term(call, contract["gives"][1]), world)
            else:
                answer = "((%s 0).setWidth %d)" % (world, width)
            out.append("%slet «'outside» ← Prooc.outside (%s) %s" % (pad, " ∧ ".join("(%s)" % x for x in ok) or "True", answer))
            for p, count in contract["writes"]:
                field, off, size = sizes[p]
                out.append("%sme := { me with %s := Prooc.scribble me.%s (%s).toNat (%s).toNat %s }"
                           % (pad, lean_name(field), lean_name(field), off, self.term(call, count, p), world))
            if contract["throws"]:      # it may end by its throw (the world says): this passes it on
                out.append("%sif (%s 0) ≠ 0#64 then" % (pad, world))
                out.append("%s  %s" % (pad, self.say_return(None, "thrown")))

    def stmts(self, s, depth, out):
        pad = "  " * depth
        if isinstance(s, (Decl, Set, Compound, Ret, OutDo)):
            self.hoist([getattr(s, "value", None), getattr(s, "call", None)], pad, out)
        elif isinstance(s, Ite):
            self.hoist([s.c], pad, out)
        elif isinstance(s, End) and s.c is not None:
            self.hoist([s.c], pad, out)
        if isinstance(s, Block):
            n = len(out)
            for x in s.stmts:
                self.stmts(x, depth, out)
            if len(out) == n:
                out.append(pad + "pure ()")
        elif isinstance(s, Seq):
            for x in s.stmts:
                self.stmts(x, depth, out)
        elif isinstance(s, (Skip, ViewDecl, OutDo)):
            pass
        elif isinstance(s, Gives):      # a value given back, not read: that the bytes it is made of are there
            for f, view, j, n in s.spans:
                at = "(%s).toNat" % self.expr(j) if j is not None else "0"
                out.append("%slet _ ← %s" % (pad, "Prooc.span me.%s %s (%s).toNat" % (lean_name(f), at, self.expr(n)) if f is not None else
                                         "Prooc.Bytes.sub %s %s (%s).toNat" % (lean_name(view), at, self.expr(n))))
            if not s.spans:
                out.append(pad + "pure ()")
        elif isinstance(s, Step):
            self.assign(s.target, "(%s %s 1#%d)" % (self.expr(s.target), s.op[0], s.width), pad, out)
        elif isinstance(s, Compound):
            lean = {"+=": "+", "-=": "-", "*=": "*", "&=": "&&&", "|=": "|||", "^=": "^^^"}[s.op]
            self.assign(s.target, "(%s %s %s)" % (self.expr(s.target), lean, self.expr(s.value)), pad, out)
        elif isinstance(s, Memcpy):
            k = "(%s).toNat" % self.expr(s.k) if s.k is not None else "0"
            j = "(%s).toNat" % self.expr(s.j) if s.j is not None else "0"
            how = "copyOwn" if s.src_field or s.src_obj or s.src_num else "copyIn"
            what = (("(%s %s)" % (dom_op(s.src_obj[2], lean_name(s.src_obj[3])), lean_name(s.src_obj[0]))
                     if laws_var(s.src_obj[2]) else "%s.%s" % (lean_name(s.src_obj[0]), lean_name(s.src_obj[1]))) if s.src_obj else
                    "(Prooc.bytesOf %s)" % lean_name(s.src_num[0]) if s.src_num else
                    "me.%s" % lean_name(s.src_field) if s.src_field else lean_name(s.src_view))
            if s.dst_num:       # into a number's bytes: it becomes the number they are
                x, w = s.dst_num
                out.append("%s%s := Prooc.ofBytes %d (← Prooc.%s (Prooc.bytesOf %s) %s %s %s (%s).toNat)"
                           % (pad, lean_name(x), w, how, lean_name(x), k, what, j, self.expr(s.n)))
            else:
                out.append("%sme := { me with %s := (← Prooc.%s me.%s %s %s %s (%s).toNat) }"
                           % (pad, lean_name(s.field), how, lean_name(s.field), k, what, j, self.expr(s.n)))
        elif isinstance(s, WinSet):     # a byte of a window lent for writing: it becomes what the write leaves it
            out.append("%s%s := (← Prooc.Bytes.write %s (%s).toNat %s)"
                       % (pad, lean_name(s.view), lean_name(s.view), self.expr(s.index), self.expr(s.value)))
        elif isinstance(s, WinSwap):    # two bytes of a window lent for writing, exchanged
            out.append("%s%s := (← Prooc.Bytes.swap %s (%s).toNat (%s).toNat)"
                       % (pad, lean_name(s.view), lean_name(s.view), self.expr(s.i), self.expr(s.j)))
        elif isinstance(s, WinPut):
            src = s.src
            whole = src.field is None and src.j is None and isinstance(src.n, Size) and src.n.view == src.view
            out.append("%s%s := (← Prooc.Bytes.put %s (%s).toNat %s)"
                       % (pad, lean_name(s.view), lean_name(s.view), self.expr(s.at), lean_name(src.view) if whole else self.expr(src)))
        elif isinstance(s, Fill):
            k = "(%s).toNat" % self.expr(s.k) if s.k is not None else "0"
            out.append("%sme := { me with %s := (← Prooc.fill me.%s %s %d#8 (%s).toNat) }"
                       % (pad, lean_name(s.field), lean_name(s.field), k, s.byte, self.expr(s.n)))
        elif isinstance(s, Memset):
            f = self.k.field[s.field]
            value = sum(s.byte << (8 * i) for i in range(f.type.width // 8))
            out.append("%sme := { me with %s := Vector.replicate %d %d#%d }" % (pad, lean_name(f.name), f.count, value, f.type.width))
        elif isinstance(s, CallStmt) and s.call.method.throws:
            out.append("%slet «'called» ← %s" % (pad, self.call(s.call)))
            if not s.call.method.const:
                out.append("%sme := «'called».1" % pad)
            out.append(self.pass_on(pad, "«'called».2"))
        elif isinstance(s, CallStmt) and s.call.method.lent:     # what it was lent for writing, written back
            m = s.call.method
            lent = [a for (n, _), a in zip(m.params, s.call.args) if n in m.lent]
            fresh = ["«'lent%d»" % i for i in range(len(lent))]
            # where each part lent, `w.sub( j, n )`, begins: taken before the call, which may write what j is of
            at = {}
            for i, a in enumerate(lent):
                if isinstance(a, Sub) and a.j is not None:
                    at[i] = "«'at%d»" % i
                    out.append("%slet %s := %s" % (pad, at[i], self.expr(a.j)))
            out.append("%slet «'called» ← %s" % (pad, self.call(s.call)))
            if not m.const:
                out.append("%sme := «'called».1" % pad)
            out.append("%slet (_, %s) := «'called».2" % (pad, ", ".join(fresh)))
            for i, (a, f) in enumerate(zip(lent, fresh)):
                if isinstance(a, Sub):      # the part's bytes, put back where they were taken from
                    out.append("%s%s := (← Prooc.Bytes.put %s (%s).toNat %s)" % (pad, lean_name(a.view), lean_name(a.view), at.get(i, "0#64"), f))
                else:
                    out.append("%s%s := %s" % (pad, lean_name(a.x), f))
        elif isinstance(s, CallStmt):
            call = self.call(s.call)
            out.append("%sme := (← %s).1" % (pad, call) if not s.call.method.const else "%slet _ ← %s" % (pad, call))
        elif isinstance(s, FieldDo) and s.method.throws:
            out.append("%slet «'called» ← %s%s%s me.%s%s" % (pad, dom_op(s.klass.k.name, lean_name(s.method.name)), s.klass.ga,
                       " ‹FUEL›" if s.method.fuel else "", lean_name(s.field), "".join(" " + self.expr(a) for a in s.args)))
            out.append("%sme := { me with %s := «'called».1 }" % (pad, lean_name(s.field)))
            out.append(self.pass_on(pad, "«'called».2"))
        elif isinstance(s, FieldDo):        # the part becomes what its method leaves it
            out.append("%sme := { me with %s := (← %s%s%s me.%s%s).1 }"
                       % (pad, lean_name(s.field), dom_op(s.klass.k.name, lean_name(s.method.name)), s.klass.ga,
                          " ‹FUEL›" if s.method.fuel else "", lean_name(s.field), "".join(" " + self.expr(a) for a in s.args)))
        elif isinstance(s, FnDo):           # each value lent becomes what the function gives back of it
            fresh = ["«'lent%d»" % i for i in range(len(s.lent))]
            out.append("%slet (_, %s) := %s" % (pad, ", ".join(fresh), self.expr(s.call)))
            for x, f in zip(s.lent, fresh):
                out.append("%s%s := %s" % (pad, lean_name(x), f))
        elif isinstance(s, LocalDo) and s.method.throws:
            out.append("%slet «'called» ← %s%s%s %s%s" % (pad, dom_op(s.klass.k.name, lean_name(s.method.name)), s.klass.ga,
                       " ‹FUEL›" if s.method.fuel else "", lean_name(s.x), "".join(" " + self.expr(a) for a in s.args)))
            out.append("%s%s := «'called».1" % (pad, lean_name(s.x)))
            out.append(self.pass_on(pad, "«'called».2"))
        elif isinstance(s, LocalDo):        # the local becomes what its method leaves it
            out.append("%s%s := (← %s%s%s %s%s).1"
                       % (pad, lean_name(s.x), dom_op(s.klass.k.name, lean_name(s.method.name)), s.klass.ga,
                          " ‹FUEL›" if s.method.fuel else "", lean_name(s.x), "".join(" " + self.expr(a) for a in s.args)))
        elif isinstance(s, ObjDecl):
            made = "%s%s%s" % (dom_op(s.klass.k.name, s.ctor.name), s.klass.ga, "".join(" " + self.expr(a) for a in s.args))
            if s.ctor.throws:       # what it throws, this throws: it is not caught
                out.append("%slet .gave %s ← %s | %s" % (pad, lean_name(s.x), made, self.say_return(None, "thrown")))
            else:
                out.append("%slet %s%s ← %s" % (pad, "mut " if s.changed else "", lean_name(s.x), made))
        elif isinstance(s, Decl) and isinstance(s.value, Call):     # `T x = method( ... );`: its state, then its answer
            out.append("%slet «'called» ← %s" % (pad, self.call(s.value)))
            out.append("%sme := «'called».1" % pad)
            self.scope.append((s.x, s.type.lean()))
            out.append("%slet mut %s : %s := «'called».2" % (pad, lean_name(s.x), s.type.lean()))
        elif isinstance(s, Decl) and self.throws_at(s.value):
            out.append(self.pass_on(pad, self.expr(s.value), "«'gave»"))
            self.scope.append((s.x, s.type.lean()))
            out.append("%slet mut %s : %s := «'gave»" % (pad, lean_name(s.x), s.type.lean()))
        elif isinstance(s, Decl):
            value = self.expr(s.value)
            self.scope.append((s.x, s.type.lean()))
            out.append("%slet mut %s : %s := %s" % (pad, lean_name(s.x), s.type.lean(), value))
        elif isinstance(s, Ite):
            out.append(pad + self.if_line(s.c))
            self.branch(s.then, depth + 1, out)
            if s.other is not None:
                out.append(pad + "else")
                self.branch(s.other, depth + 1, out)
        elif isinstance(s, Ret) and isinstance(s.value, Call):
            call = self.call(s.value)       # `return method( ... );`: its state, then its answer
            out.append("%slet «'called» ← %s" % (pad, call))
            if not s.value.method.const:
                out.append("%sme := «'called».1" % pad)
            if s.value.method.throws:
                out.append(self.pass_on(pad, "«'called».2", "«'gave»"))
                out.append(pad + self.say_return("«'gave»"))
            else:
                out.append(pad + self.say_return("«'called».2"))
        elif isinstance(s, Ret) and self.throws_at(s.value):
            out.append(self.pass_on(pad, self.expr(s.value), "«'gave»"))
            out.append(pad + self.say_return("«'gave»"))
        elif isinstance(s, Ret):
            out.append(pad + self.say_return(self.expr(s.value) if s.value is not None else "()"))
        elif isinstance(s, Throw) and self.in_ctor:     # no object is made
            out.append(pad + "return .thrown")
        elif isinstance(s, Throw):      # the state as it is: what is owed says it keeps the invariant
            out.append(pad + self.say_return(None, "thrown"))
        elif isinstance(s, End):        # nothing runs after it: the state it leaves is not looked at
            if s.c is None:
                out.append(pad + self.say_return(None, "ended"))
            else:
                out.append(pad + self.if_line(s.c, negate=True))
                out.append(pad + "  " + self.say_return(None, "ended"))
        elif isinstance(s, WhileLoop):
            self.loop(s, depth, out, None, s.c, None, s.body)
        elif isinstance(s, ForLoop):
            self.loop(s, depth, out, s.init, s.c, s.inc, s.body)
        elif isinstance(s, Break):
            out.append("%sreturn .done %s" % (pad, self.loops[-1][0]))
        elif isinstance(s, Continue):
            if self.loops[-1][1] is not None:
                self.stmts(self.loops[-1][1], depth, out)
            out.append("%sreturn .next %s" % (pad, self.loops[-1][0]))
        elif isinstance(s, Set):
            self.assign(s.target, self.expr(s.value), pad, out)
        elif isinstance(s, TextPush):
            out.append("%sme := { me with %s := me.%s ++ [%s] }" % (pad, lean_name(s.field), lean_name(s.field), self.expr(s.value)))
        elif isinstance(s, TextClear):
            out.append("%sme := { me with %s := [] }" % (pad, lean_name(s.field)))
        elif isinstance(s, TextFrom):
            src = "me.%s" % lean_name(s.src) if s.at is None else "(← Prooc.dropFrom me.%s (%s).toNat)" % (lean_name(s.src), self.expr(s.at))
            out.append("%sme := { me with %s := %s }" % (pad, lean_name(s.field), src))
        else:
            raise TypeError("not a statement of the tree: %r" % (s,))

    def assign(self, target, value, pad, out):
        if isinstance(target, Name) and target.what != "field":
            out.append("%s%s := %s" % (pad, lean_name(target.x), value))
        elif isinstance(target, Name):
            out.append("%sme := { me with %s := %s }" % (pad, lean_name(target.x), value))
        else:
            out.append("%sme := { me with %s := (← Prooc.set me.%s %s (%s)) }"
                       % (pad, lean_name(target.field), lean_name(target.field), self.index(target), value))

    def block(self, b, depth, out):
        n = len(out)
        mark = len(self.scope)
        self.stmts(b, depth, out)
        del self.scope[mark:]
        if len(out) == n:
            out.append("  " * depth + "pure ()")


# ---------------------------------------------------------------------------
# The model of a class
# ---------------------------------------------------------------------------

def field_type(f):
    """A field's type, in Lean."""
    if f.count is None:
        return f.type.lean()
    return "Vector (%s) %d" % (f.type.lean(), f.count)


def field_zero(f):
    """A field's value before the constructor has run."""
    if isinstance(f.type, ClassT):
        return dom_op(f.type.k.name, "raw")      # a part's storage before its constructor has run
    if isinstance(f.type, GenT):
        return "default"        # storage of a type of which nothing is known: any value of it
    if isinstance(f.type, (TermT, CipherT)):
        return "Network.Term.pub 0"
    if isinstance(f.type, ClosedT):
        return "default"        # a value of the set, before the constructor has made one
    if isinstance(f.type, TextT):
        return "[]"
    z = "0#%d" % f.type.width
    return z if f.count is None else "Vector.replicate %d %s" % (f.count, z)


def pre_def(k, name, bound, conds, of, tested=False):
    """What a method expects of its caller, as a Prop of the state and the arguments. The method's
    model is `none` where it is not so: so a caller that is proved safe has kept it. Or, of a way
    in for code that is not proved, what it tests: the process ends where it is not so. (Each
    condition is pure: the reader refused one that could fail to have a value.)"""
    names = " ".join(re.findall(r"\((«?\w+»?) :", bound))     # (a name Lean keeps for itself, `from`, is written «from»)
    return ["/-- WHAT IS TESTED, when the program runs, at the head of %s: the process ends, saying who called, if it is not so. -/" % of.replace("`pre(...)`", "`STRONG_CHECK`") if tested else
            "/-- WHAT IS EXPECTED OF THE CALLER of %s. Not checked when the program runs: owed by whoever calls. -/" % of,
            "def %s_pre%s : Prop := %s" % (name, bound, " ∧ ".join(t for t, _ in conds)), "",
            "instance%s : Decidable (%s_pre %s) := by unfold %s_pre; infer_instance" % (bound, name, names, name), ""]


def emit_ctor(k, c):
    """A constructor's model (`c` a Method; None for a function's): `new`, or its own name."""
    name = c.name if c else "new"
    body = Writer(k, in_ctor=True)
    lines, L = [], []
    throws = c is not None and c.throws
    for i in (c.inits if c else []):
        f = k.field[i.field]
        if isinstance(i.value, Made) and i.value.ctor.throws:     # what the part's constructor throws, this throws
            made = "%s%s%s" % (dom_op(i.value.klass.k.name, i.value.ctor.name), i.value.klass.ga, "".join(" " + body.expr(a) for a in i.value.args))
            lines += ["  let .gave «'%s» ← %s | return .thrown" % (f.name, made),
                      "  me := { me with %s := «'%s» }" % (lean_name(f.name), f.name)]
            continue
        lines.append("  me := { me with %s := %s }" % (lean_name(f.name), field_zero(f) if i.value is None else body.expr(i.value)))
    if c is not None and c.body is not None:
        body.stmts(c.body, 1, lines)
    if lines and lines[-1].strip() == "pure ()":
        lines.pop()
    params = c.params if c else []
    cb = "".join(" (%s : %s)" % (lean_name(n), t.lean()) for n, t in params)
    ca = "".join(" " + lean_name(n) for n, _ in params)
    must = []
    if c is not None and c.pre:
        L += pre_def(k, name, k.gb + cb, [Writer(k, in_ctor=True).cond(x) for x in c.pre],
                     "the constructor%s: `pre(...)`" % ("" if len(k.ctors) == 1 else " `%s`" % name), c.tested)
        must = ["  let _ ← (if %s.%s_pre%s%s then some () else none)" % (k.name, name, k.ga, ca)]
    made = "(%s)" % k.lt if k.generic else k.me_t
    if throws:      # it may throw: then no object is made (Prooc.Outcome.thrown)
        L += ["/-- The constructor may throw: what it gives back is the object made, or that it threw. -/"]
    L += ["def %s%s%s : Option %s := do" % (name, k.gb, cb, "(Prooc.Outcome %s)" % made if throws else made),
          "  let mut me := %s" % ("%s.raw%s" % (k.name, k.ga) if params or k.ga else "raw")] + must + lines + [
          "  return .gave me" if throws else "  return me", ""]
    return L


def emit_factory(k, c):
    """`checked`'s model: its tests, each of which gives back that it threw; then the constructor's
    model, which is `none` if what that expects is not so. So `checked` is safe for every argument
    only if its tests are at least what the constructor expects."""
    body = Writer(k, in_ctor=True)
    lines = []
    body.stmts(c.body, 1, lines)
    if lines and lines[-1].strip() == "pure ()":
        lines.pop()
    cb = "".join(" (%s : %s)" % (lean_name(n), t.lean()) for n, t in c.params)
    ca = "".join(" " + lean_name(n) for n, _ in c.makes.params)
    made = "(%s)" % k.lt if k.generic else k.me_t
    return ["/-- `checked`, the way in for code that is not proved: it tests, and may throw; else it makes one by",
            "the constructor, from what it was given. -/",
            "def checked%s%s : Option (Prooc.Outcome %s) := do" % (k.gb, cb, made)] + lines + [
            "  let me ← %s.%s%s%s" % (k.name, c.makes.name, k.ga, ca),
            "  return .gave me", ""]


def collections(k):
    """For each array the invariant says is in order (a loop over neighbours, Sorted): its view, what
    it holds as a list, and THE BRIDGE, that its being in order is the list's being `Pairwise`, so a
    proof says what a method does to a collection by what it does to the list."""
    L = []
    for c in (x for x in walk(k.inv) if isinstance(x, Sorted)) if k.inv is not None else []:
        a, n = lean_name(c.field), lean_name(c.count)
        f = k.field[c.field]
        rel, trans = ("(· < ·)", "BitVec.lt_trans") if c.op == "<" else ("(· ≤ ·)", "BitVec.le_trans")
        L += ["/-- THE VIEW of `%s`: what it holds, its first `%s`, in order. -/" % (c.field, c.count),
              "def view_%s%s (me : %s) : List (%s) := Prooc.view me.%s me.%s.toNat" % (a, k.gb, k.lt, f.type.lean(), a, n), "",
              "theorem length_view_%s%s (me : %s) (h : me.%s.toNat ≤ %d) : (view_%s%s me).length = me.%s.toNat :=" % (a, k.gb, k.lt, n, f.count, a, k.ga, n),
              "  Prooc.length_view me.%s h" % a, "",
              "theorem getElem_view_%s%s (me : %s) (i : Nat) (h : i < (view_%s%s me).length) :" % (a, k.gb, k.lt, a, k.ga),
              "    (view_%s%s me)[i] = me.%s[i]'(by simp [view_%s, Prooc.view] at h; omega) :=" % (a, k.ga, a, a),
              "  Prooc.getElem_view me.%s i h" % a, "",
              "/-- THE BRIDGE: `%s` in order, as the invariant's loop says it (each with the next), is its" % c.field,
              "view in order (every pair). -/",
              "theorem sorted_%s_iff%s (me : %s) (h : me.%s.toNat ≤ %d) :" % (a, k.gb, k.lt, n, f.count),
              "    Prooc.Sorted %s me.%s me.%s.toNat ↔ (view_%s%s me).Pairwise %s :=" % (rel, a, n, a, k.ga, rel),
              "  Prooc.sorted_iff (r := %s) (fun _ _ _ h1 h2 => %s h1 h2) me.%s h" % (rel, trans, a), ""]
    return L


def has_terms(k):
    """Whether a Strong::Term is anywhere in the class: then its model is written with Network."""
    methods = k.methods + k.ctors + k.factories
    types = [f.type for f in k.fields] + [m.result for m in methods] + [t for m in methods for _, t in m.params]
    tops = [k.inv] + [top for m in methods for top in [getattr(m, "body", None)] + [i.value for i in getattr(m, "inits", [])]]
    trees = [x for top in tops if top is not None for x in walk(top)]
    return any(isinstance(t, (TermT, CipherT)) for t in types) or any(isinstance(x, TermOp) for x in trees)


def emit_closed(z):
    """A closed set's model (since 2026-12-14; docs/QUEUE.md item 45, gap k): each subclass's state and
    constructor; the inductive of every value of the set, one constructor of each subclass; each
    subclass's methods; and each of the base's methods, of a value of the set: the subclass's own, of
    the one it is. A value of a closed set is const, so a method of one gives its result and nothing
    else."""
    L = ["/-! THE CLOSED SET `%s` (%s): %s. -/" % (z.name, z.place, ", ".join("`%s`" % x.name for x in z.subs)), ""]
    for sub in z.subs:
        L += ["structure %s where" % sub.name] + ["  %s : %s" % (lean_name(f.name), field_type(f)) for f in sub.fields] + [""]
        L += ["namespace %s" % sub.name, "",
              "def raw : %s := { %s }" % (sub.name, ", ".join("%s := %s" % (lean_name(f.name), field_zero(f)) for f in sub.fields)), ""]
        L += emit_ctor(sub, sub.ctor)
        L += ["end %s" % sub.name, ""]
    L += ["/-- Every value of `%s` there can be: one of each subclass's. -/" % z.name, "inductive %s where" % z.name]
    L += ["  | %s (s : %s)" % (sub.name, sub.name) for sub in z.subs]
    L += ["", "instance : Inhabited %s := ⟨.%s %s.raw⟩" % (z.name, z.subs[0].name, z.subs[0].name), ""]
    for sub in z.subs:
        L += ["namespace %s" % sub.name, ""]
        for m in sub.methods:
            lines = []
            Writer(sub, method=m).stmts(m.body, 1, lines)
            L.append("def %s (me : %s)%s : Option (%s × %s) := do" % (lean_name(m.name), sub.name, binders(m), sub.name, result_type(m)))
            L.append("  let mut me := me")
            L += ["  let mut %s := %s" % (lean_name(n), lean_name(n)) for n, _ in m.params]
            L += lines
            if not m.body.stmts or not isinstance(m.body.stmts[-1], Ret):
                L.append("  none  -- the C++ falls off the end: undefined")
            L.append("")
        L += ["end %s" % sub.name, ""]
    for m in z.methods:
        args = "".join(" " + lean_name(n) for n, _ in m.params)
        L += ["/-- `%s` of a value of `%s`: the method of the subclass it is. -/" % (m.name, z.name),
              "def %s.%s (me : %s)%s : Option (%s) :=" % (z.name, lean_name(m.name), z.name, binders(m), result_type(m)),
              "  match me with"]
        L += ["  | .%s s => Option.map Prod.snd (_root_.%s.%s s%s)" % (sub.name, sub.name, lean_name(m.name), args) for sub in z.subs]
        L.append("")
    return L


def emit_model(k, src):
    us = seen_by_laws(k.uses, k.name)
    L = ["import Prooc"] + (["import Network"] if has_terms(k) else []) + [
         "import %s%s" % (u, "Laws" if u in us else "Model") for u in k.uses] + [
         "import %sLaws" % u for u in us if u not in k.uses] + [
         # (REQ19/DOM-5, point 5) what is written over a vocabulary V it uses at a class S: by S's fit, S's ABI as V's
         "import %sOwed" % f for f in getattr(k, "fits", ())] + ["",
         "/-! GENERATED by prover/prooc.py from %s. Do not edit." % src,
         "Each method of %s as a function: the state and the arguments in, the new state and the" % k.name,
         "result out, or `none` where the C++ would read or write outside an array or a view.",
         "A method with a loop takes `fuel`, the most rounds any of its loops may run: `none` also",
         "if that is not enough. So a result at all means the C++ ends, with no memory error. -/", "",
         "set_option linter.unusedVariables false", ""] + [
         x for z in getattr(k, "sets", ()) for x in emit_closed(z)] + [

         "structure %s%s%s where" % (k.name, " (%s : Type)" % k.generic[0] if k.generic else "",
                                     "".join(" (%s_S : Type)" % u for u in part_states(k.name)))]
    for f in k.fields:
        L.append("  %s : %s" % (lean_name(f.name), field_type(f)))
    inv, pure = Writer(k, plain=True).inv_cond(k.inv) if k.inv is not None else ("True", True)
    if not pure:        # it calls a part's const method: that it has a value, and the value is true
        inv = "(%s) = some true" % inv
    parts = [f for f in k.fields if isinstance(f.type, ClassT)]
    if parts:           # each part keeps its own invariant, which its own proof shows of its methods
        inv = " ∧ ".join([f.type.inv("me." + lean_name(f.name)) for f in parts] + ["(%s)" % inv])
    L += ["", "namespace %s" % k.name, "",
          ("/-- THE INVARIANT, as the class says it: `invariant()` in %s; and first, that each part (%s)\n"
           "keeps its own. -/" % (src, ", ".join("`%s`, a %s" % (f.name, f.type.k.name) for f in parts))) if k.inv is not None and parts else
          "/-- THE INVARIANT, as the class says it: `invariant()` in %s. -/" % src if k.inv is not None else
          "/-- A function has no state: there is nothing for an invariant to say (%s). -/" % src if k.is_function else
          "/-- The class in %s says NO INVARIANT (it has no `bool invariant() const`): nothing is claimed\n"
          "of its state, and what is owed of it is memory and ending alone. -/" % src,
          "def Inv%s (me : %s) : Prop := %s" % (k.gb, k.lt, inv), "",
          "instance%s (me : %s) : Decidable (Inv%s me) := by unfold Inv; infer_instance" % (k.gb, k.lt, k.ga), "",
          ] + collections(k) + [
          "/-- Storage before the constructor has run. The constructor assigns every field, and reads none",
          "(the generator checked), so nothing depends on these values. -/",
          "def raw%s : %s := { %s }" % (k.gb, k.lt, ", ".join("%s := %s" % (lean_name(f.name), field_zero(f)) for f in k.fields)) if k.fields
          else "def raw%s : %s := {}" % (k.gb, k.lt),
          ""]
    if k.only and not k.ctors:
        L += ["/-- The class is read for some of its methods only (`only`): its constructor is not read, and",
              "what is owed of each method read holds from any state. -/", ""]
    for c in k.ctors or ([] if k.only else [None]):     # (a function is read as a class with no state: made by `new`, of nothing)
        L += emit_ctor(k, c)
    for c in k.factories:
        L += emit_factory(k, c)
    for m in k.methods:
        lines = []
        body = Writer(k, method=m)
        body.stmts(m.body, 1, lines)
        fuel = "fuel" if m.fuel else "0"
        lines = [x.replace("‹FUEL›", fuel) for x in lines]
        L += [x.replace("‹FUEL›", "fuel") for x in body.defs]
        if m.pre:
            L += pre_def(k, m.name, k.gb + " (me : %s)%s" % (k.lt, binders(m)),
                         [Writer(k, method=m, plain=True).cond(c) for c in m.pre], "`%s`: `pre(...)`" % m.name, m.tested)
        if m.unread:
            L.append("/- `%s` gives back a value of `%s`, a class that is not read: what it gives back here is nothing, and what is\n"
                     "owed of it is that the bytes that value is made of are there. -/" % (m.name, m.unread))
        if m.dtor:
            L.append("/-- The destructor, which wipes: what it leaves is what the object's storage holds when it ends. -/")
        elif not m.public:
            L.append("/-- `%s` is not public: nothing is owed of it alone, only of the public methods that call it. -/" % m.name)
        if m.rec:       # it calls itself: one call of it, a step, handed what to call for that; then the knot
            L.append("/-- One call of `%s`, which calls itself: where it does, it calls `recur`. -/" % m.name)
            L.append("def %s.step%s (fuel : Nat) (recur : %s →%s Option (%s × %s)) (me : %s)%s : Option (%s × %s) := do"
                     % (lean_name(m.name), k.gb, k.lt, "".join(" %s →" % t.lean() for _, t in m.params), k.lt, result_type(m),
                        k.lt, binders(m), k.lt, result_type(m)))
        else:
            L.append("def %s%s%s (me : %s)%s : Option (%s × %s) := do"
                     % (lean_name(m.name), k.gb, " (fuel : Nat)" if m.fuel else "", k.lt, binders(m), k.lt, result_type(m)))
        L.append("  let mut me := me")
        for n, _ in m.params:
            L.append("  let mut %s := %s" % (lean_name(n), lean_name(n)))
        if m.pre:
            L.append("  let _ ← (if %s.%s%s me%s then some () else none)"
                     % (k.name, lean_name(m.name + "_pre"), k.ga, "".join(" " + lean_name(n) for n, _ in m.params)))
        L += lines
        if not m.body.stmts or not isinstance(m.body.stmts[-1], (Ret, Throw)) and not (isinstance(m.body.stmts[-1], End) and m.body.stmts[-1].c is None):
            L.append(("  return (me, .gave ())" if m.throws or m.ends else
                      "  return (me, (%s))" % ", ".join(["()"] + [lean_name(n) for n in m.lent]) if m.lent else "  return (me, ())") if m.result is None else
                     "  none  -- the C++ falls off the end: undefined")
        L.append("")
        if m.rec:
            args = "".join(" " + lean_name(n) for n, _ in m.params)
            L += ["/-- `%s`: a call of it is its step, handed itself with one less of `fuel` to call; `none` if" % m.name,
                  "`fuel` is not enough. (`fuel` is also what a loop inside it begins with.) -/",
                  "def %s%s (fuel : Nat) (me : %s)%s : Option (%s × %s) :=" % (lean_name(m.name), k.gb, k.lt, binders(m), k.lt, result_type(m)),
                  "  match fuel with", "  | 0 => none",
                  "  | fuel + 1 => %s.%s.step%s fuel (%s.%s%s fuel) me%s" % (k.name, lean_name(m.name), k.ga, k.name, lean_name(m.name), k.ga, args), ""]
    L.append("end %s" % k.name)
    return "\n".join(L) + "\n"
