"""Mutations of the meaning table's rows (docs/PROPOSAL_meaning-table.md): each a set of text
replacements in the prover, applied to a scratch copy only. `mutate.py ROW` applies ROW's in place
(run from a copy of prover/, never the checkout's own); `mutate.py --list` prints ROW<TAB>what.
test_prooc.py's meaning reds apply a row's by `apply` (each in its copy): the mutant meaning a red
must be seen to PROVE, which pins the row (docs/MEASURE_comparison.md).

A mutation's text must be found in the prover exactly once (or, where it says how many to change, at least that many times): a change
to the prover that moves it fails here loudly, and the mutation is written again to match."""
import sys

M = {}


def mut(row, what, *edits):
    M[row] = (what, edits)


SAT_ADD = '(let x := %s; let y := %s; if x + y < x then BitVec.allOnes _ else x + y)'
NAT_SUB = '(let x := %s; let y := %s; if x < y then 0 else x - y)'
SAT_MUL = '(let x := %s; let y := %s; if (x * y).toNat = x.toNat * y.toNat then x * y else BitVec.allOnes _)'

# ---- A. expressions
mut("A1", "an integer literal loses its top bit (read as if signed, mod 2^(w-1))",
    ("reader.py", "return Lit(self.literal(c), t.width, written=",
     "return Lit(self.literal(c) % (1 << (t.width - 1)), t.width, written="))
mut("A2", "a character literal taken mod 2^7, not mod 2^w",
    ("reader.py", "return Lit(self.literal(c) % (1 << t.width), t.width, place=at)",
     "return Lit(self.literal(c) % (1 << 7), t.width, place=at)"))
mut("A3", "`true` and `false` as a value swapped (1#8 for false)",
    ("model.py", 'return "1#8" if e.value else "0#8"', 'return "0#8" if e.value else "1#8"'))
mut("A5", "a signed number widened by zero-extension (setWidth), not sign extension",
    ("cxxtypes.py", "if dst.width > src.width and src.signed:", "if False and dst.width > src.width and src.signed:"))
mut("A6", "a literal under a conversion saturated to the type, not wrapped",
    ("reader.py", "consumes(Lit(lit % (1 << dst.width), dst.width, written=first_token(inner[0])",
     "consumes(Lit(max(0, min(lit, (1 << dst.width) - 1)), dst.width, written=first_token(inner[0])"),
    ("reader.py", "consumes(Lit(lit % (1 << dst.width), dst.width, place=at)",
     "consumes(Lit(max(0, min(lit, (1 << dst.width) - 1)), dst.width, place=at)"))
mut("A7", "a number converted to bool by keeping its low byte, not by `!= 0`",
    ("cxxtypes.py", 'return "(if %s = 0#%d then 0#8 else 1#8)" % (text, src.width)',
     'return "((%s).setWidth 8)" % text'))
mut("A10", "a class's constant read one more than its value",
    ("reader.py", "return Lit(self.constant(c), int_of(c.type, c).width, place=at)",
     "return Lit(self.constant(c) + 1, int_of(c.type, c).width, place=at)"),
    ("reader.py", "            lit = self.literal(inner[0])\n            if lit is not None and dst.is_bool:",
     "            lit = self.literal(inner[0])\n            lit = lit + 1 if lit is not None and plain_literal(inner[0]) is None else lit\n            if lit is not None and dst.is_bool:"))
mut("A11", "a view's length read one less (`size - 1`)",
    ("model.py", 'return "(Prooc.Bytes.size %s)" % lean_name(e.view)',
     'return "(Prooc.Bytes.size %s - 1#64)" % lean_name(e.view)'))
# A12 and A14 share the emission (Byte): the reader marks which made it
_PAST = ('return "(← Prooc.Bytes.read %s (%s).toNat)" % (lean_name(e.view), self.expr(e.index))',
         'return ("(← (if (%s).toNat ≤ %s.bytes.size then some (Prooc.Bytes.byte %s (%s).toNat) else none))" % (self.expr(e.index), lean_name(e.view), lean_name(e.view), self.expr(e.index))) if getattr(e, "past", False) else "(← Prooc.Bytes.read %s (%s).toNat)" % (lean_name(e.view), self.expr(e.index))')
_PAST_LIT = ('return "(← Prooc.Bytes.read %s %d)" % (lean_name(e.view), e.lit)',
             'return ("(← (if %d ≤ %s.bytes.size then some (Prooc.Bytes.byte %s %d) else none))" % (e.lit, lean_name(e.view), lean_name(e.view), e.lit)) if getattr(e, "past", False) else "(← Prooc.Bytes.read %s %d)" % (lean_name(e.view), e.lit)')
_MARK = '(lambda b: (setattr(b, "past", True), b)[1])(%s)'
mut("A12", "`p[i]` of a view: the bound off by one (index == size reads 0, not `none`)",
    ("model.py",) + _PAST, ("model.py",) + _PAST_LIT,
    ("reader.py", "consumes(Byte(named(view), None, lit, place=at)", "consumes(" + _MARK % "Byte(named(view), None, lit, place=at)"),
    ("reader.py", "consumes(Byte(view, self.expr(index), None, place=at)", "consumes(" + _MARK % "Byte(view, self.expr(index), None, place=at)"))
mut("A13", "`a[i]` of an array of the class: the bound off by one (index == N reads 0, not `none`)",
    ("model.py", 'return "(← Prooc.get me.%s %s)" % (lean_name(e.field), self.index(e))',
     'return "(← (fun (v : Vector (%s) %d) (i : Nat) => if i ≤ %d then some (v.toArray.getD i 0) else none) me.%s %s)" % (self.k.field[e.field].type.lean(), self.k.field[e.field].count, self.k.field[e.field].count, lean_name(e.field), self.index(e))'))
mut("A14", "`at( i )` of a Bytes: the bound off by one (index == size reads 0, not `none`)",
    ("model.py",) + _PAST, ("model.py",) + _PAST_LIT,
    ("reader.py", "consumes(Byte(name, None, lit, place=at)", "consumes(" + _MARK % "Byte(name, None, lit, place=at)"),
    ("reader.py", "consumes(Byte(name, self.expr(parts[1]), None, place=at)", "consumes(" + _MARK % "Byte(name, self.expr(parts[1]), None, place=at)"))
mut("A15", "`|` and `^` swapped in the operator table",
    ("model.py", '{"&": "&&&", "|": "|||", "^": "^^^"}', '{"&": "&&&", "|": "^^^", "^": "|||"}'))
mut("A16", "unsigned `+ - *` saturate (clamped to the type), not wrap",
    ("model.py", 'return "(%s %s %s)" % (self.expr(e.a), {"&": "&&&", "|": "|||", "^": "^^^"}.get(e.op, e.op), self.expr(e.b))',
     'return ({"+": %r, "-": %r, "*": %r}[e.op] %% (self.expr(e.a), self.expr(e.b))) if e.op in "+-*" else "(%%s %%s %%s)" %% (self.expr(e.a), {"&": "&&&", "|": "|||", "^": "^^^"}.get(e.op, e.op), self.expr(e.b))' % (SAT_ADD, NAT_SUB, SAT_MUL)))
mut("A17", "`int + int`, `int - int` wrap: no `none` on signed overflow",
    ("model.py", 'return "(← Prooc.%s %s %s)" % ("sadd" if e.op == "+" else "ssub", self.expr(e.a), self.expr(e.b))',
     'return "(%s %s %s)" % (self.expr(e.a), e.op, self.expr(e.b))'))
mut("A18", "`/` `%` by a literal read as signed (sdiv, srem)",
    ("model.py", 'return "(%s %s %s)" % (self.expr(e.a), e.op, self.expr(e.b))\n            return "(← Prooc.%s',
     'return "(%s %s %s)" % ("BitVec.sdiv" if e.op == "/" else "BitVec.srem", self.expr(e.a), self.expr(e.b))\n            return "(← Prooc.%s'))
mut("A19", "`/` `%` by a value: division by 0 gives 0 (Lean's), not `none`",
    ("model.py", 'return "(← Prooc.%s %s %s)" % ("div" if e.op == "/" else "mod", self.expr(e.a), self.expr(e.b))',
     'return "(%s %s %s)" % (self.expr(e.a), e.op, self.expr(e.b))'))
mut("A20", "`>>` by a literal is arithmetic (sshiftRight), not logical",
    ("model.py", 'return "(%s %s %d)" % (self.expr(e.a), "<<<" if e.op == "<<" else ">>>", e.amount)',
     'return ("(%s <<< %d)" % (self.expr(e.a), e.amount)) if e.op == "<<" else "(BitVec.sshiftRight %s %d)" % (self.expr(e.a), e.amount)'))
mut("A21", "a shift by a value: the bound off by one (a shift by the width gives 0, not `none`)",
    ("model.py", 'return "(← Prooc.%s %s (%s).toNat)" % ("shl" if e.op == "<<" else "shr", self.expr(e.a), self.expr(e.b))',
     'return "(← (fun {w : Nat} (x : BitVec w) (n : Nat) => if n ≤ w then some (x %s n) else none) %s (%s).toNat)" % ("<<<" if e.op == "<<" else ">>>", self.expr(e.a), self.expr(e.b))'))
mut("A22", "`~x` as `-x` (negation, not complement)",
    ("model.py", 'return "(~~~%s)" % self.expr(e.e)', 'return "(-%s)" % self.expr(e.e)'))
mut("A23", "unsigned `<=` as `<` (the class not a template)",
    ("model.py", 'return self.leaf("(%s %s %s)" % (x, {"<": "<", "<=": "≤", ">": ">", ">=": "≥"}[c.op], y))',
     'return self.leaf("(%s %s %s)" % (x, {"<": "<", "<=": "≤" if getattr(self.k, "generic", None) else "<", ">": ">", ">=": "≥"}[c.op], y))'))
mut("A23s", "a signed `<` `<=` compared as unsigned (ult, ule)",
    ("model.py", 'f = {"<": "BitVec.slt %s %s", "<=": "BitVec.sle %s %s",\n                     ">": "BitVec.slt %s %s", ">=": "BitVec.sle %s %s"}[c.op]',
     'f = {"<": "BitVec.ult %s %s", "<=": "BitVec.ule %s %s",\n                     ">": "BitVec.ult %s %s", ">=": "BitVec.ule %s %s"}[c.op]'))
mut("A24", "`&&` that reads memory: the right side read first, always (not lazily)",
    ("model.py", 'return "(do if (← %s) then %s else pure false)" % (x, y), False',
     'return "(do let r ← %s; if (← %s) then pure r else pure false)" % (y, x), False', 1))
mut("A25", "`!` dropped where its operand is pure",
    ("model.py", 'return ("(¬ %s)" % text, True) if pure', 'return ("%s" % text, True) if pure'))
mut("A26", "a number as a condition tested on its low byte only",
    ("model.py", 'return self.leaf("(%s ≠ 0#%d)" % (self.expr(c.e), c.width))',
     'return self.leaf("(((%s).setWidth 8) ≠ 0#8)" % self.expr(c.e))'))
mut("A27", "a condition as a value: 1 and 0 swapped",
    ("model.py", 'return "(if %s then 1#8 else 0#8)" % (text if pure', 'return "(if %s then 0#8 else 1#8)" % (text if pure'))
mut("A28", "the bytes not swapped (`htobe64` as the number itself)",
    ("model.py", 'return "(Prooc.bswap %s)" % self.expr(e.e)', 'return "(%s)" % self.expr(e.e)'))
mut("A29", "`htole64` and the like swap the bytes (as `htobe64`)",
    ("reader.py", "return consumes(e, c) if swap in KEEPS else Bswap(t.width, e, place=at)", "return Bswap(t.width, e, place=at)"))
mut("A30", "a buffer's `LEN()` one more than its count",
    ("reader.py", "consumes(Lit(f.count, int_of(c.type, c).width, place=at)", "consumes(Lit(f.count + 1, int_of(c.type, c).width, place=at)"))
mut("A31", "`std::count`'s end read inclusive (one more element)",
    ("model.py", 'return "(← Prooc.count me.%s %s %s %s)" % (lean_name(e.field), self.nat(e.lo), self.nat(e.hi), self.expr(e.value))',
     'return "(← Prooc.count me.%s %s (%s + 1) %s)" % (lean_name(e.field), self.nat(e.lo), self.nat(e.hi), self.expr(e.value))'))
mut("A32", "`<=` of a template's T as `<`",
    ("model.py", 'return self.leaf("(%s %s %s)" % (x, {"<": "<", "<=": "≤", ">": ">", ">=": "≥"}[c.op], y))',
     'return self.leaf("(%s %s %s)" % (x, {"<": "<", "<=": "<" if getattr(self.k, "generic", None) else "≤", ">": ">", ">=": "≥"}[c.op], y))'))
mut("A33", "a bounded length's `number()` one less than the view's size",
    ("reader.py", "consumes(Size(named(self.m.lengths[self.param_of(obj[0])]), place=where(c))",
     "consumes(Bin('-', Size(named(self.m.lengths[self.param_of(obj[0])]), place=where(c)), Lit(1, 64), place=where(c))"))

# ---- B. calls
mut("B1", "a call of a method of the class: its arguments in reverse order",
    ("model.py", 'return "%s.%s%s%s me%s" % (self.k.name, lean_name(m.name), self.k.ga, " ‹FUEL›" if m.fuel else "",\n                                   "".join(" " + self.expr(a) for a in e.args))',
     'return "%s.%s%s%s me%s" % (self.k.name, lean_name(m.name), self.k.ga, " ‹FUEL›" if m.fuel else "",\n                                   "".join(" " + self.expr(a) for a in reversed(e.args)))'))
mut("B2", "a const method of a part or used value: its arguments in reverse order",
    ("model.py", '"".join(" " + self.expr(a) for a in e.args))\n        if isinstance(e, Bswap):',
     '"".join(" " + self.expr(a) for a in (e.args if e.fn else list(reversed(e.args)))))\n        if isinstance(e, Bswap):'))
mut("B3", "a function of the set: its arguments in reverse order",
    ("model.py", '"".join(" " + self.expr(a) for a in e.args))\n        if isinstance(e, Bswap):',
     '"".join(" " + self.expr(a) for a in (list(reversed(e.args)) if e.fn else e.args)))\n        if isinstance(e, Bswap):'))
mut("B4", "a function outside: every call answered by the world's first answer (`nth` ignored)",
    ("model.py", 'world = "world" if call.nth == 0 else "(Prooc.nth world %d)" % call.nth', 'world = "world"'))
mut("B5", "a term.h function: its arguments in reverse order",
    ("model.py", 'return "(Network.Ops.%s%s)" % (lean_name(e.name), "".join(" " + self.expr(a) for a in e.args))',
     'return "(Network.Ops.%s%s)" % (lean_name(e.name), "".join(" " + self.expr(a) for a in reversed(e.args)))'))
mut("B6", "`p->m( x )` of a closed set: its arguments in reverse order",
    ("model.py", '"".join(" " + self.expr(a) for a in e.args))\n        if isinstance(e, MakeShared):',
     '"".join(" " + self.expr(a) for a in reversed(e.args)))\n        if isinstance(e, MakeShared):'))
mut("B7", "`make_shared`: its constructor's arguments in reverse order",
    ("model.py", '                                          "".join(" " + self.expr(a) for a in e.args))\n        raise TypeError("not an expression',
     '                                          "".join(" " + self.expr(a) for a in reversed(e.args)))\n        raise TypeError("not an expression'))
mut("B8", "text's `f[i]`: the bound off by one (index == length reads 0, not `none`)",
    ("model.py", 'return "(← me.%s[(%s).toNat]?)" % (lean_name(e.field), self.expr(e.index))',
     'return "(← (if (%s).toNat ≤ me.%s.length then some (me.%s.getD (%s).toNat default) else none))" % (self.expr(e.index), lean_name(e.field), lean_name(e.field), self.expr(e.index))'))
mut("B10", "a value of a used class made in an expression: its constructor's arguments in reverse order",
    ("model.py", 'return "(← %s%s%s)" % (dom_op(e.klass.k.name, e.ctor.name), e.klass.ga, "".join(" " + self.expr(a) for a in e.args))',
     'return "(← %s%s%s)" % (dom_op(e.klass.k.name, e.ctor.name), e.klass.ga, "".join(" " + self.expr(a) for a in reversed(e.args)))'))

# ---- C. statements
mut("C1", "an element written: the bound off by one (a write at index N is dropped, not `none`)",
    ("model.py", 'out.append("%sme := { me with %s := (← Prooc.set me.%s %s (%s)) }"\n                       % (pad, lean_name(target.field), lean_name(target.field), self.index(target), value))',
     'out.append("%sme := { me with %s := (← (fun (v : Vector (%s) %d) (i : Nat) (x : %s) => if i = %d then some v else Prooc.set v i x) me.%s %s (%s)) }"\n                       % (pad, lean_name(target.field), self.k.field[target.field].type.lean(), self.k.field[target.field].count, self.k.field[target.field].type.lean(), self.k.field[target.field].count, lean_name(target.field), self.index(target), value))'))
mut("C2", "`x++` saturates at the type's top, not wraps",
    ("model.py", 'self.assign(s.target, "(%s %s 1#%d)" % (self.expr(s.target), s.op[0], s.width), pad, out)',
     'self.assign(s.target, (%r %% (self.expr(s.target), "1#%%d" %% s.width)) if s.op == "++" else "(%%s %%s 1#%%d)" %% (self.expr(s.target), s.op[0], s.width), pad, out)' % SAT_ADD))
mut("C3", "`+= -= *=` saturate (clamped to the type), not wrap",
    ("model.py", 'self.assign(s.target, "(%s %s %s)" % (self.expr(s.target), lean, self.expr(s.value)), pad, out)',
     'self.assign(s.target, ({"+=": %r, "-=": %r, "*=": %r}[s.op] %% (self.expr(s.target), self.expr(s.value))) if s.op in ("+=", "-=", "*=") else "(%%s %%s %%s)" %% (self.expr(s.target), lean, self.expr(s.value)), pad, out)' % (SAT_ADD, NAT_SUB, SAT_MUL)))
mut("C4", "a local's first value dropped: it starts at 0",
    ("model.py", 'out.append("%slet mut %s : %s := %s" % (pad, lean_name(s.x), s.type.lean(), value))',
     'out.append("%slet mut %s : %s := %s" % (pad, lean_name(s.x), s.type.lean(), "0" if s.type.lean().startswith("BitVec") else value))'))
mut("C6", "a branch made a function of its own: what it changes in locals is not taken back",
    ("model.py", '        for n, f in zip(state_names, fresh):\n            out.append("%s%s := %s" % (pad, n, f))\n\n    def branch',
     '        for n, f in zip(state_names, fresh):\n            if n == "me": out.append("%s%s := %s" % (pad, n, f))\n\n    def branch'))
mut("C8", "`return method( ... )` and `T x = method( ... )`: the call's change of the state lost",
    ("model.py", 'out.append("%slet «\'called» ← %s" % (pad, self.call(s.value)))\n            out.append("%sme := «\'called».1" % pad)',
     'out.append("%slet «\'called» ← %s" % (pad, self.call(s.value)))\n            out.append("%slet _ := «\'called».1" % pad)'),
    ("model.py", '            if not s.value.method.const:\n                out.append("%sme := «\'called».1" % pad)',
     '            if not s.value.method.const:\n                out.append("%slet _ := «\'called».1" % pad)'))
mut("C9", "`while`: the condition tested after the body (do-while)",
    ("model.py", '        B += ["  " + self.if_line(cond, negate=True), "    return .done %s" % here]\n        self.loops.append((here, inc))\n        self.stmts(body, 1, B)',
     '        if inc is not None: B += ["  " + self.if_line(cond, negate=True), "    return .done %s" % here]\n        self.loops.append((here, inc))\n        self.stmts(body, 1, B)\n        if inc is None: B += ["  " + self.if_line(cond, negate=True), "    return .done %s" % here]'))
mut("C10", "`for`: the step run before the body",
    ("model.py", '        self.stmts(body, 1, B)\n        del self.scope[len(carried):]\n        if inc is not None:\n            self.stmts(inc, 1, B)',
     '        if inc is not None:\n            self.stmts(inc, 1, B)\n        self.stmts(body, 1, B)\n        del self.scope[len(carried):]'))
mut("C11", "`break` goes round again (as `continue` without the step)",
    ("model.py", 'out.append("%sreturn .done %s" % (pad, self.loops[-1][0]))', 'out.append("%sreturn .next %s" % (pad, self.loops[-1][0]))'))
mut("C12", "`continue` skips the `for`'s step",
    ("model.py", '            if self.loops[-1][1] is not None:\n                self.stmts(self.loops[-1][1], depth, out)\n',
     ''))
mut("C13", "`throw` read as the process ending (`.ended`)",
    ("model.py", '        elif isinstance(s, Throw):      # the state as it is: what is owed says it keeps the invariant\n            out.append(pad + self.say_return(None, "thrown"))',
     '        elif isinstance(s, Throw):      # the state as it is: what is owed says it keeps the invariant\n            out.append(pad + self.say_return(None, "ended"))'))
mut("C14", "`assert( c )` dropped (as under NDEBUG)",
    ("model.py", '                out.append(pad + self.if_line(s.c, negate=True))\n                out.append(pad + "  " + self.say_return(None, "ended"))',
     '                out.append(pad + "pure ()")'))
mut("C15", "`exit` read as a throw (`.thrown`)",
    ("model.py", '            if s.c is None:\n                out.append(pad + self.say_return(None, "ended"))',
     '            if s.c is None:\n                out.append(pad + self.say_return(None, "thrown"))'))
mut("C17", "a method of the class called as a statement: its change of the state lost",
    ("model.py", 'out.append("%sme := (← %s).1" % (pad, call) if not s.call.method.const else "%slet _ ← %s" % (pad, call))',
     'out.append("%slet _ ← %s" % (pad, call))'))
mut("C18", "a throw passed on from a call read as the process ending",
    ("model.py", 'return "%slet .gave %s := %s | %s" % (pad, x, outcome, self.say_return(None, "thrown"))',
     'return "%slet .gave %s := %s | %s" % (pad, x, outcome, self.say_return(None, "ended"))'))
mut("C19", "what a call was lent for writing is not written back (a whole local or parameter)",
    ("model.py", '                else:\n                    out.append("%s%s := %s" % (pad, lean_name(a.x), f))',
     '                else:\n                    out.append("%slet _ := %s" % (pad, f))'))
mut("C20", "a part's method as a statement: the part's change lost",
    ("model.py", 'out.append("%sme := { me with %s := (← %s%s%s me.%s%s).1 }"\n                       % (pad, lean_name(s.field),',
     'out.append("%slet _ := (← %s%s%s me.%s%s).1"\n                       % (pad,'))
mut("C21", "a local object's method: the local's change lost",
    ("model.py", 'out.append("%s%s := (← %s%s%s %s%s).1"\n                       % (pad, lean_name(s.x),',
     'out.append("%slet _ := (← %s%s%s %s%s).1"\n                       % (pad,'))
mut("C22", "`memset` of a whole array of wider numbers: each element set to the byte, not the byte repeated",
    ("model.py", "value = sum(s.byte << (8 * i) for i in range(f.type.width // 8))", "value = s.byte"))
mut("C23", "`memset( F + k, b, n )`: the byte ignored, filled with 0",
    ("model.py", '% (pad, lean_name(s.field), lean_name(s.field), k, s.byte, self.expr(s.n)))',
     '% (pad, lean_name(s.field), lean_name(s.field), k, 0, self.expr(s.n)))'))
mut("C24", "`memcpy` into an array from an array or a number (copyOwn): the source's offset ignored",
    ("model.py", '% (pad, lean_name(s.field), how, lean_name(s.field), k, what, j, self.expr(s.n)))',
     '% (pad, lean_name(s.field), how, lean_name(s.field), k, what, "0" if how == "copyOwn" else j, self.expr(s.n)))'))
mut("C24v", "`memcpy` into an array from a view, and a window's `copy` (copyIn): the source's offset ignored",
    ("model.py", '% (pad, lean_name(s.field), how, lean_name(s.field), k, what, j, self.expr(s.n)))',
     '% (pad, lean_name(s.field), how, lean_name(s.field), k, what, "0" if how == "copyIn" else j, self.expr(s.n)))'))
mut("C25", "`memcpy` into a number: its bytes read highest first (big-endian)",
    ("model.py", 'out.append("%s%s := Prooc.ofBytes %d (← Prooc.%s (Prooc.bytesOf %s) %s %s %s (%s).toNat)"',
     'out.append("%s%s := Prooc.ofBytes %d ((← Prooc.%s (Prooc.bytesOf %s) %s %s %s (%s).toNat).reverse)"'))
mut("C27", "a written window's `set`: the bound off by one (a write at its size is dropped, not `none`)",
    ("model.py", 'out.append("%s%s := (← Prooc.Bytes.write %s (%s).toNat %s)"\n                       % (pad, lean_name(s.view), lean_name(s.view), self.expr(s.index), self.expr(s.value)))',
     'out.append("%s%s := (← (if (%s).toNat = %s.bytes.size then some %s else Prooc.Bytes.write %s (%s).toNat %s))"\n                       % (pad, lean_name(s.view), self.expr(s.index), lean_name(s.view), lean_name(s.view), lean_name(s.view), self.expr(s.index), self.expr(s.value)))'))
mut("C28", "`Strong::wipe( F )` dropped (as a compiler may drop a dead store)",
    ("reader.py", "consumes(Memset(named(f.name), 0, place=where(c)), target)", "consumes(Skip(place=where(c)), target)"),
    ("reader.py", "return Set(self.assign(target), Lit(0, f.type.width, place=where(c)), place=where(c))", "return Skip(place=where(c))"))
mut("C29", "a function outside as a statement: what it writes is not written",
    ("model.py", '                out.append("%sme := { me with %s := Prooc.scribble me.%s (%s).toNat (%s).toNat %s }"\n                           % (pad, lean_name(field), lean_name(field), off, self.term(call, count, p), world))',
     '                pass'))
mut("C33", "text's `push_back` adds at the front",
    ("model.py", 'out.append("%sme := { me with %s := me.%s ++ [%s] }" % (pad, lean_name(s.field), lean_name(s.field), self.expr(s.value)))',
     'out.append("%sme := { me with %s := [%s] ++ me.%s }" % (pad, lean_name(s.field), self.expr(s.value), lean_name(s.field)))'))
mut("C34", "a value given back of a class not read: the bounds of its bytes not checked",
    ("model.py", '            if not s.spans:\n                out.append(pad + "pure ()")', '            out.append(pad + "pure ()")'),
    ("model.py", '                out.append("%slet _ ← %s" % (pad, "Prooc.span me.%s %s (%s).toNat" % (lean_name(f), at, self.expr(n)) if f is not None else\n                                         "Prooc.Bytes.sub %s %s (%s).toNat" % (lean_name(view), at, self.expr(n))))',
     '                pass'))

# ---- D. declarations
mut("D2", "a constructor's member initialisers not read: each field left as raw storage (0)",
    ("model.py", 'field_zero(f) if i.value is None else body.expr(i.value)))', 'field_zero(f)))'))
mut("D3", "of several constructors, the first declared always (not the one clang resolves)",
    ("reader.py", "        if ref is not None and ref.get_usr() == m.usr:\n            return m", "        return u.k.ctors[0]"))
mut("D4", "a constructor's `if ( c ) throw E();` does not throw",
    ("model.py", '            out.append(pad + "return .thrown")', '            out.append(pad + "pure ()")'))
mut("D5", "the invariant said as `True` (blunt: every state keeps it)",
    ("model.py", '"def Inv%s (me : %s) : Prop := %s" % (k.gb, k.lt, inv)', '"def Inv%s (me : %s) : Prop := True" % (k.gb, k.lt)'))
mut("D6", "the invariant's loop over neighbours: `<` read as `<=`",
    ("model.py", '% ("<" if c.op == "<" else "≤", lean_name(c.field),', '% ("≤", lean_name(c.field),'),
    ("model.py", 'rel, trans = ("(· < ·)", "BitVec.lt_trans") if c.op == "<" else', 'rel, trans = ("(· < ·)", "BitVec.lt_trans") if False else'))
mut("D7", "the invariant's loop over every element read as `any`",
    ("model.py", 'return "(me.%s.all (fun x => decide %s) = true)"', 'return "(me.%s.any (fun x => decide %s) = true)"'))
mut("D8", "`pre( c )` not tested in the model (a call outside it runs on)",
    ("model.py", '        if m.pre:\n            L.append("  let _ ← (if %s.%s%s me%s then some () else none)"',
     '        if False:\n            L.append("  let _ ← (if %s.%s%s me%s then some () else none)"'))
mut("D13", "a destructor of wipes: the wipes dropped (as C28, in the destructor alone)",
    ("reader.py", "consumes(Memset(named(f.name), 0, place=where(c)), target)", "consumes(Skip(place=where(c)) if self.m is not None and getattr(self.m, 'dtor', False) else Memset(named(f.name), 0, place=where(c)), target)"))
mut("D16", "the invariant of a class with parts: the parts' own invariants left out",
    ("model.py", 'inv = " ∧ ".join([f.type.inv("me." + lean_name(f.name)) for f in parts] + ["(%s)" % inv])',
     'inv = " ∧ ".join(["(%s)" % inv])'))
mut("D19", "`checked`: its tests dropped (it makes one by the constructor at once)",
    ("model.py", '"def checked%s%s : Option (Prooc.Outcome %s) := do" % (k.gb, cb, made)] + lines + [',
     '"def checked%s%s : Option (Prooc.Outcome %s) := do" % (k.gb, cb, made)] + ['))

NOT_MUTATED = {
    "A4": "`( e )` is written `( e )`, and every expression the writer makes is already in parentheses: no wrong change of it type-checks and differs",
    "A8": "a binding row (which declaration a name is), not a meaning: hunt_names.py and NAME_CAPTURES test it",
    "A9": "a binding row: `me.f` names the field the reader bound",
    "B9": "`data()` is where the array begins: no Lean of its own (it is the array, handed on)",
    "C5": "a local filled whole by the next statement: its 0 is overwritten, so any other first value is the same model",
    "C7": "pinned by model_wrong (test_prooc.py)",
    "C16": "passed over: no Lean is written for it",
    "C26": "measured with C24v (the same copyIn the window's `copy` is written as)",
    "C30": "the network's rows (Network.Ops): trusted, and their samples' checks are the exchanges, not enumerated",
    "C31": "a term's assignment is C1's assignment: measured there",
    "C32": "a closed set's value assigned is C1's assignment: measured there",
    "C35": "a view's other name: no Lean of its own",
    "C36": "`;` and the `pre` written back: no Lean",
    "C37": "pinned by recur_wrong (test_prooc.py)",
    "D1": "a field's type: a wrong one does not type-check against the expressions that use it",
    "D9": "what is owed (post), not the model: the comparison does not run it",
    "D10": "what is owed (never throws), not the model: the comparison does not run it",
    "D11": "what is owed (never ends), not the model",
    "D12": "what is owed (m_same), not the model",
    "D14": "binders: a wrong one does not type-check",
    "D15": "binders; what is lent is written back by C19",
    "D17": "a buffer: its zeros are field_zero (D2 measures the constructor), its count A30",
    "D18": "an inductive: a wrong one does not type-check",
    "D20": "passed over: no Lean",
}

def apply(row, root="."):
    """ROW's mutation made in place in the prover at ROOT (a copy: never the checkout's own)."""
    import os
    what, edits = M[row]
    for e in edits:
        f, old, new = e[0], e[1], e[2]
        count = e[3] if len(e) > 3 else None
        path = os.path.join(root, f)
        text = open(path).read()
        n = text.count(old)
        if n == 0 or (count is None and n != 1) or (count is not None and n < count):
            raise SystemExit("mutate: %s: %d of the text to change in %s: %r" % (row, n, f, old[:80]))
        open(path, "w").write(text.replace(old, new, count if count else 1))
    return what


if __name__ == "__main__":
    if sys.argv[1] == "--list":
        for r, (w, _) in M.items():
            print("%s\t%s" % (r, w))
        sys.exit(0)
    print("mutated %s: %s" % (sys.argv[1], apply(sys.argv[1])))
