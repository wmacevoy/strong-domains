"""
planted -- meaning bugs planted in the prover, one at a time, to measure prover/difftest.py
(docs/MEASURE_difftest.md; prover/difftest/measure.py applies them to a copy of prover/, never to it).

Each: (id, the meaning-table row, the file under prover/, old text, new text[, old, new]...). Each old
text must be in its file once, or the bug is not planted (measure.py says so: the prover moved, and
the bug is to be written again). CLASSES are of how a class is read and modelled, for difftest.py's
classes; CLAIMS of how a claims file is read (claims_reader.py) and made what is owed (claims.py), for
`difftest.py --claims`. Each is one that would let the prover say PROVED of something false, or prove
less: what the measure counts is whether the lane sees it, and how soon.
"""

CLASSES = [
    ("M1", "A13", "ProocCore.lean",
     "def get (v : Vector α n) (i : Nat) : Option α := v[i]?",
     "def get (v : Vector α n) (i : Nat) : Option α := v[i]? <|> (if i = n then v[0]? else none)"),
    ("M2", "A13", "ProocCore.lean",
     "  if h : i < n then some (v.set i x h) else none",
     "  if h : i < n then some (v.set i x h) else if i = n then some v else none"),
    ("M3", "A16", "model.py",
     '            return "(%s %s %s)" % (self.expr(e.a), {"&": "&&&", "|": "|||", "^": "^^^"}.get(e.op, e.op), self.expr(e.b))',
     '            if e.op == "+":\n'
     '                return "(if BitVec.uaddOverflow %s %s then BitVec.allOnes _ else %s + %s)" % (self.expr(e.a), self.expr(e.b), self.expr(e.a), self.expr(e.b))\n'
     '            return "(%s %s %s)" % (self.expr(e.a), {"&": "&&&", "|": "|||", "^": "^^^"}.get(e.op, e.op), self.expr(e.b))'),
    ("M4", "A23s", "model.py", "            if c.signed:\n", "            if False:\n"),
    ("M5", "A5", "cxxtypes.py", "    if dst.width > src.width and src.signed:", "    if False:"),
    ("M6", "A20", "model.py",
     'return "(%s %s %d)" % (self.expr(e.a), "<<<" if e.op == "<<" else ">>>", e.amount)',
     'return ("(%s <<< %d)" % (self.expr(e.a), e.amount)) if e.op == "<<" else "((%s).sshiftRight %d)" % (self.expr(e.a), e.amount)'),
    ("M7", "A21", "Prooc.lean",
     "def shr (x : BitVec w) (n : Nat) : Option (BitVec w) := if n < w then some (x >>> n) else none",
     "def shr (x : BitVec w) (n : Nat) : Option (BitVec w) := if n ≤ w then some (x >>> n) else none",
     "theorem shr_of_lt (x : BitVec w) (h : n < w) : shr x n = some (x >>> n) := by simp [shr, h]",
     "theorem shr_of_lt (x : BitVec w) (h : n < w) : shr x n = some (x >>> n) := by simp [shr, Nat.le_of_lt h]"),
    ("M8", "A19", "Prooc.lean",
     "def div (x y : BitVec w) : Option (BitVec w) := if y = 0 then none else some (x / y)",
     "def div (x y : BitVec w) : Option (BitVec w) := some (x / y)"),
    ("M9", "A26", "model.py",
     'return self.leaf("(%s ≠ 0#%d)" % (self.expr(c.e), c.width))',
     'return self.leaf("(((%s).setWidth 8) ≠ 0#8)" % (self.expr(c.e),))'),
    ("M10", "A10", "reader.py",
     "return Lit(self.constant(c), int_of(c.type, c).width, place=at)",
     "return Lit(self.constant(c) + 1, int_of(c.type, c).width, place=at)"),
    ("M11", "A1", "model.py",
     'return "%d#%d" % (e.value, e.width)',
     'return "%d#%d" % (e.value % (1 << (e.width - 1)), e.width)'),
    ("M12", "C4", "model.py",
     '            out.append("%slet mut %s : %s := %s" % (pad, lean_name(s.x), s.type.lean(), value))\n        elif isinstance(s, Ite):',
     '            out.append("%slet mut %s : %s := 0" % (pad, lean_name(s.x), s.type.lean()))\n        elif isinstance(s, Ite):'),
    ("M13", "D5", "model.py",
     "    if not pure:        # it calls a part's const method",
     "    inv, pure = \"True\", True\n    if not pure:        # it calls a part's const method"),
    ("M14", "C2", "model.py",
     'self.assign(s.target, "(%s %s 1#%d)" % (self.expr(s.target), s.op[0], s.width), pad, out)',
     'self.assign(s.target, "(%s %s 0#%d)" % (self.expr(s.target), s.op[0], s.width), pad, out)'),
    ("M15", "A25", "model.py",
     'return ("(¬ %s)" % text, True) if pure',
     'return ("(%s)" % text, True) if pure'),
    ("M16", "A23", "model.py",
     '{"<": "<", "<=": "≤", ">": ">", ">=": "≥"}[c.op]',
     '{"<": "<", "<=": "<", ">": ">", ">=": "≥"}[c.op]'),
    ("M17", "A6", "cxxtypes.py",
     '    return "((%s).setWidth %d)" % (text, dst.width)\n',
     '    if dst.width < src.width:\n'
     '        return "(if (%s).toNat < 2 ^ %d then (%s).setWidth %d else BitVec.allOnes %d)" % (text, dst.width, text, dst.width, dst.width)\n'
     '    return "((%s).setWidth %d)" % (text, dst.width)\n'),
    ("M18", "A15", "model.py",
     '{"&": "&&&", "|": "|||", "^": "^^^"}.get(e.op, e.op)',
     '{"&": "&&&", "|": "|||", "^": "|||"}.get(e.op, e.op)'),
    ("M19", "F8", "claims.py",
     'sign = {"<=": "≤", ">=": "≥", "==": "=", "!=": "≠"}.get(e.op, e.op)',
     'sign = {"<=": "≤", ">=": "≥", "==": "≤", "!=": "≠"}.get(e.op, e.op)'),
    ("M20", "F4", "claims.py",
     '"%s ≤ %s" % (x, self.number(s.bounds[1], None, []))]',
     '"%s < %s" % (x, self.number(s.bounds[1], None, []))]'),
]


CLAIMS = [
    # claims.py: what is owed
    ("C1", "F8", "claims.py",
     'sign = {"<=": "≤", ">=": "≥", "==": "=", "!=": "≠"}.get(e.op, e.op)',
     'sign = {"<=": "≤", ">=": "≥", "==": "≤", "!=": "≠"}.get(e.op, e.op)'),          # `==` owed as `<=`
    ("C2", "F4", "claims.py",
     '"%s ≤ %s" % (x, self.number(s.bounds[1], None, []))]',
     '"%s < %s" % (x, self.number(s.bounds[1], None, []))]'),                          # a loop's last value left out
    ("C3", "F4", "claims.py",
     'within = ["%s ≤ %s" % (self.number(s.bounds[0], None, []), x),',
     'within = ["%s < %s" % (self.number(s.bounds[0], None, []), x),'),                # a loop's first value left out
    ("C4", "F2", "claims.py",
     'return "(%s %s %s)" % (self.cond(e.a, state, gets, guard), "∧" if e.op == "&&" else "∨", self.cond(e.b, state, gets, guard))',
     'return "(%s %s %s)" % (self.cond(e.a, state, gets, guard), "∨", self.cond(e.b, state, gets, guard))'),   # `&&` owed as `||`
    ("C5", "F8", "claims.py",
     'sign = {"<=": "≤", ">=": "≥", "==": "=", "!=": "≠"}.get(e.op, e.op)',
     'sign = {"<=": "≤", ">=": "≥", "==": "=", "!=": "≠", "<": "≤"}.get(e.op, e.op)'),  # `<` owed as `<=`
    ("C6", "F2", "claims.py",
     'return "(¬ %s)" % self.cond(e.c, state, gets, False)',
     'return "(%s)" % self.cond(e.c, state, gets, False)'),                           # `!` dropped
    ("C7", "A15", "claims.py",
     '{"&": "&&&"}.get(e.op, e.op)',
     '{"&": "|||"}.get(e.op, e.op)'),                                                  # `&` owed as `|`
    ("C8", "A16", "claims.py",
     '{"&": "&&&"}.get(e.op, e.op)',
     '{"&": "&&&", "-": "+"}.get(e.op, e.op)'),                                        # `-` owed as `+`
    ("C9", "F2", "claims.py",
     'return "(if %s then %s else %s)" % (self.cond(e.c, state, gets, False), self.number(e.a, state, gets), self.number(e.b, state, gets))',
     'return "(if %s then %s else %s)" % (self.cond(e.c, state, gets, False), self.number(e.b, state, gets), self.number(e.a, state, gets))'),  # `?:` its two sides swapped
    # claims_reader.py: how the file is read
    ("R1", "F2", "claims_reader.py",
     'return self.made(Logic(op, self.cond(a, made), self.cond(b, made)), e)',
     'return self.made(Logic("||", self.cond(a, made), self.cond(b, made)), e)'),     # `&&` read as `||`
    ("R2", "F4", "claims_reader.py",
     'bounds = [Lit(0, 8), Lit(1, 8)]     # every bool',
     'bounds = [Lit(0, 8), Lit(0, 8)]     # every bool'),                               # all<bool>() is false alone
    ("R3", "F4", "claims_reader.py",
     'bounds = [self.number(bounds[0], w, frozenset()), self.number(bounds[1], w, frozenset())]',
     'bounds = [self.number(bounds[0], w, frozenset()), self.number(bounds[0], w, frozenset())]'),   # a loop at its first value alone
    ("R4", "F2", "claims_reader.py",
     'return self.made(LNot(self.cond(list(e.get_children())[0], made)), e)',
     'return self.cond(list(e.get_children())[0], made)'),                             # `!` dropped
    ("R5", "G13", "claims_reader.py",
     '# a const method that gives a bool: true where it gives other than 0 (a bool is a byte in the model)\n'
     '            return self.made(Cmp("!=", self.number(e, 8, made), Lit(0, 8), False), e)',
     '# a const method that gives a bool: true where it gives other than 0 (a bool is a byte in the model)\n'
     '            return self.made(Cmp("==", self.number(e, 8, made), Lit(0, 8), False), e)'),   # a method's bool read negated
    ("R6", "F3", "claims_reader.py",
     'args = [self.argument(a, p, made) for a, p in zip(s.get_arguments(), params)]',
     'args = [self.argument(a, p, made) for a, p in zip(s.get_arguments(), params)][::-1]'),   # a call's arguments reversed
    ("R7", "A1", "claims_reader.py",
     'return self.made(Lit(int(text, 0), t.width), e), t',
     'return self.made(Lit(int(text, 0) + 1, t.width), e), t'),                        # a literal read one more
    ("R8", "A16", "claims_reader.py",
     'return self.made(Bin(op, na, nb), e), t',
     'return self.made(Bin(op, nb, na), e), t'),                                       # `a - b` read as `b - a`
    ("R9", "F2", "claims_reader.py",
     'return self.made(Choose(self.cond(c, made), self.number(a, t.width, made), self.number(b, t.width, made)), e), t',
     'return self.made(Choose(self.cond(c, made), self.number(b, t.width, made), self.number(a, t.width, made)), e), t'),  # `?:` swapped
]

ALL = CLASSES + CLAIMS


def lane(bug):
    """The lane a bug is measured in: the claims' cases for a bug of the claims, else the classes'."""
    return "claims" if bug in CLAIMS else "classes"
