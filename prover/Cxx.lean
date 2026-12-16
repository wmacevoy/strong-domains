/-! What the C++ of the subset means, said once, in Lean (docs/QUEUE.md item 63; the owner's shape,
2026-12-16, docs/PROPOSAL_meaning-table.md *Decided*). Trusted: this file is where "this C++ means
that" is said, one definition a construct, each citing the clause of the standard it follows (C++20,
N4861; a reader checks each against the clause: the K4 left).

A method is here as a tree of its own words (`Method`), with no meaning but this file's: the reader
copies it out of what Clang read, and is not trusted for it. The kernel is asked two things of it
(gen/CReadingOwed.lean, written by prover/reading.py from Clang alone): printed back (`Method.tokens`),
it is the method's tokens, as Clang gives them, each name with the declaration Clang binds it to and
each declaration with its type (so the tree is the parse of those words: the printer puts in every
parenthesis C++'s grammar needs, so a tree of another shape prints other words); and `call` of it is
the model the generator wrote. So the model, and every proof about it, is of what this file says.

Undefined behaviour is `none`; so is anything this file does not say (a type or a construct outside
the family): either way the model must be `none` there too, and a model that is `none` is not proved
safe. Names are keyed by their declaration (its offset in the class's file), never by their spelling.

Family 1 (expressions and statements over unsigned numbers): integer literals, names of fields,
parameters and locals, `true`, `false`, `( )`, `!`, `~`, `* / % + - << >> < > <= >= == != & ^ | &&
||`; `x = e;`, `T x = e;`, `if`/`else`, `{ }`, `return`. No loops, calls, arrays or views yet. -/

namespace Cxx

/-- The types of the family. `i32` is `int`: what a literal is, and what a narrower number becomes
before arithmetic ([conv.prom]). -/
inductive Ty where
  | bool | u8 | u16 | u32 | u64 | i32
  deriving DecidableEq, Repr

/-- How prover/reading.py names a declaration's type, from Clang's canonical type. -/
def Ty.tag : Ty → String
  | .bool => "bool" | .u8 => "u8" | .u16 => "u16" | .u32 => "u32" | .u64 => "u64" | .i32 => "i32"

/-- A value, with its type. -/
inductive Val where
  | bool (b : Bool) | u8 (v : BitVec 8) | u16 (v : BitVec 16) | u32 (v : BitVec 32) | u64 (v : BitVec 64) | i32 (v : BitVec 32)

def Val.ty : Val → Ty
  | .bool _ => .bool | .u8 _ => .u8 | .u16 _ => .u16 | .u32 _ => .u32 | .u64 _ => .u64 | .i32 _ => .i32

/-- The value as 64 bits: an unsigned one or a bool with zeros above it, an `int` with its sign. -/
def Val.wide : Val → BitVec 64
  | .bool b => if b then 1#64 else 0#64
  | .u8 v => v.setWidth 64 | .u16 v => v.setWidth 64 | .u32 v => v.setWidth 64 | .u64 v => v
  | .i32 v => v.signExtend 64

/-- A conversion ([conv.integral]/3, C++20: to an integer type, the value congruent modulo 2^N; [conv.bool]:
to `bool`, zero is false and anything else true). A value of the type already is itself. -/
def Val.conv (t : Ty) (v : Val) : Val :=
  if v.ty = t then v else
  match t with
  | .bool => .bool (v.wide != 0#64)
  | .u8 => .u8 (v.wide.setWidth 8) | .u16 => .u16 (v.wide.setWidth 16)
  | .u32 => .u32 (v.wide.setWidth 32) | .u64 => .u64 v.wide
  | .i32 => .i32 (v.wide.setWidth 32)

/-- Integral promotion ([conv.prom]/1, /6): a `bool`, an 8- or 16-bit unsigned number becomes an `int`,
which holds every value of each. -/
def Val.promote (v : Val) : Val :=
  match v with
  | .bool _ | .u8 _ | .u16 _ => v.conv .i32
  | _ => v

/-- The usual arithmetic conversions ([expr.arith.conv]/1.5) of two promoted operands: one type, the
unsigned one where they differ in sign at the same width, else the wider. -/
def common : Ty → Ty → Ty
  | .u64, _ => .u64 | _, .u64 => .u64
  | .u32, _ => .u32 | _, .u32 => .u32
  | _, _ => .i32

/-- The two operands of an arithmetic, bitwise or comparison operator, promoted and brought to their
common type. -/
def arith (a b : Val) : Val × Val :=
  let a := a.promote
  let b := b.promote
  let t := common a.ty b.ty
  (a.conv t, b.conv t)

/-- A contextual conversion to `bool` ([conv.bool]; an `if`'s condition, an operand of `!`, `&&`, `||`). -/
def Val.truth (v : Val) : Bool :=
  match v.conv .bool with
  | .bool b => b
  | _ => false

inductive UnOp where
  | lnot | compl     -- `!`  `~`
  deriving DecidableEq

inductive BinOp where
  | mul | div | rem | add | sub | shl | shr | lt | gt | le | ge | eq | ne | band | bxor | bor | land | lor
  deriving DecidableEq

/-- `a op b` of two values of one type, after `arith` ([expr.mul], [expr.add], [expr.bit.and],
[expr.xor], [expr.or], [expr.rel], [expr.eq]). Unsigned: modulo 2^N ([basic.fundamental]/2). `int`:
undefined where the result is not an `int` ([expr.pre]/4). `/` and `%` by zero: undefined
([expr.mul]/4); `int`'s quotient is truncated toward zero, and its remainder has the dividend's sign. -/
def bin (op : BinOp) (a b : Val) : Option Val :=
  match op, a, b with
  | .add, .u32 x, .u32 y => some (.u32 (x + y)) | .add, .u64 x, .u64 y => some (.u64 (x + y))
  | .sub, .u32 x, .u32 y => some (.u32 (x - y)) | .sub, .u64 x, .u64 y => some (.u64 (x - y))
  | .mul, .u32 x, .u32 y => some (.u32 (x * y)) | .mul, .u64 x, .u64 y => some (.u64 (x * y))
  | .add, .i32 x, .i32 y => if x.saddOverflow y then none else some (.i32 (x + y))
  | .sub, .i32 x, .i32 y => if x.ssubOverflow y then none else some (.i32 (x - y))
  | .mul, .i32 x, .i32 y => if x.smulOverflow y then none else some (.i32 (x * y))
  | .div, .u32 x, .u32 y => if y = 0 then none else some (.u32 (x / y))
  | .div, .u64 x, .u64 y => if y = 0 then none else some (.u64 (x / y))
  | .rem, .u32 x, .u32 y => if y = 0 then none else some (.u32 (x % y))
  | .rem, .u64 x, .u64 y => if y = 0 then none else some (.u64 (x % y))
  | .div, .i32 x, .i32 y => if y = 0 ∨ x.sdivOverflow y then none else some (.i32 (x.sdiv y))
  | .rem, .i32 x, .i32 y => if y = 0 ∨ x.sdivOverflow y then none else some (.i32 (x.srem y))
  | .band, .u32 x, .u32 y => some (.u32 (x &&& y)) | .band, .u64 x, .u64 y => some (.u64 (x &&& y))
  | .band, .i32 x, .i32 y => some (.i32 (x &&& y))
  | .bor, .u32 x, .u32 y => some (.u32 (x ||| y)) | .bor, .u64 x, .u64 y => some (.u64 (x ||| y))
  | .bor, .i32 x, .i32 y => some (.i32 (x ||| y))
  | .bxor, .u32 x, .u32 y => some (.u32 (x ^^^ y)) | .bxor, .u64 x, .u64 y => some (.u64 (x ^^^ y))
  | .bxor, .i32 x, .i32 y => some (.i32 (x ^^^ y))
  | .lt, .u32 x, .u32 y => some (.bool (decide (x < y))) | .lt, .u64 x, .u64 y => some (.bool (decide (x < y)))
  | .gt, .u32 x, .u32 y => some (.bool (decide (x > y))) | .gt, .u64 x, .u64 y => some (.bool (decide (x > y)))
  | .le, .u32 x, .u32 y => some (.bool (decide (x ≤ y))) | .le, .u64 x, .u64 y => some (.bool (decide (x ≤ y)))
  | .ge, .u32 x, .u32 y => some (.bool (decide (x ≥ y))) | .ge, .u64 x, .u64 y => some (.bool (decide (x ≥ y)))
  | .eq, .u32 x, .u32 y => some (.bool (decide (x = y))) | .eq, .u64 x, .u64 y => some (.bool (decide (x = y)))
  | .ne, .u32 x, .u32 y => some (.bool (decide (x ≠ y))) | .ne, .u64 x, .u64 y => some (.bool (decide (x ≠ y)))
  | .lt, .i32 x, .i32 y => some (.bool (x.slt y)) | .gt, .i32 x, .i32 y => some (.bool (y.slt x))
  | .le, .i32 x, .i32 y => some (.bool (x.sle y)) | .ge, .i32 x, .i32 y => some (.bool (y.sle x))
  | .eq, .i32 x, .i32 y => some (.bool (decide (x = y))) | .ne, .i32 x, .i32 y => some (.bool (decide (x ≠ y)))
  | _, _, _ => none

/-- `a << b`, `a >> b` ([expr.shift]): each operand promoted alone, the result of the left's type;
undefined where the right is negative or not below the left's width. Unsigned: `<<` modulo 2^N, `>>`
the quotient by 2^b. `int` (C++20): `<<` the value congruent to a·2^b modulo 2^N, `>>` rounds down. -/
def shift (left : Bool) (a b : Val) : Option Val :=
  let n := b.promote
  let amount : Option Nat := match n with
    | .i32 v => if v.msb then none else some v.toNat
    | v => some v.wide.toNat
  match amount, a.promote with
  | some k, .u32 x => if k < 32 then some (.u32 (if left then x <<< k else x >>> k)) else none
  | some k, .u64 x => if k < 64 then some (.u64 (if left then x <<< k else x >>> k)) else none
  | some k, .i32 x => if k < 32 then some (.i32 (if left then x <<< k else x.sshiftRight k)) else none
  | _, _ => none

/-- An integer literal as written: decimal digits, no suffix. Its type is `int` where it fits there
([lex.icon]/2, Table 8); a larger one is not in the family. -/
def literal (n : Nat) : Option Val :=
  if n < 2147483648 then some (.i32 (BitVec.ofNat 32 n)) else none

/-- A name's slot: its declaration (the offset of its name in the class's file), its type, and its
value; `none` if declared and given none yet (to read it is undefined: [basic.indet]/2). -/
structure Slot where
  d : Nat
  t : Ty
  v : Option Val

abbrev Store := List Slot

def Store.find : Store → Nat → Option Slot
  | [], _ => none
  | s :: rest, d => if s.d = d then some s else Store.find rest d

def Store.put : Store → Nat → Val → Store
  | [], _, _ => []
  | s :: rest, d, x => if s.d = d then { s with v := some x } :: rest else s :: Store.put rest d x

/-- The state a method runs in: the object's fields, and its parameters and locals. -/
structure St where
  fields : Store
  locals : Store

/-- The slot of a declaration: a parameter or a local, else a field of the object. -/
def St.find (s : St) (d : Nat) : Option Slot :=
  match s.locals.find d with
  | some x => some x
  | none => s.fields.find d

inductive Expr where
  | lit (n : Nat)                          -- an integer literal
  | truth (b : Bool)                       -- `true`, `false`
  | name (word : String) (d : Nat)         -- a field, a parameter or a local, by its declaration
  | paren (e : Expr)
  | un (op : UnOp) (e : Expr)
  | bin (op : BinOp) (a b : Expr)

/-- What an expression is, of the state ([expr]). The operands of a binary operator other than `&&`
and `||` are both evaluated (their order does not matter here: the family's expressions change
nothing); `&&`, `||` evaluate the right only where the left does not decide ([expr.log.and], [expr.log.or]). -/
def eval (s : St) : Expr → Option Val
  | .lit n => literal n
  | .truth b => some (.bool b)
  | .name _ d => (s.find d).bind (·.v)
  | .paren e => eval s e
  | .un .lnot e => (eval s e).map fun v => .bool (!v.truth)
  | .un .compl e => (eval s e).bind fun v =>
      match v.promote with
      | .u32 x => some (.u32 (~~~x)) | .u64 x => some (.u64 (~~~x)) | .i32 x => some (.i32 (~~~x)) | _ => none
  | .bin .land a b => (eval s a).bind fun x => if x.truth then (eval s b).map fun y => .bool y.truth else some (.bool false)
  | .bin .lor a b => (eval s a).bind fun x => if x.truth then some (.bool true) else (eval s b).map fun y => .bool y.truth
  | .bin .shl a b => (eval s a).bind fun x => (eval s b).bind fun y => shift true x y
  | .bin .shr a b => (eval s a).bind fun x => (eval s b).bind fun y => shift false x y
  | .bin op a b => (eval s a).bind fun x => (eval s b).bind fun y => let p := arith x y; Cxx.bin op p.1 p.2

inductive Stmt where
  | skip
  | seq (a b : Stmt)
  | block (s : Stmt)
  | set (word : String) (d : Nat) (e : Expr)                                   -- `x = e;`
  | decl (type : List String) (word : String) (d : Nat) (t : Ty) (e : Expr)    -- `T x = e;`
  | ite (c : Expr) (t : Stmt) (hasElse : Bool) (e : Stmt)
  | ret (e : Option Expr)

/-- How a statement ends: it goes on, or the method has returned, with the fields as they then are. -/
inductive Flow where
  | go (s : St)
  | back (fields : Store) (v : Option Val)

def andThen (r : Option Flow) (next : St → Option Flow) : Option Flow :=
  match r with
  | some (.go s) => next s
  | r => r

/-- `x = e` ([expr.ass]/3): e converted to the type of x, stored in x's slot. -/
def assign (d : Nat) (e : Expr) (s : St) : Option Flow :=
  (eval s e).bind fun v =>
    match s.locals.find d with
    | some x => some (.go { s with locals := s.locals.put d (v.conv x.t) })
    | none => match s.fields.find d with
      | some x => some (.go { s with fields := s.fields.put d (v.conv x.t) })
      | none => none

/-- The end of a block: the locals declared in it are gone ([basic.scope.block]). -/
def leave (n : Nat) (r : Option Flow) : Option Flow :=
  match r with
  | some (.go s) => some (.go { s with locals := s.locals.take n })
  | r => r

/-- A statement, in a method whose result is of type `rt` (`none`: `void`) ([stmt]). `return e`
converts e to the result's type ([stmt.return]/2). -/
def exec (rt : Option Ty) : Stmt → St → Option Flow
  | .skip, s => some (.go s)
  | .seq a b, s => andThen (exec rt a s) (exec rt b)
  | .block a, s => leave s.locals.length (exec rt a s)
  | .set _ d e, s => assign d e s
  | .decl _ _ d t e, s => (eval s e).bind fun v =>
      if (s.locals.find d).isSome then none else some (.go { s with locals := s.locals ++ [⟨d, t, some (v.conv t)⟩] })
  | .ite c t hasElse e, s => (eval s c).bind fun v =>
      if v.truth then exec rt t s else if hasElse then exec rt e s else some (.go s)
  | .ret none, s => match rt with
      | none => some (.back s.fields none)
      | some _ => none
  | .ret (some e), s => match rt with
      | some t => (eval s e).bind fun v => some (.back s.fields (some (v.conv t)))
      | none => none

/-- A parameter: its type's words, its name, its declaration and type. -/
structure Param where
  type : List String
  word : String
  d : Nat
  t : Ty

/-- A method, or a constructor, or `invariant()`: as written, from its result's words to its body's
closing brace. `rt`, its result's type (`none`: `void`, or a constructor). `quals`, the words between
its parameters and its body (`const`, `noexcept`): said, and here given no meaning. -/
structure Method where
  result : List String
  name : String
  d : Nat
  rt : Option Ty
  params : List Param
  quals : List String
  body : Stmt

/-- The slots of a list of declarations, each given a value of its type; `none` if one is not. -/
def load : List (Nat × Ty) → List Val → Option Store
  | [], [] => some []
  | (d, t) :: ds, v :: vs => if v.ty = t then (load ds vs).map (⟨d, t, some v⟩ :: ·) else none
  | _, _ => none

/-- The value of each slot, in order; `none` if one has none. -/
def values : Store → Option (List Val)
  | [] => some []
  | s :: rest => s.v.bind fun v => (values rest).map (v :: ·)

/-- A call of method `m` of an object whose fields are declared as `fields` and hold `fv`, given
`args`: the fields after it, and what it gave back. To fall off the end of a method that is to give
something back is undefined ([stmt.return]/4). -/
def finish (void : Bool) : Option Flow → Option (List Val × Option Val)
  | some (.back f v) => (values f).map fun x => (x, v)
  | some (.go s) => if void then (values s.fields).map fun x => (x, none) else none
  | none => none

def call (fields : List (Nat × Ty)) (m : Method) (fv args : List Val) : Option (List Val × Option Val) :=
  (load fields fv).bind fun fs => (load (m.params.map fun p => (p.d, p.t)) args).bind fun ls =>
    finish m.rt.isNone (exec m.rt m.body ⟨fs, ls⟩)

/-- A constructor of no parameters run on fresh storage, each field declared and given no value
([dcl.init]/12: indeterminate): the fields it leaves; `none` if it leaves one with none. -/
def construct (fields : List (Nat × Ty)) (m : Method) : Option (List Val) :=
  (finish true (exec none m.body ⟨fields.map fun (d, t) => ⟨d, t, none⟩, []⟩)).map (·.1)

/-! The tree, written back as the words it was read from. A name is its word and, as reading.py
writes it, `@` and its declaration; a declaration is that and `:` and its type. Parentheses that the
tree has no `paren` for are put in wherever C++'s grammar ([expr], the precedence of its operators)
would read the words otherwise: so two trees of one text print it alike only if they are one parse. -/

def UnOp.word : UnOp → String
  | .lnot => "!" | .compl => "~"

def BinOp.word : BinOp → String
  | .mul => "*" | .div => "/" | .rem => "%" | .add => "+" | .sub => "-" | .shl => "<<" | .shr => ">>"
  | .lt => "<" | .gt => ">" | .le => "<=" | .ge => ">=" | .eq => "==" | .ne => "!="
  | .band => "&" | .bxor => "^" | .bor => "|" | .land => "&&" | .lor => "||"

/-- How tightly an operator binds: higher binds tighter. Every binary one is left-associative. -/
def BinOp.prec : BinOp → Nat
  | .mul | .div | .rem => 13 | .add | .sub => 12 | .shl | .shr => 11
  | .lt | .gt | .le | .ge => 9 | .eq | .ne => 8
  | .band => 7 | .bxor => 6 | .bor => 5 | .land => 4 | .lor => 3

/-- An expression's own tightness: a primary or a unary one binds tightest. -/
def Expr.prec : Expr → Nat
  | .bin op _ _ => op.prec
  | .un _ _ => 15
  | _ => 16

def wrap (need : Nat) (e : Expr) (ws : List String) : List String :=
  if e.prec < need then ["("] ++ ws ++ [")"] else ws

def Expr.tokens : Expr → List String
  | .lit n => [toString n]
  | .truth b => [if b then "true" else "false"]
  | .name x d => [x, "@" ++ toString d]
  | .paren e => ["("] ++ e.tokens ++ [")"]
  | .un op e => [op.word] ++ wrap 15 e e.tokens
  | .bin op a b => wrap op.prec a a.tokens ++ [op.word] ++ wrap (op.prec + 1) b b.tokens

def declared (word : String) (d : Nat) (t : String) : List String := [word, "@" ++ toString d ++ ":" ++ t]

/-- An `if` with no `else`, where an `else` follows it, would take that `else` ([stmt.if]/1): so,
there, its braces are printed (and are not in the text: such a tree is refused). -/
def Stmt.dangles : Stmt → Bool
  | .ite _ _ false _ => true
  | .ite _ _ true e => e.dangles
  | _ => false

/-- Words a tree may give that its meaning does not read: a type's words (the type itself is the
declaration's `:` tag, which Clang gives), and a method's qualifiers. Each is one of a few words that
no expression or statement of the family is made of, so no code can be hidden in them; any other
prints as a word no text has (the review of 2026-12-16: a `quals` that took the whole body). -/
def typeWords : List String :=
  ["bool", "void", "int", "unsigned", "signed", "char", "short", "long", "const", "std", "::",
   "uint8_t", "uint16_t", "uint32_t", "uint64_t", "int8_t", "int16_t", "int32_t", "int64_t"]

def qualWords : List String := ["const", "noexcept"]

def only (allowed : List String) (ws : List String) : List String :=
  ws.map fun w => if allowed.elem w then w else "⟨not one of the words allowed here⟩"

/-- A branch of an `if` is one statement ([stmt.if]/1): a tree that has a sequence, or nothing,
there prints as no text does (else `if (c) a; b;` would print alike as `a` and `b` both in the branch
and `b` after it: the review of 2026-12-16). -/
def branch (s : Stmt) (ws : List String) : List String :=
  match s with
  | .seq _ _ | .skip => ["⟨not one statement⟩"]
  | _ => ws

def Stmt.tokens : Stmt → List String
  | .skip => []
  | .seq a b => a.tokens ++ b.tokens
  | .block s => ["{"] ++ s.tokens ++ ["}"]
  | .set x d e => [x, "@" ++ toString d, "="] ++ e.tokens ++ [";"]
  | .decl type x d t e => only typeWords type ++ declared x d t.tag ++ ["="] ++ e.tokens ++ [";"]
  | .ite c t hasElse e =>
      ["if", "("] ++ c.tokens ++ [")"] ++
      (if hasElse then (if t.dangles then ["{"] ++ branch t t.tokens ++ ["}"] else branch t t.tokens) ++ ["else"] ++ branch e e.tokens
       else branch t t.tokens)
  | .ret none => ["return", ";"]
  | .ret (some e) => ["return"] ++ e.tokens ++ [";"]

def Param.tokens (p : Param) : List String := only typeWords p.type ++ declared p.word p.d p.t.tag

def Param.list : List Param → List String
  | [] => []
  | [p] => p.tokens
  | p :: ps => p.tokens ++ [","] ++ Param.list ps

def Method.tokens (m : Method) : List String :=
  only typeWords m.result ++ declared m.name m.d (match m.rt with | some t => t.tag | none => "void") ++
  ["("] ++ Param.list m.params ++ [")"] ++ only qualWords m.quals ++
  (match m.body with | .block _ => m.body.tokens | _ => ["⟨not a body⟩"])

/-! For the kernel to be shown that a tree's meaning is a model: unfold both, and take each branch on
both sides. -/

theorem andThen_go (s : St) (k : St → Option Flow) : andThen (some (.go s)) k = k s := rfl
theorem andThen_back (f : Store) (v : Option Val) (k : St → Option Flow) : andThen (some (.back f v)) k = some (.back f v) := rfl
theorem andThen_none (k : St → Option Flow) : andThen none k = none := rfl
theorem leave_go (n : Nat) (s : St) : leave n (some (.go s)) = some (.go { s with locals := s.locals.take n }) := rfl
theorem leave_back (n : Nat) (f : Store) (v : Option Val) : leave n (some (.back f v)) = some (.back f v) := rfl
theorem leave_none (n : Nat) : leave n none = none := rfl

theorem finish_go (v : Bool) (s : St) : finish v (some (.go s)) = if v then (values s.fields).map fun x => (x, none) else none := rfl
theorem finish_back (v : Bool) (f : Store) (r : Option Val) : finish v (some (.back f r)) = (values f).map fun x => (x, r) := rfl
theorem finish_none (v : Bool) : finish v none = none := rfl

theorem finish_ite [Decidable c] (v : Bool) (a b : Option Flow) :
    finish v (if c then a else b) = if c then finish v a else finish v b := by split <;> rfl

theorem bind_ite [Decidable c] (f : α → Option β) (a b : Option α) :
    Option.bind (if c then a else b) f = if c then Option.bind a f else Option.bind b f := by split <;> rfl

theorem map_ite [Decidable c] (f : α → β) (a b : Option α) :
    Option.map f (if c then a else b) = if c then Option.map f a else Option.map f b := by split <;> rfl

theorem andThen_ite [Decidable c] (a b : Option Flow) (k : St → Option Flow) :
    andThen (if c then a else b) k = if c then andThen a k else andThen b k := by split <;> rfl

theorem leave_ite [Decidable c] (n : Nat) (a b : Option Flow) :
    leave n (if c then a else b) = if c then leave n a else leave n b := by split <;> rfl

/-- `cxx_agree [the model's names]`: unfold the tree's meaning and the model, and compare. -/
macro "cxx_agree" "[" names:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (simp [Cxx.call, Cxx.construct, Cxx.load, Cxx.values, Cxx.exec, Cxx.andThen_go, Cxx.andThen_back, Cxx.andThen_none,
      Cxx.leave_go, Cxx.leave_back, Cxx.leave_none, Cxx.assign, Cxx.eval,
      Cxx.literal, Cxx.bin, Cxx.shift, Cxx.arith, Cxx.common, Cxx.Val.promote, Cxx.Val.conv, Cxx.Val.wide, Cxx.Val.ty,
      Cxx.Val.truth, Cxx.St.find, Cxx.Store.find, Cxx.Store.put, Cxx.finish_go, Cxx.finish_back, Cxx.finish_none, Cxx.finish_ite, Cxx.bind_ite, Cxx.map_ite, Cxx.andThen_ite,
      Cxx.leave_ite, $names,*]))

end Cxx
