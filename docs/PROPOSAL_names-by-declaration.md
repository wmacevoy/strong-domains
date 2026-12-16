# Proposal: the prover binds every C++ name by Clang's declaration, not its spelling

Written by Claude Opus 5.5 on 2026-12-16, on the owner's decision of that day ("the prover resolves
C++ names by the compiler's (clang's) declarations, not by spelling"), branch `prover-names-by-decl`.
A spike of the reader (`prover/reader.py`) and what Clang gives; the change it proposes is on the
same branch.

## The family, one cause

Each of these was found by a review and fixed case by case; each was the reader taking a name by its
spelling where C++ binds it to another declaration: a kept name read in a later loop; a loop's bounds
reaching what follows; a made-up name (stem and number) equal to a program's; a shadowed loop
variable; a static local; `q::g` read as the local `g`; `q::take_in` given `take_in`'s contract; an
overload of a method outside; and, open, `q::bounds` read as the local `bounds`
(`docs/reviews/2026-12-15-fresh-review-name-hygiene-5.md`, 1: PROVED, divides by zero on call 100002).

The spike found more of the same shape in `reader.py`, none yet shown proving a false claim:
every table of a body's locals (`objects`, `made`, `views`, `raw`, `closed_locals`, `unread`,
`filled`) indexed by a use's spelling; a method of this class or of a used one found by its spelling
(`ready.get(ref.spelling)`), so an overload not read is taken for one that is; a used class found
by its spelling (`USED[decl.spelling]`), so `r::Bounds` is read as the `Bounds` the set proved; a
function of the set matched by its qualified spelling, so an overload of it in another header is
taken for it; the invariant's loop over text checking its bound by the variable's spelling
(`q::i < f.size()`); a method defined outside its class with its parameters named otherwise than
where it is declared (the body's `b` read as the declaration's `b`).

## What Clang gives (run, 2026-12-16)

- Every `DECL_REF_EXPR` and `MEMBER_REF_EXPR` has `referenced`: the declaration C++ bound it to.
  Cursors compare by `clang_equalCursors` and hash by `clang_hashCursor` (the Python binding's
  `==` and `hash`), so a declaration is a dictionary key. In a test file, `q::bounds`, the local
  `bounds`, `::x`, a `using q::x;` and a local `x` were each bound to their own declaration.
- A method's USR is the same at its declaration and its definition; a used class template's
  instance names its methods by the instance's USR, and `clang_getSpecializedCursorTemplate` gives
  the template's own method, whose USR is the one the reader recorded.
- A class's or function's USR found where it stands (subject.py) is its USR in the text read.

So Clang can give it: nothing here needs the JSON dump.

## The design

**Bind.** A body reader keeps one table, `bound`: declaration → (Lean name, param or local). It is
filled where a declaration is read, and nowhere else: the function's own parameters (of the
definition whose body is read) when the reader is made, each local at `declare`. Every use of a
local or a parameter is resolved by `local(c)` (the entry in `bound` of `c.referenced`, or a refusal);
every other table of locals is keyed by the declaration, not by a name. Fields: `c.referenced` must be
a field of this class (its semantic parent is the class read). Methods of this class and of a used
class, constructors and functions outside: by USR (the template's own, for an instance). A used class
and a function of the set: by the USR subject.py found where `uses` says it stands.

**Make apart.** A local's or a parameter's Lean name stays its spelling (the proofs read some of
them). It is unique where it is read because the reader refuses, at a declaration, any name already
declared and still in scope in that function (`declare`, now for every kind of local: numbers, terms,
objects, views, values made to be given back), the model's scopes are C++'s (a branch or a loop body
ends its names), fields are written `me.f`, and every name the model makes has a `'` in it or is one
of `OWN`, which no C++ name may be. With uses bound only through `bound`, a Lean name is written only
for the declaration C++ binds that use to: there is no list of shapes to keep up.

**Guard the guard.** A check in `test_prooc.py` reads `reader.py` and fails if a table of locals,
or the method tables, is indexed by a `.spelling` (seen failing on the code before).

**What the trusted part grows by.** `reader.py`: the table and its three helpers (about 40 lines),
the method lookup by USR (10), the class and function lookups by USR (10); `clang_edge.py`: none
(`clang_getSpecializedCursorTemplate` is already called). It shrinks by the spelling paths it replaces.

**Red cases.** Each member of the family, and `larger`, in `test_prooc.py`. A generator,
`hunt_code.py`, writes functions over a local object and a local number beside namespace objects,
namespace constants, static members, using-declarations, nested blocks and overloads of the same
spellings, and checks each against an oracle independent of the reader: which declaration each use
names is the generator's own (it writes `q::x` or a bare `x` where it knows C++'s lookup), and the
expected verdict follows from it (refused if any use names state outside; read otherwise), with the
model of a renamed copy (every outside name made distinct) the same text.

## Not done

Lean names made from the declaration (spelling plus a number per declaration): it would make
capture impossible even if a table were indexed wrongly, but changes every generated file and the
proofs that read the names, for no case the binding leaves open. Raised for the owner.
