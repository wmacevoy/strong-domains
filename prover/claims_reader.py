"""The reader of a proof file (model/forall.h; claims.py's docstring says what is read): Clang's
cursors in, the tree of cxx.py's last section out. Every question asked of Clang about a proof, and
every refusal of one, is here; claims.py writes what is owed from the tree and refuses nothing.

It reads in the order claims.py did when it wrote as it read, so that of a file with several faults
the first refused is the one it always was. That order is not the text's in one place: at a loop
over an object already made, every statement of the body is first asked what it is, and then what
a round hands to the next is read, before the body is.

Its own helpers, not reader.py's, where the two do not behave the same: `strip` sees through
parentheses and what changes no value, never a conversion, and `width` takes no int; a refusal says
the file and line, not the column. A conversion, written (`static_cast<T>( x )`, `T( x )`, `(T)x`)
or made by C++ unasked (a promotion, a narrowing where a value is handed on, a number made a bool),
is read as the conversion it is, to its type's width, or refused (docs/QUEUE.md item 69). A bool is a byte that is
0 or 1, as in the model (docs/QUEUE.md item 56, G13): `width` gives it 8, `true` is 1, and a loop over
all<bool>() is over 0 and 1 alone, as run small it is.

Nothing parsed is dropped (docs/QUEUE.md item 70): after a claim is read, every cursor of its body must
be consumed by a node of the tree read, or be one of five steps that change no value, each step's reason
checked from Clang's types; else the claim is refused (no_drop, and the notes above it).
"""

import os
import re

import clang.cindex as ci
from clang.cindex import CursorKind as K, TypeKind as TK

import accepted
import statement
from clang_edge import ASSERT_FAILS, NO_ASSERT, Unsupported, declared_at, directive_marks, in_system, operator_of, real, sole_initializer
from cxxtypes import Int
from cxx import walk
from cxx import (Bin, Cmp, Conv, Lit, LNot, Logic, Name,
                 AllBytes, AllOf, AllValues, Ask, AskInv, CallDo, CallFn, Choose, Do, LeavesNothing, Make, Proof, Prove, SeqByte, SeqSize, Window)

UNSIGNED = (TK.UCHAR, TK.USHORT, TK.UINT, TK.ULONG, TK.ULONGLONG)


class Refused(Exception):
    pass


def refuse(c, why):
    f = c.location.file
    raise Refused("%s:%d: %s" % (os.path.basename(f.name) if f else "?", c.location.line, why))


CASTS = (K.CXX_STATIC_CAST_EXPR, K.CXX_FUNCTIONAL_CAST_EXPR, K.CSTYLE_CAST_EXPR)
SIGNED = {TK.SCHAR: 8, TK.SHORT: 16, TK.INT: 32, TK.LONG: 64, TK.LONGLONG: 64}


def bare(t):
    """A type as Clang says it in full, without the `const` or `volatile` of its own: of a pointer,
    those after its `*` (`unsigned char *const`), not its pointee's (`const unsigned char *` is another
    type; a conversion to it is same_pointee's step, `const` alone, not `volatile`)."""
    t = t.get_canonical()
    s = t.spelling
    if t.kind == TK.POINTER:
        while s.endswith((" const", " volatile")):
            s = s.rsplit(" ", 1)[0]
        return t.kind, s
    while s.startswith(("const ", "volatile ")):
        s = s.split(" ", 1)[1]
    return t.kind, s


def only_child(e):
    ch = [c for c in e.get_children() if c.kind not in (K.TYPE_REF, K.NAMESPACE_REF, K.TEMPLATE_REF)]
    return ch[0] if len(ch) == 1 else None


def strip(e):
    """`e` without the parentheses around it and the nodes Clang makes that change no value: an
    implicit one (UNEXPOSED_EXPR) of its one child's own type, `const` aside. Clang makes an implicit
    node of a type other than its child's only where a value is converted (to read an lvalue, to add
    `const`, to keep a temporary, the type stays); so a conversion is never seen through here, and is
    read by `conversion` (docs/QUEUE.md item 69: `static_cast<uint8_t>( x )` was read as x)."""
    while True:
        x = only_child(e)
        if x is None or not (e.kind == K.PAREN_EXPR or (e.kind == K.UNEXPOSED_EXPR and bare(e.type) == bare(x.type))):
            return e
        e = x


REFERENCES = (TK.LVALUEREFERENCE, TK.RVALUEREFERENCE)


def to_reference(e):
    """Whether `e` is a cast in words to a reference type: `(T&) x`, `static_cast<T&>( x )`, `R( x )` of
    an R that names one. It reads x's bytes as a T, not x's value converted; Clang gives its type without
    the `&` (the fresh review of QUEUE item 70: `(bool&) b` is 0 at 256, and was read as b ≠ 0). Known
    by an `&` among the cast's own tokens (not its operand's), or a type it names that is a reference."""
    if e.kind not in CASTS:
        return False
    x = only_child(e)
    inner = (x.extent.start.offset, x.extent.end.offset) if x is not None else (0, 0)
    own = [t.spelling for t in e.get_tokens() if not inner[0] <= t.extent.start.offset < inner[1]]
    return "&" in own or "&&" in own or any(c.kind == K.TYPE_REF and c.type.get_canonical().kind in REFERENCES
                                            for c in e.get_children())


def conversion(e):
    """What a conversion converts: of a cast in words (static_cast, `T( x )`, `(T)x`), or an implicit
    node of another type than its child's; else None. Refused: a cast to a reference (to_reference)."""
    x = only_child(e)
    if x is None:
        return None
    if to_reference(e):
        refuse(e, "a cast to a reference (`%s`): it reads the bytes of what it is given as another type, "
                  "not its value converted; write `static_cast<T>( x )`" % " ".join(t.spelling for t in e.get_tokens()))
    if e.kind in CASTS or (e.kind == K.UNEXPOSED_EXPR and bare(e.type) != bare(x.type)):
        return x
    return None


def same_pointee(t, u):
    """Whether t and u are pointers to one type, `const` aside: a conversion between them keeps the
    address and reads nothing as another type, so it is a step (the owner, 2026-12-17, question 1 of
    docs/PROPOSAL_tree-shake.md: no general pointer cast). Not one: an array decayed to a pointer (its
    child is no pointer), to a base, to `void*`. Of a window's argument only the first is reachable today:
    every window type the class reader takes (reader.subarray_of, fixed_of, model/Bytes.hpp) is made of
    a pointer to (`const`) unsigned char, which no pointer to a class converts to, nor `void*` unasked."""
    t, u = t.get_canonical(), u.get_canonical()
    if t.kind != TK.POINTER or u.kind != TK.POINTER:
        return False
    def unconst(p):
        s = p.get_pointee().get_canonical().spelling
        return s[len("const "):] if s.startswith("const ") else s
    return unconst(t) == unconst(u)


def byte_vector(t):
    """Whether t, `const` and a reference aside, is the standard library's std::vector<unsigned char>,
    whose data() and size() the reader takes for the loop's bytes. By its declaration in a system header,
    not by its spelling: until 2026-12-17 any type whose spelling held `vector<unsigned char` was taken,
    and `Foo<std::vector<unsigned char>>`, made from each sequence, had its own data() read as the loop's
    bytes (QUEUE item 71, found with the window's pointer step)."""
    t = t.get_canonical()
    if t.kind in REFERENCES:
        t = t.get_pointee().get_canonical()
    d = t.get_declaration()
    return d.kind != K.NO_DECL_FOUND and d.spelling == "vector" and in_system(d.location) \
        and re.fullmatch(r"(const )?std::vector<unsigned char(, std::allocator<unsigned char>)?>", t.spelling) is not None


def made_by(e):
    """The call a loop's range is made by: `e` itself, through what changes no value and a functional
    cast of a class to itself (`every_bytes( 16 )`); not a call found anywhere under it (the review of
    docs/QUEUE.md item 69: `( all<uint32_t>( 0, 5 ), all<uint32_t>( 0, 9 ) )` was read as 0 to 5)."""
    e = strip(e)
    while e.kind == K.CXX_FUNCTIONAL_CAST_EXPR and only_child(e) is not None and bare(e.type) == bare(only_child(e).type):
        e = strip(only_child(e))
    return e


# The no-drop check (docs/PROPOSAL_tree-shake.md, docs/QUEUE.md item 70) ---------------------------------
# Every cursor of a claim's body is consumed, or is one of the steps below, or the claim is refused.
# Consumed: the reader made a node at it (ProofReader.made) and that node is in the tree the claim is
# read into; so a reading made and then set aside (item 69's cast, read and dropped) consumes nothing.
# A step is judged here, from Clang's types, never from what the reader did; each step's reason:
#   same type     a node of one child, of that child's type, `const` aside: a parenthesis, a read of a
#                 variable, a temporary kept, a cast to the type it has. The value is the child's.
#   same bits     a conversion between unsigned types of one width (a bool a byte that is 0 or 1), not
#                 into a bool from another type. The value is the child's.
#   widened to compare
#                 a conversion to a type at least as wide, of a value that is not negative, under a
#                 comparison (through other steps of these three): C++ compares the two converted values, and the
#                 reader compares the two values unconverted at a width that holds both (compare), the
#                 same for values not negative. (A step a comparison makes, not a node's own meaning: a
#                 place docs/QUEUE.md item 74 is to make compositional.)
#   same pointee  an implicit conversion between pointers to one type, `const` aside (same_pointee): the
#                 address kept, nothing read as another type. No other pointer conversion is a step (the
#                 owner, 2026-12-17, question 1 of docs/PROPOSAL_tree-shake.md: "no general pointer cast").
#   part of a type
#                 a reference to a type, template or namespace, or what stands in a declared type before
#                 the declared name (`bounded_of<uint32_t, 0, 100> b`): it is read as its parent's type,
#                 so it is consumed where that parent is.
# What stays assumed (the review's finding 5): that a node made at a cursor says what that cursor means
# (its operator, its value, its name), and that claims.py writes every part of every node in the tree.
# The first is what the witnesses (items 72, 73) test; the second is claims.py's, read, not checked here.

TYPE_PARTS = (K.TYPE_REF, K.TEMPLATE_REF, K.NAMESPACE_REF)
COMPARES = ("<=", "<", ">=", ">", "==", "!=")
STEPPED = CASTS + (K.UNEXPOSED_EXPR, K.PAREN_EXPR)


def kind_of(t):
    return t.get_canonical().kind


def not_negative(e):
    """Whether every value C++ gives `e` is not negative, by its type and how it is made: an unsigned
    number, a bool, an integer literal, or one of these converted to its own type or a wider one."""
    if kind_of(e.type) in UNSIGNED + (TK.BOOL,) or e.kind == K.INTEGER_LITERAL:
        return True
    x = only_child(e)
    return x is not None and e.kind in STEPPED and e.type.get_size() >= x.type.get_size() and not_negative(x)


def widening(c):
    """A conversion to a number at least as wide of a value that is not negative (not into a bool)."""
    x = only_child(c)
    return x is not None and c.kind in STEPPED and not to_reference(c) and (kind_of(c.type) in UNSIGNED or kind_of(c.type) in SIGNED) \
        and c.type.get_size() >= x.type.get_size() and not_negative(x)


def step(c, up):
    """The step `c` is (above), or None. `up`: the cursors above c, nearest last, each with why it
    stands (judged)."""
    x = only_child(c)
    if x is None or c.kind not in STEPPED:
        return None
    if bare(c.type) == bare(x.type):
        return "same type"
    if to_reference(c):
        return None
    if c.kind == K.UNEXPOSED_EXPR and same_pointee(c.type, x.type):
        return "same pointee"
    if c.kind == K.PAREN_EXPR:
        return None
    k, kx = kind_of(c.type), kind_of(x.type)
    if k in UNSIGNED + (TK.BOOL,) and kx in UNSIGNED + (TK.BOOL,) and c.type.get_size() == x.type.get_size() \
            and (k != TK.BOOL or kx == TK.BOOL):
        return "same bits"
    if widening(c):
        for p, why in reversed(up):
            if why == "consumed" and p.kind == K.BINARY_OPERATOR and operator_of(p) in COMPARES:
                return "widened to compare"
            if why not in ("same type", "same bits", "widened to compare"):
                break
    return None


def key(c):
    """A cursor, as one node of Clang's tree whatever way it was reached (libclang's `==` tells apart a
    call's argument from the same node reached as the call's child)."""
    return c.hash, c.kind, c.extent.start.offset, c.extent.end.offset


def opened(call):
    """Where the arguments of a call by a type's name begin: its first `(` or `{` outside the type's
    `< >` (a template's; libclang does not say where, of a call it has not resolved)."""
    depth = 0
    for t in call.get_tokens():
        depth += {"<": 1, ">": -1, ">>": -2}.get(t.spelling, 0)
        if depth == 0 and t.spelling in ("(", "{"):
            return t.extent.start.offset
    return -1


def in_type(c, up):
    """Whether `c` stands in a type as written, under a parent that stands: a reference to a type, a
    template or a namespace; in a declaration, before the declared name; of a call of a constructor, a
    child that is not one of its arguments (`all<bounded_of<T, A, B>>()`'s A and B: of a call in a
    template, which libclang leaves unresolved, one before its arguments begin); of a functional cast
    (`Strong::fixed<27, T>( ... )`), one before its `(`; or under one of these."""
    if not up or up[-1][1] is None or c.kind.is_attribute():
        return False        # (an attribute is not a type: `cleanup( f )` calls f at the scope's end)
    p, why = up[-1]
    if why == "part of a type" or c.kind in TYPE_PARTS or (p.kind == K.VAR_DECL and c.extent.end.offset <= p.location.offset):
        return True
    if p.kind == K.CXX_FUNCTIONAL_CAST_EXPR:
        return c.extent.end.offset <= opened(p)
    if p.kind != K.CALL_EXPR:
        return False
    if p.referenced is not None:
        return p.referenced.kind == K.CONSTRUCTOR and key(c) not in {key(a) for a in p.get_arguments()}
    return c.extent.end.offset <= opened(p)


def judged(c, up, used):
    """Why `c` may stand in a claim read: "consumed", "part of a type", a step's name (above); or None."""
    if key(c) in used:
        return "consumed"
    if in_type(c, up):
        return "part of a type"
    return step(c, up)


# What may stand, unread, under what a reader has read (a body, a claim, an invariant, ...): one list for
# both readers (this file's no_drop and reader.no_drop), each with why it changes nothing read. Every
# other cursor is consumed by a node of the tree read, or refused; and no attribute stands there at all
# (attribute_at). `python claims_reader.py --no-drop-table` prints it as prover/README.md shows it.
NO_DROP = {
    "consumed": ("both", "a node of the tree read was made of it"),
    "part of a type": ("both", "it stands in a type as written: a reference to a type, a template or a namespace; in a "
                               "declaration, before the declared name; a template's arguments (in_type); never an attribute"),
    "same type": ("both", "a conversion, cast or parenthesis whose type is its one child's, a reference's aside"),
    "same pointee": ("both", "C++'s own conversion of a pointer to a pointer to the same type, `const` aside"),
    "same bits": ("both", "a conversion between unsigned numbers (or bools) of one size, not of a number into a bool"),
    "widened to compare": ("both", "a widening of a number that is not negative, under a comparison, through steps alone"),
    "callee": ("the class reader", "the method or function a consumed call names, and C++'s pointer to it: the call's node says which"),
    "this of a member": ("the class reader", "`this`, under a consumed member it reaches: the member's node says this object's"),
}


def attribute_at(body):
    """The first token of an attribute in `body` (`[[ ]]` or `alignas`), or None: libclang shows a cursor
    for only some (the fresh review: `cleanup( free )` before a name was taken as its type), so the
    readers refuse each by its text. A compiler's own spelling (`__attribute__`, `__declspec`) is refused
    with every compiler's word, in every file read (accepted.KEYWORDS)."""
    toks = [t for t in body.get_tokens() if t.kind != ci.TokenKind.COMMENT]     # (`[ /* */ [` is `[[`: the review of QUEUE 104, 2)
    for i, t in enumerate(toks):
        if t.spelling == "alignas" or (t.spelling == "[" and i + 1 < len(toks) and toks[i + 1].spelling == "["):
            return t
    return None


def no_drop_table():
    out = ["| May stand unread (no_drop) | In | Why it changes nothing read |", "| --- | --- | --- |"]
    out += ["| %s | %s | %s |" % (k, who, why) for k, (who, why) in NO_DROP.items()]
    return "\n".join(out) + "\n"


# Every reader of C++ (the class reader, reader.py; this file's claims reader; an exchange's claims reader,
# exchange_claims.py) reads a body or a declaration through `held`, and through it alone: what NO_DROP and
# the storage classes ask is then asked of every route in (the Fable review of 2cf947c, findings 1 and 2:
# the exchange's claims reader had neither). test_prooc.py's `one_walk` holds it: every cursor any reader
# looks into, under a body, lies under a body `held` walked.
WALKED = []         # (test_prooc.py's one_walk: each body `held` was given, as (file, start, end) offsets)


def held(body, used, where, into, refuse, more=None):
    """Refused, by `refuse( cursor, why )`: under `body`, a cursor that is not in `used` (consumed) nor on
    NO_DROP for this reader (`more( c, up )`, the class reader's own steps, or None); any attribute
    (attribute_at); and any declaration that is static, extern or thread_local (made once, not each time
    the body runs, and kept outside it). `where`: what was read, for the message ("CLAIM( x )", "the body
    of m"); `into`: what it is read into ("owed", "in the model")."""
    WALKED.append((os.path.realpath(body.extent.start.file.name) if body.extent.start.file else "",
                   body.extent.start.offset, body.extent.end.offset))
    t = attribute_at(body)
    if t is not None:
        refuse(body, "in %s, an attribute (`%s`): what is read is read as written, and an attribute is not read" % (where, t.spelling))

    def check(c, up):
        if c.kind == K.VAR_DECL and (c.storage_class in (ci.StorageClass.STATIC, ci.StorageClass.EXTERN)
                                     or c.tls_kind != ci.TLSKind.NONE):
            refuse(c, "in %s, a static, extern or thread_local declaration: it is made once, not each time what "
                      "is read runs, and kept outside it" % where)
        if c.kind.is_statement():       # (its parts are what its kind's shape names: statement.py, QUEUE 125 and 127)
            try:
                statement.parts(c)
            except statement.Unread as e:
                refuse(c, "in %s, %s" % (where, e))
        why = judged(c, up, used)
        if why is None and more is not None:
            why = more(c, up)
        if why is None:
            text = " ".join(t.spelling for t in c.get_tokens()) or "(no text: made by C++ unasked)"
            refuse(c, "in %s, `%s` is parsed but read into nothing %s (%s, of type `%s`): every part of what is "
                      "read is read, or is a step that changes no value (docs/QUEUE.md items 70, 71)"
                      % (where, text, into, c.kind.name, c.type.spelling))
        for x in c.get_children():
            check(x, up + [(c, why)])
    check(body, [])


def no_drop(body, used, where):
    """A claim's body, through `held`: `where` the claim's name."""
    held(body, used, "CLAIM( %s )" % where, "owed", refuse)


def int_type(t, c):
    """A number's type in a claim, as an Int: unsigned, or a bool (a byte), or signed (an int a literal
    is, or a promotion makes); refused if it is none of them."""
    k = t.get_canonical().kind
    if k in SIGNED:
        return Int(SIGNED[k], True)
    return Int(width(t, c), False, k == TK.BOOL)


def at_least(v):
    """The fewest bits of 8, 16, 32 or 64 that hold v."""
    return next(w for w in (8, 16, 32, 64) if v < 1 << w)


def width(t, c):
    t = t.get_canonical()
    if t.kind == TK.BOOL:
        return 8
    if t.kind not in UNSIGNED:
        refuse(c, "a number that is not an unsigned integer (`%s`)" % t.spelling)
    return t.get_size() * 8


# model/forall.h's, by Clang's names for them: a function of their spelling elsewhere (in a namespace of
# the claims file's, say) is not them, and is read as any other call (fresh review, 2026-12-16)
HOLDS_USR = "c:@F@HOLDS#b#"
LEAVES_NOTHING_USR = "c:@FT@>1#Tleaves_nothing#&1t0.0#b#"


HOME = os.path.dirname(os.path.abspath(__file__))
_TRUSTED = {}


# The prover's own files a program may include, by directory: only these. Any other file under model/ or
# trusted/ is a file of the program's (a class of model/ is), held to every list: a file there is always
# equal to itself (the review of QUEUE 104, 4: model/Sneak.hpp, included, chose by `#ifdef __clang__`).
TRUSTED_FILES = {"model": ("forall.h", "runs.h", "Bytes.hpp"),     # (Bytes.hpp: the byte view, by hand; it tests PROOC_CHECKED)
                 "trusted": ("bounded.h", "caller.h", "frames.h", "subarray.h", "term.h", "throws.h", "wipe.h", "copy.h")}


def trusted(path, name=None):
    """Whether a file is one of the prover's own a claim is read against (model/forall.h, model/runs.h,
    trusted/term.h, ...), named `name` if given: by its bytes, as an adopter keeps exact copies, never by
    its name alone (a header of the program's named runs.h is not it: fresh review, 2026-12-16)."""
    base = os.path.basename(path)
    if name is not None and base != name:
        return False
    if path not in _TRUSTED:
        data = open(path, "rb").read()
        _TRUSTED[path] = any(base in names and open(os.path.join(HOME, d, base), "rb").read() == data
                             for d, names in TRUSTED_FILES.items())
    return _TRUSTED[path]


def own_header(path):
    """Whether a file is one of the headers of the prover's own a claims file may include, by its bytes:
    model/forall.h, model/runs.h, or one of trusted/ (not model/'s classes, which are samples)."""
    base = os.path.basename(path)
    there = os.path.join(HOME, "trusted", base)
    return (base in ("forall.h", "runs.h") and trusted(path, base)) or \
        (os.path.exists(there) and open(there, "rb").read() == open(path, "rb").read())


def of_trusted(decl, name, file):
    """Whether a declaration (a type's, or a function's) is the prover's `name` of `file`, or an
    instance of it: by where its template is declared, never its spelling alone."""
    if decl is None or decl.kind == K.NO_DECL_FOUND:
        return False
    t = ci.conf.lib.clang_getSpecializedCursorTemplate(decl)
    d = t if t is not None else decl
    return d.spelling == name and d.location.file is not None and trusted(d.location.file.name, file)


CLAIMS = ("CLAIM", "CLAIM_OF_EVERY", "PROOF")      # (PROOF: CLAIM's word before REQUIREMENTS_v4)


def inside_of(d):
    """The domain a declaration is inside of: the namespaces above the `imp` it is under (`Jugs::imp::DREGS`:
    ("Jugs",)), or None where it is under no `imp`."""
    spaces, p = [], d.semantic_parent
    while p is not None and p.kind != K.TRANSLATION_UNIT:
        if p.kind == K.NAMESPACE:
            spaces.insert(0, p.spelling)
        p = p.semantic_parent
    return tuple(spaces[:spaces.index("imp")]) if "imp" in spaces else None


def grammar(tu, source, files, needed=None, domain=None):
    """Refused: a claims file that is not, at file scope, only these (docs/PROPOSAL_allow-list.md):
        #include <H>         H a system header (not a file of the program's of that name)
        #include "F"         F the file a domain of the set was read from (`files`), or a header of the
                             prover's own, known by its bytes (model/forall.h, model/runs.h, trusted/*.h),
                             or a header a `needs` line of a member of the set names (`needed`, {file:
                             the names so needed}): of that one, where it is no file of the set, the
                             claims file names those constants and nothing else (ProofReader.number
                             reads one as its value)
        CLAIM( name ) { ... } and CLAIM_OF_EVERY( name, ( params ), ( at ) ) { ... }, forall.h's (or PROOF)
    Anything else is refused without being named: any other preprocessor line (`#define`, `#if`, ...),
    and whatever the lists of accepted.py do not hold (`_Pragma`, a trigraph); any declaration at file scope (a namespace, a using-declaration, a class, a function
    not made by CLAIM, a specialization, a member of a class defined out of line, ...); and, anywhere in
    the file, a macro expanded but the prover's own or a system header's of accepted.SYSTEM_MACROS, so that the text a person
    audits is the text read. Inside a claim, what is read is read() and refuses what it does not know.
    `tu` must be parsed with the detailed preprocessing record (claims.py, exchange_claims.py)."""
    here = os.path.realpath(source)
    allowed = {os.path.realpath(f) for f in files}
    needed = {os.path.realpath(f): set(names) for f, names in (needed or {}).items()}

    def mine(c):
        return c.location.file is not None and real(c.location.file.name) == here

    def no(line, why):
        raise Refused("%s:%d: %s: a claims file holds only #include <H> of a system header, #include \"F\" of a "
                      "file of the set or of the prover's own, and CLAIM or CLAIM_OF_EVERY" % (os.path.basename(here), line, why))

    # Its bytes, directives and tokens, by the lists (accepted.py): every directive an #include, of
    # <...> or "...", written whole on its line; no trigraph, no `_Pragma`, no compiler's own word.
    try:
        accepted.claims_file(tu, source)
    except Unsupported as e:
        raise Refused(str(e))
    size = os.path.getsize(source)
    toks = list(tu.get_tokens(extent=tu.get_extent(source, (0, size))))
    angled = {}
    for i, t in directive_marks(toks):
        angled[t.location.line] = toks[i + 2].spelling == "<"
    by_needs = set()    # the headers this file includes only because a `needs` line names them (no file of the set)
    claims = {}         # where each CLAIM begins, the one place a function may be declared at file scope: its name
    for c in tu.cursor.get_children():
        if not mine(c):
            continue
        if c.kind == K.MACRO_INSTANTIATION:
            if c.spelling in ("assert", "assert_perror"):
                no(c.location.line, NO_ASSERT)
            d = c.referenced
            f = d.location.file if d is not None else None
            if f is None or not ((in_system(d.location) and c.spelling in accepted.SYSTEM_MACROS) or own_header(f.name)):
                no(c.location.line, "the macro %s, not one of the system's listed (accepted.SYSTEM_MACROS) nor the prover's own" % c.spelling)
            if c.spelling in CLAIMS and trusted(f.name, "forall.h"):
                claims[c.extent.start.offset] = claim_name(c, no)
        elif c.kind == K.INCLUSION_DIRECTIVE:
            f = c.get_included_file()
            if f is None or c.location.line not in angled:
                no(c.location.line, "an #include not found")
            if angled[c.location.line]:
                if not in_system(ci.SourceLocation.from_position(tu, f, 1, 1)):
                    no(c.location.line, "#include <%s> of %s, not a system header" % (c.spelling, f.name))
            elif os.path.realpath(f.name) in needed and os.path.realpath(f.name) not in allowed:
                by_needs.add(os.path.realpath(f.name))
            elif os.path.realpath(f.name) not in allowed and not own_header(f.name):
                no(c.location.line, "#include \"%s\" of %s, not a file of the set nor of the prover's own, nor one a `needs` "
                                    "line of a member of the set names" % (c.spelling, f.name))
    # Of a header it includes only because a `needs` line names it (another domain's, and no file of the set), a
    # claims file names the constants so needed and nothing else: not its classes, its functions, another constant.
    # (A header it does not itself include, reached through a file of the set, is as it was: what a claim may
    # name of it is the reader's to say, and a consumer's claims name a needed type so.)
    for c in tu.cursor.get_children():
        for x in (c.walk_preorder() if mine(c) and c.kind not in (K.MACRO_INSTANTIATION, K.INCLUSION_DIRECTIVE) else ()):
            r = x.referenced if mine(x) and x.kind not in (K.NAMESPACE_REF, K.COMPOUND_STMT) else None
            f = os.path.realpath(r.location.file.name) if r is not None and r.location.file is not None else None
            # What is under a domain's `imp` is its inside, and a claims file of another domain names none of it: a
            # constant, a function, a class (the owner, 2027-01-01: "not ::imp is abi"). `domain`: the namespaces of
            # the class these claims are of (claims.py), whose own inside they may name.
            if domain is not None and r is not None and f is not None and not own_header(f) and not in_system(r.location):
                of = inside_of(r)
                if of is not None and of != tuple(domain):
                    no(x.location.line, "`%s`, which is under %s::imp: the inside of %s, which a claim does not name (of %s it names "
                                        "what is of its ABI: what is in its namespace and not under imp)"
                       % (r.spelling, "::".join(of), "::".join(of), "::".join(of)))
            if f in by_needs and not (r.kind == K.VAR_DECL and r.spelling in needed[f]):
                no(x.location.line, "`%s`, of %s, a header this file includes only because a `needs` line names it, for %s: "
                                    "of that header a claims file names the constants so needed and nothing else"
                   % (r.spelling, os.path.basename(f), ", ".join(sorted(needed[f]))))
    for c in tu.cursor.get_children():
        if not mine(c) or c.kind in (K.MACRO_INSTANTIATION, K.INCLUSION_DIRECTIVE):
            continue
        at = c.extent.start.offset
        if not (c.kind in (K.FUNCTION_DECL, K.FUNCTION_TEMPLATE) and at in claims and c.spelling == "claim_" + str(claims[at])):
            no(c.location.line, "%s `%s` at file scope" % (c.kind.name.lower().replace("_", " "), c.spelling))
        claims[at] = None       # (one function of each CLAIM)
        for v in c.walk_preorder():     # (an assert by any spelling: the library's failure call, QUEUE 103)
            if v.kind in (K.CALL_EXPR, K.DECL_REF_EXPR) and v.spelling in ASSERT_FAILS:
                no(v.location.line, NO_ASSERT)


def claim_name(m, no):
    """The name a CLAIM( name ), PROOF( name ) or CLAIM_OF_EVERY( name, ( params ), ( at ) ) is given,
    which must be one word, and each list in parentheses with no parentheses, braces or `;` in it: so a
    CLAIM declares one function, its claim, and nothing beside it (fresh review, 2026-12-16)."""
    toks = [t.spelling for t in m.get_tokens()]
    if len(toks) < 4 or toks[1] != "(" or toks[-1] != ")" or not re.match(r"^[A-Za-z_]\w*$", toks[2]):
        no(m.location.line, "a %s whose name is not one word" % m.spelling)
    if m.spelling != "CLAIM_OF_EVERY":
        if len(toks) != 4:
            no(m.location.line, "a %s( name ) with more than its name" % m.spelling)
        return toks[2]
    rest = toks[3:-1]       # , ( params ) , ( at )
    groups, i = [], 0
    while i < len(rest):
        if rest[i] != "," or i + 1 >= len(rest) or rest[i + 1] != "(":
            no(m.location.line, "a CLAIM_OF_EVERY that is not ( name, ( params ), ( at ) )")
        j = rest.index(")", i + 1) if ")" in rest[i + 1:] else len(rest)
        inner = rest[i + 2:j]
        if j == len(rest) or any(t in ("(", ")", "{", "}", ";") for t in inner):
            no(m.location.line, "a CLAIM_OF_EVERY whose lists are not plain")
        groups.append(inner)
        i = j + 1
    if len(groups) != 2:
        no(m.location.line, "a CLAIM_OF_EVERY that is not ( name, ( params ), ( at ) )")
    return toks[2]


def no_specializations(tu, set_usrs):
    """Refused: an explicit or partial specialization, outside the prover's own files, of a template of
    the set or of the prover's (bounded_of, all, leaves_nothing): the claim would be read against the
    template's model, and C++ would run the specialization (fresh review, 2026-12-16). In the claims
    file itself the grammar refuses it first; this is for the headers it includes, which the grammar
    does not reach. A member of a class template explicitly specialized for one instance (`template <>
    bool kept_of<uint32_t, 0, 100>::least() ...`) is one too: its template is the member, whose class is
    the set's (the Fable review of 2c30391, finding 2), so the template and each class around it are asked."""
    for c in tu.cursor.walk_preorder():
        if c.kind not in (K.CLASS_DECL, K.STRUCT_DECL, K.FUNCTION_DECL, K.CXX_METHOD, K.CLASS_TEMPLATE_PARTIAL_SPECIALIZATION,
                          K.CONSTRUCTOR, K.DESTRUCTOR, K.CONVERSION_FUNCTION, K.VAR_DECL, K.FUNCTION_TEMPLATE):
            continue
        t = ci.conf.lib.clang_getSpecializedCursorTemplate(c)
        if t is None or c.location.file is None or trusted(c.location.file.name):
            continue
        x = t
        while x is not None and x.kind not in (K.TRANSLATION_UNIT, K.NAMESPACE):     # (classes around it, not its namespace)
            if x.get_usr() in set_usrs or (x.location.file is not None and trusted(x.location.file.name)):
                refuse(c, "a specialization of `%s`, a template of the set or of the prover's own%s: a claim is read "
                          "against the template's model, never a specialization of it"
                          % (x.spelling, "" if x == t else " (its member `%s`)" % t.spelling))
            x = x.semantic_parent


def made_from(c):
    """Clang's name for a declaration; of an instance of a template, the template's own, which is what
    its file defines (and the set was read from)."""
    t = ci.conf.lib.clang_getSpecializedCursorTemplate(c)
    return (t if t is not None else c).get_usr()


def read(tu, source, klass, classes=None, functions=None, needed=None):
    """Each CLAIM( name ) of the file `source` (not of what it includes), read: a list of Proof.
    `klass` is the name the domain whose file this is is proved under. The proof is of a set of
    domains: that one, and those proved before it, `classes` and `functions`, each {Clang's name for
    its declaration (its USR, claims.py `the_set`): the name it is proved under}. It may make objects
    of any of those classes and call any of those functions: those very declarations, never another of
    their spelling."""
    here = os.path.realpath(source)
    classes = dict(classes or {})
    klass = klass[0] if isinstance(klass, tuple) else klass
    out = []
    for c in tu.cursor.get_children():
        if (c.kind in (K.FUNCTION_DECL, K.FUNCTION_TEMPLATE) and c.is_definition() and c.spelling.startswith("claim_")
                and c.location.file and os.path.realpath(c.location.file.name) == here):
            out.append(ProofReader(c, klass, classes, functions or {}, needed).read())
    return out


class ProofReader:
    """One CLAIM, read. `made`, handed down, is the set of the objects made where a thing is read
    (their declarations' USRs); one made in a loop is not, after it, as no round of that loop is
    known to have run."""

    def __init__(self, fn, klass, classes, functions, needed=None):
        self.fn, self.C = fn, klass
        self.needed = {os.path.realpath(f): set(names) for f, names in (needed or {}).items()}     # {a header: the constants `needs` lines name of it}
        self.classes = classes          # {a class's USR: the name it is proved under}
        self.functions = functions      # the same, of functions
        self.bytes = set()              # the loop variables that are sequences of bytes
        self.length = {}                # of those, each that has a length, every_bytes( n ): n
        self.objs = {}                  # each object's declaration's USR: (its name, its class, proved under)
        self.instances = {}             # of each object of a class template, by its name: (its type, its parameters' values)
        self.obj = None                 # (kept for what reads one object: the first made)
        self.generic = None             # of a claim of every instance (CLAIM_OF_EVERY): (its type's name, its values' names)
        if fn.kind == K.FUNCTION_TEMPLATE:
            self.generic = self.parameters(fn)
        # the names declared in each block open where a thing is read, outermost first: a name declared
        # again inside is refused, as what is owed reads a name by its spelling (fresh review, 2026-12-15, 2)
        self.scopes = [set([self.generic[0]] + self.generic[1]) if self.generic else set()]
        self.own = set()                # the USRs of what the claim itself declares: the only numbers it reads by name
        self.at = {}                    # of each node made, by id: (the node, the cursors it is made at), for no_drop

    def made(self, node, *at):
        """`node`, made at the cursors `at`: they are consumed if, and only if, it is in the tree read."""
        self.at.setdefault(id(node), (node, []))[1].extend(c for c in at if c is not None)
        return node

    def again(self, node, old, *at):
        """`node`, made of `old` read again (a literal at another width): at what old was made at, and `at`."""
        return self.made(node, *(self.at.get(id(old), (None, []))[1] + list(at)))

    @staticmethod
    def member(e):
        """Of a call of a method, `obj.m( ... )`: the member reference and the object it names."""
        ch = list(e.get_children())
        if ch and ch[0].kind == K.MEMBER_REF_EXPR and list(ch[0].get_children()):
            return [ch[0], strip(list(ch[0].get_children())[0])]
        return []

    @staticmethod
    def each(var):
        """Of a loop's variable, what C++ makes it each round of the range, unasked (`*__begin`): every
        cursor of its initializer, if none has text other than the loop's `:`; else none, so that what
        is written there is refused as not read (a conversion is refused before, by same_as_all)."""
        parts = [x for c in var.get_children() if c.extent.start.offset > var.location.offset for x in c.walk_preorder()]
        return parts if all([t.spelling for t in x.get_tokens()] == [":"] for x in parts) else []

    @staticmethod
    def callee(e):
        """Of a call of a function by its name, `f( ... )`: what names f, through the conversion C++ makes
        of a function to its address. Nothing else beside the arguments is the callee's."""
        args = list(e.get_arguments())
        out = []
        for c in e.get_children():
            if c in args:
                continue
            while c is not None and c.kind in (K.UNEXPOSED_EXPR, K.PAREN_EXPR):
                out.append(c)
                c = only_child(c)
            if c is not None and c.kind in (K.DECL_REF_EXPR, K.OVERLOADED_DECL_REF):
                # (in a template, a name not yet resolved: the DECL_REF_EXPR holds what it may name)
                out += [c] + [x for x in c.get_children() if x.kind == K.OVERLOADED_DECL_REF]
        return out

    def declare(self, c, name):
        if any(name in s for s in self.scopes):
            refuse(c, "`%s` is declared where a `%s` around it already is: a name that shadows another is not read "
                      "(choose another name)" % (name, name))
        self.scopes[-1].add(name)
        self.own.add(c.get_usr())

    def parameters(self, fn):
        """Of a claim of every instance, its parameters: `typename T` and then values of T, as a class
        template of the set takes them (bounded_of's). Of the claim's own names."""
        ps = [c for c in fn.get_children() if c.kind in (K.TEMPLATE_TYPE_PARAMETER, K.TEMPLATE_NON_TYPE_PARAMETER, K.TEMPLATE_TEMPLATE_PARAMETER)]
        if not ps or ps[0].kind != K.TEMPLATE_TYPE_PARAMETER or len(ps) < 2 \
                or any(p.kind != K.TEMPLATE_NON_TYPE_PARAMETER or p.type.spelling != ps[0].spelling for p in ps[1:]):
            refuse(fn, "a claim of every instance whose parameters are not `typename T` and then values of T")
        return ps[0].spelling, [p.spelling for p in ps[1:]]

    def set_names(self):
        return ", ".join(sorted(set(self.classes.values()) | set(self.functions.values())))

    # numbers ------------------------------------------------------------------------------------
    def instance(self, var):
        """Of an object of a class template (`bounded<0, 100, uint32_t>`), the instance it is of:
        its type, unsigned, and the values of its other parameters, in the template's order. In a claim
        of every instance, the instance is the claim's own parameters, in their order."""
        t = var.type.get_canonical()
        n = t.get_num_template_arguments()
        if self.generic:
            T, vs = self.generic
            # (canonical, the claim's type is `type-parameter-0-0`, whatever its name or the alias it is written with)
            inner = t.spelling[t.spelling.index("<") + 1:t.spelling.rindex(">")] if "<" in t.spelling else ""
            if [a.strip() for a in inner.split(",")] != ["type-parameter-0-0"] + vs:
                refuse(var, "in a claim of every instance, an object that is not of the class at the claim's own "
                            "parameters, in their order (`%s<%s>`)" % (t.get_declaration().spelling, ", ".join([T] + vs)))
            self.instances[var.spelling] = (T, "".join(" " + v for v in vs))
            return
        if n <= 0:
            return
        T = t.get_template_argument_type(0)
        w = width(T, var)
        # (this libclang gives a type's template arguments' values only as text: `bounded_of<unsigned int, 0, 100>`)
        inner = t.spelling[t.spelling.index("<") + 1:t.spelling.rindex(">")]
        args = [a.strip().lower().rstrip("ul") for a in inner.split(",")][1:]
        if len(args) != n - 1 or not all(re.fullmatch(r"-?\d+", a) for a in args):
            refuse(var, "a class template's instance whose parameters are not numbers written out (`%s`)" % t.spelling)
        got = ("BitVec %d" % w, "".join(" %d#%d" % (int(a) % (1 << w), w) for a in args))
        if self.instances.get(var.spelling, got) != got:
            # (what is owed reads an object's instance by its name, one for the whole claim)
            refuse(var, "`%s` names objects of two instances in one claim: give each its own name" % var.spelling)
        self.instances[var.spelling] = got

    def number(self, e, w, made):
        """A number, as C++ makes it: of its own type's width, which must be `w` where w is given."""
        if self.generic:
            return self.number_of_every(strip(e), made)
        n, t = self.value(e, made)
        if w is not None and t.width != w:
            refuse(e, "a number of %d bits where one of %d is read" % (t.width, w))
        return n

    def value(self, e, made):
        """(the node, its type as an Int) of a number. Every value it gives is one C++ gives there, at
        its type's width; one of a signed type is not negative (a literal, or an unsigned number made
        an int by C++), so it is read as unsigned."""
        e = strip(e)
        x = conversion(e)
        if x is not None:
            # a conversion: to an unsigned type (or a bool) it is exact, as the class reader's (A5); to a
            # signed type only where C++ makes it unasked of a value that fits (a promotion), so that no
            # value read is negative
            dst = int_type(e.type, e)
            n, src = self.value(x, made)
            if dst.signed and (e.kind != K.UNEXPOSED_EXPR or src.width > dst.width or (src.width == dst.width and not src.signed)):
                refuse(e, "a conversion to a signed type (`%s`): a number of a claim is unsigned" % e.type.spelling)
            if isinstance(n, Lit):
                return self.again(Lit((1 if n.value else 0) if dst.is_bool else n.value % (1 << dst.width), dst.width), n, e), dst
            if src.width == dst.width and (src.is_bool or not dst.is_bool):
                return n, dst       # (the same bits: a value not negative of a signed type, or a bool as a byte)
            return self.made(Conv(src, dst, n, cast=e.kind != K.UNEXPOSED_EXPR), e), dst
        t = int_type(e.type, e)
        if t.signed and e.kind != K.INTEGER_LITERAL:
            refuse(e, "a number of a signed type (`%s`) that is not a literal: a number of a claim is unsigned" % e.type.spelling)
        if e.kind == K.INTEGER_LITERAL:
            text = "".join(t.spelling for t in e.get_tokens()).lower().rstrip("ul")
            return self.made(Lit(int(text, 0), t.width), e), t
        if e.kind == K.CXX_BOOL_LITERAL_EXPR:
            return self.made(Lit(1 if next(iter(e.get_tokens())).spelling == "true" else 0, 8), e), t
        if e.kind == K.DECL_REF_EXPR and e.referenced.kind == K.VAR_DECL and e.referenced.get_usr() not in self.objs:
            # a name is written by its spelling, so it must be one the claim declares: `q::x` or a global
            # `x` would be read as the claim's own `x` (fresh review of the name hygiene, 2026-12-15, 1)
            if self.needs(e.referenced):       # a constant a `needs` line of a member of the set names: its value
                return self.made(Lit(self.constant(e) % (1 << t.width), t.width), e), t
            if e.referenced.get_usr() not in self.own:
                refuse(e, "`%s`, a number not declared in the claim where it is read (a loop's variable or a kept result, declared "
                          "before; what a loop's body ends by saying is read at the loop, before the body): write its value" % e.spelling)
            return self.made(Name(e.spelling, "var", decl=declared_at(e.referenced)), e), t
        if e.kind == K.CALL_EXPR and e.referenced is not None and e.referenced.spelling == "size":
            ch = list(e.get_children())
            on = strip(list(ch[0].get_children())[0]) if ch and ch[0].kind == K.MEMBER_REF_EXPR and list(ch[0].get_children()) else None
            if on is not None and on.kind == K.DECL_REF_EXPR and on.referenced.get_usr() in self.bytes:
                return self.made(SeqSize(on.spelling), e, *self.member(e)), t
        if e.kind == K.CALL_EXPR and e.referenced is not None and e.referenced.spelling == "operator[]":
            ch = [strip(x) for x in e.get_children()]
            if len(ch) != 3 or ch[0].kind != K.DECL_REF_EXPR or ch[0].referenced.get_usr() not in self.bytes:
                refuse(e, "`[ i ]` of something that is not a loop's sequence of bytes")
            return self.made(SeqByte(ch[0].spelling, self.number(list(e.get_children())[2], 64, made)), e, ch[0], *self.callee(e)), t
        if e.kind == K.CALL_EXPR and e.referenced is not None and e.referenced.kind == K.FUNCTION_DECL:
            f = made_from(e.referenced)
            if f not in self.functions:
                refuse(e, "a call of `%s`, which is not a function of the set proved before this file (%s), as C++ "
                          "binds it" % (e.referenced.spelling, self.set_names()))
            params = list(e.referenced.get_arguments())
            return self.made(CallFn(self.functions[f], [self.lent(a, p, made) for a, p in zip(e.get_arguments(), params)]), e, *self.callee(e)), t
        if e.kind == K.CALL_EXPR:
            m, obj = self.method(e)
            if not m.is_const_method():
                refuse(e, "in a condition, a method that is not const")
            if obj not in made:
                refuse(e, "the object is asked something before it is made")
            params = list(m.get_arguments())
            args = [self.argument(a, p, made) for a, p in zip(e.get_arguments(), params)]     # a number, or a window
            return self.made(Ask(m.spelling, *self.objs[obj][:1], self.objs[obj][1], args or None), e, *self.member(e)), t
        if e.kind == K.CONDITIONAL_OPERATOR:
            c, a, b = list(e.get_children())
            return self.made(Choose(self.cond(c, made), self.number(a, t.width, made), self.number(b, t.width, made)), e), t
        if e.kind == K.BINARY_OPERATOR and operator_of(e) in ("+", "-", "%", "&"):
            # arithmetic on one unsigned type, as C++ does it: modulo 2^w, which BitVec is. Of 32 bits
            # or more only: a narrower one is promoted to int first, which is signed. And `%` by a
            # literal that is not 0: by 0, C++ is undefined, and BitVec's says x.
            op = operator_of(e)
            bw = width(e.type, e)
            if bw < 32:
                refuse(e, "arithmetic on a number narrower than 32 bits (C++ makes it an int first)")
            a, b = list(e.get_children())
            na, nb = self.number(a, bw, made), self.number(b, bw, made)
            if op == "%" and not (isinstance(nb, Lit) and nb.value != 0):
                refuse(e, "`%` by other than a number written out that is not 0")
            return self.made(Bin(op, na, nb), e), t
        refuse(e, "a number this does not read (a loop's variable, a literal, a const method of an object, a function of the set, `?:`, + - % & of them, a conversion of one)")

    def compare(self, op, a, b, made):
        """`a op b` of two numbers. C++ compares them as one type, to which each is converted; as no
        value read is negative, that is comparing their values: so each is read without the conversions
        that widen it, and compared at the widest width either needs, the narrower widened there (as the
        statement was written before these were read, where that was exact)."""
        sides = []
        for x in (a, b):
            n, t = self.value(x, made)
            while isinstance(n, Conv) and n.dst.width >= n.src.width and not n.dst.is_bool:
                n, t = n.e, n.src
            sides.append((n, at_least(n.value) if isinstance(n, Lit) else t.width, t))
        w = max(need for _, need, _ in sides)
        out = []
        for n, need, t in sides:
            if isinstance(n, Lit):
                out.append(self.again(Lit(n.value, w), n))
            elif t.width < w:
                out.append(Conv(t, Int(w), n))
            else:
                out.append(n)
        return Cmp(op, out[0], out[1], False)

    def number_of_every(self, e, made):
        """A number of a claim of every instance: a value of T, all that is known of which is how two
        compare by `<=`. One of the claim's parameters, or what a const method of an object that takes
        nothing and gives a T gives."""
        T, vs = self.generic
        if e.kind == K.DECL_REF_EXPR and e.referenced is not None and e.referenced.kind == K.TEMPLATE_NON_TYPE_PARAMETER \
                and e.spelling in vs:
            return self.made(Name(e.spelling, "var", decl=declared_at(e.referenced)), e)
        if e.kind == K.CALL_EXPR and e.referenced is None:
            m, obj = self.method_of_every(e)
            params = [p for p in m.semantic_parent.get_children() if p.kind == K.TEMPLATE_TYPE_PARAMETER]
            if not m.is_const_method() or list(m.get_arguments()) or not params \
                    or m.result_type.spelling != params[0].spelling:
                refuse(e, "in a claim of every instance, a method that is not const, takes something, or gives other than T (not yet)")
            if obj not in made:
                refuse(e, "the object is asked something before it is made")
            return self.made(Ask(m.spelling, *self.objs[obj][:1], self.objs[obj][1], None), e, *self.member(e))
        refuse(e, "in a claim of every instance, a number that is not one of its parameters (%s) or what a const "
                  "method of an object gives" % ", ".join(vs))

    def method_of_every(self, e):
        """In a claim of every instance, Clang does not say which method a call is of (its object's
        type is not yet known): the method of the class template of that name, and the object's USR."""
        ch = list(e.get_children())
        if not ch or ch[0].kind != K.MEMBER_REF_EXPR or not list(ch[0].get_children()):
            refuse(e, "a call that is not of a method of an object of the set (%s)" % self.set_names())
        on = strip(list(ch[0].get_children())[0])
        name = list(ch[0].get_tokens())[-1].spelling
        if on.kind != K.DECL_REF_EXPR or on.referenced is None or on.referenced.get_usr() not in self.objs:
            refuse(e, "a call that is not of a method of an object of the set (%s)" % self.set_names())
        klass = on.referenced.type.get_canonical().get_declaration()
        ms = [m for m in klass.get_children() if m.kind == K.CXX_METHOD and m.spelling == name]
        if len(ms) != 1:
            refuse(e, "a call of `%s`, which is not one method of the class template" % name)
        return ms[0], on.referenced.get_usr()

    def lent(self, a, p, made):
        """What a function of the set is handed: a number; or, for a parameter that is a value of a
        class by `const T&` (lent for the call, read), an object of the claim, made before it, as
        it is. A `T&` (lent for writing) is not yet read here: what the call leaves it would be kept."""
        t = p.type.get_canonical()
        if t.kind == TK.LVALUEREFERENCE:
            if not t.get_pointee().is_const_qualified():
                refuse(a, "a function handed something to write (`T&`), in a claim (not yet)")
            t = t.get_pointee().get_canonical()
        if t.kind != TK.RECORD:
            return self.number(a, width(t, a), made)
        o = strip(a)
        if o.kind != K.DECL_REF_EXPR or o.referenced is None or o.referenced.get_usr() not in self.objs:
            refuse(a, "a value of a class handed to a function that is not an object of the claim, by its name")
        if o.referenced.get_usr() not in made:
            refuse(a, "the object is handed on before it is made")
        return self.made(Name(self.objs[o.referenced.get_usr()][0], "object", decl=declared_at(o.referenced)), o)

    def method(self, e):
        """A call of a method of an object made here: (the method, the object's USR)."""
        m = e.referenced
        ch = list(e.get_children())
        on = strip(list(ch[0].get_children())[0]) if ch and ch[0].kind == K.MEMBER_REF_EXPR and list(ch[0].get_children()) else None
        if m is None or m.kind != K.CXX_METHOD or on is None or on.kind != K.DECL_REF_EXPR or on.referenced.get_usr() not in self.objs:
            refuse(e, "a call that is not of a method of an object of the set (%s)" % self.set_names())
        return m, on.referenced.get_usr()

    def argument(self, a, p, made, written=False):
        """What a method is handed: a number; or, for a parameter that is a window on bytes, a Window.
        `written`: a function lent it for writing may be handed one (a Window of a sequence the loop
        gives by value, so the claim owns its bytes); else a window lent for writing is refused."""
        t = p.type.get_canonical().spelling
        if t.startswith("Strong::subarray<unsigned char *") and not written:
            refuse(a, "a window lent for writing, handed to other than a function of the set called as a statement (not yet)")
        fixed = re.match(r"Strong::fixed<(\d+)[UL]*[,>]", t)
        view = t in ("Bytes", "const Bytes")
        if view:        # (the prover's own, by its declaration's file, never by the spelling: reader.is_bytes)
            f = p.type.get_canonical().get_declaration().location.file
            if f is None or not trusted(os.path.realpath(f.name), "Bytes.hpp"):
                refuse(a, "a parameter of a class named Bytes that is not the prover's byte view (model/Bytes.hpp, by its bytes)")
        if not (t.startswith("Strong::subarray<") or fixed or view):
            return self.number(a, width(p.type, a), made)
        found = []
        def walk(c):
            if c.kind == K.DECL_REF_EXPR and c.referenced.kind == K.VAR_DECL:
                found.append(c)
            if c.kind == K.CALL_EXPR and c.referenced is not None and c.referenced.kind == K.CXX_METHOD and c.referenced.spelling not in ("data", "size"):
                refuse(c, "a window made of something other than `b.data(), b.size()`")
            for ch in c.get_children():
                walk(ch)
        walk(a)
        made_of = "".join(t.spelling for t in a.get_tokens())
        if fixed:       # N bytes by its type: made of where a sequence of N begins
            n = int(fixed.group(1))
            if len(found) != 1 or self.length.get(found[0].referenced.get_usr()) != n \
                    or not made_of.endswith("(%s.data())" % found[0].spelling):
                refuse(a, "a fixed window of %d bytes that is not `W( b.data() )` of one loop's sequence of every_bytes( %d )" % (n, n))
            return self.made(Window(found[0].spelling), *self.window(a))
        if len(found) != 2 or found[0].referenced != found[1].referenced or found[0].referenced.get_usr() not in self.bytes \
                or not made_of.endswith("(%s.data(),%s.size())" % (found[0].spelling, found[0].spelling)):
            refuse(a, "a window that is not `W( b.data(), b.size() )` of one loop's sequence of bytes")
        return self.made(Window(found[0].spelling), *self.window(a))

    @staticmethod
    def window(a):
        """Of a window handed on, `W( b.data(), b.size() )` or `W( b.data() )`: the constructor's call
        (through steps), and of each of its arguments, the call of data() or size() and its object,
        through what C++ makes of a pointer to bytes unasked, `const` added alone (same_pointee). Nothing
        else is the window's: what else is written there is refused as not read."""
        c, out = made_by(a), []
        if c.kind == K.CXX_FUNCTIONAL_CAST_EXPR:        # `Strong::fixed<27, T>( ... )`: its template's arguments beside the call
            calls = [x for x in c.get_children() if x.kind == K.CALL_EXPR and bare(x.type) == bare(c.type)]
            out, c = [c], (calls[0] if len(calls) == 1 else c)
        if c.kind != K.CALL_EXPR or c.referenced is None or c.referenced.kind != K.CONSTRUCTOR:
            return []
        out.append(c)
        for x in c.get_arguments():
            x = strip(x)
            while x.kind == K.UNEXPOSED_EXPR and only_child(x) is not None and same_pointee(x.type, only_child(x).type):
                out.append(x)
                x = strip(only_child(x))
            if x.kind == K.CALL_EXPR and x.referenced is not None and x.referenced.spelling in ("data", "size"):
                out += [x] + ProofReader.member(x)
        return out

    def lend(self, s, made=frozenset()):
        """`f( W( b.data(), b.size() ), ... );`: a function of the set, called as a statement, lent a
        written window on a loop's sequence b, which the loop gives by value (its bytes are the claim's
        own). After it, b is what the call gave back. Each sequence lent once, and nothing else lent
        for writing (not yet)."""
        f = made_from(s.referenced)
        params = list(s.referenced.get_arguments())
        written = [p for p in params if p.type.get_canonical().spelling.startswith("Strong::subarray<unsigned char *")]
        # (since 2026-12-30) an object of the claim lent for writing (`U&`, U a class of the set): after the call it is
        # what the call gives back of it, as after a method of its own; what the function gives is dropped
        objs = [p for p in params if p not in written and p.type.get_canonical().kind == TK.LVALUEREFERENCE
                and not p.type.get_canonical().get_pointee().is_const_qualified()
                and p.type.get_canonical().get_pointee().get_canonical().kind == TK.RECORD]
        if objs and written:
            refuse(s, "a function called as a statement lent both a window and an object for writing (not yet)")
        if not objs and (s.referenced.result_type.get_canonical().kind != TK.VOID or not written):
            refuse(s, "a function called as a statement that gives something, or is lent no window for writing: what it "
                      "gives is kept nowhere (call it in a HOLDS)")
        args, lent_objs = [], []
        for a, p in zip(s.get_arguments(), params):
            if p in objs:
                o = strip(a)
                if o.kind != K.DECL_REF_EXPR or o.referenced is None or o.referenced.get_usr() not in self.objs:
                    refuse(a, "what a function is lent for writing (`T&`) is not an object of the claim, by its name")
                if o.referenced.get_usr() not in made:
                    refuse(a, "the object is lent before it is made")
                args.append(self.made(Name(self.objs[o.referenced.get_usr()][0], "object", decl=declared_at(o.referenced)), o))
                lent_objs.append(args[-1].x)
            elif p in written:
                w = self.argument(a, p, frozenset(), written=True)
                var = next(x.referenced for x in a.walk_preorder() if x.kind == K.DECL_REF_EXPR and x.spelling == w.x)
                if var.type.is_const_qualified() or var.type.kind == TK.LVALUEREFERENCE:
                    refuse(a, "a window lent for writing on `%s`, which the loop gives as const: write "
                              "`for ( std::vector<unsigned char> %s : every_bytes() )`, so its bytes are the claim's" % (w.x, w.x))
                args.append(w)
            else:
                t = p.type.get_canonical()
                if t.kind == TK.LVALUEREFERENCE or t.kind == TK.RECORD:
                    refuse(a, "a function called as a statement handed other than numbers and windows lent for writing (not yet)")
                args.append(self.number(a, width(t, a), frozenset()))
        lent = [a.x for a in args if isinstance(a, Window)]
        if len(set(lent)) < len(lent):
            refuse(s, "one sequence lent twice to a call for writing: the two windows would be one memory")
        if len(set(lent_objs)) < len(lent_objs):
            refuse(s, "one object lent twice to a call for writing: the two would be one memory")
        if f not in self.functions:
            refuse(s, "a call of `%s`, which is not a function of the set proved before this file (%s), as C++ binds it"
                      % (s.referenced.spelling, self.set_names()))
        return self.made(CallDo(self.functions[f], args, lent, objects=lent_objs, void=s.referenced.result_type.get_canonical().kind == TK.VOID), s, *self.callee(s))

    # conditions ---------------------------------------------------------------------------------
    def cond(self, e, made):
        e = strip(e)
        if e.kind == K.BINARY_OPERATOR:
            a, b = list(e.get_children())
            op = operator_of(e)
            if op in ("&&", "||"):
                return self.made(Logic(op, self.cond(a, made), self.cond(b, made)), e)
            if self.generic and op in ("<", ">", ">=", "==", "!="):     # (`>=`: a T's own, not `<=` turned round)
                # (of T, a claim of every instance knows `<=` alone, as the template's proof does: Lean's `=`
                # is not C++'s `==` of every T, which at a floating T's NaN is false of a value and itself:
                # the Fable review of 2c30391, finding 5)
                refuse(e, "in a claim of every instance, `%s`: write it with `<=` and `!`" % op)
            if op in ("<=", "<", ">=", ">", "==", "!="):
                if self.generic:
                    return self.made(Cmp(op, self.number(a, None, made), self.number(b, None, made), False), e)
                return self.made(self.compare(op, a, b, made), e)
            refuse(e, "the operator `%s` in a condition" % op)
        if e.kind == K.UNARY_OPERATOR and next(iter(e.get_tokens())).spelling == "!":
            return self.made(LNot(self.cond(list(e.get_children())[0], made)), e)
        if self.generic and e.kind == K.CALL_EXPR and e.referenced is None \
                and list(e.get_children()) and list(e.get_children())[0].kind == K.MEMBER_REF_EXPR:
            m, obj = self.method_of_every(e)
            if m.spelling != "invariant":
                refuse(e, "in a claim of every instance, a condition of a method other than `invariant()` (not yet)")
            if obj not in made:
                refuse(e, "the object is asked something before it is made")
            return self.made(AskInv(*self.objs[obj][:1], self.objs[obj][1]), e, *self.member(e))
        if e.kind == K.CALL_EXPR and e.referenced is not None and e.referenced.kind == K.FUNCTION_DECL \
                and made_from(e.referenced) == LEAVES_NOTHING_USR and of_trusted(e.referenced, "leaves_nothing", "forall.h"):
            # what the object's destructor would leave of it (model/forall.h; docs/QUEUE.md item 60)
            args = [strip(a) for a in e.get_arguments()]
            o = args[0] if len(args) == 1 else None
            if o is None or o.kind != K.DECL_REF_EXPR or o.referenced is None or o.referenced.get_usr() not in self.objs:
                refuse(e, "leaves_nothing( x ) of other than an object of the claim, by its name")
            if o.referenced.get_usr() not in made:
                refuse(e, "the object is asked something before it is made")
            d = o.referenced.type.get_canonical().get_declaration()
            if not any(x.kind == K.DESTRUCTOR and any(b.kind == K.COMPOUND_STMT and list(b.get_children()) for b in x.get_children())
                       for x in d.get_children()):
                refuse(e, "leaves_nothing( %s ) of a class whose destructor does nothing (it leaves the object as it is)" % o.spelling)
            return self.made(LeavesNothing(*self.objs[o.referenced.get_usr()][:1], self.objs[o.referenced.get_usr()][1]), e, o, *self.callee(e))
        if e.kind == K.CALL_EXPR and e.referenced is not None and e.referenced.kind == K.CXX_METHOD \
                and e.referenced.spelling == "invariant":
            _, obj = self.method(e)
            if obj not in made:
                refuse(e, "the object is asked something before it is made")
            return self.made(AskInv(*self.objs[obj][:1], self.objs[obj][1]), e, *self.member(e))
        x = None if self.generic else conversion(e)
        if x is not None and e.type.get_canonical().kind == TK.BOOL:
            # a number made a bool (`HOLDS( x )`, `!x`, `static_cast<bool>( x )`): true where it is not 0
            if x.type.get_canonical().kind == TK.BOOL:
                return self.cond(x, made)
            n, t = self.value(x, made)
            return self.made(Cmp("!=", n, Lit(0, t.width), False), e)
        if e.kind == K.DECL_REF_EXPR and e.type.get_canonical().kind == TK.BOOL:
            # a loop's bool: true where it is not 0
            return self.made(Cmp("!=", self.number(e, 8, made), Lit(0, 8), False), e)
        if e.kind == K.CALL_EXPR and e.type.get_canonical().kind == TK.BOOL:
            # a const method that gives a bool: true where it gives other than 0 (a bool is a byte in the model)
            return self.made(Cmp("!=", self.number(e, 8, made), Lit(0, 8), False), e)
        refuse(e, "a condition this does not read (comparisons, `&&`, `||`, `!`, `invariant()`, a method giving a bool)")

    # statements ---------------------------------------------------------------------------------
    @staticmethod
    def conjuncts(e):
        e = strip(e)
        if e.kind == K.BINARY_OPERATOR and operator_of(e) == "&&":
            a, b = list(e.get_children())
            return ProofReader.conjuncts(a) + ProofReader.conjuncts(b)
        return [e]

    @staticmethod
    def names(e, var):
        if e.kind == K.DECL_REF_EXPR and e.referenced == var:
            return True
        return any(ProofReader.names(c, var) for c in e.get_children())

    def kind(self, s):
        s = strip(s)
        if s.kind == K.DECL_STMT:
            return "make", s
        if s.kind == K.CXX_FOR_RANGE_STMT:
            return "loop", s
        if s.kind == K.CALL_EXPR and s.referenced is not None and s.referenced.get_usr() == HOLDS_USR \
                and of_trusted(s.referenced, "HOLDS", "forall.h"):
            return "prove", s
        if self.generic and s.kind == K.CALL_EXPR and s.referenced is None and next(s.get_tokens()).spelling == "HOLDS":
            return "prove", s       # (in a template, Clang leaves HOLDS unresolved: its argument's type is not yet known)
        if s.kind == K.CALL_EXPR:
            return "call", s
        refuse(s, "a statement this does not read (an object made, a loop over all<T>, a call of an object's method, HOLDS)")

    def carried(self, loop_body, var):
        """The conditions a round hands to the next: of the HOLDS that end the body, each conjunct that does not name the loop's variable."""
        last = []
        for s in loop_body:
            k, s = self.kind(s)
            if k == "prove":
                last.append(s)
            else:
                last = []
        out = []
        for p in last:
            for c in self.conjuncts(list(p.get_arguments())[0]):
                if not self.names(c, var):
                    out.append(c)
        return out

    def stmts(self, cursors, made, names=()):
        """The statements of one block, read in order: (the nodes, whether the object is made after them).
        `names`: what the block declares before its first statement (a loop's variable)."""
        out = []
        self.scopes.append(set())
        try:
            for n, c in names:
                self.declare(c, n)
            for c in cursors:
                node, made = self.stmt(c, made)
                out.append(node)
        finally:
            self.scopes.pop()
        return out, made

    def stmt(self, c, made):
        k, s = self.kind(c)
        if self.generic and k in ("make", "call"):
            refuse(s, "in a claim of every instance, an object made or a method called (not yet: a loop over all<D>() and HOLDS)")
        if k == "make":
            v = [c for c in s.get_children() if c.kind == K.VAR_DECL]
            if any(x.storage_class in (ci.StorageClass.STATIC, ci.StorageClass.EXTERN) or x.tls_kind != ci.TLSKind.NONE for x in v):
                refuse(s, "a static, extern or thread_local declaration: it is made once, not in each round")
            if len(v) == 1 and v[0].type.get_canonical().kind in UNSIGNED + (TK.BOOL,):
                self.declare(v[0], v[0].spelling)
                return self.made(self.kept(v[0], made), s), made
            named = made_from(v[0].type.get_canonical().get_declaration()) if len(v) == 1 else None
            if len(v) != 1 or named not in self.classes:
                refuse(s, "what is made here is not one object of a class of the set (%s)" % self.set_names())
            if v[0].get_usr() in made:
                refuse(s, "what is made here is made again: each object once")
            self.declare(v[0], v[0].spelling)
            self.objs[v[0].get_usr()] = (v[0].spelling, self.classes[named])
            self.instance(v[0])
            self.obj = self.obj or v[0]
            by = [c for c in v[0].get_children() if c.kind == K.CALL_EXPR]
            args = []
            if by and list(by[0].get_arguments()):
                params = list(by[0].referenced.get_arguments())
                args = [self.number(a, width(p.type, a), made) for a, p in zip(by[0].get_arguments(), params)]
            # Of a class of more than one constructor, each is named by what it takes, as the model has it.
            ctor = by[0].referenced if by else None
            ctors = [x for x in ctor.semantic_parent.get_children() if x.kind == K.CONSTRUCTOR
                     and not (x.is_copy_constructor() or x.is_move_constructor())] if ctor is not None else []
            # (named by its declaration in the class, as the model is: never a redeclaration's names)
            name = "new_" + "_".join(p.spelling for p in ctor.canonical.get_arguments()) if len(ctors) > 1 and args else "new"
            return self.made(Make(v[0].spelling, args, self.classes[named], name), s, v[0], *by[:1]), made | {v[0].get_usr()}
        if k == "prove":
            return self.made(Prove(self.cond(list(s.get_arguments())[0], made)), s, *self.callee(s)), made
        if k == "call":
            if s.referenced is not None and s.referenced.kind == K.FUNCTION_DECL:
                return self.lend(s, made), made
            m, obj = self.method(s)
            if obj not in made:
                refuse(s, "the object is used before it is made")
            params = list(m.get_arguments())
            args = [self.argument(a, p, made) for a, p in zip(s.get_arguments(), params)]
            name, klass = self.objs[obj]
            return self.made(Do(m.spelling, m.result_type.get_canonical().kind == TK.VOID, args, name, klass), s, *self.member(s)), made
        # a loop
        # (by name: a range-for's init-statement has no cursor, and is refused by its words: statement.py, QUEUE 125)
        var, over, body_at = statement.in_order(s, refuse, "variable", "range", "body")
        if body_at.kind != K.COMPOUND_STMT:
            refuse(s, "a loop that is not `for ( T x : all<T>() ) { ... }`")
        body = list(body_at.get_children())
        over = [over]
        seq = byte_vector(var.type)
        if not seq and "vector<unsigned char" in var.type.get_canonical().spelling:
            refuse(var, "a loop's variable `%s` of type `%s`: a sequence of bytes is a std::vector<unsigned char>, "
                        "whose data() and size() are the bytes (byte_vector)" % (var.spelling, var.type.spelling))
        decl = var.type.get_canonical().get_declaration()
        named = made_from(decl) if decl.kind != K.NO_DECL_FOUND else None
        if named in self.classes:
            # all<D>(), D a domain of the set: every value its invariant keeps. The loop's variable is
            # an object, as one made is, but any of them, not a new one.
            if made:
                refuse(s, "a loop over all<%s>() after an object is made (not yet: read it first)" % decl.spelling)
            alls = [c for o in over for c in o.walk_preorder()
                    if c.kind == K.CALL_EXPR and of_trusted(c.type.get_canonical().get_declaration(), "all", "forall.h")]
            if not alls or not (len(over) == 1 and made_by(over[0]) == alls[0]):
                refuse(s, "a loop of a class's values over something other than all<%s>()" % decl.spelling)
            self.same_as_all(s, var, alls[0].type)
            self.objs[var.get_usr()] = (var.spelling, self.classes[named])
            self.instance(var)
            inside, _ = self.stmts(body, made | {var.get_usr()}, [(var.spelling, var)])
            return self.made(AllOf(var.spelling, self.classes[named], inside, s.location.line), s, var, body_at, alls[0], *self.each(var)), made
        if self.generic:
            refuse(s, "in a claim of every instance, a loop over other than all<D>() (not yet)")
        w = None if seq else width(var.type, var)
        ctor = length = None
        def find(c):
            nonlocal ctor
            if c.kind == K.CALL_EXPR and c.referenced is not None and c.referenced.kind == K.CONSTRUCTOR and ctor is None:
                ctor = c
            for ch in c.get_children():
                find(ch)
        for c in over:
            find(c)
        if ctor is not None and not (len(over) == 1 and made_by(over[0]) == ctor):
            refuse(s, "a loop whose range is not one all<T>(), all<T>( a, b ), every_bytes() or every_bytes( n ), written as itself")
        if seq:
            if ctor is None or not of_trusted(ctor.type.get_canonical().get_declaration(), "every_bytes", "forall.h"):
                refuse(s, "a loop of sequences of bytes over something other than every_bytes() or every_bytes( n )")
            self.bytes.add(var.get_usr())
            given = list(ctor.get_arguments())
            if given:
                n = self.value(given[0], frozenset())[0] if strip(given[0]).kind != K.DECL_REF_EXPR else None
                if not isinstance(n, Lit):
                    refuse(s, "every_bytes( n ) of an n that is not a number written out")
                self.length[var.get_usr()] = n.value
                length = n
        elif ctor is None or not of_trusted(ctor.type.get_canonical().get_declaration(), "all", "forall.h"):
            refuse(s, "a loop over something other than all<T>() or all<T>( a, b )")
        else:
            self.same_as_all(s, var, ctor.type)
        bounds = [] if seq else list(ctor.get_arguments())
        if bounds:
            bounds = [self.number(bounds[0], w, frozenset()), self.number(bounds[1], w, frozenset())]
        elif not seq and var.type.get_canonical().kind == TK.BOOL:
            bounds = [Lit(0, 8), Lit(1, 8)]     # every bool: a byte that is 0 or 1, not every byte
        keep = [self.cond(c, made) for c in self.carried(body, var)] if made else []
        inside, _ = self.stmts(body, made, [(var.spelling, var)])
        if seq:
            node = self.again(AllBytes(var.spelling, inside, keep, s.location.line, self.length.get(var.get_usr())), length)
        else:
            node = AllValues(var.spelling, w, bounds, inside, keep, s.location.line)
        return self.made(node, s, var, body_at, ctor, *self.each(var)), made

    @staticmethod
    def same_as_all(s, var, over):
        """Refused: `for ( U x : all<T>() )`, U not T: C++ converts each value of T to U as x is made
        (`for ( uint8_t x : all<uint32_t>( 1000, 1100 ) )` is over 232 to 255 and 0 to 76), and what is
        owed is of every U between the bounds read as U (docs/QUEUE.md item 69)."""
        t = over.get_canonical().get_template_argument_type(0)
        if bare(t) != bare(var.type):
            refuse(s, "a loop whose variable is a `%s` over all<%s>(): C++ converts each value as the variable is made; "
                      "write `for ( %s %s : all<%s>() )`" % (var.type.spelling, t.spelling, t.spelling, var.spelling, t.spelling))

    def kept(self, v, made):
        """`T x = obj.method( args );`, T a number or a bool: the call made as a statement of its own, and
        what it gives kept as x, a number the rest may read (docs/QUEUE.md item 61). Its method may change
        the object. Of nothing else: a number of the claim's own is a loop's or such a call's."""
        init = [strip(c) for c in v.get_children() if c.kind not in (K.TYPE_REF, K.NAMESPACE_REF)]
        if len(init) != 1 or init[0].kind != K.CALL_EXPR or init[0].referenced is None or init[0].referenced.kind != K.CXX_METHOD:
            refuse(v, "a number of the claim's own given by other than a call of a method of an object of the set: "
                      "`T x = obj.method( ... );` (a loop gives the others)")
        c = init[0]
        m, obj = self.method(c)
        if obj not in made:
            refuse(c, "the object is used before it is made")
        if m.result_type.get_canonical().get_canonical().spelling != v.type.get_canonical().spelling:
            refuse(v, "a number kept as `%s` of a method that gives `%s`: keep it as what the method gives"
                      % (v.type.get_canonical().spelling, m.result_type.get_canonical().spelling))
        width(v.type, v)
        args = [self.argument(a, p, made) for a, p in zip(c.get_arguments(), list(m.get_arguments()))]
        name, klass = self.objs[obj]
        return self.made(Do(m.spelling, False, args, name, klass, keep=v.spelling), v, c, *self.member(c))

    def needs(self, d):
        """Whether the declaration d is a constant a `needs` line of a member of the set names: that name, at
        namespace scope, in that file."""
        return (d.location.file is not None and d.spelling in self.needed.get(os.path.realpath(d.location.file.name), ())
                and d.semantic_parent.kind in (K.NAMESPACE, K.TRANSLATION_UNIT))

    def constant(self, e):
        """The value of the needed constant e names: a const number made of one literal (not yet: any other).
        Read only from its own definition's initializer, in the header named, the one declaration of the name
        in what is compiled (clang_edge.sole_initializer: until 2026-12-31 the whole declaration was walked,
        and a literal of its TYPE, `extern const decltype( 568u ) PINT;`, was read as its value, 0 in the
        C++); and the literal is the value Clang gives the constant, in its declared type, or it is refused."""
        d = e.referenced
        init, value = sole_initializer(d)
        if init is None:
            refuse(e, "`%s`, a needed constant: %s (a constant is read from its own definition's initializer, one literal, "
                      "in the header the `needs` line names): write its value" % (e.spelling, value))
        made = [x for x in init.walk_preorder() if x.kind.is_expression() and x.kind not in (K.UNEXPOSED_EXPR, K.PAREN_EXPR)]
        words = "".join(t.spelling for t in made[0].get_tokens()) if len(made) == 1 else ""
        if not d.type.is_const_qualified() or len(made) != 1 or made[0].kind != K.INTEGER_LITERAL or not words:
            refuse(e, "`%s`, a needed constant that is not a const number made of one literal (not yet): write its value" % e.spelling)
        lit = int(words.lower().rstrip("ul"), 0)
        if lit != value:
            refuse(e, "`%s`, a needed constant made of the literal %d, which is %d in its declared type: write the value it has"
                      % (e.spelling, lit, value))
        return lit

    def read(self):
        body = [c for c in self.fn.get_children() if c.kind == K.COMPOUND_STMT]
        if len(body) != 1:
            refuse(self.fn, "a CLAIM with no body")
        stmts, _ = self.stmts(list(body[0].get_children()), frozenset())
        proof = self.made(Proof(self.fn.spelling[len("claim_"):], stmts, dict(self.instances), self.generic), body[0])
        no_drop(body[0], {key(c) for n in walk(proof) for c in self.at.get(id(n), (None, []))[1]}, proof.name)
        return proof


if __name__ == "__main__":     # python claims_reader.py --no-drop-table: NO_DROP, as prover/README.md shows it
    import sys
    if sys.argv[1:] != ["--no-drop-table"]:
        sys.exit("usage: python claims_reader.py --no-drop-table")
    sys.stdout.write(no_drop_table())
