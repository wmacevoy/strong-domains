"""The reader: Clang's cursors in, the tree of cxx.py out. Every question asked of Clang, and every
refusal, is here (and in subject.py and clang_edge.py); nothing here knows how Lean is written.

It reads in the order the generator always has, statement by statement in the order of the text,
so that of a class with several faults, the first refused is the one it always was.

Nothing it parses is dropped (docs/QUEUE.md item 71): each node records the cursors it was made of
(`where`, `consumes`), and once a body, a constructor's initializer, the invariant, a pre( ... ), a
`checked`'s tests or a method that gives a field's bytes is read, every cursor under it is consumed, or
is one of the steps claims_reader.py lists (`judged`, one list for both readers), or it is refused
(`no_drop`).
"""

import clang.cindex as ci
from clang.cindex import CursorKind as CK, TypeKind as TK

import os
import re
import sys

import cxx
import clang_edge
from clang_edge import ASSERT_FAILS, NO_ASSERT, declared_at, Unsupported, in_system, operator_of
from claims_reader import bare as bare_type, held, key as cursor_key, only_child, step, trusted as trusted_file, widening
import statement
from cxxtypes import ABI_V4, OPTIONS, OWN, READ, USED, BytesT, CipherT, ClassT, ClosedT, GenT, Int, TermT, TextT
from cxx import (Byte, Call, Getter, Cmp, Compl, Conv, Count, Div, Elem, Lit, LNot, Logic, Name, NonZero,
                 OtherCall, Made, FieldDo, FnDo, LocalDo, Paren, Bin, SignedBin, Shift, Size, TermOp, Truth, Value,
                 Block, Break, CallStmt, Compound, Continue, Decl, ForLoop, Ite, Fill, Memcpy, Memset, ObjDecl, OutCall, OutDo, Ret,
                 Seq, Set, Skip, Sorted, Step, Sub, Bswap, Gives, Throw, End, ViewDecl, WhileLoop, WinSet, WinPut, WinSwap,
                 Every, MakeShared, TextAt, TextClear, TextElem, TextFrom, TextPush, TextSize, Virtual)


UNSIGNED = {TK.UCHAR: 8, TK.USHORT: 16, TK.UINT: 32, TK.ULONG: 64, TK.ULONGLONG: 64, TK.BOOL: 8}
SIGNED = {TK.INT: 32, TK.LONG: None, TK.LONGLONG: None, TK.WCHAR: None}     # None: the width is the type's own (std::count's ptrdiff_t; wchar_t, a code point)


class Place(str):
    """Where a node stands, "file:line:column", as cxx.Node.place has it; and, not written anywhere,
    the cursor it was read at, so that no_drop knows which cursor the node consumes."""
    cursor = None


def where(cursor):
    p = Place(clang_edge.where(cursor))
    p.cursor = cursor
    return p


# The no-drop check (docs/PROPOSAL_tree-shake.md, docs/QUEUE.md item 71; item 70's in claims_reader.py,
# whose steps and their reasons are the one list both readers use: claims_reader.step, judged).
# Consumed: the cursor a node of the tree read is made at (its place), and the cursors a node is said to
# be made of besides (consumes): of each, with `whole`, every cursor under it, where the node's meaning
# is stated over all of it (a thrown value is not read, nor what a call before the end of the process
# says). A node read and then set aside consumes nothing. Every other cursor of a body read is a step,
# or the body is refused.
MADE_OF = {}        # id(node): (node, [(cursor, whole)])


def consumes(node, *cursors, whole=False):
    """`node`, recorded as made of `cursors` besides its place; with `whole`, of all under each."""
    if node is not None:
        MADE_OF.setdefault(id(node), (node, []))[1].extend((c, whole) for c in cursors if c is not None)
    return node


def callee(c, up):
    """Whether c names what the call above it calls, the call consumed: its member (`x.m`, `m`), or the
    function's name, and C++'s making a pointer of it (`f`)."""
    if not up or up[-1][1] not in ("consumed", "callee"):
        return False
    p = up[-1][0]
    if up[-1][1] == "callee":
        return c.kind == CK.DECL_REF_EXPR and c.referenced is not None and c.referenced == p.referenced
    if p.kind != CK.CALL_EXPR or p.referenced is None or (next(p.get_children(), None) != c and not p.spelling.startswith("operator")):
        return False        # (of an operator, `a = b`, its name stands between its two sides)
    if c.kind in (CK.MEMBER_REF_EXPR, CK.DECL_REF_EXPR):
        return c.referenced == p.referenced
    ch = list(c.get_children())
    return c.kind == CK.UNEXPOSED_EXPR and len(ch) == 1 and ch[0].kind == CK.DECL_REF_EXPR and ch[0].referenced == p.referenced \
        and c.type.get_canonical().kind == TK.POINTER and c.type.get_canonical().get_pointee().kind == TK.FUNCTIONPROTO


def address_steps(c):
    """What a place handed to memcpy or memset (byte_place, number_place, object_bytes) is read through,
    from the argument down, which its node consumes: a conversion or cast of a pointer to a pointer, or
    of an array to its first's (the address kept: [expr.static.cast]/13, [conv.ptr]/2; memcpy and memset
    take any object's bytes as void*), `&x`, and `P + k` of a byte pointer (in_bytes; k is read as a
    number). A cast to or from a number is none of these."""
    out = []
    while True:
        ch = [x for x in c.get_children() if x.kind != CK.TYPE_REF]
        kind = c.type.get_canonical().kind
        if c.kind == CK.PAREN_EXPR and len(ch) == 1:
            pass
        elif c.kind == CK.BINARY_OPERATOR and len(ch) == 2 and kind == TK.POINTER and tokens_after(c, ch[0]) == "+":
            ch = ch[:1]
        elif c.kind == CK.UNARY_OPERATOR and len(ch) == 1 and kind == TK.POINTER and first_token(c) == "&":
            pass
        elif c.kind in (CK.UNEXPOSED_EXPR, CK.CSTYLE_CAST_EXPR, CK.CXX_STATIC_CAST_EXPR, CK.CXX_REINTERPRET_CAST_EXPR) \
                and len(ch) == 1 and kind == TK.POINTER \
                and ch[0].type.get_canonical().kind in (TK.POINTER, TK.CONSTANTARRAY, TK.INCOMPLETEARRAY):
            pass
        elif c.kind in (CK.MEMBER_REF_EXPR, CK.DECL_REF_EXPR):
            return out + [c]        # the place's own name: a field, a view, a local number
        elif c.kind == CK.CALL_EXPR and ch and ch[0].kind == CK.MEMBER_REF_EXPR:
            return out + [c] + receiver(ch[0])      # `x.data()`, a buffer's or another value's bytes
        else:
            return out
        out.append(c)
        c = ch[0]


def chain(start, end):
    """The cursors from `start` down to `end` (not it), one child each: where the reader has checked the
    value at `end` is the value at `start` (a byte 0 to 255 handed to memset as an int, say)."""
    out, c = [], start
    while cursor_key(c) != cursor_key(end):
        out.append(c)
        ch = [x for x in c.get_children() if x.kind != CK.TYPE_REF]
        if len(ch) != 1:
            return []
        c = ch[0]
    return out


def receiver(callee):
    """What a method's call is made on, `x` of `x.m( ... )`: the object its node names (parentheses and
    what changes no value between are left to the steps)."""
    return [unparen(x) for x in callee.get_children()]


def literal_of(x):
    """What a number written out (literal(), plain_literal) is read from, below x: the literal, a constant's
    name, and the conversions between that widen it (a promotion, an int literal handed as uint64_t), which
    keep its value. A narrowing between is left to the steps, and so refused."""
    leaf = unparen(x)
    return [leaf] + [c for c in chain(x, leaf) if widening(c)]


def read_as(new, old):
    """`new`, read in place of `old` (a node made and then said otherwise): made of what old was made of."""
    if isinstance(old.place, Place):
        consumes(new, old.place.cursor)
    for c, whole in MADE_OF.get(id(old), (None, []))[1]:
        consumes(new, c, whole=whole)
    return new


def dependent_paren(c):
    """Whether c is a parenthesis Clang leaves unresolved in a template (`( raw )`, of no type yet): its
    one expression, between `(` and `)`, which is its value."""
    words = [t.spelling for t in c.get_tokens()]
    return c.kind == CK.UNEXPOSED_EXPR and c.type.spelling == "" and len(list(c.get_children())) == 1 \
        and words[:1] == ["("] and words[-1:] == [")"]


def decays(c):
    """Whether c is an array's decay to a pointer to its first element (`const` aside): where it begins."""
    x = only_child(c)
    t, u = c.type.get_canonical(), x.type.get_canonical() if x is not None else None
    if c.kind != CK.UNEXPOSED_EXPR or u is None or t.kind != TK.POINTER or u.kind != TK.CONSTANTARRAY:
        return False
    return bare_type(t.get_pointee())[1] == bare_type(u.element_type)[1]


def copies(start, end):
    """The copies C++ makes unasked between `start` and `end` under it (a one-child call of a copy or
    move constructor, as a value of a class is handed on or given back), which a node that reads
    through them consumes: a copy is the same value. Any other cursor between is left to the steps."""
    out, c = [], start
    while c is not None and cursor_key(c) != cursor_key(end):
        ch = [x for x in c.get_children() if x.kind not in (CK.TYPE_REF, CK.TEMPLATE_REF, CK.NAMESPACE_REF)]
        if c.kind == CK.CALL_EXPR and c.referenced is not None and c.referenced.kind == CK.CONSTRUCTOR \
                and (c.referenced.is_copy_constructor() or c.referenced.is_move_constructor()):
            out.append(c)
        c = ch[0] if len(ch) == 1 else None
    return out


def no_drop(body, tree, what, also=()):
    """A body (a cursor read into `tree`), through claims_reader.held, the one walk every reader's C++
    goes through: refused, a cursor no node of the tree consumes, nor one of `also`, nor on
    claims_reader.NO_DROP for this reader. `what`: what was read, for the message."""
    used = {cursor_key(c) for c in also}
    for n in nodes_in(tree):
        if isinstance(n.place, Place):
            used.add(cursor_key(n.place.cursor))
        for c, whole in MADE_OF.get(id(n), (None, []))[1]:
            used.update(cursor_key(x) for x in c.walk_preorder()) if whole else used.add(cursor_key(c))

    def more(c, up):
        if c.kind == CK.CXX_THIS_EXPR and up and up[-1][1] == "consumed" and up[-1][0].kind == CK.MEMBER_REF_EXPR:
            return "this of a member"       # `this` a member is reached through: the member's node says this object's
        if callee(c, up):
            return "callee"         # the method or function a call names: the call's node says which (what it is called on is read apart)
        return None
    held(body, used, what, "in the model", refuse, more)


def named_in(c, only):
    """Whether `only` names a method: by its name, or by its name and how many parameters it has
    (`decrypt:2`), where several have one name."""
    n = len([x for x in c.get_children() if x.kind == CK.PARM_DECL])
    return c.spelling in only or "%s:%d" % (c.spelling, n) in only


def refuse(cursor, why):
    raise Unsupported("%s: %s" % (where(cursor), why))


FUNCTIONS = (CK.CXX_METHOD, CK.FUNCTION_DECL, CK.CONSTRUCTOR, CK.DESTRUCTOR, CK.FUNCTION_TEMPLATE, CK.CONVERSION_FUNCTION)


def own_local(ref):
    """Whether a name refers to a parameter or a local of a function: what the model writes by its
    spelling. A variable of a namespace, a class or a file is not, whatever it is spelled as (fresh
    review of the name hygiene, 2026-12-15, 3: `q::g` was read as a local `g`)."""
    return ref is not None and (ref.kind == CK.PARM_DECL
                                or ref.kind == CK.VAR_DECL and ref.semantic_parent is not None and ref.semantic_parent.kind in FUNCTIONS)


def usr_of(ref):
    """Clang's name for a function or a method: of a class template's instance, the template's own
    method's (which is what the reader recorded, reading the template)."""
    made_from = ci.conf.lib.clang_getSpecializedCursorTemplate(ref)
    return (made_from if made_from is not None and made_from.kind in FUNCTIONS else ref).get_usr()


def method_of(methods, ref):
    """The method of these (cxx.Method) that a call names, as C++ binds it: by Clang's name for it, never
    its spelling (an overload of it, or a method of another class of its spelling, is not it); or None."""
    if ref is None or ref.kind not in FUNCTIONS:
        return None
    usr = usr_of(ref)
    return next((m for m in methods if m.usr is not None and m.usr == usr), None)


# The names the model writes as globals, unqualified or as the head of a dotted name: Lean, the prelude's
# modules, and (below, `apart`) the domains of the set. Lean reads `x.f` as a field of a local x before a
# namespace x, so a local or parameter of one of these spellings would capture what the model means by it
# (a local `Prooc` made `Prooc.div a Prooc` the bitvector's field `div`: an error there, and a reading
# that is not the model's wherever such a field exists).
MODEL_GLOBALS = {"Prooc", "ProocCore", "Network", "NetworkFacts", "Frames", "BitVec", "Option", "IO", "Nat", "Int",
                 "List", "Vector", "Prod", "Unit", "Prop", "Type", "True", "False", "some", "none", "pure", "decide",
                 "Inhabited", "Decidable", "LE", "DecidableLE"}       # (each seen in gen/, 2026-12-16)


def apart(cursor, name, klass, method=None):
    """A local's or a parameter's name, refused where the model writes the same name as a global: a
    domain's state type, `D_S`, and a closed set's subclasses too (and the method's own, where it has a
    loop: BodyReader.loop)."""
    domains = {klass.name, OPTIONS.get("as")} | set(USED) | set(USED_FN) | set(CLOSED) | set(OPTIONS.get("of", {})) \
        | {s.name for z in CLOSED.values() for s in z.subs}
    if name in MODEL_GLOBALS or name in domains or (name.endswith("_S") and name[:-2] in domains) \
            :
        refuse(cursor, "a local or a parameter named '%s', as the model names something of its own (Lean's, the "
                       "prelude's, or a domain of the set): choose another" % name)
    return name


def named(name):
    """A name the model will be written with: refused if it is one of the model's own. Asked where
    the generator, when it wrote as it read, first wrote the name, so that the same name is refused
    first."""
    if name in OWN:
        raise Unsupported("the name '%s' is the model's own: choose another." % name)
    return name


def int_of(t, cursor):
    """An integer type the model knows exactly, as Int; refused if it is not one."""
    k = t.get_canonical().kind
    if k in (TK.LVALUEREFERENCE, TK.RVALUEREFERENCE):
        refuse(cursor, "a reference that is not a parameter (a field, a local, or what is given back): a borrow is "
                       "lent for one call, as a parameter, and nothing keeps or gives back a reference (as a value, a reference is not one the model knows)")
    if k in UNSIGNED:
        return Int(UNSIGNED[k], False, k == TK.BOOL)
    if k in SIGNED:
        return Int(SIGNED[k] or t.get_canonical().get_size() * 8, True)
    refuse(cursor, "the type '%s' is not one the model knows exactly (the unsigned "
                   "integers of 8 to 64 bits; int only where a literal or a promotion makes one, "
                   "and the signed number std::count gives)."
           % t.spelling)


def is_gen(k, t):
    g = getattr(k, "generic", None)
    return bool(g) and t.spelling.replace("const ", "").strip() == g[0]


def typ(k, t, cursor):
    return GenT() if is_gen(k, t) else int_of(t, cursor)


def not_checked(cursor, method_name, used_name):
    """A proved class is called by proved classes, which are proved to call it rightly: it has no
    use for a test when the program runs. So only a way in for code that is not proved, a method
    named `..._checked`, may take, make or call anything `_checked`. Under STRONG_ABI=v4 only: v5 has
    no `_checked`, and a name ending so means nothing."""
    if ABI_V4 and "_checked" in used_name and not method_name.endswith("_checked"):
        refuse(cursor, "'%s' in '%s', which is not a `_checked` way in: what is proved is called by what is "
                       "proved, and tests nothing when the program runs" % (used_name, method_name))


# trusted/term.h's functions, and no others, are what may be done to a Strong::Term: what each takes
# ("term" or "u64") and gives ("term", "bool" or "u64"). Each is read as Network.Ops's of its name.
TERM_OPS = {"pub": (["u64"], "term"), "key": ([], "term"), "pair": (["term", "term"], "term"),
            "first": (["term"], "term"), "second": (["term"], "term"), "is_pub": (["term"], "bool"),
            "number": (["term"], "u64"), "seal": (["term"] * 3, "term"), "opens": (["term"] * 3, "bool"),
            "opened": (["term"] * 3, "term"), "secret": (["u64"], "term"), "is_pair": (["term"], "bool"),
            "is_secret": (["term"], "bool"), "secret_number": (["term"], "u64")}


def in_term_h(c):
    """Whether a declaration is trusted/term.h's: in the lines subject.subject_text wrote it at, in
    the text read. (A file of the program's own that says a Strong::Term is not it.)"""
    lines, loc = OPTIONS.get("term"), c.location if c is not None else None
    return (bool(lines) and loc is not None and loc.file is not None and loc.file.name == OPTIONS.get("term_file")
            and lines[0] <= loc.line <= lines[1])


def is_term(t):
    """Whether a type is a Strong::Term: by value, const, or a reference to one."""
    t = t.get_canonical()
    if t.kind in (TK.LVALUEREFERENCE, TK.RVALUEREFERENCE):
        t = t.get_pointee().get_canonical()
    d = t.get_declaration() if t.kind == TK.RECORD else None
    return (d is not None and d.spelling == "Term" and d.semantic_parent is not None
            and d.semantic_parent.kind == CK.NAMESPACE and d.semantic_parent.spelling == "Strong")


def is_cipher(t):
    """Whether a type is a Strong::Cipher, a handle of the cipher (trusted/term.h): by value or by reference."""
    t = t.get_canonical()
    if t.kind in (TK.LVALUEREFERENCE, TK.RVALUEREFERENCE):
        t = t.get_pointee().get_canonical()
    d = t.get_declaration() if t.kind == TK.RECORD else None
    return (d is not None and d.spelling == "Cipher" and d.semantic_parent is not None
            and d.semantic_parent.kind == CK.NAMESPACE and d.semantic_parent.spelling == "Strong")


def holds_cipher(t):
    """Whether a value of this type holds a Strong::Cipher: it is one, or a field of its class is a value (or an
    array of values) that holds one."""
    t = t.get_canonical()
    while t.kind in (TK.CONSTANTARRAY, TK.INCOMPLETEARRAY):
        t = t.get_array_element_type().get_canonical()
    if t.kind != TK.RECORD:
        return False
    return is_cipher(t) or any(holds_cipher(x.type) for x in t.get_declaration().get_children() if x.kind == CK.FIELD_DECL)


def term_of(t, cursor):
    """TermT, for trusted/term.h's Strong::Term by value or by const reference; None for a type that
    is no Strong::Term. Refused: another's, or one that may be written through; a Strong::Cipher, a
    handle, anywhere but a field of the class (G4)."""
    if is_cipher(t) and cursor.kind != CK.FIELD_DECL:
        refuse(cursor, "a Strong::Cipher other than a field of the class: a handle is made by the constructor, "
                       "and only sealed and opened with")
    if not is_term(t):
        return None
    ct = t.get_canonical()
    if ct.kind in (TK.LVALUEREFERENCE, TK.RVALUEREFERENCE):
        if ct.kind == TK.RVALUEREFERENCE or not ct.get_pointee().is_const_qualified():
            refuse(cursor, "a Strong::Term by a reference that is not const: the term it names could be changed from outside")
        ct = ct.get_pointee().get_canonical()
    if not in_term_h(ct.get_declaration()):
        refuse(cursor, "a Strong::Term that is not trusted/term.h's: a class whose file includes term.h is read "
                       "with the prover's own")
    return TermT()


def term_uses(body, kc):
    """Refuses, in a body, anything done to a Strong::Term but what trusted/term.h's functions do, and
    copying one: its address, a comparison, a method of its own, a constructor of its own but the
    copy, and a function that is not term.h's (nor this class's method) handed one. Asked before the
    body is read, so that what is refused says so of the term."""
    said = ", ".join(TERM_OPS)
    for x in body.walk_preorder():
        if x.kind == CK.UNARY_OPERATOR and any(is_term(y.type) for y in x.get_children()) and first_token(x) == "&":
            refuse(x, "the address of a Strong::Term: a term is handed on only by itself, to term.h's functions (%s)" % said)
        ref = x.referenced if x.kind == CK.CALL_EXPR else None
        if ref is None:
            continue
        if in_term_h(ref):
            if ref.kind == CK.FUNCTION_DECL and ref.spelling in TERM_OPS:
                continue
            if ref.kind == CK.CONSTRUCTOR and (ref.is_copy_constructor() or ref.is_move_constructor()):
                continue        # a copy of a term, which C++ makes where one is handed or kept
            if ref.kind == CK.CXX_METHOD and ref.spelling == "operator=" and (ref.is_copy_assignment_operator_method()
                                                                              or ref.is_move_assignment_operator_method()):
                continue        # a term kept: read where it stands (BodyReader.term_set)
            if ref.semantic_parent is not None and ref.semantic_parent.spelling == "Cipher" and (
                    (ref.kind == CK.CONSTRUCTOR and not list(x.get_arguments())) or
                    (ref.kind == CK.CXX_METHOD and ref.spelling in ("seal", "open"))):
                continue        # a handle of the cipher made, or sealed and opened with (BodyReader.cipher_call; G4)
            if ref.semantic_parent is not None and ref.semantic_parent.spelling == "Cipher":
                refuse(x, "a Strong::Cipher's `%s`: a handle is only sealed and opened with (its end may be compared "
                          "whole, by an `operator==` that is `= default`)" % ref.spelling)
            if ref.spelling.startswith("operator"):
                refuse(x, "a Strong::Term compared (`%s`): a term is told apart only by term.h's functions (%s), "
                          "as the cipher tells it" % (ref.spelling, said))
            if ref.kind == CK.CONSTRUCTOR:
                refuse(x, "a Strong::Term made by its own constructor: a term is made by term.h's functions alone (%s)" % said)
            refuse(x, "`%s`, a Strong::Term's own: nothing is done to a term but by term.h's functions (%s)" % (ref.spelling, said))
        if ref.kind in (CK.CXX_METHOD, CK.CONSTRUCTOR) and kc is not None and ref.semantic_parent == kc:
            continue        # this class's own method, which takes a term as a parameter
        if part_step(x, kc):
            continue        # a part's method, which may be handed a term this method holds (BodyReader.part_term)
        head = next(iter(x.get_children()), None)
        handed = list(x.get_arguments()) + (list(head.get_children()) if head is not None and head.kind == CK.MEMBER_REF_EXPR else [])
        if any(is_term(a.type) for a in handed):
            refuse(x, "a Strong::Term handed to `%s`, which is not one of term.h's functions (%s)" % (ref.spelling, said))


def part_step(call, kc):
    """Whether a call is of a method of a part: a field of this class (kc) that is a value of a class
    `uses` names, reached through this object. Such a call may be handed a Strong::Term (since
    2026-12-19, sample/porter/): what it may be handed, and where what it gives back may stand, is
    BodyReader.part_term's and part_gives's to say; every other call handed one is refused (term_uses)."""
    ref = call.referenced
    callee = next(iter(call.get_children()), None)
    if ref is None or ref.kind != CK.CXX_METHOD or kc is None or callee is None or callee.kind != CK.MEMBER_REF_EXPR:
        return False
    base = [unparen(x) for x in callee.get_children()]
    field = base[0].referenced if len(base) == 1 and base[0].kind == CK.MEMBER_REF_EXPR else None
    if field is None or field.kind != CK.FIELD_DECL or field.semantic_parent is None \
            or field.semantic_parent.canonical != kc.canonical or any(x.kind != CK.CXX_THIS_EXPR for x in base[0].get_children()):
        return False
    t = field.type.get_canonical()
    decl = t.get_declaration() if t.kind == TK.RECORD else None
    return decl is not None and OPTIONS.get("used_usr", {}).get(decl.spelling) == decl.get_usr()


def is_caller(t):
    return t.get_canonical().spelling in ("Strong::caller", "const Strong::caller")


def subarray_of(t):
    """The type as it is said in full, for a Strong::subarray of unsigned bytes, written (`unsigned
    char*`, a window lent for writing: written_of) or not; or None. What it says they are (its second
    argument) is not read: every window is the one byte view."""
    m = re.match(r"(?:const )?(Strong::subarray<(?:const )?unsigned char \*(?:, [\w:<>, ]+)?>)$", t.get_canonical().spelling)
    return m.group(1) if m else None


def written_of(t):
    """Whether a type is a Strong::subarray of unsigned bytes that may be written."""
    return re.match(r"(?:const )?Strong::subarray<unsigned char \*", t.get_canonical().spelling) is not None


def fixed_of(t):
    """(the type as it is said in full, N) for a Strong::fixed<N, of>, a window of N bytes; or None.
    What it says they are is not read, as of a subarray."""
    m = re.match(r"(?:const )?(Strong::fixed<(\d+)[UL]*(?:, [\w:<>, ]+)?>)$", t.get_canonical().spelling)
    return (m.group(1), int(m.group(2))) if m else None


def is_window_type(t):
    """Whether a type is one of trusted/subarray.h's windows, of any elements, written or not (an
    aligned one too: its alignment is its type's, kept by the lint, and its bytes read as any window's)."""
    return re.match(r"(?:const )?Strong::(?:subarray|fixed|aligned)<", t.get_canonical().spelling) is not None


def window_made(t, a):
    """For an argument A of a window type T made where it is handed, `Strong::subarray<E>( p, n )` or
    `Strong::fixed<N>( p )`: (p, n), n the cursor of its length or, of a fixed window, N. Else None."""
    if not is_window_type(t):
        return None
    a = unparen(a)
    while True:
        kids = [x for x in a.get_children() if x.kind not in (CK.TYPE_REF, CK.TEMPLATE_REF, CK.NAMESPACE_REF)]
        ref = a.referenced
        if a.kind == CK.CALL_EXPR and ref is not None and ref.kind == CK.CONSTRUCTOR \
                and not (ref.is_copy_constructor() or ref.is_move_constructor()):
            given = list(a.get_arguments())
            fixed = fixed_of(a.type)
            if fixed is not None and len(given) == 1:
                return given[0], fixed[1]
            if fixed is None and len(given) == 2:
                return given[0], given[1]
            return None
        if a.kind == CK.CXX_FUNCTIONAL_CAST_EXPR and kids:      # `fixed<4>( p )`: its template's arguments, then what it is made by
            kids = kids[-1:]
        if len(kids) != 1:
            return None
        a = unparen(kids[0])


def window_parts(a):
    """The cursors window_made reads through, from the argument to the window's constructor's call (it
    and what makes it; the copy C++ makes of it on the way, and its template's arguments, are left to
    the steps), which the node that takes the window consumes."""
    out, a = [], unparen(a)
    while True:
        kids = [x for x in a.get_children() if x.kind not in (CK.TYPE_REF, CK.TEMPLATE_REF, CK.NAMESPACE_REF)]
        ref = a.referenced
        if a.kind == CK.CALL_EXPR and ref is not None and ref.kind == CK.CONSTRUCTOR \
                and not (ref.is_copy_constructor() or ref.is_move_constructor()):
            return out + [a]
        if a.kind in (CK.CXX_FUNCTIONAL_CAST_EXPR, CK.CALL_EXPR):
            out.append(a)       # `fixed<4>( p )`, a copy of the window: the same window
        if a.kind == CK.CXX_FUNCTIONAL_CAST_EXPR and kids:
            kids = kids[-1:]
        if len(kids) != 1:
            return out
        a = unparen(kids[0])


def is_bytes(t):
    """Whether a type is a byte view: a window (Strong::subarray, Strong::fixed), or the prover's own Bytes,
    known by its declaration's file, model/Bytes.hpp by its bytes, never by its spelling (the Fable review of
    ba540b1, plausible 6: a class of the program's own named Bytes was read as the view, its at() never read)."""
    if subarray_of(t) is not None or fixed_of(t) is not None:
        return True
    if t.get_canonical().spelling not in ("Bytes", "const Bytes"):
        return False
    f = t.get_canonical().get_declaration().location.file
    return f is not None and trusted_file(os.path.realpath(f.name), "Bytes.hpp")


def tokens_after(cursor, child):
    """The first token of `cursor` after the end of `child`: a binary operator's own token."""
    if cursor.kind in (CK.BINARY_OPERATOR, CK.COMPOUND_ASSIGNMENT_OPERATOR):
        # asked of the library itself: the words are not where the cursor says, inside a macro's argument
        text = operator_of(cursor)
        if text:
            return text
    end = child.extent.end.offset
    for t in cursor.get_tokens():
        if t.extent.start.offset >= end:
            return t.spelling
    refuse(cursor, "an operator the generator could not read (is it in a macro?)")


def plain_literal(c):
    """The number an integer literal says, through the conversions around it; or None. A literal
    a macro stands for (`AE_FINALIZE`, `( 1 )`) has no words of its own where it is used: Clang is
    asked its value."""
    c = unparen(c)
    if c.kind == CK.CHARACTER_LITERAL and c.type.get_canonical().kind == TK.WCHAR:
        return evaluated(c)         # `L'['`: a code point (since 2026-12-14), as Clang gives its value
    if c.kind != CK.INTEGER_LITERAL:
        return None
    if not any(True for _ in c.get_tokens()):
        return evaluated(c)
    return int(first_token(c).lower().rstrip("ul"), 0)


def evaluated(c):
    """The value Clang gives an integer literal (clang_Cursor_Evaluate, which the bindings do not
    declare); refused if it gives none."""
    import ctypes
    lib = ci.conf.lib
    if not getattr(lib, "_prooc_eval", False):
        lib.clang_Cursor_Evaluate.argtypes, lib.clang_Cursor_Evaluate.restype = [ci.Cursor], ctypes.c_void_p
        lib.clang_EvalResult_getKind.argtypes, lib.clang_EvalResult_getKind.restype = [ctypes.c_void_p], ctypes.c_int
        lib.clang_EvalResult_getAsLongLong.argtypes, lib.clang_EvalResult_getAsLongLong.restype = [ctypes.c_void_p], ctypes.c_longlong
        lib.clang_EvalResult_dispose.argtypes, lib.clang_EvalResult_dispose.restype = [ctypes.c_void_p], None
        lib._prooc_eval = True
    r = lib.clang_Cursor_Evaluate(c)
    if not r:
        refuse(c, "a literal Clang gives no value of")
    try:
        if lib.clang_EvalResult_getKind(r) != 1:        # CXEval_Int
            refuse(c, "a literal that is not an integer")
        return lib.clang_EvalResult_getAsLongLong(r)
    finally:
        lib.clang_EvalResult_dispose(r)


def outer_constant(v):
    """The number a const declared outside any class is, if a literal gives it; else None."""
    value = [x for x in v.get_children() if x.kind != CK.TYPE_REF]
    lit = plain_literal(value[0]) if len(value) == 1 else None
    it = int_of(v.type, v)
    return None if lit is None or it.signed else lit % (1 << it.width)


def unparen(c):
    while c.kind in (CK.UNEXPOSED_EXPR, CK.PAREN_EXPR) and len(list(c.get_children())) == 1:
        c = list(c.get_children())[0]
    return c


def first_token(cursor):
    for t in cursor.get_tokens():
        return t.spelling
    refuse(cursor, "an expression with no text of its own (is it in a macro?)")


def words(body):
    """The words of a body, as the compiler's tokenizer gives them, its comments left out."""
    return [t.spelling for t in body.get_tokens() if t.kind != ci.TokenKind.COMMENT]


def qual_of(cursor):
    """A class's name with its namespaces."""
    names, c = [cursor.spelling], cursor.semantic_parent
    while c is not None and c.kind == CK.NAMESPACE:
        names.insert(0, c.spelling)
        c = c.semantic_parent
    return "::".join(names)


# ---------------------------------------------------------------------------
# A closed set, and text with a bound (since 2026-12-14; docs/QUEUE.md item 45, gap k)
# ---------------------------------------------------------------------------

def std_held(t):
    """Whether t is a std::shared_ptr, a std::vector or a std::basic_string: a closed set's value or text,
    which only the forms read for them may name (closed_type, text_of)."""
    ct = t.get_canonical()
    return ct.kind == TK.RECORD and re.match(r"(const )?std::(__\w+::)?(shared_ptr|vector|basic_string)<", ct.spelling) is not None


def closed_base(t):
    """The base's cursor, where t is `std::shared_ptr<const B>` of a class B; else None."""
    ct = t.get_canonical()
    if ct.kind != TK.RECORD or not re.match(r"(const )?std::(__\w+::)?shared_ptr<", ct.spelling):
        return None
    if ct.get_num_template_arguments() != 1:
        return None
    a = ct.get_template_argument_type(0)
    d = a.get_canonical().get_declaration()
    if d is None or d.kind not in (CK.CLASS_DECL, CK.STRUCT_DECL):
        return None
    return d if a.is_const_qualified() else False


def text_of(t, cursor):
    """A TextT, where t is a std::vector of numbers or of wchar_t, or a std::wstring; else None."""
    ct = t.get_canonical()
    m = re.match(r"(const )?std::(__\w+::)?(vector|basic_string)<", ct.spelling) if ct.kind == TK.RECORD else None
    if m is None:
        return None
    e = ct.get_template_argument_type(0).get_canonical()
    if m.group(3) == "basic_string" and e.kind != TK.WCHAR:
        refuse(cursor, "text of `char` (a std::string; not yet: its elements are signed bytes, read as numbers nowhere "
                       "yet): a std::wstring, or a std::vector of wchar_t or of unsigned numbers, is read")
    it = int_of(e, cursor)
    if it.signed and e.kind != TK.WCHAR:
        refuse(cursor, "text of a signed type other than wchar_t")
    return TextT(it, ct.spelling)


CLOSED = {}         # the closed sets read for the class being read, by their base's name: each after those it makes
CLOSED_READING = set()


def closed_type(t, cursor):
    """A ClosedT, where t is `std::shared_ptr<const B>`, with B's set read (once); else None."""
    b = closed_base(t)
    if b is False:
        refuse(cursor, "a std::shared_ptr to what is not const: what it points to could be changed by any name "
                       "that shares it (a closed set is `std::shared_ptr<const B>`)")
    if b is None:
        return None
    read_closed(b, cursor)
    return ClosedT(b.spelling)


def subclasses(base):
    """Every class defined in the text read whose base is `base`, in the order of the text."""
    found = []

    def walk(c):
        for x in c.get_children():
            if x.kind == CK.NAMESPACE:
                walk(x)
            elif x.kind in (CK.CLASS_DECL, CK.STRUCT_DECL) and x.is_definition():
                bs = [b for b in x.get_children() if b.kind == CK.CXX_BASE_SPECIFIER]
                if any(b.type.get_canonical().get_declaration().get_usr() == base.get_usr() for b in bs):
                    found.append(x)
    walk(base.translation_unit.cursor)
    return found


def closed_members(classes):
    """The Clang names (USRs) of the classes of closed sets that these classes hold values of: each
    base, and its subclasses. They are read where a class holds one (read_closed), not alone."""
    out = set()
    for c in classes:
        for x in c.walk_preorder():
            b = closed_base(x.type) if x.kind in (CK.FIELD_DECL, CK.VAR_DECL, CK.CXX_METHOD) else None
            if x.kind == CK.CXX_METHOD:
                b = closed_base(x.result_type)
            if b:
                out.add(b.get_usr())
                out.update(s.get_usr() for s in subclasses(b))
    return out


def read_closed(base, at):
    """A closed set: its base and every subclass of it in the text read. Its values are made only by
    `std::make_shared` of one of those, in code that is proved, and are never handed in by code that
    is not (a closed set is not a parameter of the ABI): so the set is closed by construction, and
    the model's inductive is every value there can be."""
    name = base.spelling
    if name in CLOSED and CLOSED[name].usr != base.get_usr():
        refuse(at, "two closed sets of one name, '%s' (the model names a set by its base's name)" % name)
    if name in CLOSED:
        return CLOSED[name]
    if name in CLOSED_READING:
        refuse(at, "closed sets that make values of each other, or of themselves (not yet: the model's inductives "
                   "would be one another's)")
    CLOSED_READING.add(name)
    if not base.is_definition() or base.kind != CK.CLASS_DECL:
        refuse(at, "a closed set whose base '%s' is not a class defined in the text read" % name)
    z = cxx.Closed(name, place=where(base))
    z.usr = base.get_usr()
    z.decl = declared_at(base)
    texts = []
    for c in base.get_children():
        if c.kind == CK.CXX_ACCESS_SPEC_DECL:
            continue
        if c.kind == CK.DESTRUCTOR:
            body = [x for x in c.get_children() if x.kind == CK.COMPOUND_STMT]
            if (body and list(body[0].get_children())) or (not body and not any(t.spelling == "default" for t in c.get_tokens())):
                refuse(c, "a destructor that does something")
            continue
        if c.kind == CK.CXX_METHOD:
            if not c.is_virtual_method() or not c.is_const_method() or c.access_specifier != ci.AccessSpecifier.PUBLIC:
                refuse(c, "a method of a closed set's base that is not public, `virtual` and `const` (a value of a closed "
                          "set is const: what its methods give is all it does)")
            m = cxx.Method(c.spelling, True, True, None, place=where(c))
            m.usr = c.get_usr()         # a call through `->` is matched to it by this (method_of)
            m.decl = declared_at(c)
            rt = c.result_type
            if rt.get_canonical().kind == TK.VOID:
                refuse(c, "a method of a closed set that gives nothing: it is const, so it would do nothing")
            m.result = closed_type(rt, c) or typ(None, rt, c)
            if isinstance(m.result, ClosedT) and m.result.name == name:
                refuse(c, "a method of a closed set that gives a value of its own set (not yet)")
            for x in c.get_children():
                if x.kind == CK.PARM_DECL:
                    if x.type.get_canonical().kind not in UNSIGNED and x.type.get_canonical().kind != TK.WCHAR:
                        refuse(x, "a parameter of a closed set's method that is not a number or a wchar_t (not yet)")
                    m.params.append((x.spelling, int_of(x.type, x)))
            m.pure = c.is_pure_virtual_method()
            z.methods.append(m)
            texts.append(c)
            continue
        refuse(c, "%s in a closed set's base: it says its methods, and nothing else (no state, no constructor)"
                  % c.kind.name.lower().replace("_", " "))
    if not z.methods:
        refuse(base, "a closed set whose base says no method")
    subs = subclasses(base)
    if not subs:
        refuse(base, "a closed set with no subclass in the text read")
    for c in subs:
        k = read_closed_sub(c, base, z, texts)
        for m in k.methods:
            if m.fuel or m.rec or m.throws or m.ends or m.pre or m.lent or m.world or m.unread:
                refuse(c, "a method of a closed set, '%s', with a loop, a call of itself, a throw, an end of the process, "
                          "a pre, a borrow for writing, or a call outside (not yet)" % m.name)
        if k.ctor is not None and (k.ctor.throws or k.ctor.pre or len(k.ctors) > 1):
            refuse(c, "a subclass of a closed set whose constructor expects something or throws, or of more than one (not yet)")
        for f in k.fields:
            if not isinstance(f.type, Int) or f.count is not None:
                refuse(c, "a subclass of a closed set that holds other than numbers (not yet)")
        z.subs.append(k)
    CLOSED_READING.discard(name)
    CLOSED[name] = z
    return z


def read_closed_sub(cursor, base, z, base_texts):
    """A subclass of a closed set, read as a class is (read_whole), with the base's methods it does not
    override read as its own: every method of the base is then a method of each subclass."""
    for b in cursor.get_children():
        if b.kind == CK.CXX_BASE_SPECIFIER and b.access_specifier != ci.AccessSpecifier.PUBLIC:
            refuse(b, "a subclass of a closed set whose base is not public")
    mine = OPTIONS["only"], OPTIONS["no_invariant"]
    OPTIONS["only"], OPTIONS["no_invariant"] = None, True
    try:
        k, _ = read_whole(cursor, closed=(base, z, base_texts))
    finally:
        OPTIONS["only"], OPTIONS["no_invariant"] = mine
    if k.inv is not None:
        refuse(cursor, "an invariant of a subclass of a closed set (not yet: its values are made anywhere in what "
                       "is proved, and what holds of them is what the code that makes them shows)")
    return k


class BodyReader:
    """A method's body, the constructor's, or the invariant, read into the tree."""

    def __init__(self, klass, kc, ready, in_ctor=False, method=None, plain=False, fn=None):
        for f in (fn, fn.get_definition() if fn is not None else None):
            if f is not None:       # a body read where it is defined: outside the class, a closed set's subclass, a function used
                no_volatile(f)
        self.k = klass
        self.kc = kc                # the class's cursor, or None for a function
        self.ready = ready          # the methods read before this one, by name: what a call may name
        self.in_ctor = in_ctor
        self.plain = plain          # the invariant or a precondition: a condition on the fields, which cannot fail
        self.m = method
        self.assigned = set()       # constructor only: fields, and (field, index) for array elements
        self.head = None            # the body's pre( ... ), as with_pre wrote it at its head: its cursors (key)
        self.scope = [n for n, _ in method.params] if method else []     # the names a loop would carry
        self.loops = []             # the loops we are inside: the increment's cursor, or None
        self.count = 0              # the loops read
        self.in_block = 0           # inside a branch the model writes as a function of its own
        self.calls_fuel = False     # it calls a method that has a loop
        # Every name of a local or a parameter is bound by the declaration C++ binds it to, never by its
        # spelling (the owner, 2026-12-16; docs/PROPOSAL_names-by-declaration.md): `bound` is each
        # declaration read in this body, its name in the model and what it is. It is filled here and at
        # `declare` alone; a use is read by `decl_of` and `local`, and every table below of locals is keyed
        # by the declaration.
        self.bound = {}
        self.visible = []           # the names declared and in scope: a name is declared again only where none is
        params = [x for x in fn.get_children() if x.kind == CK.PARM_DECL and not is_caller(x.type)] if fn is not None else []
        if method is not None and fn is not None and [x.spelling for x in params] != method.declared:
            refuse(fn, "a function whose parameters are named otherwise where its body is than where it is declared: "
                       "the model names them as declared")
        for x in params:
            self.bound[x] = (apart(x, x.spelling, klass, method), "param")
            self.visible.append(x.spelling)
        if method is not None and params:
            method.param_decls = {x.spelling: declared_at(x) for x in params}     # (bind_names)
        assert fn is not None or method is None or not method.params, "a body with parameters read with no cursor to bind them by"
        decl = {x.spelling: x for x in params}
        self.objects = {decl[n]: t for n, t in method.params if isinstance(t, ClassT)} if method else {}
        self.made = {}          # the locals of a class's type made in this body, by declaration: their ObjDecl
        self.throw_ok = set()   # the calls that stand where a throw can be passed on (allow_throw)
        self.unread = set()         # locals of the type given back, not read: made to be given back (their declarations)
        self.filled = set()         # locals declared with no value, every byte of which the next statement copies in (their declarations)
        self.outcalls = 0           # calls of a function outside the program read in this method
        self.views = {decl[n]: n for n, t in method.params if isinstance(t, BytesT) and t.length and t.readable} if method else {}
        self.raw = {decl[n] for n, t in method.params if isinstance(t, BytesT) and t.length} if method else set()
        self.fixed = {n: t.fixed for n, t in method.params if isinstance(t, BytesT) and t.fixed} if method else {}
        self.closed_locals = {}     # the locals that are values of a closed set, by declaration: the set's
        self.every = None           # in the invariant's loop over every element of a text field: (the field, the loop's variable's declaration)

    # ---- names: by the declaration C++ binds each to

    def decl_of(self, c):
        """The declaration a name of a local or a parameter of this body is, as C++ binds it; None if c
        is not such a name (another variable of its spelling is not it)."""
        c = unparen(c)
        if c.kind != CK.DECL_REF_EXPR or c.referenced is None or c.referenced not in self.bound:
            return None
        return c.referenced

    def decl_named(self, name):
        """Where the local or parameter of this body in scope by this name is declared, as the tree says
        it (each name in scope is one declaration's: `declare` refuses another)."""
        assert name in self.visible, "decl_named: %s is not in scope" % name
        return declared_at(next(d for d, (n, _) in reversed(list(self.bound.items())) if n == name))

    def name_of(self, c):
        """The model's name of the local or parameter c names, or None."""
        d = self.decl_of(c)
        return self.bound[d][0] if d is not None else None

    def param_of(self, c):
        """The name of the parameter of this body c names, or None."""
        d = self.decl_of(c)
        return self.bound[d][0] if d is not None and self.bound[d][1] == "param" else None

    def local(self, c):
        """Name, of a use of a local or a parameter of this body; refused if C++ binds c to anything else."""
        d = self.decl_of(c)
        if d is None:
            refuse(c, "a name that is not a local or a parameter of this function, as C++ binds it (a global, "
                      "or another variable of the spelling of one, is state outside the class)")
        return Name(named(self.bound[d][0]), self.bound[d][1], place=where(c), decl=declared_at(d))

    # ---- a closed set, and text with a bound (since 2026-12-14; docs/QUEUE.md item 45, gap k)

    def text_field(self, c):
        """The text field a name of a field of this object is, through C++'s casts; or None."""
        c = unparen(c)
        if c.kind != CK.MEMBER_REF_EXPR or c.referenced is None or c.referenced.kind != CK.FIELD_DECL:
            return None
        f = self.own_member(c)
        if f is None or not isinstance(f.type, TextT):
            return None
        self.own_field(c)
        return f

    def text_call(self, c):
        """(the text field, the method's name, its arguments) of a call of a method of one of this
        object's text fields (`[]` for `f[i]`); or None."""
        if c.kind != CK.CALL_EXPR:
            return None
        parts = list(c.get_children())
        if c.spelling == "operator[]" and len(parts) == 3 and self.text_field(parts[0]) is not None:
            return self.text_field(parts[0]), "[]", [parts[2]]
        if parts and parts[0].kind == CK.MEMBER_REF_EXPR:
            base = list(parts[0].get_children())
            if len(base) == 1 and self.text_field(base[0]) is not None:
                return self.text_field(base[0]), c.spelling, parts[1:]
        return None

    def text_parts(self, c):
        """The text field's own name in a call text_call reads (the call itself is its node's)."""
        parts = list(c.get_children())
        if c.spelling == "operator[]":
            return [unparen(parts[0])]
        return [unparen(list(parts[0].get_children())[0])]

    def text_expr(self, c):
        """A number read of text: `f.size()`, or `f[i]`, owed below its size."""
        return consumes(self.text_read(c), *self.text_parts(c))

    def text_read(self, c):
        f, op, args = self.text_call(c)
        at = where(c)
        if self.in_ctor:
            refuse(c, "text read in the constructor")
        named(f.name)
        if op == "size" and not args:
            if int_of(c.type, c).width != 64:
                refuse(c, "size() of text, as other than 64 bits")
            return TextSize(f.name, place=at)
        if op == "[]":
            i = unparen(args[0])
            if self.every is not None and self.every[0] == f.name and i.kind == CK.DECL_REF_EXPR and i.referenced == self.every[1]:
                return consumes(TextElem(f.name, place=at), i)
            if self.plain:
                refuse(c, "an element of text in the invariant, but in a loop over every element of it, "
                          "`for ( T i = 0; i < %s.size(); i++ ) if ( !( ... %s[i] ... ) ) return false;`" % (f.name, f.name))
            it = int_of(args[0].type, args[0])
            if it.signed:
                refuse(args[0], "an index of a signed type (it could be negative): use an unsigned one")
            return TextAt(f.name, self.expr(args[0]), place=at)
        refuse(c, "text read by '%s' (size() and [] are read; push_back, clear, assign and = change it)" % op)

    def text_stmt(self, c):
        """A statement that changes one of this object's text fields: `f.push_back( x );`, `f.clear();`,
        `f.assign( g.begin() [+ i], g.end() );`, `f = g;`; or None."""
        x = c
        while x.kind == CK.UNEXPOSED_EXPR and len(list(x.get_children())) == 1:
            x = list(x.get_children())[0]
        if x.kind != CK.CALL_EXPR:
            return None
        at = where(c)
        parts = list(x.get_children())
        if x.spelling == "operator=" and len(parts) == 3 and self.text_field(parts[0]) is not None:
            f, g = self.text_field(parts[0]), self.text_field(parts[2])
            if g is None or g.type.ctype != f.type.ctype:
                refuse(x, "text assigned other than another text field of its own type, whole")
            named(f.name)
            named(g.name)
            return consumes(Set(Name(f.name, "field", place=where(unparen(parts[0])), decl=f.decl),
                                Name(g.name, "field", place=where(unparen(parts[2])), decl=g.decl), place=at), x)
        called = self.text_call(x)
        if called is None:
            return None
        f, op, args = called
        named(f.name)
        node = self.text_change(c, x, f, op, args)
        return consumes(node, x, *self.text_parts(x))

    def text_change(self, c, x, f, op, args):
        at = where(c)
        if op == "push_back" and len(args) == 1:
            t = int_of(args[0].type, args[0])
            if (t.width, t.signed) != (f.type.elem.width, f.type.elem.signed):
                refuse(args[0], "an element pushed that is not of the text's own type")
            return TextPush(f.name, self.expr(args[0]), place=at)
        if op == "clear" and not args:
            return TextClear(f.name, place=at)
        if op == "assign" and len(args) == 2:
            first, last = unparen(args[0]), unparen(args[1])
            n = None
            if first.kind == CK.CALL_EXPR and first.spelling == "operator+":
                bits = list(first.get_children())
                first, n = unparen(bits[0]), bits[-1]
            ends, made_of = [], [unparen(args[0])]
            for e, want in ((first, "begin"), (last, "end")):
                e = unparen(e)
                made_of += [e] + [unparen(y) for x in e.get_children() for y in x.get_children()]       # `g.begin()`: g
                inner = list(e.get_children())
                g = self.text_field(list(inner[0].get_children())[0]) if (e.kind == CK.CALL_EXPR and e.spelling == want and len(inner) == 1
                                                                       and inner[0].kind == CK.MEMBER_REF_EXPR
                                                                       and len(list(inner[0].get_children())) == 1) else None
                ends.append(g)
            if ends[0] is not None and ends[0].name == f.name:
                # (the Fable review of ba540b1, plausible 2: [sequence.reqmts], assign( i, j ): i and j are not iterators into the text itself)
                refuse(x, "text assigned from itself, `%s.assign( %s.begin() + i, %s.end() )`: a range of the text it is "
                          "assigned to, which C++ leaves undefined" % (f.name, f.name, f.name))
            if ends[0] is None or ends[1] is None or ends[0].name != ends[1].name or ends[0].type.ctype != f.type.ctype:
                refuse(x, "text assigned other than another text field's elements from an index to its end, "
                          "`%s.assign( g.begin() + i, g.end() )`" % f.name)
            g = ends[0]
            named(g.name)
            if n is None:
                return consumes(TextFrom(f.name, g.name, None, place=at), *made_of)
            lit = self.literal(n)
            if lit is not None:
                if lit < 0:
                    refuse(n, "text from a negative index")
                return consumes(TextFrom(f.name, g.name, Lit(lit, 64, place=where(n)), place=at), *made_of, n, *literal_of(n))
            # through the implicit conversion to the iterator's (signed) step alone, to a number of 64 bits
            # unsigned: what is under it is read by expr, every conversion as C++ makes it (docs/QUEUE.md
            # item 69: `+ static_cast<uint64_t>( static_cast<uint8_t>( i ) )` was read as i; and, its
            # review, `+ static_cast<uint32_t>( k )` as k)
            inner, stepped = n, []
            while inner.kind in (CK.UNEXPOSED_EXPR, CK.PAREN_EXPR) and len(list(inner.get_children())) == 1 \
                    and (inner.kind == CK.PAREN_EXPR or inner.type.get_canonical().kind in SIGNED):
                stepped.append(inner)
                inner = list(inner.get_children())[0]
            it = int_of(inner.type, inner)
            if it.signed or it.width != 64:
                refuse(n, "text from an index that is not an unsigned number of 64 bits")
            return consumes(TextFrom(f.name, g.name, self.expr(inner), place=at), *made_of, *stepped)     # (the step to the iterator's, above)
        refuse(x, "text changed by '%s' (push_back, clear, assign from an index to the end, and = are read)" % op)

    def closed_holder(self, c):
        """(a Name, its set's name), where c names a value of a closed set: a field of this object, a
        local, through C++'s casts; else None."""
        c = unparen(c)
        if c.kind == CK.MEMBER_REF_EXPR and c.referenced is not None and c.referenced.kind == CK.FIELD_DECL:
            f = self.own_member(c)
            if f is not None and isinstance(f.type, ClosedT):
                self.own_field(c)
                if self.in_ctor:
                    refuse(c, "a field read in the constructor (it may not have a value yet)")
                return Name(named(f.name), "field", place=where(c), decl=f.decl), f.type.name
        if self.decl_of(c) in self.closed_locals:
            return self.local(c), self.closed_locals[self.decl_of(c)]
        return None

    def virtual_call(self, c):
        """Virtual, for `p->m( args )` on a value of a closed set; or None."""
        if c.kind != CK.CALL_EXPR:
            return None
        parts = list(c.get_children())
        if not parts or parts[0].kind != CK.MEMBER_REF_EXPR:
            return None
        arrow = list(parts[0].get_children())
        if len(arrow) != 1 or unparen(arrow[0]).kind != CK.CALL_EXPR or unparen(arrow[0]).spelling != "operator->":
            return None
        held = list(unparen(arrow[0]).get_children())
        h = self.closed_holder(held[0]) if held else None
        if h is None:
            refuse(c, "a call through `->` of what is not the name of a value of a closed set (a field or a local "
                      "`std::shared_ptr<const B>`)")
        obj, name = h
        m = method_of(CLOSED[name].methods, c.referenced)
        if m is None:
            refuse(c, "a call of '%s', which is not a method of the closed set %s" % (c.spelling, name))
        if self.plain:
            refuse(c, "a closed set's method called in the invariant or a precondition (not yet)")
        args = parts[1:]
        if len(args) != len(m.params):
            refuse(c, "a call with a default argument")
        given = []
        for a, (_, t) in zip(args, m.params):
            ta = int_of(a.type, a)
            if (ta.width, ta.signed) != (t.width, t.signed):
                refuse(a, "an argument that is not the parameter's own type")
            given.append(self.expr(a))
        named(m.name)
        return consumes(bound_to(Virtual(obj, name, m.name, given, place=where(c)), {"closed": CLOSED[name].decl, "method": m.decl}),
                        unparen(arrow[0]), *chain(held[0], unparen(held[0])))     # (`->` of the shared_ptr, a member of its base: the value it holds)

    def closed_value(self, c, want):
        """A value of the closed set `want` (its base's name): made by `std::make_shared` of one of its
        subclasses, given by a method of a closed set, or a name of one."""
        x, walked = c, []
        while True:
            x = unparen(x)
            kids = [y for y in x.get_children() if y.kind not in (CK.TYPE_REF, CK.TEMPLATE_REF, CK.NAMESPACE_REF)]
            if x.kind == CK.CALL_EXPR and x.referenced is not None and x.referenced.kind == CK.CONSTRUCTOR and len(kids) == 1:
                walked.append(x)
                x = kids[0]         # (std::shared_ptr's own: a copy, a move, or from a pointer to a subclass)
                continue
            break
        at = where(c)
        if x.kind == CK.CALL_EXPR and x.spelling == "make_shared":
            t = x.type.get_canonical()
            made = t.get_template_argument_type(0).get_canonical().get_declaration() if t.get_num_template_arguments() == 1 else None
            z = CLOSED.get(want)
            sub = next((k for k in z.subs if made is not None and k.qual == qual_of(made) and k.name == made.spelling), None) if z else None
            if sub is None:
                refuse(c, "std::make_shared of what is not a subclass of the closed set %s read here" % want)
            args = kids[1:]
            if len(sub.ctors) > 1:
                refuse(c, "std::make_shared of a subclass of more than one constructor (not yet)")
            params = sub.ctor_params
            if len(args) != len(params):
                refuse(c, "std::make_shared handed other than what %s's constructor takes" % sub.name)
            given = []
            for a, (_, pt) in zip(args, params):
                ta = int_of(a.type, a)
                if (ta.width, ta.signed) != (pt.width, pt.signed):
                    refuse(a, "an argument that is not the parameter's own type")
                given.append(self.expr(a))
            if sub.ctor is not None and (sub.ctor.throws or sub.ctor.pre):
                refuse(c, "std::make_shared of a subclass whose constructor expects something, or throws (not yet)")
            # (a value of the set, made of that subclass: the shared_ptr's own making it one of the set's is that)
            return consumes(bound_to(MakeShared(want, sub, given, place=at), {"closed": z.decl}), x, *walked)
        v = self.virtual_call(x) if x.kind == CK.CALL_EXPR else None
        if v is not None:
            r = next(m for m in CLOSED[v.closed].methods if m.name == v.method).result
            if not isinstance(r, ClosedT) or r.name != want:
                refuse(c, "a value of the closed set %s that is not one: what %s gives" % (want, v.method))
            return consumes(v, *copies(c, x))
        h = self.closed_holder(x)
        if h is not None:
            if h[1] != want:
                refuse(c, "a value of the closed set %s that is of %s" % (want, h[1]))
            return consumes(h[0], *copies(c, x))
        refuse(c, "a value of the closed set %s made other than by std::make_shared of one of its subclasses, a method of "
                  "a closed set, or a name of one (a field or a local)" % want)

    # ---- expressions

    def this_member(self, c):
        """Whether c names a field declared in this class, as C++ binds it (a field of another class of its
        spelling is not one). What it is reached through is asked by the caller."""
        ref = c.referenced if c is not None else None
        return (c is not None and c.kind == CK.MEMBER_REF_EXPR and ref is not None and ref.kind == CK.FIELD_DECL
                and self.kc is not None and ref.semantic_parent is not None and ref.semantic_parent.canonical == self.kc.canonical)

    def own_member(self, c):
        """The field (cxx.Field) of this class c names, as C++ binds it; or None."""
        return self.k.field.get(c.referenced.spelling) if self.this_member(c) else None

    def own_field(self, c):
        ref = c.referenced
        if self.own_member(c) is None:
            refuse(c, "a member that is not a field of this class")
        for child in c.get_children():
            if child.kind != CK.CXX_THIS_EXPR:
                refuse(c, "a field reached through something other than this object")
        f = self.k.field[ref.spelling]
        if isinstance(f.type, ClassT):
            refuse(c, "the part '%s' used but by calling a method of it: a part is never copied, "
                      "assigned or handed on, so it is changed by its own methods and nothing else" % f.name)
        return f

    def array_place(self, c):
        """Elem, for an ARRAY_SUBSCRIPT_EXPR on one of the class's own arrays."""
        base, index = list(c.get_children())
        walked = []
        while base.kind in (CK.UNEXPOSED_EXPR, CK.PAREN_EXPR):
            walked.append(base)         # (the array made a pointer to its first, as C++ indexes)
            base = list(base.get_children())[0]
        if base.kind != CK.MEMBER_REF_EXPR:
            refuse(c, "an index into something that is not an array field of this class")
        f = self.own_field(base)
        if f.count is None:
            refuse(c, "an index into a field that is not an array")
        it = int_of(index.type, index)
        i = self.expr(index)
        if it.signed:
            lit = self.literal(index)
            if lit is None:
                refuse(index, "an index of a signed type (it could be negative): use an unsigned one")
            return consumes(Elem(f.name, i, lit, place=where(c)), base, *walked)
        return consumes(Elem(f.name, i, None, place=where(c)), base, *walked)

    def literal(self, c):
        """A literal's number, or a constant of the class's (a name for one)."""
        lit = plain_literal(c)
        if lit is not None:
            return lit
        c = unparen(c)
        if c.kind == CK.DECL_REF_EXPR and self.constant(c) is not None:
            return self.constant(c)
        return None

    def constant(self, c):
        ref = c.referenced
        if ref is not None and ref.kind == CK.VAR_DECL and (self.kc is not None and ref.semantic_parent == self.kc):
            return self.k.constants.get(ref.spelling)
        if ref is not None and ref.kind == CK.VAR_DECL:
            for u in self.k.uses.values():      # U::NAME, of a class it takes: that very declaration, by USR
                if ref.get_usr() in getattr(u, "constant_usrs", {}):
                    return u.constants[u.constant_usrs[ref.get_usr()]]
        if (ref is not None and ref.kind == CK.VAR_DECL and ref.semantic_parent.kind in (CK.NAMESPACE, CK.TRANSLATION_UNIT)
                and ref.type.is_const_qualified()):
            return outer_constant(ref)       # a name for a number, beside the classes
        return None

    def calls_itself(self, c):
        """Whether a CALL_EXPR calls the method (or the function) being read: it recurs."""
        ref = c.referenced
        return (self.m is not None and not self.in_ctor and self.m.usr is not None and ref is not None
                and ref.kind in (CK.CXX_METHOD, CK.FUNCTION_DECL) and ref.get_usr() == self.m.usr)

    def own_call(self, c, stmt=False):
        """Call, if a CALL_EXPR calls a method of this class on this object, or the method (or the
        function) being read calls itself; else None. `stmt`: the call is a statement of its own,
        where what it is lent for writing is written back."""
        parts = list(c.get_children())
        if parts and self.calls_itself(c):
            if parts[0].kind == CK.MEMBER_REF_EXPR and any(x.kind != CK.CXX_THIS_EXPR for x in parts[0].get_children()):
                refuse(c, "a method called on something other than this object")
            if self.plain:
                refuse(c, "a call in the invariant or a precondition")
            if self.loops:
                refuse(c, "a call of '%s' by itself in a loop (not yet: a loop's round is a function of its own, "
                          "written before the method)" % c.referenced.spelling)
            if self.m.throws or self.m.ends:
                refuse(c, "a call of '%s' by itself, which may throw or end the process (not yet: what it gives back "
                          "is then an Outcome)" % c.referenced.spelling)
            not_checked(c, self.m.name, c.referenced.spelling)
            m = self.m
            m.rec = True
        else:
            if not parts or parts[0].kind != CK.MEMBER_REF_EXPR:
                return None
            ref = parts[0].referenced
            if ref is None or ref.kind != CK.CXX_METHOD or (self.kc is None or ref.semantic_parent != self.kc):
                return None
            if any(x.kind != CK.CXX_THIS_EXPR for x in parts[0].get_children()):
                refuse(c, "a method called on something other than this object")
            if self.plain and not self.in_ctor and self.m is not None and len(parts) == 1:
                g = getter_value(method_of(self.ready.values(), ref))      # a precondition said by the ABI: by a getter
                if g is not None:
                    return bound_to(Getter(ref.spelling, g, place=where(c)), {"method": declared_at(ref)})
            if self.in_ctor or self.plain:
                refuse(c, "a call in the constructor or the invariant (in a precondition, a call of a const "
                          "method that takes nothing and is `return value;` alone is read as that value)")
            not_checked(c, self.m.name if self.m else "the constructor", ref.spelling)
            m = method_of(self.ready.values(), ref)
            if m is None:
                refuse(c, "a call to '%s', which is not written before this method (and is not this method "
                          "calling itself): the model of a call is the model of what is called" % ref.spelling)
            if m.ends:
                refuse(c, "a call of '%s', which may end the process: what its caller does then is not read yet" % m.name)
        self.lent_call(c, m, written_back=stmt)
        if m.throws:
            self.may_throw(c, m)
        args = parts[1:]
        # A view is handed on as a pointer and its length, two arguments for one parameter, as to a
        # constructor (sub_view): n bytes of one of this method's views, from j, owed within it.
        if len(args) != sum(2 if isinstance(t, BytesT) and t.length else 1 for _, t in m.params):
            refuse(c, "a call with a default argument")
        given = []
        for _, t in m.params:
            a = args.pop(0)
            if isinstance(t, BytesT) and not t.length:      # a window: this method's own, handed on whole
                w = self.window_arg(a)
                given.append(read_as(Name(w.view, "param", place=where(a), decl=self.decl_named(w.view)), w) if w.j is None and isinstance(w.n, Size) else w)
                continue
            if isinstance(t, BytesT):
                n = args.pop(0)
                pa, ln = read_of(a), read_of(n)
                # the view itself (of bytes read as they are, or of chars), with its own length: handed on as it is
                whole = self.name_of(pa) if self.decl_of(pa) in self.views or self.decl_of(pa) in self.raw else None
                if whole is not None and t.length and self.m.lengths.get(self.param_of(ln)) == whole:
                    given.append(consumes(Name(named(whole), "param", place=where(a), decl=declared_at(self.decl_of(pa))), pa, ln))
                else:
                    given.append(self.sub_view(a, n, t))
                    if given[-1].field is not None:
                        self.view_apart(c, a, m)
                continue
            if isinstance(t, TermT):
                given.append(self.texpr(a))
                continue
            if isinstance(t, ClassT):
                o = unparen(a)
                while o.kind == CK.CALL_EXPR and len(list(o.get_children())) == 1:     # the copy C++ makes of it
                    o = unparen(list(o.get_children())[0])
                if not t.same(self.objects.get(self.decl_of(o))):
                    refuse(a, "an argument of a class's type that is not the name of a value of that class")
                given.append(consumes(Name(named(self.name_of(o)), "object", place=where(o), decl=declared_at(self.decl_of(o))), *copies(a, o)))
                continue
            if int_of(a.type, a).width != t.width:
                refuse(a, "an argument that is not the parameter's own type")
            given.append(self.expr(a))
        if m.lent:      # each is written back after the call: so it is a name of the caller's, and handed once
            lent = [a for (n, _), a in zip(m.params, given) if n in m.lent]
            for a in lent:
                # a part of one of this method's windows lent for writing, `w.sub( j, n )` (since 2026-12-13):
                # written back into w at j when the call returns. What the call may touch is that part alone.
                if isinstance(a, Sub) and a.field is None and a.view in self.m.lent:
                    continue
                if not isinstance(a, Name) or a.what not in ("param", "local"):
                    refuse(c, "a call of '%s', lent for writing what is not a name of a parameter or a local, nor a "
                              "sub() of a window this method is lent for writing: what it writes is written back to "
                              "that (a number by its variable)" % m.name)
            # The borrow's one name: while a part of w is lent for writing, the call is handed nothing else
            # of w: not w, and not another part of it (not yet: that two parts do not overlap is not proved)
            names = [a.x for a in given if isinstance(a, Name)] + [a.view for a in given if isinstance(a, Sub)]
            if any(names.count(a.x if isinstance(a, Name) else a.view) > 1 for a in lent):
                refuse(c, "a call of '%s' handed one name twice, once lent for writing (or two windows of one window, "
                          "one of them lent for writing): the two would be one memory in the C++, and two in the model" % m.name)
        if m.fuel:
            self.calls_fuel = True
        named(m.name)
        return Call(m, given, place=where(c))

    def view_apart(self, c, a, m):
        """Refused: a view of one of this object's own arrays (`a`, handed at the call `c` to the method `m` of
        this class) where that method, or one it calls, names the array itself. The model hands the view as a
        copy of the bytes made at the call (Prooc.Bytes.ofArray); in C++ it is the array, live: a write of the
        array in the callee is seen through the view, and a copy of the view into it overlaps (the Fable review
        of ba540b1, finding 3). A callee that never names the array cannot tell the two apart. By Clang's
        binding of each member named in the callee's text, and in the text of every function it calls that is
        defined in the text read."""
        fields = {x.referenced.get_usr() for x in a.walk_preorder()
                  if x.kind == CK.MEMBER_REF_EXPR and x.referenced is not None and x.referenced.kind == CK.FIELD_DECL}
        if not fields:
            refuse(a, "a view of this object's own bytes handed to '%s', of a field Clang does not name: whether the "
                      "method names it itself is not seen" % m.name)
        seen, todo = set(), [c.referenced]
        while todo:
            f = todo.pop()
            f = f.get_definition() if f is not None else None
            if f is None:
                refuse(c, "a view of this object's own bytes handed to '%s', whose text (or that of what it calls) is not "
                          "found: whether it names those bytes itself is not seen" % m.name)
            if f.get_usr() in seen:
                continue
            seen.add(f.get_usr())
            for x in f.walk_preorder():
                if x.kind == CK.MEMBER_REF_EXPR and x.referenced is not None and x.referenced.get_usr() in fields:
                    refuse(a, "a view of this object's own `%s` handed to '%s', which names `%s` itself%s: the view is "
                              "that array in C++, live, and a copy made at the call in the model; hand it a copy of the "
                              "bytes, or let it read the field" % (x.referenced.spelling, m.name, x.referenced.spelling,
                                                                 "" if f.get_usr() == c.referenced.get_definition().get_usr()
                                                                 else " (in '%s', which it calls)" % f.spelling))
                if x.kind in (CK.CALL_EXPR, CK.MEMBER_REF_EXPR, CK.DECL_REF_EXPR) and x.referenced is not None \
                        and x.referenced.kind in FUNCTIONS and not in_system(x.referenced.location):
                    todo.append(x.referenced)       # (one with no text here is refused above: not seen)

    def view_of(self, c):
        """The view a pointer's name stands for (a parameter, or a local made from one), or None."""
        return self.views.get(self.decl_of(c))

    def other_call(self, c, term=False):
        """OtherCall, for a call to a const method of a parameter that is another class; or None.
        `term`: the call stands where a part's method may be handed a term (part_gives)."""
        parts = list(c.get_children())
        if not parts or parts[0].kind != CK.MEMBER_REF_EXPR:
            return None
        part = self.part_of(parts[0])
        if part is not None:
            if self.in_ctor or (self.plain and self.m is not None):
                refuse(c, "a call on a part in the constructor or a precondition")
            ct = part.type
        else:
            base = [unparen(x) for x in parts[0].get_children()]
            if len(base) == 1 and base[0].kind == CK.DECL_REF_EXPR:
                self.local(base[0])         # refused, if C++ binds it to other than a local or parameter of this body
            if len(base) != 1 or self.decl_of(base[0]) not in self.objects:
                return None
            ct = self.objects[self.decl_of(base[0])]
        k = ct.k
        ref = parts[0].referenced
        m = method_of(k.methods, ref) if ref is not None and ref.kind == CK.CXX_METHOD else None
        if m is None or not m.const or not m.public or m.result is None or len(parts) - 1 != len(m.params):
            refuse(c, "a call on a %s that is not to a public const method of its class that gives a number"
                      % ("part" if part is not None else "parameter") + (" (one that changes the part is a statement "
                      "of its own)" if part is not None and m is not None and not m.const else ""))
        if m.ends:
            refuse(c, "a call of '%s', which may end the process: what its caller does then is not read yet" % m.name)
        self.lent_call(c, m)
        if m.throws:
            self.may_throw(c, m)
        given = []
        for a, (_, t) in zip(parts[1:], m.params):
            t = ct.of(t)
            if part is not None and term and isinstance(t, TermT):
                given.append(self.part_term(a))
                continue
            if not isinstance(t, Int) or int_of(a.type, a).width != t.width:
                refuse(a, "an argument that is not the parameter's own type")
            given.append(self.expr(a))
        if m.fuel:
            self.calls_fuel = True
        named(m.name)
        if part is not None:
            return consumes(bound_to(OtherCall(named(part.name), ct, m, given, field=True, place=where(c)), {"obj": part.decl}), *receiver(parts[0]))
        return consumes(bound_to(OtherCall(named(self.name_of(base[0])), ct, m, given, place=where(c)), {"obj": declared_at(self.decl_of(base[0]))}), base[0])

    def part_term(self, a):
        """A Strong::Term handed to a part's method (since 2026-12-19, sample/porter/): the name of a
        parameter or a local of this method, a term this method holds by value. The part's method is
        handed its value, as a number's: in the model the part's state after, and what it gives back,
        are of the part's state before and that value alone."""
        at = self.term_at(a)
        if at.kind != CK.DECL_REF_EXPR:
            refuse(a, "a Strong::Term handed to a part's method that is not the name of a parameter or a local of "
                      "this method (not yet: a term a part is handed is one this method was given, or one a "
                      "part's method gave back, kept in a local)")
        return self.texpr(a)

    def part_gives(self, c):
        """OtherCall, if a CALL_EXPR calls a const method of a part that gives a Strong::Term: read
        only as a local's first value, `Strong::Term x = part.method( ... );` (since 2026-12-19). Else None."""
        parts = list(c.get_children()) if c.kind == CK.CALL_EXPR else []
        if not parts or parts[0].kind != CK.MEMBER_REF_EXPR or self.part_of(parts[0]) is None:
            return None
        call = self.other_call(c, term=True)
        if not isinstance(call.method.result, TermT):
            refuse(c, "a call on a part, as a term, of a method that gives none")
        return call

    def part_of(self, callee):
        """The field a method is called on, if it is a part: a field of this class that is a value
        of another class, reached through this object; or None."""
        base = [unparen(x) for x in callee.get_children()]
        if len(base) != 1 or base[0].kind != CK.MEMBER_REF_EXPR:
            return None
        f = self.own_member(base[0])
        if f is None:
            return None
        if any(x.kind != CK.CXX_THIS_EXPR for x in base[0].get_children()):
            refuse(callee, "a part reached through something other than this object")
        return f if isinstance(f.type, ClassT) else None

    def allow_throw(self, c):
        """A call that stands where what it throws can be passed on: the whole value of a `return`
        or of a local's first value, or a statement of its own (through C++'s casts and copies)."""
        while c is not None:
            c = unparen(c)
            self.throw_ok.add(c.hash)
            inner = list(c.get_children()) if c.kind in (CK.UNEXPOSED_EXPR, CK.CALL_EXPR) else []
            c = inner[0] if c.kind == CK.UNEXPOSED_EXPR and len(inner) == 1 else None

    def fn_do(self, c):
        """FnDo, if a CALL_EXPR calls a function of the set that is lent a value of another class for
        writing (`U&`), as a statement of its own (REQ19/DOM-5: the write back at a proved caller); else
        None. Each such value is handed by the caller's own name of it, one it may itself change: a
        parameter it is lent for writing, or a local it made."""
        ref = c.referenced
        u = used_function(ref) if ref is not None and ref.kind == CK.FUNCTION_DECL else None
        if u is None or not u.methods[0].lent:
            return None
        m = u.methods[0]
        if any(not isinstance(t, ClassT) for p, t in m.params if p in m.lent):
            return None         # (a number or a window lent for writing: not yet, refused where the call is read)
        if self.in_ctor or self.plain or self.loops or self.in_block or self.m is None:
            refuse(c, "a call of a function lent a value for writing, in a loop, a branch of more than one statement, "
                      "the constructor, the invariant or a precondition: what it gives back is written back only in the body's own statements")
        if m.throws:
            refuse(c, "a call of '%s', which is lent a value for writing and may throw (not yet)" % ref.spelling)
        call = self.fn_call(c, stmt=True)
        names = [a.x for (p, _), a in zip(m.params, call.args) if p in m.lent]
        every = [a.x for (_, t), a in zip(m.params, call.args) if isinstance(t, ClassT)]
        if any(every.count(n) > 1 for n in names):
            refuse(c, "a call of '%s' handed one name twice, once lent for writing: the two would be one memory in the C++, and two in the model" % ref.spelling)
        for a, (p, _) in zip(list(c.get_children())[1:], m.params):
            if p not in m.lent:
                continue
            d = self.decl_of(unparen(a))
            if d in self.made:
                self.made[d].changed = True
            elif self.param_of(unparen(a)) not in self.m.lent:
                refuse(a, "a value lent on for writing that this method may not change: it is a parameter this method is lent "
                          "for writing (`U&`), or a local it made")
        return FnDo(call, names, place=where(c))

    def fn_call(self, c, stmt=False):
        """OtherCall, for a call of a function of the set (`uses U`): the call of its model, on its
        one state, with what it expects of its caller, or may throw, owed here as at a method's.
        `stmt`: as a statement of its own, lent values for writing (fn_do)."""
        ref = c.referenced
        if ref is None or ref.kind != CK.FUNCTION_DECL:
            return None
        u = used_function(ref)
        if u is None:
            return None
        m = u.methods[0]
        not_checked(c, self.m.name if self.m else "the constructor", ref.spelling)
        if self.in_ctor or self.plain:
            refuse(c, "a call of a function in the constructor, the invariant or a precondition")
        args = list(c.get_children())[1:]
        if len(args) != len(m.params):
            refuse(c, "a call with a default argument")
        if m.ends:
            refuse(c, "a call of '%s', which may end the process: what its caller does then is not read yet" % ref.spelling)
        if not stmt:
            self.lent_call(c, m)
        if m.throws:
            self.may_throw(c, m)
        given = []
        for a, (_, t) in zip(args, m.params):
            if isinstance(t, ClassT) and getattr(t.k, "vocabulary", False):
                # (REQ19/DOM-5, point 5) what is written over a vocabulary is read where S is the vocabulary; at a class
                # that fits, C++ binds a call handed the value by that class's type, which may be another function
                refuse(a, "a value of a vocabulary handed on to a function (not yet: at a class that fits, C++ binds the "
                          "call by that class, and what was read is the call at the vocabulary)")
            if isinstance(t, ClassT):
                # A value of another domain lent on, to read (`const U&`): by the caller's own name of it, a
                # parameter or a local of that class. The function reads it as its own parameter is read, and
                # keeps none of it (the borrow's rule, held where the function is read).
                b = unparen(a)
                ct = self.objects.get(self.decl_of(b)) if b.kind == CK.DECL_REF_EXPR else None
                if ct is None or ct.k.name != t.k.name or ct.ga != t.ga:
                    refuse(a, "a value of another class handed to a function of the set that is not the name of a parameter "
                              "or a local of that class (it is lent on by its own name)")
                given.append(self.local(b))
                continue
            if not isinstance(t, Int) or int_of(a.type, a).width != t.width:
                refuse(a, "an argument that is not the parameter's own type (a function of the set is handed numbers)")
            given.append(self.expr(a))
        self.k.uses[u.name] = u
        return bound_to(OtherCall(u.name, ClassT(u, None, None), m, given, fn=True, place=where(c)), {"obj": u.decl})

    def lent_call(self, c, m, written_back=False):
        """A call, from proved code, of what is lent something for writing. A call of a method of
        this class (or of itself) as a statement of its own: the caller's model writes back what the
        call gives back of each (own_call). Anywhere else, not yet (refused, so that nothing is read
        as unchanged that the call may write)."""
        if m.lent and written_back and m.throws:
            refuse(c, "a call of '%s', which is lent %s for writing and may throw (not yet: the write back of "
                      "an Outcome)" % (m.name, ", ".join(m.lent)))
        if m.lent and not written_back:
            refuse(c, "a call of '%s', which is lent %s for writing, from proved code (not yet: the write back at a "
                      "proved caller)" % (m.name, ", ".join(m.lent)))

    def may_throw(self, c, m):
        """A call of a method that may throw is read where its throw is passed on, and the caller
        then may throw what it throws (read_method marked it so): nothing is caught."""
        if (c.hash not in self.throw_ok or self.loops or self.in_block or self.in_ctor or self.plain
                or self.m is None or not self.m.throws):
            refuse(c, "a call of '%s', which may throw, where its throw is not passed on: it is read as "
                      "`return call;`, `T x = call;` or a statement of its own, not inside an expression, "
                      "a loop or a branch of more than one statement" % m.name)

    def local_do(self, c):
        """LocalDo, if a CALL_EXPR calls a method that is not const of a local value of another class
        made in this body; else None. The local is changed as a part is, by its own public methods,
        handed numbers; what each expects of its caller is owed here, as at a part's call."""
        parts = list(c.get_children())
        if not parts or parts[0].kind != CK.MEMBER_REF_EXPR:
            return None
        base = [unparen(x) for x in parts[0].get_children()]
        if len(base) == 1 and base[0].kind == CK.DECL_REF_EXPR:
            self.local(base[0])         # refused, if C++ binds it to other than a local or parameter of this body
        # (or a parameter of another class's value lent for writing, `U& x`: changed as a local is, by U's own methods)
        lent = len(base) == 1 and self.m is not None and self.decl_of(base[0]) in self.objects and self.param_of(base[0]) in self.m.lent
        if len(base) != 1 or (self.decl_of(base[0]) not in self.made and not lent):
            return None
        ref = parts[0].referenced
        u = self.objects[self.decl_of(base[0])]
        m = method_of(u.k.methods, ref) if ref is not None and ref.kind == CK.CXX_METHOD else None
        if m is None or m.const:
            return None         # a const one is read as an expression (other_call)
        if self.in_ctor or self.plain or self.loops or self.in_block:
            refuse(c, "a call that changes a local value of a class, in a loop, a branch of more than one statement, "
                      "the constructor, the invariant or a precondition: a local is changed only in the body's own statements")
        if not m.public or len(parts) - 1 != len(m.params):
            refuse(c, "a call on a local value of a class that is not to a public method of its class, with every argument")
        not_checked(c, self.m.name, m.name)
        self.lent_call(c, m)
        if m.ends:
            refuse(c, "a call of '%s', which may end the process: what its caller does then is not read yet" % m.name)
        if m.throws:
            self.may_throw(c, m)
        given = []
        for a, (_, t) in zip(parts[1:], m.params):
            t = u.of(t)
            if not isinstance(t, Int) or int_of(a.type, a).width != t.width:
                refuse(a, "an argument that is not the parameter's own type (a local's method is handed numbers)")
            given.append(self.expr(a))
        if m.fuel:
            self.calls_fuel = True
        named(m.name)
        if not lent:
            self.made[self.decl_of(base[0])].changed = True
        return consumes(bound_to(LocalDo(named(self.name_of(base[0])), u, m, given, place=where(c)), {"x": declared_at(self.decl_of(base[0]))}), base[0])

    def part_do(self, c):
        """FieldDo, if a CALL_EXPR calls a method that is not const of a part; else None."""
        parts = list(c.get_children())
        if not parts or parts[0].kind != CK.MEMBER_REF_EXPR:
            return None
        part = self.part_of(parts[0])
        ref = parts[0].referenced
        if part is None or ref is None or ref.kind != CK.CXX_METHOD:
            return None
        m = method_of(part.type.k.methods, ref)
        if m is None or m.const:
            return None         # a const one is read as an expression (other_call), and refused as a statement there
        if self.in_ctor or self.plain:
            refuse(c, "a call on a part in the constructor, the invariant or a precondition")
        if not m.public or len(parts) - 1 != len(m.params):
            refuse(c, "a call on a part that is not to a public method of its class, with every argument")
        not_checked(c, self.m.name, m.name)
        self.lent_call(c, m)
        if m.ends:
            refuse(c, "a call of '%s', which may end the process: what its caller does then is not read yet" % m.name)
        if m.throws:
            self.may_throw(c, m)
        given = []
        for a, (_, t) in zip(parts[1:], m.params):
            t = part.type.of(t)
            if isinstance(t, TermT):
                given.append(self.part_term(a))
                continue
            if not isinstance(t, Int) or int_of(a.type, a).width != t.width:
                refuse(a, "an argument that is not the parameter's own type (a part's method is handed numbers)")
            given.append(self.expr(a))
        if m.fuel:
            self.calls_fuel = True
        named(m.name)
        return consumes(FieldDo(named(part.name), part.type, m, given, place=where(c)), *receiver(parts[0]))

    def of_t(self, c):
        """Whether an expression is of a class template's own type T, or one of its value parameters."""
        if not getattr(self.k, "generic", None):
            return False
        g = unparen(c)
        return is_gen(self.k, g.type) or (g.kind == CK.DECL_REF_EXPR and g.referenced is not None
                                         and g.referenced.kind == CK.TEMPLATE_NON_TYPE_PARAMETER)

    def gexpr(self, g):
        """A value of the type T: a name for one, and nothing else. Nothing is done to a T but to
        keep it, hand it back, and compare it."""
        if (g.kind == CK.DECL_REF_EXPR and g.referenced is not None and g.referenced.kind == CK.TEMPLATE_NON_TYPE_PARAMETER
                and self.kc is not None and g.referenced.semantic_parent == self.kc):
            return Name(named(g.spelling), "generic", place=where(g), decl=declared_at(g.referenced))      # the class template's own parameter, as C++ binds it
        if self.decl_of(g) is not None:
            return self.local(g)
        if g.kind == CK.MEMBER_REF_EXPR:
            f = self.own_field(g)
            if self.in_ctor:
                refuse(g, "the constructor reads a field")
            return Name(named(f.name), "field", place=where(g), decl=f.decl)
        refuse(g, "of a class template's type %s, only a name for a value: nothing is known of the "
                  "type but that two of it compare by `<=`" % self.k.generic[0])

    def term_op(self, c):
        """TermOp, for a call of one of trusted/term.h's functions; else None."""
        ref = c.referenced if c.kind == CK.CALL_EXPR else None
        if ref is None or ref.kind != CK.FUNCTION_DECL or not in_term_h(ref) or ref.spelling not in TERM_OPS:
            return None
        if ref.spelling == "key" and any(isinstance(f.type, CipherT) for f in self.k.field.values()):
            # The model reads key() as the key, wherever it is called; refused here so that a handle's
            # promise holds of the C++ too (trusted/term.h, Strong::Cipher)
            refuse(c, "Strong::key() in a class that holds a Strong::Cipher: an end that holds a handle reaches the "
                      "key only through it, by sealing and opening")
        if ref.spelling == "key" and self.kc is not None and holds_cipher(self.kc.type):
            # (the same promise, of a handle a part holds: what has such an end reaches the key only through the end)
            refuse(c, "Strong::key() in a class with a part that holds a Strong::Cipher: what has an end that holds a "
                      "handle reaches the key only through that end's steps")
        takes, gives = TERM_OPS[ref.spelling]
        args = list(c.get_arguments())
        if len(args) != len(takes):
            refuse(c, "term.h's %s, with %d arguments, not %d" % (ref.spelling, len(args), len(takes)))
        given = []
        for a, t in zip(args, takes):
            if t == "term":
                given.append(self.texpr(a))
                continue
            it = int_of(a.type, a)
            if it.signed or it.width != 64:
                refuse(a, "an argument that is not the parameter's own type (an unsigned 64-bit number)")
            given.append(self.expr(a))
        return bound_to(TermOp(ref.spelling, given, gives, place=where(c)), {"name": declared_at(ref)})

    def texpr(self, c):
        """A Strong::Term: the name of one (a local, a parameter, a field), a call of one of term.h's
        functions that gives one, or of this class's method that does. Where C++ copies a term, the
        copy is the term."""
        return consumes(self.term_of(c), *copies(c, self.term_at(c)))

    @staticmethod
    def term_at(c):
        """Where a term is, below the copies C++ makes of it (texpr)."""
        while True:
            c = unparen(c)
            ref = c.referenced
            kids = [x for x in c.get_children() if x.kind not in (CK.TYPE_REF, CK.NAMESPACE_REF)]
            if (c.kind == CK.CALL_EXPR and ref is not None and ref.kind == CK.CONSTRUCTOR and in_term_h(ref)
                    and (ref.is_copy_constructor() or ref.is_move_constructor()) and len(kids) == 1):
                c = kids[0]
                continue
            return c

    def term_of(self, c):
        while True:
            c = unparen(c)
            ref = c.referenced
            kids = [x for x in c.get_children() if x.kind not in (CK.TYPE_REF, CK.NAMESPACE_REF)]
            if (c.kind == CK.CALL_EXPR and ref is not None and ref.kind == CK.CONSTRUCTOR and in_term_h(ref)
                    and (ref.is_copy_constructor() or ref.is_move_constructor()) and len(kids) == 1):
                c = kids[0]
                continue
            break
        at = where(c)
        ref = c.referenced
        if c.kind == CK.DECL_REF_EXPR:
            return self.local(c)
        if c.kind == CK.MEMBER_REF_EXPR:
            f = self.own_field(c)
            if not isinstance(f.type, TermT):
                refuse(c, "a field that is not a Strong::Term where one is wanted")
            if self.in_ctor:
                refuse(c, "a field read in the constructor (it may not have a value yet)")
            return Name(named(f.name), "field", place=at, decl=f.decl)
        op = self.term_op(c)
        if op is not None and op.gives == "term":
            return op
        if op is None and c.kind == CK.CALL_EXPR and self.own_call(c) is not None:
            call = self.own_call(c)
            if not call.method.const or not isinstance(call.method.result, TermT):
                refuse(c, "a call inside an expression to a method that is not const, or gives nothing: "
                          "make the call a statement of its own")
            return call
        refuse(c, "a Strong::Term that is not the name of one, nor made by term.h's functions (%s)" % ", ".join(TERM_OPS))

    def term_set(self, c):
        """Set, for `x = term;` where x is a Strong::Term (C++'s own copy of one): of a field, a local
        or a parameter. Else None."""
        c = unparen(c)
        ref = c.referenced if c.kind == CK.CALL_EXPR else None
        if ref is None or ref.kind != CK.CXX_METHOD or ref.spelling != "operator=" or not in_term_h(ref):
            return None
        parts = list(c.get_children())
        lhs, value = unparen(parts[0]), parts[-1]
        if lhs.kind == CK.MEMBER_REF_EXPR:
            f = self.own_field(lhs)
            target = Name(named(f.name), "field", place=where(lhs), decl=f.decl)
            if isinstance(f.type, CipherT):
                # A handle of the cipher (G4) is made once, by the constructor, and is then only sealed
                # and opened with: it holds the key the two ends share (Network.Ops.key).
                words = [w.spelling for w in value.get_tokens()]
                if not self.in_ctor or words not in (["Strong", "::", "Cipher", "(", ")"], ["Cipher", "(", ")"]):
                    refuse(c, "a Strong::Cipher assigned other than by the constructor, `%s = Strong::Cipher();`" % f.name)
                self.assigned.add(f.name)
                return Set(target, consumes(TermOp("key", [], "term", place=where(value)), value, whole=True), place=where(c))     # (its words, above)
            if self.in_ctor:
                self.assigned.add(f.name)
        elif lhs.kind == CK.DECL_REF_EXPR:
            target = self.local(lhs)
        else:
            refuse(c, "an assignment to something that is not a local, a parameter or a field")
        return Set(target, self.texpr(value), place=where(c))

    def cipher_call(self, c):
        """For `h.seal( n, body )` or `h.open( n, body )`, h a field of this class that is a Strong::Cipher
        (trusted/term.h; G4): (the method's name, the key h holds, n, the body lent, a term local or
        parameter of this method's). Else None. The body is sealed or opened in place: as Network.Ops,
        `seal key (pub n) body`, or `opened_in key (pub n) body`; `open` also gives whether it opened."""
        while c.kind == CK.UNEXPOSED_EXPR and len(list(c.get_children())) == 1:
            c = list(c.get_children())[0]
        c = unparen(c)
        ref = c.referenced if c.kind == CK.CALL_EXPR else None
        if ref is None or ref.kind != CK.CXX_METHOD or ref.semantic_parent is None or ref.semantic_parent.spelling != "Cipher" \
                or not in_term_h(ref):
            return None
        if ref.spelling not in ("seal", "open"):
            refuse(c, "a Strong::Cipher's `%s`: a handle is only sealed and opened with" % ref.spelling)
        callee = list(c.get_children())[0]
        base = [unparen(x) for x in callee.get_children()] if callee.kind == CK.MEMBER_REF_EXPR else []
        if len(base) != 1 or base[0].kind != CK.MEMBER_REF_EXPR:
            refuse(c, "a Strong::Cipher's method called on other than a field of this class")
        f = self.own_field(base[0])
        args = list(c.get_arguments())
        n, body = args[0], unparen(args[1])
        it = int_of(n.type, n)
        if it.signed or it.width != 64:
            refuse(n, "a nonce that is not an unsigned 64-bit number")
        if self.decl_of(body) is None or term_of(body.type, body) is None:
            refuse(body, "a term lent to the cipher that is not a term local or parameter of this method's")
        lent = self.local(body)
        return ref.spelling, Name(named(f.name), "field", place=where(base[0]), decl=f.decl), self.expr(n), lent

    def expr(self, c):
        """An integer expression: a number of c.type's width."""
        k = c.kind
        at = where(c)
        if self.of_t(c):
            return self.gexpr(unparen(c))
        op = self.term_op(c)
        if op is not None:
            if op.gives == "term":
                refuse(c, "a Strong::Term where a number is wanted")
            return op if op.gives == "u64" else Value(op, place=at)
        if c.type.get_canonical().kind in (TK.POINTER, TK.LVALUEREFERENCE, TK.RVALUEREFERENCE):
            refuse(c, "a pointer or a reference: the state could leave the class by it")
        if k == CK.INTEGER_LITERAL:
            t = int_of(c.type, c)
            return Lit(self.literal(c), t.width, written=next((x.spelling for x in c.get_tokens()), None), place=at)
        if k == CK.CHARACTER_LITERAL and self.literal(c) is not None:
            t = int_of(c.type, c)
            return Lit(self.literal(c) % (1 << t.width), t.width, place=at)
        if k == CK.PAREN_EXPR:
            return Paren(self.expr(list(c.get_children())[0]), place=at)
        if k in (CK.UNEXPOSED_EXPR, CK.CSTYLE_CAST_EXPR, CK.CXX_STATIC_CAST_EXPR, CK.CXX_FUNCTIONAL_CAST_EXPR):
            inner = [x for x in c.get_children() if x.kind != CK.TYPE_REF]
            if len(inner) != 1:
                refuse(c, "an expression the generator does not know")
            dst = int_of(c.type, c)
            lit = self.literal(inner[0])
            if lit is not None and dst.is_bool:
                return consumes(Lit(1 if lit else 0, 8, place=at), *literal_of(inner[0]))
            if lit is not None and k == CK.UNEXPOSED_EXPR and inner[0].kind == CK.INTEGER_LITERAL:
                return consumes(Lit(lit % (1 << dst.width), dst.width, written=first_token(inner[0]), converted=dst, place=at), inner[0])
            if lit is not None:
                return consumes(Lit(lit % (1 << dst.width), dst.width, place=at), *literal_of(inner[0]))     # a literal, converted here
            e = self.expr(inner[0])
            return Conv(int_of(inner[0].type, inner[0]), dst, e, cast=k != CK.UNEXPOSED_EXPR,
                        same=c.type.get_canonical() == inner[0].type.get_canonical(), place=at)
        if k == CK.CXX_BOOL_LITERAL_EXPR:
            return Truth(first_token(c) == "true", place=at)
        if k == CK.CALL_EXPR and self.text_call(c) is not None:
            return self.text_expr(c)
        if k == CK.CALL_EXPR and self.virtual_call(c) is not None:
            v = self.virtual_call(c)
            if not isinstance(next(m for m in CLOSED[v.closed].methods if m.name == v.method).result, Int):
                refuse(c, "a value of a closed set where a number is wanted")
            return v
        if k == CK.CALL_EXPR and is_std_count(c):
            return self.std_count(c)
        if k == CK.CALL_EXPR:
            out = self.outside_call(c)      # a function outside the program: its answer, by its contract
            if out is not None:
                return out
            swap = system_call(c, SWAPS + KEEPS) or (c.spelling if c.spelling in SWAPS and c.referenced is not None
                                                     and c.referenced.kind == CK.FUNCTION_DECL and c.spelling.startswith("__builtin") else None)
            if swap is not None:        # the machine's byte order and the other: htobe64, be64toh, htole64 ...
                args = list(c.get_children())[1:]
                t = int_of(c.type, c)
                if len(args) != 1 or int_of(args[0].type, args[0]).width != t.width:
                    refuse(c, "a byte swap of a number of another width")
                e = self.expr(args[0])
                return consumes(e, c) if swap in KEEPS else Bswap(t.width, e, place=at)     # (a number as it is: the call is that number)
        if self.buffer_call(c, 1) is not None:     # a buffer's length: the number it was made of
            f = self.buffer_call(c, 1)
            return consumes(Lit(f.count, int_of(c.type, c).width, place=at), *receiver(list(c.get_children())[0]))
        if k == CK.DECL_REF_EXPR and self.constant(c) is not None:
            return Lit(self.constant(c), int_of(c.type, c).width, place=at)
        if k == CK.DECL_REF_EXPR and self.m is not None and self.param_of(c) in self.m.lengths:
            return Size(named(self.m.lengths[self.param_of(c)]), place=at)     # a view's length, by its name
        if k == CK.DECL_REF_EXPR:
            name = self.local(c)
            int_of(c.type, c)
            return name
        if k == CK.MEMBER_REF_EXPR:
            f = self.own_field(c)
            if isinstance(f.type, (TextT, ClosedT)):
                refuse(c, "text, or a value of a closed set, used whole where a number is wanted")
            if f.count is not None:
                refuse(c, "an array used whole: only its elements are read")
            if self.in_ctor:
                refuse(c, "a field read in the constructor (it may not have a value yet)")
            return Name(named(f.name), "field", place=at, decl=f.decl)
        if k == CK.ARRAY_SUBSCRIPT_EXPR and unparen(list(c.get_children())[0]).kind == CK.DECL_REF_EXPR:
            base, index = list(c.get_children())
            view = self.view_of(base)
            if view is None:
                refuse(c, "an index into a pointer that is not a view of const unsigned bytes (a parameter "
                          "with its length after it, or a `const unsigned char*` local made from one)")
            if int_of(index.type, index).signed:
                lit = self.literal(index)
                if lit is None or lit < 0:
                    refuse(index, "an index of a signed type (it could be negative): use an unsigned one")
                return consumes(Byte(named(view), None, lit, place=at), unparen(base), *literal_of(index))
            named(view)
            return consumes(Byte(view, self.expr(index), None, place=at), unparen(base))
        if k == CK.ARRAY_SUBSCRIPT_EXPR:
            if self.in_ctor:
                refuse(c, "an element read in the constructor (it may not have a value yet)")
            e = self.array_place(c)
            if self.plain:
                if e.lit is None or e.lit >= self.k.field[e.field].count:
                    refuse(c, "the invariant names an element by a number inside the array")
            named(e.field)
            return e
        if k == CK.CALL_EXPR and self.bounded_size(c) is not None:
            return self.bounded_size(c)
        if k == CK.CALL_EXPR and self.fn_call(c) is not None:
            return self.fn_call(c)
        if k == CK.CALL_EXPR and self.other_call(c) is not None:
            return self.other_call(c)
        if k == CK.CALL_EXPR and self.own_call(c) is not None:
            call = self.own_call(c)
            if isinstance(call, Getter):
                return call
            if not call.method.const or call.method.result is None:
                refuse(c, "a call inside an expression to a method that is not const, or gives nothing: "
                          "make the call a statement of its own")
            return call
        if k == CK.CALL_EXPR:
            parts = list(c.get_children())
            callee = parts[0] if parts else None
            if callee is None or callee.kind != CK.MEMBER_REF_EXPR or callee.spelling not in ("at", "size"):
                refuse(c, "a call that is not to a method of this class, nor at() or size() of a Bytes parameter")
            view = list(callee.get_children())
            while view and view[0].kind in (CK.UNEXPOSED_EXPR, CK.PAREN_EXPR):
                view = list(view[0].get_children())
            if len(view) != 1 or self.param_of(view[0]) is None or not is_bytes(view[0].type):
                refuse(c, "at() or size() of something that is not a Bytes parameter")
            name = named(self.param_of(view[0]))
            if callee.spelling == "size":
                if len(parts) != 1 or int_of(c.type, c).width != 64:
                    refuse(c, "size() takes nothing and gives 64 bits")
                if name in self.fixed:      # its length is its type
                    return consumes(Lit(self.fixed[name], 64, place=at), callee, view[0])
                return consumes(Size(name, place=at), callee, view[0])
            if len(parts) != 2:
                refuse(c, "at() takes one unsigned index")
            lit = self.literal(parts[1])
            if name in self.fixed:
                if lit is None or lit < 0 or lit >= self.fixed[name]:
                    refuse(c, "at() of a fixed window of %d bytes, at an index that is not written out below %d"
                              % (self.fixed[name], self.fixed[name]))
                return consumes(Byte(name, None, lit, whole=True, place=at), callee, view[0], *literal_of(parts[1]))
            if lit is not None and lit >= 0:       # as `p[4]` is read
                return consumes(Byte(name, None, lit, place=at), callee, view[0], *literal_of(parts[1]))
            if int_of(parts[1].type, parts[1]).signed:
                refuse(c, "at() takes one unsigned index")
            return consumes(Byte(name, self.expr(parts[1]), None, place=at), callee, view[0])
        if k == CK.BINARY_OPERATOR:
            a, b = list(c.get_children())
            op = tokens_after(c, a)
            if op in ("<", "<=", ">", ">=", "==", "!=", "&&", "||"):
                return Value(self.cond(c), place=at)
            t = int_of(c.type, c)
            if op in ("/", "%"):
                if t.signed or int_of(a.type, a).width != t.width or int_of(b.type, b).width != t.width:
                    refuse(c, "'%s' on signed numbers, or on two different types" % op)
                by = self.literal(b)
                if by is not None and by % (1 << t.width) != 0:
                    x = self.expr(a)
                    return Div(op, x, self.expr(b), True, place=at)
                # By a number known only when it runs: undefined at zero, so owed never to be.
                if self.plain or by is not None:
                    refuse(c, "a division by zero, or in the invariant by a number that is not a literal")
                x = self.expr(a)
                return Div(op, x, self.expr(b), False, place=at)
            if op in ("<<", ">>"):
                amount = self.literal(b)
                if t.signed or (amount is not None and not 0 <= amount < t.width):
                    refuse(c, "a shift of a signed number, or by a literal that is not below the width: "
                              "either can be undefined")
                if amount is not None:
                    return consumes(Shift(op, self.expr(a), None, amount, place=at), *literal_of(b))
                # By an amount known only when it runs: undefined at the width or more, so it is an
                # error of the same standing as a read outside an array, and owed never to happen.
                if int_of(b.type, b).signed:
                    refuse(c, "a shift by a signed amount (it could be negative, which is undefined): "
                              "use an unsigned one of 32 bits or more")
                if self.plain:
                    refuse(c, "a shift in the invariant by an amount that is not a literal")
                x = self.expr(a)
                return Shift(op, x, self.expr(b), None, place=at)
            if op in ("&", "|", "^"):
                x = self.expr(a)
                return Bin(op, x, self.expr(b), place=at)
            if op in ("+", "-") and t.signed and t.width >= 32 and all(signed_as_written(x) for x in (a, b)):
                # Two signed numbers as the C++ has them (not unsigned ones promoted): undefined
                # where it overflows, and so owed never to.
                x = self.expr(a)
                return SignedBin(op, x, self.expr(b), place=at)
            if op in ("+", "-", "*"):
                if t.signed:
                    refuse(c, "'%s' on signed numbers can overflow, which is undefined: make them unsigned, "
                              "or (+ and -) both of a signed type of 32 bits or more as written" % op)
                x = self.expr(a)
                return Bin(op, x, self.expr(b), place=at)
            refuse(c, "the operator '%s' here (the spike knows + - * & | ^ and comparisons)" % op)
        if k == CK.UNARY_OPERATOR:
            op = first_token(c)
            if op == "!":
                return Value(self.cond(c), place=at)
            if op == "~":
                return Compl(self.expr(list(c.get_children())[0]), place=at)
            refuse(c, "the operator '%s' (an address or a dereference would let state out; ++ and -- "
                      "are written as assignments)" % op)
        if k == CK.CXX_THIS_EXPR:
            refuse(c, "`this` as a value: the object could be handed to something else")
        refuse(c, "%s (not in the spike's subset)" % k.name.lower().replace("_", " "))

    def cond(self, c):
        """A condition. (The model keeps C++'s order in it: the right side of && or || is not read
        when the left decides.)"""
        k = c.kind
        at = where(c)
        if k == CK.PAREN_EXPR:
            node = self.cond(list(c.get_children())[0])
            node.parens += 1
            return node
        if k == CK.CXX_BOOL_LITERAL_EXPR:
            return Truth(first_token(c) == "true", place=at)
        if (k == CK.UNEXPOSED_EXPR and getattr(self.k, "generic", None) and len(list(c.get_children())) == 1
                and c.type.get_canonical().kind in (TK.INVALID, TK.DEPENDENT)):
            return self.cond(list(c.get_children())[0])      # in a class template: the parentheses of an initializer
        if k == CK.UNEXPOSED_EXPR and c.type.get_canonical().kind == TK.BOOL:
            inner = list(c.get_children())[0]
            if inner.type.get_canonical().kind == TK.BOOL:
                return self.cond(inner)
            e = self.expr(inner)
            return NonZero(e, int_of(inner.type, inner).width, place=at)
        if k == CK.UNARY_OPERATOR and first_token(c) == "!":
            return LNot(self.cond(list(c.get_children())[0]), place=at)
        if k == CK.BINARY_OPERATOR:
            a, b = list(c.get_children())
            op = tokens_after(c, a)
            if op in ("&&", "||"):
                x = self.cond(a)
                return Logic(op, x, self.cond(b), place=at)
            if op in ("<", "<=", ">", ">=", "==", "!=") and (self.of_t(a) or self.of_t(b)):
                if op != "<=" or not (self.of_t(a) and self.of_t(b)):
                    refuse(c, "two values of a class template's type are compared by `<=`, and no other way")
                x = self.expr(a)
                return Cmp("<=", x, self.expr(b), False, place=at)
            if op in ("<", "<=", ">", ">=", "==", "!="):
                ta, tb = int_of(a.type, a), int_of(b.type, b)
                if (ta.width, ta.signed) != (tb.width, tb.signed):
                    refuse(c, "a comparison of two different types")
                x = self.expr(a)
                return Cmp(op, x, self.expr(b), ta.signed, place=at)
        if self.term_op(c) is not None and self.term_op(c).gives == "bool":
            return self.term_op(c)     # is_pub or opens: a condition
        if c.type.get_canonical().kind == TK.BOOL and k in (CK.DECL_REF_EXPR, CK.MEMBER_REF_EXPR, CK.CALL_EXPR):
            return NonZero(self.expr(c), 8, place=at)
        refuse(c, "a condition the generator does not know (comparisons, !, && and ||)")

    # ---- statements

    def declare(self, cursor, name, carried=True):
        """A local's declaration: bound (see `bound`), and refused where a name of its spelling is in scope, so
        that a name of the model is one declaration's wherever it is read. `carried`: a number or a term,
        which a loop or a branch written as a function of its own is handed (an object, a view or a value made to
        be given back is not)."""
        if name in self.visible:
            refuse(cursor, "the name '%s' is declared twice in one method: give the inner one its own name" % name)
        self.visible.append(name)
        self.bound[cursor] = (apart(cursor, name, self.k, self.m), "local")
        if carried:
            self.scope.append(name)

    def function_names(self, cursors):
        """The names the model writes a loop's or a branch's own function with, asked in the order
        it first writes them: what it changes of what is in scope, the method's name, everything in
        scope."""
        changed = assigned_names(cursors)
        for n in self.scope:
            if n in changed:
                named(n)
        named(self.m.name)
        for n in self.scope:
            named(n)

    def outlined(self, c):
        """Whether the model writes a branch as a function of its own (model.Writer.outlined says
        the same of the tree): more than one statement, and no way out of it but its end. Asked here
        because a value of another class is not made inside one, and of the names that function is
        written with, a name of the model's own is refused before what is inside it."""
        if self.in_ctor or getattr(self.k, "generic", None) or c.kind != CK.COMPOUND_STMT or len(list(c.get_children())) < 2:
            return False
        # nor one where the method calls itself: that function would be written before the method
        return not any(x.kind in (CK.BREAK_STMT, CK.CONTINUE_STMT, CK.RETURN_STMT)
                       or (x.kind == CK.CALL_EXPR and self.calls_itself(x)) for x in c.walk_preorder())

    def branch(self, c):
        mark, seen = len(self.scope), len(self.visible)
        if self.outlined(c):
            self.function_names([c])
            loops, self.loops = self.loops, []
            self.in_block += 1
            node = self.stmt(c)
            self.in_block -= 1
            self.loops = loops
        else:
            node = self.stmt(c)
        del self.scope[mark:]
        del self.visible[seen:]
        return node

    def loop(self, c, init, cond, inc, body):
        mark, seen = len(self.scope), len(self.visible)
        first = self.stmt(init) if init is not None else None
        carried, seen_first = len(self.scope), len(self.visible)
        self.function_names([cond, body, inc])
        self.count += 1
        test = self.cond(cond)
        self.loops.append(inc)
        inside = self.stmt(body)
        if self.m is not None and self.m.name in [n for n, _ in self.bound.values()]:
            # (the model calls a loop `m.loopN`, unqualified, where a local of the method's name would be read
            # as that local's field: fresh review, 2026-12-16)
            refuse(c, "a loop in a method with a local or a parameter named as the method, '%s': choose another" % self.m.name)
        del self.scope[carried:]
        del self.visible[seen_first:]
        step = self.stmt(inc) if inc is not None else None
        self.loops.pop()
        del self.scope[mark:]
        del self.visible[seen:]
        if c.kind == CK.FOR_STMT:
            return ForLoop(first, test, step, inside, place=where(c))
        return WhileLoop(test, inside, place=where(c))

    def stmt(self, c):
        k = c.kind
        at = where(c)
        if k in (CK.CALL_EXPR, CK.UNEXPOSED_EXPR):
            self.allow_throw(c)         # a call as a statement of its own
        if k == CK.COMPOUND_STMT:
            stmts, inner = [], list(c.get_children())
            if self.head is None:       # the body itself: the calls with_pre wrote at its head (pre_of)
                self.head = set()
                for x in inner:
                    if x.kind != CK.CALL_EXPR or x.spelling != "__builtin_assume":
                        break
                    self.head.add(cursor_key(x))
            for i, s in enumerate(inner):
                # A call of the system's that writes a string literal, just before the process ends: it
                # says why (`fprintf( stderr, "..." ); exit( 1 );`). It reads nothing of the program's,
                # and nothing after it is looked at: what it writes is trusted to be its own (said_only).
                if (said_only(unparen(s)) and i + 1 < len(inner)
                        and is_end(inner[i + 1]) and not self.in_ctor):
                    stmts.append(consumes(Skip(place=where(s)), s, whole=True))     # (nothing of it is read: so all of it)
                    continue
                if i + 1 < len(inner) and filled_next(s, inner[i + 1]):
                    self.filled.add(filled_next(s, inner[i + 1]))
                stmts.append(self.stmt(s))
            return Block(stmts, place=at)
        if self.m is not None and not self.in_ctor and is_end(c):
            if not plain_arguments(unparen(c)):
                refuse(c, "an end of the process given more than literals")
            return consumes(End(None, system_call(unparen(c)), place=at), c, whole=True)     # (literals, not read)
        if k == CK.CALL_EXPR and c.spelling == "__builtin_assume":
            # a pre( condition ), written here by with_pre: it is the method's pre (pre_of), read apart; so
            # all of it, where it stands among those at the head of the body, and nothing of another
            return consumes(Skip(place=at), c, whole=cursor_key(c) in self.head)
        if self.in_ctor and not (k in (CK.BINARY_OPERATOR, CK.DECL_STMT) or is_throw(c) or guard_of(c) is not None
                                 or self.term_set(c) is not None
                                 or (k == CK.CALL_EXPR and c.spelling in ("memset", "memcpy"))
                                 or (k == CK.CALL_EXPR and is_copy(c))
                                 or (k == CK.CALL_EXPR and c.spelling == "copy" and self.window_of(c) is not None)):
            refuse(c, "the constructor may assign its fields, copy or set bytes into them, and test what it is "
                      "given and throw (`if ( c ) throw ...;`): nothing else")
        if k == CK.UNARY_OPERATOR and step_of(c) is not None:      # x++ or --x, its value not used
            lhs = list(c.get_children())[0]
            t = int_of(lhs.type, lhs)
            if t.signed:
                refuse(c, "++ or -- of a signed number")
            self.expr(lhs)
            return Step(step_of(c) * 2, self.assign(lhs), t.width, place=at)
        if k == CK.COMPOUND_ASSIGNMENT_OPERATOR:
            lhs, rhs = list(c.get_children())
            op = tokens_after(c, lhs)
            t, tr = int_of(lhs.type, lhs), int_of(rhs.type, rhs)
            if op not in ("+=", "-=", "*=", "&=", "|=", "^=") or t.signed or t.width < 32 or (tr.width, tr.signed) != (t.width, False):
                refuse(c, "'%s' here: the two sides are one unsigned type of 32 bits or more, and the "
                          "operator is one of + - * & | ^" % op)
            self.expr(lhs)
            value = self.expr(rhs)
            return Compound(op, self.assign(lhs), value, place=at)
        if k in (CK.CALL_EXPR, CK.UNEXPOSED_EXPR) and not self.in_ctor and self.cipher_call(c) is not None:
            name, key, n, body = self.cipher_call(c)
            nonce = TermOp("pub", [n], "term", place=at)
            return Set(body, TermOp("seal" if name == "seal" else "opened_in", [key, nonce, body], "term", place=at), place=at)
        if k in (CK.CALL_EXPR, CK.UNEXPOSED_EXPR) and self.term_set(c) is not None:
            return self.term_set(c)
        if k == CK.CALL_EXPR and c.spelling == "memset":
            return self.memset(c)
        if k == CK.CALL_EXPR and is_wipe(c):
            return self.wipe(c)
        if k == CK.CALL_EXPR and is_copy(c):
            return self.memcpy(c, masked=True)
        if k == CK.CALL_EXPR and c.spelling == "memcpy":
            return self.memcpy(c)
        if k == CK.CALL_EXPR and c.spelling == "copy" and self.window_of(c) is not None:
            return self.window_copy(c)
        put = c
        while put.kind == CK.UNEXPOSED_EXPR and len(list(put.get_children())) == 1:     # (a temporary's cleanup: `w.put( i, v.sub( j, n ) )`)
            put = list(put.get_children())[0]
        if put.kind == CK.CALL_EXPR and put.spelling in ("set", "put", "swap") and self.window_of(put, put.spelling) is not None:
            return self.window_write(put)
        if k in (CK.CALL_EXPR, CK.UNEXPOSED_EXPR) and self.text_stmt(c) is not None:
            return self.text_stmt(c)
        assigned = c
        while assigned.kind == CK.UNEXPOSED_EXPR and len(list(assigned.get_children())) == 1:
            assigned = list(assigned.get_children())[0]
        if assigned.kind == CK.CALL_EXPR and assigned.spelling == "operator=" and len(list(assigned.get_children())) == 3:
            lhs, _, rhs = list(assigned.get_children())
            h = self.closed_holder(lhs)
            if h is not None:       # a value of a closed set, assigned: what it names becomes another value
                if h[0].what == "field":
                    self.assigned.add(h[0].x)
                return consumes(Set(h[0], self.closed_value(rhs, h[1]), place=at), assigned)
        if k == CK.CALL_EXPR:
            out = self.outside_call(c)
            if out is not None:
                return OutDo(out, place=at)
        if k == CK.UNEXPOSED_EXPR and len(list(c.get_children())) == 1 and list(c.get_children())[0].kind == CK.CALL_EXPR \
                and self.own_call(list(c.get_children())[0], stmt=True) is not None:
            # a call of this object's own handed a window by value, which C++ wraps (its copy's end)
            return CallStmt(self.own_call(list(c.get_children())[0], stmt=True), place=at)
        if k == CK.CALL_EXPR and self.own_call(c, stmt=True) is not None:
            return CallStmt(self.own_call(c, stmt=True), place=at)
        if k == CK.CALL_EXPR and self.part_do(c) is not None:
            return self.part_do(c)
        if k == CK.CALL_EXPR and self.local_do(c) is not None:
            return self.local_do(c)
        if k == CK.CALL_EXPR and c.referenced is not None and c.referenced.kind == CK.FUNCTION_DECL:
            done = self.fn_do(c)
            if done is not None:
                return done
        if k == CK.NULL_STMT:
            return Skip(place=at)
        if k == CK.DECL_STMT:
            decls = []
            for v in c.get_children():
                if v.kind != CK.VAR_DECL:
                    refuse(v, "a declaration that is not a variable")
                if v.storage_class in (ci.StorageClass.STATIC, ci.StorageClass.EXTERN) or v.tls_kind != ci.TLSKind.NONE:
                    # the model makes each local new in each call; such a one outlives the call (fresh review, 2026-12-15)
                    refuse(v, "a local that is static, extern or thread_local: it is state outside the object")
                init = [x for x in v.get_children() if x.kind not in (CK.TYPE_REF,)]
                vt = v.type.get_canonical()
                if vt.kind == TK.POINTER:
                    # Another name for a view: `const unsigned char* p = reinterpret_cast<...>( data )`,
                    # or `= data`. It is given once (a pointer is never assigned: expr refuses one).
                    src = init[0] if len(init) == 1 else None
                    if src is not None and src.kind in (CK.CXX_REINTERPRET_CAST_EXPR, CK.CXX_STATIC_CAST_EXPR, CK.CSTYLE_CAST_EXPR):
                        inner = [x for x in src.get_children() if x.kind != CK.TYPE_REF]
                        src = inner[0] if len(inner) == 1 else None
                    src = unparen(src) if src is not None else None
                    to = vt.get_pointee()
                    if (src is None or self.decl_of(src) not in self.raw or self.param_of(src) is None
                            or to.kind != TK.UCHAR or not to.is_const_qualified()):
                        refuse(v, "a local pointer that is not `const unsigned char*`, made once from a view's own pointer")
                    self.declare(v, v.spelling, carried=False)
                    self.views[v] = self.param_of(src)
                    # (a view's own pointer, its bytes read as unsigned: the cast is the view's, a ViewDecl's meaning)
                    cast = [init[0]] if init[0].kind in (CK.CXX_REINTERPRET_CAST_EXPR, CK.CXX_STATIC_CAST_EXPR, CK.CSTYLE_CAST_EXPR) else []
                    decls.append(consumes(bound_to(ViewDecl(v.spelling, self.param_of(src), place=where(v)), {"x": declared_at(v)}), *cast, src))
                    continue
                opened = self.cipher_call(init[0]) if len(init) == 1 and v.type.get_canonical().kind == TK.BOOL else None
                if opened is not None and opened[0] == "open":
                    # whether it opened, then the body, opened in place (G4)
                    _, key, n, body = opened
                    self.declare(v, v.spelling)
                    test = TermOp("opens", [key, TermOp("pub", [n], "term", place=where(v)), body], "bool", place=where(v))
                    decls.append(bound_to(Decl(named(v.spelling), typ(self.k, v.type, v), Value(test, place=where(v)),
                                               word=next((w.spelling for w in v.get_tokens()), ""), place=where(v)), {"x": declared_at(v)}))
                    decls.append(Set(body, TermOp("opened_in", [key, TermOp("pub", [n], "term", place=where(v)), body], "term",
                                                  place=where(v)), place=where(v)))
                    call = init[0]
                    while call.kind in (CK.UNEXPOSED_EXPR, CK.PAREN_EXPR) and len(list(call.get_children())) == 1:
                        call = list(call.get_children())[0]
                    consumes(decls[-2], call)       # (`h.open( n, body )`: the test, and the body opened in place)
                    continue
                if term_of(v.type, v) is not None:
                    init = [x for x in init if x.kind != CK.NAMESPACE_REF]
                    if len(init) != 1:
                        refuse(v, "the local '%s' has no first value: a term is made by term.h's functions" % v.spelling)
                    # `Strong::Term t = method( ... );`, a method of this object's that changes it: its
                    # state, then its answer, as `return method( ... );` (since 2026-12-14, docs/QUEUE.md
                    # item 56, G1: a wire end's send is its act, then the head of what that gives written)
                    called = unparen(init[0])
                    while called.kind in (CK.CALL_EXPR, CK.UNEXPOSED_EXPR) and len(list(called.get_children())) == 1:
                        called = unparen(list(called.get_children())[0])     # the copy C++ makes of it
                    call = self.own_call(called) if called.kind == CK.CALL_EXPR else None
                    if call is not None and not isinstance(call, Getter) and not call.method.const:
                        if not isinstance(call.method.result, TermT) or call.method.lent or call.method.throws or call.method.ends:
                            refuse(v, "a term given by a call that gives no term, is lent something for writing, or may "
                                      "throw or end the process (not yet)")
                        self.declare(v, v.spelling)
                        decls.append(bound_to(Decl(named(v.spelling), TermT(), call, word=next((w.spelling for w in v.get_tokens()), ""), place=where(v)), {"x": declared_at(v)}))
                        continue
                    given_back = self.part_gives(self.term_at(init[0]))      # what a part's const method gave back (since 2026-12-19)
                    value = consumes(given_back, *copies(init[0], self.term_at(init[0]))) if given_back is not None else self.texpr(init[0])
                    self.declare(v, v.spelling)
                    decls.append(bound_to(Decl(named(v.spelling), TermT(), value, word=next((w.spelling for w in v.get_tokens()), ""), place=where(v)), {"x": declared_at(v)}))
                    continue
                ct = closed_type(v.type, v)
                if ct is not None:          # a value of a closed set: `const std::shared_ptr<const B> d = ...;`
                    init = [x for x in init if x.kind not in (CK.TEMPLATE_REF, CK.NAMESPACE_REF)]
                    if len(init) != 1:
                        refuse(v, "the local '%s' has no first value: a value of a closed set is never null" % v.spelling)
                    value = self.closed_value(init[0], ct.name)
                    self.declare(v, v.spelling)
                    self.closed_locals[v] = ct.name
                    decls.append(bound_to(Decl(named(v.spelling), ct, value, word=next((w.spelling for w in v.get_tokens()), ""), place=where(v)), {"x": declared_at(v)}))
                    continue
                if std_held(v.type):
                    refuse(v, "a local that is text (not yet: text is a field)")
                if vt.kind == TK.RECORD and self.m is not None and self.m.unread == plain_type(v.type):
                    decls.append(self.gives(v))
                    continue
                if vt.kind == TK.RECORD:
                    # A value of another class, made by its constructor: `U name( arguments );`. What that
                    # constructor expects of its caller is owed here: its model is `none` where it is not so.
                    u = used_class(v, vt)
                    init = [x for x in init if x.kind != CK.TEMPLATE_REF]
                    made = unparen(init[0]) if len(init) == 1 else None
                    given = list(made.get_children()) if made is not None and made.kind == CK.CALL_EXPR else None
                    by = chosen(u, made, v) if given is not None else None
                    wanted = by and sum(2 if isinstance(t, BytesT) and t.length else 1 for _, t in by.params)
                    if given is None or len(given) != wanted or self.loops or self.in_block:
                        refuse(v, "a local of a class's type that is not made by its constructor, `%s %s( ... );`, "
                                  "outside any loop" % (u.k.name, v.spelling))
                    args = []
                    for _, t in u.params(by):
                        a = given.pop(0)
                        if isinstance(t, BytesT) and not t.length:      # a window handed on whole
                            args.append(self.window_arg(a))
                            continue
                        if isinstance(t, BytesT):
                            args.append(self.sub_view(a, given.pop(0), t))
                            continue
                        if int_of(a.type, a).width != t.width:
                            refuse(a, "an argument that is not the parameter's own type")
                        args.append(self.expr(a))
                    self.declare(v, v.spelling, carried=False)
                    self.objects[v] = u
                    decls.append(consumes(bound_to(ObjDecl(named(v.spelling), u, args, ctor=by, place=where(v)), {"x": declared_at(v)}), made))
                    self.made[v] = decls[-1]
                    continue
                if v.type.get_canonical().kind in (TK.LVALUEREFERENCE, TK.RVALUEREFERENCE):
                    int_of(v.type, v)       # (refused: a reference kept in a local; of a class's value it was said as "no first value")
                if len(init) != 1 and v not in self.filled:
                    refuse(v, "the local '%s' has no first value: it would begin as anything" % v.spelling)
                t = typ(self.k, v.type, v)
                if len(init) == 1:
                    self.allow_throw(init[0])
                value = Lit(0, t.width, place=where(v)) if len(init) != 1 else self.expr(init[0])     # (every byte is copied in next)
                self.declare(v, v.spelling)
                decls.append(bound_to(Decl(named(v.spelling), t, value, word=next((w.spelling for w in v.get_tokens()), ""), place=where(v)), {"x": declared_at(v)}))
            return consumes(decls[0], c) if len(decls) == 1 else Seq(decls, place=at)
        if k == CK.IF_STMT:
            # (by name, never by place: `if ( init; c ) a` has three children, as `if ( c ) a else b` has: QUEUE 127)
            condition, then, other = statement.in_order(c, refuse, "condition", "then", "else")
            test = self.cond(condition)
            then = self.branch(then)
            return Ite(test, then, self.branch(other) if other is not None else None, place=at)
        if k == CK.RETURN_STMT and self.m is not None and self.m.unread:
            value = [unparen(x) for x in c.get_children()]
            given = value[:1]
            while value and value[0].kind in (CK.CALL_EXPR, CK.UNEXPOSED_EXPR) and len(list(value[0].get_children())) == 1:
                value = [unparen(list(value[0].get_children())[0])]     # the copy C++ makes of it
            if len(value) != 1 or self.decl_of(value[0]) not in self.unread:
                refuse(c, "a return, of a value that is not read, of other than a local made to be given back")
            return consumes(Ret(None, place=at), value[0], *copies(given[0], value[0]))
        if k == CK.RETURN_STMT:
            value = list(c.get_children())
            if value:
                self.allow_throw(value[0])
            called = unparen(value[0]) if value else None
            if called is not None and called.kind == CK.CALL_EXPR and self.own_call(called) is not None:
                call = self.own_call(called)     # `return method( ... );`: its state, then its answer
                if call.method.result is None:
                    refuse(c, "the return of a call that gives nothing")
                return Ret(call, place=at)
            if value and isinstance(self.m.result, TermT):
                return Ret(self.texpr(value[0]), place=at)
            if value and isinstance(self.m.result, ClosedT):
                return Ret(self.closed_value(value[0], self.m.result.name), place=at)
            return Ret(self.expr(value[0]) if value else None, place=at)
        if k in (CK.WHILE_STMT, CK.FOR_STMT) and getattr(self.k, "generic", None):
            refuse(c, "a loop in a class template")
        if k == CK.WHILE_STMT:
            cond, body = statement.in_order(c, refuse, "condition", "body")
            return self.loop(c, None, cond, None, body)
        if k == CK.FOR_STMT:
            parts = statement.in_order(c, refuse, "init", "condition", "step", "body")
            if any(x is None for x in parts):
                refuse(c, "a for with a part left out: write all three, or a while")
            return self.loop(c, parts[0], parts[1], parts[2], parts[3])
        if k == CK.BREAK_STMT and self.loops:
            return Break(place=at)
        if k == CK.CONTINUE_STMT and self.loops:
            if self.loops[-1] is not None:
                self.stmt(self.loops[-1])       # read again where the model writes it again: before the round goes on
            return Continue(place=at)
        if k == CK.UNEXPOSED_EXPR and [x.kind for x in c.get_children()] == [CK.CXX_THROW_EXPR]:
            c, k = next(c.get_children()), CK.CXX_THROW_EXPR      # the temporaries the throw makes, cleaned up after
        if k == CK.CXX_THROW_EXPR:
            # What is thrown is not read: so it may say nothing of the state, and is made of
            # literals alone. What its constructor does is trusted (it commits no memory error).
            thrown = list(c.get_children())
            if len(thrown) != 1 or thrown[0].type.get_canonical().kind != TK.RECORD:
                refuse(c, "a throw that is not of a value of a class (a rethrow, or of a number)")
            if not literals_only(thrown[0], made=True):
                refuse(c, "a thrown value made of more than literals, by its constructor: what it says is not read, "
                          "so it may not depend on the state, nor read outside memory")
            return consumes(Throw(place=at), c, whole=True)     # (what is thrown is not read: so all of it)
        if k == CK.BINARY_OPERATOR:
            lhs, rhs = list(c.get_children())
            if tokens_after(c, lhs) != "=":
                refuse(c, "an expression as a statement that is not an assignment")
            value = self.expr(rhs)
            return Set(self.assign(lhs), value, place=at)
        # A value of another class assigned whole (`tank = Water::Tank();`): changed, and not by its own class's
        # methods. Said as that (REQ19/DOM-5, point 4), not as a statement outside the subset.
        for y in c.walk_preorder():
            if y.kind == CK.CALL_EXPR and y.spelling == "operator=":
                for z in y.get_children():
                    z = unparen(z)
                    if z.kind == CK.DECL_REF_EXPR and self.decl_of(z) in self.objects:
                        refuse(c, "a value of another class ('%s') assigned whole: it is changed only by its own class's public "
                                  "methods, each a statement of its own, so that it comes back changed only by its own "
                                  "domain's operations (REQ19/DOM-5)" % z.spelling)
        refuse(c, "%s (not in the spike's subset: no do-while, calls, switch, goto, try, new or delete)"
               % k.name.lower().replace("_", " "))

    def assign(self, lhs):
        """What an assignment assigns: a Name (a local, a parameter, a field) or an Elem."""
        if lhs.kind == CK.DECL_REF_EXPR and self.m is not None and self.param_of(lhs) in self.m.lengths:
            refuse(lhs, "an assignment to a view's length: it says how many bytes may be read")
        if lhs.kind == CK.DECL_REF_EXPR:
            self.expr(lhs)
            return self.local(lhs)
        if lhs.kind == CK.MEMBER_REF_EXPR:
            f = self.own_field(lhs)
            if f.count is not None:
                refuse(lhs, "an array assigned whole")
            self.assigned.add(f.name)
            return Name(named(f.name), "field", place=where(lhs), decl=f.decl)
        if lhs.kind == CK.ARRAY_SUBSCRIPT_EXPR:
            e = self.array_place(lhs)
            if self.in_ctor:
                if e.lit is None:
                    refuse(lhs, "the constructor names each element by a number")
                self.assigned.add((e.field, e.lit))
            named(e.field)
            return e
        refuse(lhs, "an assignment to something that is not a local, a field, or an element")

    def outside_call(self, c):
        """OutCall, if a CALL_EXPR calls a function outside the program that the program gives a
        contract for; else None. Outside any loop; each call in a method is answered by a world of its
        own (the method's j-th, from 0, by Prooc.nth world j), so that every answer of each is reached
        whatever the others answer."""
        c = unparen(c)
        ref = c.referenced if c.kind == CK.CALL_EXPR else None
        if ref is None or ref.spelling not in OPTIONS["outside"]:
            return None
        of = OPTIONS["outside"][ref.spelling]["of"]
        if (ref.kind, of is None) not in ((CK.FUNCTION_DECL, True), (CK.CXX_METHOD, False)):
            return None
        if of is None and ref.get_usr() != OPTIONS["outside"][ref.spelling].get("usr"):
            # another function of the same spelling (another namespace, another overload) is not the one
            # the contract is of (fresh review of the name hygiene, 2026-12-15, 4)
            refuse(c, "'%s' is not the function its contract is of (%s)" % (ref.spelling, OPTIONS["outside"][ref.spelling]["file"]))
        if of is not None:
            # A method of what a field holds (`outside NAME of FIELD`): that state is the method's
            # own, not modelled, as what a function keeps is (trusted: that it is its alone).
            head = list(c.get_children())[0] if list(c.get_children()) else None
            obj = [unparen(x) for x in head.get_children()] if head is not None and head.kind == CK.MEMBER_REF_EXPR else []
            if len(obj) != 1 or obj[0].kind != CK.MEMBER_REF_EXPR or obj[0].spelling != of or of not in self.k.handles:
                refuse(c, "'%s' is called of what is not the field its contract names (%s)" % (ref.spelling, of))
            if not self.this_member(obj[0]) or any(x.kind != CK.CXX_THIS_EXPR for x in obj[0].get_children()):
                refuse(c, "'%s' is called of a %s that is not this object's own" % (ref.spelling, of))
            if len([x for x in ref.semantic_parent.get_children() if x.kind == CK.CXX_METHOD and x.spelling == ref.spelling]) != 1:
                # its contract names it by its spelling alone: an overload would be taken for it
                refuse(c, "'%s', a method outside with more than one of that name: its contract cannot say which" % ref.spelling)
            if ref.exception_specification_kind != ci.ExceptionSpecificationKind.BASIC_NOEXCEPT \
                    and not OPTIONS["outside"][ref.spelling]["throws"]:
                refuse(c, "'%s' may throw (it does not say noexcept), and its contract does not say so "
                          "(`outside %s throws`)" % (ref.spelling, ref.spelling))
        if self.m is None or self.in_ctor or self.plain:
            refuse(c, "a call of a function outside the program in a constructor or the invariant")
        if self.loops:
            refuse(c, "a call of a function outside the program in a loop (not yet: each round would need a world of its own)")
        contract = OPTIONS["outside"][ref.spelling]
        params = [p for p in ref.get_children() if p.kind == CK.PARM_DECL]
        given = list(c.get_children())[1:]
        if len(given) != len(params):
            refuse(c, "a call with a default argument")
        named_in = {p for p, _ in contract["reads"]} | {p for p, _ in contract["writes"]}
        if contract["throws"] and ref.result_type.get_canonical().kind != TK.VOID:
            refuse(c, "'%s' may throw and gives back a value (not yet)" % ref.spelling)
        args, lengths, made_of = [], [], []
        for p, a in zip(params, given):
            made = window_made(p.type, a)
            if made is not None:
                # A window made here of the class's bytes and handed out (`subarray<T>( p, n )`,
                # `fixed<N>( p )`): its contract says what it does with the window's own length.
                place_at, n = made
                counts = [k for q, k in contract["reads"] + contract["writes"] if q == p.spelling]
                if counts != ["size"]:
                    refuse(a, "a window handed to '%s' whose contract does not say once that it reads or writes "
                              "the window's size (`reads|writes %s size`)" % (ref.spelling, p.spelling))
                place = self.byte_place(place_at)
                writes = p.spelling in {q for q, _ in contract["writes"]}
                if place is None or (writes and place[0] is None):
                    refuse(a, "a window handed to '%s' that is not made of one of this class's arrays of bytes%s"
                              % (ref.spelling, "" if writes else ", or a view"))
                made_of += window_parts(a) + address_steps(place_at)
                if isinstance(n, int):
                    length = Lit(n, 64, place=where(a))
                else:
                    if int_of(n.type, n).signed and self.literal(n) is None:
                        refuse(n, "a window's length that is a signed number (it could be negative)")
                    length = self.expr(n)
                args.append((p.spelling, "write" if writes else "read", place))
                lengths.append((p.spelling, length))
                continue
            if is_window_type(p.type):
                refuse(a, "a window handed to '%s' that is not made where it is handed, of the class's bytes (not yet)" % ref.spelling)
            if (p.spelling, "size") in contract["reads"] + contract["writes"]:
                refuse(a, "'%s' is said to read or write the size of %s, which is not a window" % (ref.spelling, p.spelling))
            if p.type.get_canonical().kind == TK.POINTER and p.spelling in contract["keeps"]:
                # The function's own state: a field of the class that only such calls are handed,
                # which the model does not read (trusted: that it is the function's, and nothing else's).
                h = unparen(a)
                while h.kind in (CK.CSTYLE_CAST_EXPR, CK.CXX_STATIC_CAST_EXPR, CK.UNEXPOSED_EXPR) and len(list(h.get_children())) == 1:
                    h = unparen(list(h.get_children())[0])
                if not self.this_member(h) or h.spelling not in self.k.handles or any(x.kind != CK.CXX_THIS_EXPR for x in h.get_children()):
                    refuse(a, "what '%s' keeps is not a field of this class that holds the function's own state" % ref.spelling)
                args.append((p.spelling, "keeps", None))
                made_of += address_steps(a) + [h]      # (not read: the function's own)
                continue
            if p.type.get_canonical().kind == TK.POINTER:
                place = self.byte_place(a)
                if p.spelling in {q for q, _ in contract["writes"]}:
                    if place is None or place[0] is None:
                        refuse(a, "what '%s' writes is not one of this class's arrays of bytes" % ref.spelling)
                    args.append((p.spelling, "write", place))
                    made_of += address_steps(a)
                elif p.spelling in named_in:
                    if place is None:
                        refuse(a, "what '%s' reads is not an array of bytes of this class, or a view" % ref.spelling)
                    args.append((p.spelling, "read", place))
                    made_of += address_steps(a)
                elif unparen(a).kind in (CK.CXX_NULL_PTR_LITERAL_EXPR, CK.GNU_NULL_EXPR) or self.literal(a) == 0:
                    args.append((p.spelling, "null", None))
                    made_of += chain(a, unparen(a)) + [unparen(a)]      # (a null pointer, made of 0)
                else:
                    refuse(a, "a pointer handed to '%s' that its contract does not say how many bytes of it are "
                              "read or written" % ref.spelling)
            else:
                args.append((p.spelling, "int", (self.expr(a), int_of(p.type, p).signed)))
        for q, _ in contract["reads"] + contract["writes"]:
            if q not in [p.spelling for p in params]:
                refuse(c, "the contract of '%s' names a parameter it does not have: %s" % (ref.spelling, q))
        nth = self.outcalls
        self.outcalls += 1
        self.m.world = True
        spaces, at_ = [], ref.semantic_parent
        while at_ is not None and at_.kind in (CK.NAMESPACE, CK.LINKAGE_SPEC):
            if at_.kind == CK.NAMESPACE:
                spaces.insert(0, at_.spelling)
            at_ = at_.semantic_parent
        contract["sig"] = (ref.result_type.spelling, [(p.type.spelling, p.spelling) for p in params], spaces,
                           ref.exception_specification_kind == ci.ExceptionSpecificationKind.BASIC_NOEXCEPT)
        rt = ref.result_type.get_canonical()
        result = None if rt.kind == TK.VOID else (int_of(rt, c).width, int_of(rt, c).signed)
        # (the contract as the tree holds it: its file relative to where the prover runs, so the tree is the same on every machine)
        held = dict(contract, file=os.path.relpath(contract["file"]) if contract["file"] else None)
        if of is not None:
            made_of += receiver(list(c.get_children())[0])      # the field the method is called of
        return consumes(bound_to(OutCall(ref.spelling, args, result, lengths=lengths, nth=nth, place=where(c), contract=held),
                                 dict({"name": declared_at(ref)}, **{"args.%d.0" % i: declared_at(p) for i, p in enumerate(params)})), *made_of)

    def buffer_call(self, c, which):
        """The buffer field whose data method (which 0) or length method (1) this calls; else None."""
        c = unparen(c)
        if c.kind != CK.CALL_EXPR:
            return None
        parts = list(c.get_children())
        if len(parts) != 1 or parts[0].kind != CK.MEMBER_REF_EXPR:
            return None
        obj = [x for x in parts[0].get_children()]
        if len(obj) != 1 or unparen(obj[0]).kind != CK.MEMBER_REF_EXPR:
            return None
        held = unparen(obj[0])
        f = self.own_member(held) if all(x.kind == CK.CXX_THIS_EXPR for x in held.get_children()) else None
        if f is None or not f.buffer or parts[0].spelling != f.buffer[which]:
            return None
        r = parts[0].referenced
        t = held.type.get_canonical().get_declaration()
        if r is None or r.semantic_parent is None or r.semantic_parent.canonical != t.canonical \
                or len([x for x in t.get_children() if x.kind == CK.CXX_METHOD and x.spelling == r.spelling]) != 1:
            refuse(c, "a buffer's %s that is not its type's one method of that name (an overload: which C++ calls is "
                      "not what `buffer` says)" % parts[0].spelling)
        return f

    def byte_place(self, c):
        """A place memcpy is handed: (field, None) for one of the class's byte arrays, or (None,
        view) for a view's pointer; with what is added to it, `X + k` (None if nothing). Else None."""
        c = unparen(c)
        while c.kind in (CK.CSTYLE_CAST_EXPR, CK.CXX_STATIC_CAST_EXPR, CK.CXX_REINTERPRET_CAST_EXPR, CK.UNEXPOSED_EXPR) \
                and len([x for x in c.get_children() if x.kind != CK.TYPE_REF]) == 1:
            c = unparen([x for x in c.get_children() if x.kind != CK.TYPE_REF][0])
        k = None
        if c.kind == CK.BINARY_OPERATOR and tokens_after(c, list(c.get_children())[0]) == "+":
            in_bytes(c)
            c, off = list(c.get_children())
            c = unparen(c)
            if int_of(off.type, off).signed and self.literal(off) is None:
                refuse(off, "a place moved by a signed number (it could be negative)")
            k = self.expr(off)      # (the model takes its number: its width does not matter)
            while c.kind in (CK.CSTYLE_CAST_EXPR, CK.CXX_STATIC_CAST_EXPR, CK.CXX_REINTERPRET_CAST_EXPR, CK.UNEXPOSED_EXPR) \
                    and len([x for x in c.get_children() if x.kind != CK.TYPE_REF]) == 1:     # `(T*)p.data() + k`: the cast is of p's
                c = unparen([x for x in c.get_children() if x.kind != CK.TYPE_REF][0])
        if self.buffer_call(c, 0) is not None:      # a buffer's bytes
            return (self.buffer_call(c, 0).name, None, k)
        if c.kind == CK.MEMBER_REF_EXPR:
            f = self.own_field(c)
            if f.count is None or f.type.width != 8:
                refuse(c, "a memcpy of a field that is not an array of bytes")
            if f.type.is_bool:
                # (the Fable review of 2026-12-18, 5) a byte written into a bool that is not 0 or 1 is no
                # bool, and loading it is undefined: a bool array is no place of bytes, read or written
                refuse(c, "the bytes of an array of bool, as a place of bytes: a byte written there that is not 0 or 1 is no bool")
            return (f.name, None, k)
        view = self.view_of(c)
        if view is None and self.decl_of(c) in self.raw:
            view = self.name_of(c)       # a view of signed bytes: copied as bytes, which is all memcpy does
        if view is not None:
            return (None, view, k)
        return None

    def bounded_size(self, c):
        """Size, for `n.number()` of a view's length that is a bounded number: the view's size."""
        parts = list(c.get_children())
        if len(parts) != 1 or parts[0].kind != CK.MEMBER_REF_EXPR or parts[0].spelling != "number" or self.m is None:
            return None
        obj = [unparen(x) for x in parts[0].get_children()]
        while len(obj) == 1 and obj[0].kind == CK.UNEXPOSED_EXPR and len(list(obj[0].get_children())) == 1:
            obj = [unparen(list(obj[0].get_children())[0])]
        if len(obj) != 1 or self.param_of(obj[0]) not in self.m.lengths:
            return None
        return consumes(Size(named(self.m.lengths[self.param_of(obj[0])]), place=where(c)), obj[0])

    def window_arg(self, a):
        """A window handed on: one of this method's window parameters, whole (`U x( text );`), or
        `text.sub( i, n )` (trusted/subarray.h), its n bytes from i, owed within it, as `p + j, n` is."""
        given = a
        a = unparen(a)
        # passed by value: the window's copy constructor around it (a CALL_EXPR of one argument)
        while a.kind in (CK.UNEXPOSED_EXPR, CK.CALL_EXPR) and len(list(a.get_children())) == 1:
            a = unparen(list(a.get_children())[0])
        if a.kind == CK.CALL_EXPR and a.spelling == "sub":
            parts = list(a.get_children())
            w = self.window_of(a, "sub") if len(parts) == 3 else None
            if w is None:
                refuse(a, "sub() of something that is not one of this method's window parameters, or not of ( i, n )")
            name = named(self.param_of(w))
            if name in self.fixed:
                refuse(a, "sub() of a fixed window (read it at indices written out)")
            for x in parts[1:]:
                if int_of(x.type, x).signed and self.literal(x) is None:
                    refuse(x, "a window's sub() takes unsigned numbers")
            j = None if self.literal(parts[1]) == 0 else self.expr(parts[1])     # from 0: as a pointer with nothing added
            return consumes(Sub(name, j, self.expr(parts[2]), place=where(a)), w, *copies(given, a),
                            *(literal_of(parts[1]) if j is None else []))
        if self.param_of(a) is None or not is_bytes(a.type):
            refuse(a, "a window handed on that is not one of this method's window parameters, whole or by sub()")
        name = named(self.param_of(a))
        return consumes(Sub(name, None, Size(name, place=where(a)), place=where(a)), *copies(given, a))

    def sub_view(self, p, n, t):
        """A view handed on as a pointer and a number of bytes (`p + j, n`): n bytes of one of this
        method's views, or of one of the class's arrays of bytes, from j, owed within it."""
        if t is not None and not t.length:
            refuse(p, "a view handed on to what takes one but not as a pointer and its length (not yet)")
        place = self.byte_place(p)
        if place is None:
            refuse(p, "bytes handed on that are not of one of this method's own views or of the class's arrays")
        if int_of(n.type, n).signed and self.literal(n) is None:
            refuse(n, "a number of bytes of a signed type")
        if place[1] is None:
            return consumes(Sub(None, place[2], self.expr(n), field=named(place[0]), place=where(p)), *address_steps(p))
        return consumes(Sub(named(place[1]), place[2], self.expr(n), place=where(p)), *address_steps(p))

    def gives(self, v):
        """`const U x( a, ... );` of the type the method gives back, which is not read: each argument
        a value of a proved class, a number, or `std::string( p, n )`, whose n bytes at p are owed to
        be there. What U's constructor does with them is trusted (it commits no memory error)."""
        if self.loops or self.in_block:
            refuse(v, "a value to be given back made in a loop or a branch of its own")
        init = [x for x in v.get_children() if x.kind not in (CK.TYPE_REF, CK.TEMPLATE_REF, CK.NAMESPACE_REF)]
        made = init[0] if len(init) == 1 else None
        while made is not None and made.kind == CK.UNEXPOSED_EXPR and len(list(made.get_children())) == 1:
            made = list(made.get_children())[0]
        if made is None or made.kind != CK.CALL_EXPR:
            refuse(v, "a value to be given back that is not made by a constructor, `U x( ... );`")
        made_of = [made]
        window = window_made(v.type, init[0])
        if window is not None:
            # A window given back, made of the class's bytes (`subarray<T> w( p, n ); return w;`): its n
            # bytes at p are owed within the array, and one that may be written is of an array, not a view.
            p, n = window
            place = self.byte_place(p)
            if place is None:
                refuse(p, "a window given back that is not made of one of this class's arrays of bytes, or a view")
            written = not re.search(r"<\s*const ", v.type.get_canonical().spelling.replace("const Strong::", "Strong::"))
            if written and place[1] is not None:
                refuse(p, "a window that may be written, given back, made of a view (whose bytes may not be)")
            if isinstance(n, int):
                count = Lit(n, 64, place=where(v))
            else:
                if int_of(n.type, n).signed and self.literal(n) is None:
                    refuse(n, "a window's length that is a signed number (it could be negative)")
                count = self.expr(n)
            self.declare(v, v.spelling, carried=False)
            self.unread.add(v)
            return consumes(bound_to(Gives(v.spelling, [(named(place[0]) if place[1] is None else None,
                                                         named(place[1]) if place[1] is not None else None, place[2], count)], place=where(v)),
                                     {"x": declared_at(v)}), *window_parts(init[0]), *address_steps(p))
        spans = []
        for a in made.get_children():
            s = string_of(a, made_of)
            if s is not None:
                sub = self.sub_view(s[0], s[1], None)
                spans.append((sub.field, sub.view, sub.j, sub.n))
                made_of += address_steps(s[0])
                continue
            o = unparen(a)
            while o.kind == CK.UNEXPOSED_EXPR and len(list(o.get_children())) == 1:
                o = unparen(list(o.get_children())[0])
            if self.decl_of(o) in self.objects:
                made_of.append(o)       # (the value given back is not read: of this, only that it is one of its class's)
                continue        # a value of a proved class, copied: it keeps its invariant
            if a.type.get_canonical().kind in UNSIGNED:
                self.expr(a)
                continue
            refuse(a, "what a value to be given back is made of: a value of a proved class, a number, or "
                      "`std::string( p, n )`")
        self.declare(v, v.spelling, carried=False)
        self.unread.add(v)
        return consumes(bound_to(Gives(v.spelling, spans, place=where(v)), {"x": declared_at(v)}), *made_of)

    def object_bytes(self, c):
        """(the value's name, its array) for `x.data()` with x a value of another class, made here or
        given, and data a method of x's class that gives where one of its arrays of bytes begins
        (with what is added to it, as byte_place); else None."""
        c = unparen(c)
        while c.kind in (CK.CSTYLE_CAST_EXPR, CK.CXX_STATIC_CAST_EXPR, CK.CXX_REINTERPRET_CAST_EXPR, CK.UNEXPOSED_EXPR) \
                and len([x for x in c.get_children() if x.kind != CK.TYPE_REF]) == 1:
            c = unparen([x for x in c.get_children() if x.kind != CK.TYPE_REF][0])
        k = None
        if c.kind == CK.BINARY_OPERATOR and tokens_after(c, list(c.get_children())[0]) == "+":
            in_bytes(c)
            c, off = list(c.get_children())
            c = unparen(c)
            if int_of(off.type, off).signed and self.literal(off) is None:
                refuse(off, "a place moved by a signed number (it could be negative)")
            k = off
        parts = list(c.get_children()) if c.kind == CK.CALL_EXPR else []
        if len(parts) != 1 or parts[0].kind != CK.MEMBER_REF_EXPR:
            return None
        obj = [unparen(x) for x in parts[0].get_children()]
        if len(obj) != 1 or self.decl_of(obj[0]) not in self.objects:
            return None
        u = self.objects[self.decl_of(obj[0])]
        if parts[0].spelling not in u.k.gives or parts[0].referenced is None \
                or usr_of(parts[0].referenced) not in getattr(u.k, "gives_usr", set()):
            return None         # (another method of its spelling, an overload, is not it)
        if self.loops or self.in_block:
            refuse(c, "the bytes of a value of another class read in a loop or a branch of its own (not yet)")
        return (named(self.name_of(obj[0])), u.k.gives[parts[0].spelling], self.expr(k) if k is not None else None,
                u.k.name, parts[0].spelling, declared_at(parts[0].referenced))

    def memcpy(self, c, masked=False):
        """memcpy( FIELD [+ k], SOURCE [+ j], n ): n bytes into one of the class's byte arrays,
        from another or from a view. What is owed is that both are within: the model is `none`
        where either is passed, as a read or a write outside an array is. `masked`: the call is
        Strong::copy( FIELD [+ k], SOURCE [+ j], n ) (trusted/copy.h: is_copy), which is that memcpy and
        no call of it when n is 0, and is read as it. The library's own, of a number of bytes that is
        not a number written out above 0, from a view or with a buffer, is refused: memcpy of no bytes
        is undefined where a pointer is null, a view of no bytes may have a null pointer (a buffer of
        none too), and the model says of no bytes copied that nothing is wrong (the owner, 2026-12-19:
        "do the once version")."""
        parts = list(c.get_children())
        ref = unparen(parts[0]).referenced if parts else None
        if masked:
            if len(parts) != 4:
                refuse(c, "Strong::copy takes where to, where from, and how many bytes")
        elif ref is None or ref.kind != CK.FUNCTION_DECL or not in_system(ref.location) or len(parts) != 4:
            refuse(c, "a memcpy that is not the library's")
        dnum, snum = self.number_place(parts[1]), self.number_place(parts[2])
        if (dnum or snum) and (self.loops or self.in_block):
            refuse(c, "a copy into or from a number's bytes in a loop or a branch of its own (not yet)")
        dst, obj = (dnum[0], None, None) if dnum else self.byte_place(parts[1]), self.object_bytes(parts[2])
        src = (None, None, obj[2]) if obj is not None else (None, None, None) if snum else self.byte_place(parts[2])
        if dst is None or dst[0] is None:
            refuse(c, "a memcpy into something that is not one of this class's arrays of bytes")
        if src is None:
            refuse(c, "a memcpy from something that is not an array of bytes of this class, or a view")
        if dnum and snum:
            refuse(c, "a copy from one number into another (say `x = y`)")
        if obj is None and not dnum and src[0] == dst[0]:
            refuse(c, "a memcpy within one array (its two places may overlap, which is undefined)")
        n = unparen(parts[3])
        maybe_null = (obj is None and not snum and src[0] is None) \
            or any(x is not None and getattr(self.k.field.get(x), "buffer", None) for x in (dst[0], src[0]))
        if not masked and maybe_null and not (self.literal(n) or 0) > 0:
            refuse(c, "a memcpy of a number of bytes that may be 0, from a view or with a buffer: memcpy of no bytes is "
                      "undefined where a pointer is null, and a view of no bytes may have a null pointer; copy them by "
                      "Strong::copy( to, from, n ) (trusted/copy.h), which makes no call of memcpy when n is 0")
        signed = int_of(n.type, n).signed and self.literal(n) is None
        if signed and int_of(parts[3].type, parts[3]).signed:
            refuse(n, "a memcpy of a number of bytes of a signed type")
        if signed:
            n = parts[3]        # a signed number, as C++ converts it to size_t: a negative one is a vast count
        if self.in_ctor and src[0] is not None:
            refuse(c, "a copy from a field in the constructor (it may not have a value yet)")
        count = self.expr(n)
        said = {}       # (where each name it holds that is not a field's or a parameter's is declared: bind_names binds those)
        if obj is not None:
            u = next(t for t in self.objects.values() if t.k.name == obj[3])
            said.update({"src_obj.0": self.decl_named(obj[0]), "src_obj.1": u.k.field[obj[1]].decl,
                         "src_obj.3": obj[5]})
        for key, num in (("dst_num.0", dnum), ("src_num.0", snum)):
            if num:
                said[key] = self.decl_named(num[0])
        made_of = address_steps(parts[1]) + address_steps(parts[2]) + [x for x in chain(parts[3], n) if widening(x)]
        if dnum:
            return consumes(bound_to(Memcpy(None, None, src[0], src[1], src[2], count, src_obj=(obj[0], obj[1], obj[3], obj[4]) if obj else None, dst_num=dnum, place=where(c)), said), *made_of)
        self.assigned.add(dst[0])
        self.cover(dst[0], parts[1], n)
        named(dst[0])
        return consumes(bound_to(Memcpy(dst[0], dst[2], src[0], src[1], src[2], count, src_obj=(obj[0], obj[1], obj[3], obj[4]) if obj else None, src_num=snum, place=where(c)), said), *made_of)

    def window_of(self, c, method="copy"):
        """The window parameter a call `W.copy( ... )` (or `W.sub( ... )`) is made on (trusted/subarray.h), or None."""
        parts = list(c.get_children())
        if not parts or parts[0].kind != CK.MEMBER_REF_EXPR or parts[0].spelling != method:
            return None
        view = list(parts[0].get_children())
        while view and view[0].kind in (CK.UNEXPOSED_EXPR, CK.PAREN_EXPR):
            view = list(view[0].get_children())
        if len(view) != 1 or self.param_of(view[0]) is None or not is_bytes(view[0].type):
            return None
        return view[0]

    def window_copy(self, c):
        """W.copy( FIELD [+ k], i, n ), W a window parameter (trusted/subarray.h): n bytes of the
        window from the i-th into one of the class's arrays of bytes, read as memcpy( FIELD + k,
        W + i, n ) is. What is owed is that both are within: the model is `none` where either is
        passed, as for memcpy."""
        parts = list(c.get_children())
        if len(parts) != 4:
            refuse(c, "a window's copy() takes where to, from which element, and how many")
        name = named(self.param_of(self.window_of(c)))
        if name in self.fixed:
            refuse(c, "copy() of a fixed window (read it at indices written out)")
        dst = self.byte_place(parts[1])
        if dst is None or dst[0] is None:
            refuse(c, "a window's copy() into something that is not one of this class's arrays of bytes")
        for x in (parts[2], parts[3]):
            if int_of(x.type, x).signed and self.literal(x) is None:
                refuse(x, "a window's copy() takes unsigned numbers")
        offset = self.expr(parts[2])
        count = self.expr(parts[3])
        self.assigned.add(dst[0])
        self.cover(dst[0], parts[1], unparen(parts[3]))
        named(dst[0])
        return consumes(Memcpy(dst[0], dst[2], None, name, offset, count, src_obj=None, place=where(c)), *address_steps(parts[1]), self.window_of(c))

    def window_write(self, c):
        """W.set( i, x ), W.put( i, from ) or W.swap( i, j ), W a window parameter lent for writing
        (trusted/subarray.h): one byte at i, the bytes of another window (one of this method's, whole
        or by sub()) from i, or the bytes at i and j exchanged. What is owed is that each falls within W, and the other within its own; W's bytes are then
        what the write leaves them, and given back at the end (Method.lent). Not into a window that is
        not lent for writing, and not from W itself (the model would read W as it was)."""
        parts = list(c.get_children())
        w = self.window_of(c, c.spelling)
        name = named(self.param_of(w))
        if self.in_ctor or self.plain or self.m is None or name not in self.m.lent:
            refuse(c, "a write through a window that is not one of this method's parameters lent for writing "
                      "(a `Strong::subarray<unsigned char*>`)")
        if len(parts) != 3:
            refuse(c, "a window's %s() takes where, and %s" % (c.spelling, {"set": "a byte", "put": "a window", "swap": "where else"}[c.spelling]))
        for x in (parts[1:] if c.spelling == "swap" else parts[1:2]):
            if int_of(x.type, x).signed and self.literal(x) is None:
                refuse(x, "a window's %s() takes an unsigned index" % c.spelling)
        at = self.expr(parts[1])
        if c.spelling == "swap":
            return consumes(WinSwap(name, at, self.expr(parts[2]), place=where(c)), w)
        if c.spelling == "set":
            v = int_of(parts[2].type, parts[2])
            if v.width != 8 or v.signed:
                refuse(parts[2], "a window's set() takes an unsigned byte")
            return consumes(WinSet(name, at, self.expr(parts[2]), place=where(c)), w)
        src = self.window_arg(parts[2])
        if src.view == name:
            refuse(c, "a window put into itself: its bytes would be read as they were before the write")
        return consumes(WinPut(name, at, src, place=where(c)), w)

    def number_place(self, c):
        """(its name, its width) for `&x`, x a local number or a parameter of an unsigned type: its
        bytes, as a place memcpy is handed. Else None."""
        c = unparen(c)
        while c.kind in (CK.CSTYLE_CAST_EXPR, CK.CXX_STATIC_CAST_EXPR, CK.CXX_REINTERPRET_CAST_EXPR, CK.UNEXPOSED_EXPR) \
                and len([x for x in c.get_children() if x.kind != CK.TYPE_REF]) == 1:
            c = unparen([x for x in c.get_children() if x.kind != CK.TYPE_REF][0])
        if c.kind != CK.UNARY_OPERATOR or first_token(c) != "&":
            return None
        x = unparen(list(c.get_children())[0])
        if self.decl_of(x) is None:
            refuse(c, "the address of something that is not a local number or a parameter")
        t = int_of(x.type, x)
        if t.signed or t.is_bool:
            refuse(c, "the bytes of a signed number, or a bool")
        if self.m is not None and self.param_of(x) in self.m.lengths:
            refuse(c, "the bytes of a view's length")
        return (named(self.name_of(x)), t.width)

    def memset(self, c):
        """memset( FIELD, BYTE, sizeof( FIELD ) ), of one of the class's own arrays, whole: every
        element becomes that byte in each of its bytes. Any other memset could write anywhere."""
        parts = list(c.get_children())
        ref = unparen(parts[0]).referenced if parts else None
        if ref is None or ref.kind != CK.FUNCTION_DECL or not in_system(ref.location) or len(parts) != 4:
            refuse(c, "a memset that is not the library's")
        target, size = unparen(parts[1]), unparen(parts[3])
        byte = plain_literal(parts[2])
        words = [t.spelling for t in size.get_tokens()]
        # sizeof of that very field, as C++ binds the name in it (a parameter or local of its spelling is not it)
        sized = [x.referenced for x in size.walk_preorder() if x.kind in (CK.MEMBER_REF_EXPR, CK.DECL_REF_EXPR)]
        whole = (size.kind == CK.CXX_UNARY_EXPR and [w for w in words if w not in "()"] == ["sizeof", target.spelling]
                 and sized == [target.referenced])
        base = target
        if base.kind == CK.BINARY_OPERATOR and tokens_after(base, list(base.get_children())[0]) == "+":
            base = unparen(list(base.get_children())[0])
        f = self.own_member(base) if all(x.kind == CK.CXX_THIS_EXPR for x in base.get_children()) else None
        if size.kind == CK.CXX_UNARY_EXPR and not whole:
            refuse(c, "a memset that is not memset( FIELD, BYTE, sizeof( FIELD ) ) of an array of this class (a sizeof "
                      "of other than that very field, as C++ binds the name in it)")
        part = not whole and f is not None and f.count is not None and f.type.width == 8
        place = self.byte_place(parts[1]) if part else None     # (a whole array may be of any width; a part, of bytes only)
        if place is not None and place[0] is not None and not whole and byte is not None and 0 <= byte <= 255:
            # Part of an array of bytes: n bytes from k, owed within it.
            if int_of(size.type, size).signed and self.literal(size) is None:
                refuse(size, "a memset of a number of bytes of a signed type")
            self.assigned.add(place[0])
            self.cover(place[0], parts[1], size)
            return consumes(Fill(named(place[0]), place[2], byte, self.expr(size), place=where(c)),
                            *address_steps(parts[1]), *chain(parts[2], unparen(parts[2])), unparen(parts[2]), *[x for x in chain(parts[3], size) if widening(x)])
        if (target.kind != CK.MEMBER_REF_EXPR or byte is None or not 0 <= byte <= 255 or size.kind != CK.CXX_UNARY_EXPR
                or not whole):
            refuse(c, "a memset that is not memset( FIELD, BYTE, sizeof( FIELD ) ) of an array of this class")
        f = self.own_field(target)
        if f.count is None:
            refuse(c, "a memset of something that is not an array of this class")
        if f.type.is_bool and byte not in (0, 1):
            # (the Fable review of 2026-12-18, 5) every byte of it would be no bool, and loading one is undefined
            refuse(c, "a memset of an array of bool with the byte %d: a byte that is not 0 or 1 is no bool" % byte)
        self.assigned.update((f.name, i) for i in range(f.count))
        node = consumes(Memset(named(f.name), byte, place=where(c)), *address_steps(parts[1]), target,
                        *chain(parts[2], unparen(parts[2])), unparen(parts[2]), *chain(parts[3], size))
        return consumes(node, size, whole=True)     # (sizeof of that very field: whole, above)

    def wipe(self, c):
        """Strong::wipe( FIELD ) (trusted/wipe.h), of one of the class's own fields: every byte of it 0,
        by stores a compiler may not drop. An array: as memset( FIELD, 0, sizeof( FIELD ) ); a number:
        as FIELD = 0 (docs/QUEUE.md item 60)."""
        args = list(c.get_arguments())
        target = unparen(args[0]) if len(args) == 1 else None
        if target is None or target.kind != CK.MEMBER_REF_EXPR:
            refuse(c, "Strong::wipe of other than one of this class's own fields")
        f = self.own_field(target)
        if f.count is not None:
            if not isinstance(f.type, Int) or f.type.signed:
                refuse(c, "Strong::wipe of an array of other than unsigned numbers")
            self.assigned.update((f.name, i) for i in range(f.count))
            return consumes(Memset(named(f.name), 0, place=where(c)), target)
        if not isinstance(f.type, Int) or f.type.signed:
            refuse(c, "Strong::wipe of a field that is not an unsigned number or an array of them")
        return Set(self.assign(target), Lit(0, f.type.width, place=where(c)), place=where(c))

    def cover(self, field, at, n):
        """In the constructor: the elements of `field` a copy or a fill of n bytes at `at` assigns,
        where both its place and n are numbers written out (else none is known to be assigned, and
        the constructor is refused if one is left with no value)."""
        if not self.in_ctor:
            return
        k, count = self.offset_of(at), self.literal(n)
        if k is not None and count is not None:
            self.assigned.update((field, i) for i in range(k, k + count))

    def std_count(self, c):
        """std::count( F + LO, F + HI, V ), of one of the class's own arrays of unsigned numbers:
        how many of its elements from LO up to HI equal V. F alone is F + 0. V is a literal an
        element can be, or a number of the element's own type. Whether the range is within the
        array is owed where it is read (it is none, as an element out of it is)."""
        args = list(c.get_children())[1:]
        if len(args) != 3:
            refuse(c, "a std::count that is not of a range and a value")
        if self.in_ctor:
            refuse(c, "a std::count in the constructor (the array may not have a value yet)")
        (f, lo), (g, hi) = self.count_end(args[0]), self.count_end(args[1])
        if f.name != g.name:
            refuse(c, "a std::count whose range begins in one array and ends in another")
        w = f.type
        if not isinstance(w, Int) or w.signed or getattr(f, "chars", False):
            refuse(c, "a std::count of an array that is not of unsigned numbers")
        v = args[2]
        lit = self.literal(v)
        if lit is not None:
            if lit < 0 or lit >= (1 << w.width):
                refuse(v, "a std::count of a value no element can be")
            value = Lit(lit, w.width, place=where(v))
        else:
            inner = unparen(v)
            while inner.kind == CK.UNEXPOSED_EXPR and len(list(inner.get_children())) == 1:
                inner = unparen(list(inner.get_children())[0])
            t = int_of(inner.type, inner)
            if t.signed or t.width != w.width:
                refuse(v, "a std::count of a value that is not a literal, nor of the element's own type")
            value = self.expr(inner)
        named(f.name)
        return consumes(Count(f.name, lo, hi, value, int_of(c.type, c).width, place=where(c)),
                        *address_steps(args[0]), *address_steps(args[1]), *(literal_of(v) if lit is not None else []))

    def count_end(self, c):
        """One end of std::count's range, `F` or `F + N`: the field and N (a Lit 0 where it is F)."""
        c = unparen(c)
        while c.kind == CK.UNEXPOSED_EXPR and len(list(c.get_children())) == 1:
            c = unparen(list(c.get_children())[0])
        n = None
        if c.kind == CK.BINARY_OPERATOR and tokens_after(c, list(c.get_children())[0]) == "+":
            c, n = list(c.get_children())
            c = unparen(c)
            while c.kind == CK.UNEXPOSED_EXPR and len(list(c.get_children())) == 1:
                c = unparen(list(c.get_children())[0])
        if c.kind != CK.MEMBER_REF_EXPR:
            refuse(c, "a std::count of a range that is not of an array of this class (F, or F + N)")
        f = self.own_field(c)
        if f.count is None:
            refuse(c, "a std::count of a range of a field that is not an array")
        if n is None:
            return f, Lit(0, 64, place=where(c))
        lit = self.literal(n)
        if lit is not None:
            if lit < 0:
                refuse(n, "a std::count of a range that begins or ends before its array")
            return f, Lit(lit, 64, place=where(n))
        if int_of(n.type, n).signed:
            refuse(n, "an end of a std::count's range of a signed type (it could be negative): use an unsigned one")
        return f, self.expr(n)

    def offset_of(self, c):
        """The number a place handed to memcpy or memset is moved by (`X + k`): 0 if it is not
        moved, None if k is not a number written out."""
        c = unparen(c)
        while c.kind in (CK.CSTYLE_CAST_EXPR, CK.CXX_STATIC_CAST_EXPR, CK.CXX_REINTERPRET_CAST_EXPR, CK.UNEXPOSED_EXPR) \
                and len([x for x in c.get_children() if x.kind != CK.TYPE_REF]) == 1:
            c = unparen([x for x in c.get_children() if x.kind != CK.TYPE_REF][0])
        if c.kind == CK.BINARY_OPERATOR and tokens_after(c, list(c.get_children())[0]) == "+":
            in_bytes(c)
            return self.literal(list(c.get_children())[1])
        return 0


ENDS = ("exit", "_Exit", "_exit", "abort")         # the system's: each ends the process
# the system's byte swaps (glibc's, which htobe64 and be64toh are), and what is a number as it is (htole64)
SWAPS = ("__bswap_16", "__bswap_32", "__bswap_64", "__builtin_bswap16", "__builtin_bswap32", "__builtin_bswap64")
KEEPS = ("__uint16_identity", "__uint32_identity", "__uint64_identity")


def filled_next(decl, nxt):
    """The local's declaration, where `decl` declares one number with no value and `nxt` is
    `memcpy( &x, ..., N )` of all its N bytes, x that very local; else None."""
    vs = list(decl.get_children()) if decl.kind == CK.DECL_STMT else []
    if len(vs) != 1 or vs[0].kind != CK.VAR_DECL or [x for x in vs[0].get_children() if x.kind != CK.TYPE_REF]:
        return None
    t = vs[0].type.get_canonical()
    if t.kind not in UNSIGNED or t.kind == TK.BOOL or nxt.kind != CK.CALL_EXPR or nxt.spelling != "memcpy":
        return None
    parts = list(nxt.get_children())
    if len(parts) != 4:
        return None
    to, n = unparen(parts[1]), plain_literal(parts[3])
    while to.kind in (CK.UNEXPOSED_EXPR, CK.CSTYLE_CAST_EXPR) and len(list(to.get_children())) == 1:
        to = unparen(list(to.get_children())[0])
    if to.kind != CK.UNARY_OPERATOR or n != UNSIGNED[t.kind] // 8:
        return None
    x = unparen(list(to.get_children())[0])
    return vs[0] if x.kind == CK.DECL_REF_EXPR and x.referenced == vs[0] else None


def in_bytes(c):
    """Refused: `P + k` of a pointer P to other than a byte: C++ moves it k elements, k times their
    size in bytes, and a place memcpy or memset is handed is read as moved k bytes. The casts read
    through to find the place are of the pointer, so this is asked of the `+` itself (docs/QUEUE.md
    item 69: `(uint32_t*)bytes + 2` was read as bytes + 2, where C++ writes from byte 8)."""
    t = c.type.get_canonical()
    if t.kind != TK.POINTER or t.get_pointee().get_size() != 1:
        refuse(c, "a place moved by `+` as a `%s`, in steps of other than one byte: move it as bytes" % c.type.spelling)


def plain_type(t):
    """A type as Clang says it in full, its `const` left off."""
    return t.get_canonical().spelling.replace("const ", "")


def string_of(c, made_of=None):
    """(pointer, count) for `std::string( p, n )`, through what C++ wraps around it; else None. Into
    `made_of`, if given: the string's own call and its allocator by default (no words: nothing read)."""
    c = unparen(c) if c.kind == CK.PAREN_EXPR else c
    while c.kind == CK.UNEXPOSED_EXPR and len(list(c.get_children())) == 1:
        c = list(c.get_children())[0]
    parts = [x for x in c.get_children() if x.kind not in (CK.NAMESPACE_REF, CK.TYPE_REF, CK.TEMPLATE_REF)]
    default = [x for x in parts[2:] if not list(x.get_tokens())]
    parts = parts[:2] + [x for x in parts[2:] if list(x.get_tokens())]     # (the allocator, by its default: no words of its own)
    if (c.type.get_canonical().spelling.replace("const ", "").startswith("std::basic_string<char") and len(parts) == 2
            and parts[0].type.get_canonical().kind in (TK.POINTER, TK.CONSTANTARRAY)):
        if made_of is not None:
            made_of.append(c)
            for d in default:
                made_of.extend(d.walk_preorder())
        return parts[0], parts[1]
    return None


def is_throw(c):
    return c.kind == CK.CXX_THROW_EXPR or (c.kind == CK.UNEXPOSED_EXPR and [x.kind for x in c.get_children()] == [CK.CXX_THROW_EXPR])


def guard_of(c):
    """The condition of `if ( c ) throw ...;` (or `{ throw ...; }`), with no else; else None."""
    if c.kind != CK.IF_STMT:
        return None
    condition, then, other = statement.in_order(c, refuse, "condition", "then", "else")
    if other is not None:
        return None
    if then.kind == CK.COMPOUND_STMT and len(list(then.get_children())) == 1:
        then = list(then.get_children())[0]
    return condition if is_throw(then) else None


def is_std_count(c):
    """Whether a CALL_EXPR calls the standard library's std::count."""
    ref = c.referenced
    if ref is None or ref.spelling != "count" or not in_system(ref.location):
        return False
    p = ref.semantic_parent
    while p is not None and p.kind == CK.NAMESPACE and p.spelling != "std":
        p = p.semantic_parent       # (an inline namespace of the library's, such as __1)
    return p is not None and p.kind == CK.NAMESPACE and p.spelling == "std"


def system_call(c, names=None):
    """The name of the system's function a CALL_EXPR calls (one declared in a system header, and in
    `names` if they are given); else None."""
    if c.kind != CK.CALL_EXPR:
        return None
    ref = c.referenced
    if ref is None or ref.kind != CK.FUNCTION_DECL or not in_system(ref.location):
        return None
    return ref.spelling if names is None or ref.spelling in names else None


LITERALS = (CK.INTEGER_LITERAL, CK.STRING_LITERAL, CK.CHARACTER_LITERAL, CK.CXX_BOOL_LITERAL_EXPR)


def literals_only(c, made=False):
    """Whether c is made of literals and names the system declares (`stderr`) alone, through what C++
    makes unasked (UNEXPOSED_EXPR), parentheses and the types written; with `made`, a value of a class
    made by its constructor of these too (what is thrown). No operator, cast, subscript or call: what is
    read whole, unread (a system call before the end, End's arguments, a throw), can then commit no memory
    error (docs/QUEUE.md item 71's review: `fputs( (const char*) 16, stderr )` before exit, and
    `&"..."[ 4000 ]` thrown, were read; the C++ reads outside memory)."""
    for x in c.walk_preorder():
        if x.kind in LITERALS + (CK.UNEXPOSED_EXPR, CK.PAREN_EXPR, CK.TYPE_REF, CK.NAMESPACE_REF, CK.TEMPLATE_REF):
            continue
        if x.kind == CK.DECL_REF_EXPR and x.referenced is not None and x.referenced.kind == CK.VAR_DECL and in_system(x.referenced.location):
            continue
        if made and x.kind in (CK.CALL_EXPR, CK.CXX_FUNCTIONAL_CAST_EXPR) and x.type.get_canonical().kind == TK.RECORD \
                and (x.kind == CK.CXX_FUNCTIONAL_CAST_EXPR or (x.referenced is not None and x.referenced.kind == CK.CONSTRUCTOR)):
            continue
        return False
    return True


# What may stand, unread, just before the process ends (BodyReader.stmt): a call that writes one string
# literal whole, to stderr or stdout. Each reads the literal to its end and nothing else, so it can commit
# no memory error; a call of other literals may (the Fable review of 2cf947c, finding 9: `fwrite( "x", 1,
# 4000, stderr )` reads 4000 bytes of 2). Each: its arguments, in order ("text" a string literal, with no
# `%` where it is a format; "stream" stderr or stdout).
SAID = {"fputs": ("text", "stream"), "puts": ("text",), "fprintf": ("stream", "format"), "printf": ("format",)}


def said_only(c):
    """Whether c is a call of SAID, its arguments as listed there."""
    name = system_call(c, SAID)
    if name is None:
        return False
    args = list(c.get_arguments())
    if len(args) != len(SAID[name]):
        return False
    for a, what in zip(args, SAID[name]):
        while a.kind in (CK.UNEXPOSED_EXPR, CK.PAREN_EXPR) and len(list(a.get_children())) == 1:
            a = list(a.get_children())[0]
        if what == "stream":
            if not (a.kind == CK.DECL_REF_EXPR and a.referenced is not None and a.referenced.kind == CK.VAR_DECL
                    and in_system(a.referenced.location) and a.spelling in ("stderr", "stdout")):
                return False
        elif a.kind != CK.STRING_LITERAL or (what == "format" and "%" in a.spelling):
            return False
    return True


def plain_arguments(c):
    """Whether every argument of a call is made of literals and names the system declares alone
    (literals_only): so the call reads nothing of the program's, and no memory outside."""
    return all(literals_only(a) for a in list(c.get_children())[1:])


def signed_as_written(c):
    """Whether an operand is of a signed type of 32 bits or more as it is written: a literal, or a
    name or expression of that type, not a narrower or unsigned number C++ converted to one."""
    while c.kind in (CK.UNEXPOSED_EXPR, CK.PAREN_EXPR) and len(list(c.get_children())) == 1:
        inner = list(c.get_children())[0]
        k = inner.type.get_canonical().kind
        if k not in SIGNED:
            return inner.kind == CK.INTEGER_LITERAL     # a literal, made the type it is used at
        c = inner
    k = c.type.get_canonical().kind
    return k in SIGNED and (SIGNED[k] or 64) >= 32


def is_end(c):
    """Whether a statement ends the process: a call of exit, _Exit, _exit or abort."""
    c = unparen(c)
    return system_call(c, ENDS) is not None




def no_assert(cursor):
    """Refused: an assert anywhere in what is read of the class (its methods, constructors and
    invariant): its call of the library's failure (ASSERT_FAILS), as the prover reads it, with NDEBUG
    not defined. The word `assert` itself, which a build with NDEBUG makes nothing, is refused where
    the files are read (clang_edge.compiler_chosen); this is the expansion, whatever spells it."""
    for v in cursor.walk_preorder():
        if v.kind in (CK.CALL_EXPR, CK.DECL_REF_EXPR) and v.spelling in ASSERT_FAILS:
            refuse(v, NO_ASSERT)


def step_of(c):
    """"+" or "-" if this UNARY_OPERATOR is ++ or --, before or after; else None."""
    words = [t.spelling for t in c.get_tokens()]
    for w in (words[:1] + words[-1:]):
        if w in ("++", "--"):
            return w[0]
    return None


def assigned_names(cursors):
    """The names of what the cursors assign: model.Writer.changed_in says the same of the tree. Asked
    here only for the order in which names are refused (see BodyReader.function_names)."""
    names = set()
    for top in cursors:
        if top is None:
            continue
        for c in top.walk_preorder():
            if c.kind == CK.CALL_EXPR:
                continue
            if c.kind == CK.UNARY_OPERATOR and step_of(c) is None:
                continue
            if c.kind not in (CK.BINARY_OPERATOR, CK.COMPOUND_ASSIGNMENT_OPERATOR, CK.UNARY_OPERATOR):
                continue
            lhs = list(c.get_children())[0]
            if c.kind == CK.BINARY_OPERATOR and tokens_after(c, lhs) != "=":
                continue
            lhs = unparen(lhs)
            if lhs.kind == CK.DECL_REF_EXPR:
                names.add(lhs.spelling)
    return names


def bare(n):
    """A node without the parentheses and the conversions around it."""
    while isinstance(n, (Paren, Conv)):
        n = n.e
    return n


def getter_value(m):
    """Of a method read before: if it is const, takes nothing, and is `return value;` alone, with a
    value that cannot fail to have one, that value; else None."""
    if m is None or not m.const or m.params or m.pre or m.throws or m.ends or m.world or m.fuel:
        return None
    body = m.body.stmts if isinstance(m.body, Block) else []
    if len(body) != 1 or not isinstance(body[0], Ret) or body[0].value is None or can_fail(body[0].value, True):
        return None
    return body[0].value


def can_fail(c, plain, parts=False):
    """Whether a condition could fail to have a value: it reads a view, or an array (but in the
    invariant or a precondition, by a number inside it), or calls, or divides or shifts by what is
    known only when it runs. With `parts` (the invariant), a call of a part's const method, and a
    std::count, are let through: the invariant is then that the condition has a value, and is true
    (in C++'s order, so a count after `&&` is had only where what is before it holds)."""
    return any((isinstance(x, (Byte, Call, OtherCall, Count, Virtual, TextAt, MakeShared)) and not (parts and isinstance(x, OtherCall) and x.field)
                and not (parts and isinstance(x, Count)))
               or (isinstance(x, Elem) and not plain)
               or (isinstance(x, Div) and not x.known) or (isinstance(x, Shift) and x.amount is None)
               for x in cxx.walk(c))


# ---------------------------------------------------------------------------
# The class
# ---------------------------------------------------------------------------

def spaces_of(c):
    """The namespaces a declaration is in, outermost first."""
    out, p = [], c.semantic_parent
    while p is not None and p.kind == CK.NAMESPACE:
        out.insert(0, p.spelling)
        p = p.semantic_parent
    return tuple(out)


def named_as(spaces, spelling, name):
    """Whether a thing of these namespaces and this spelling is the one `name` says: its own name,
    or its name with the namespaces it is in, every one, outermost first (`Stats::imp::max`). Every one, since
    2026-12-30: its namespace is its domain (prove.sh, domain_of), and `Jars::Spy` said of a class in
    `Evil::Jars` joined the domain Jars (the independent review of 2026-12-30, 1; until then the innermost sufficed)."""
    want = name.split("::")
    return spelling == want[-1] and (len(want) == 1 or tuple(want[:-1]) == tuple(spaces))


USED_FN = {}        # the functions of the set read, by their domain's name


def used_function(ref):
    """The function of the set a call names (`uses U`, where from/U says `FILE function NAME`), read
    as a class with one method, `call`, under its domain's name; or None."""
    for u, theirs in OPTIONS.get("of", {}).items():
        q = theirs.get("function")
        said = OPTIONS.get("used_usr", {}).get(u)
        if q and named_as(spaces_of(ref), ref.spelling, q) and (said is None or said == ref.get_usr()):
            if u not in USED_FN:
                k = read_function(ref.get_definition() or ref)
                k.name, k.qual = u, "::".join(spaces_of(ref) + (ref.spelling,))
                USED_FN[u] = k
            return USED_FN[u]
    return None


def used_class(cursor, t):
    """The class a value's type is, as a ClassT: a class read here, or a class template read here,
    at the type and the values this use gives it."""
    decl = t.get_declaration()
    at = None
    made_from = ci.conf.lib.clang_getSpecializedCursorTemplate(decl)
    if decl.kind == CK.CLASS_DECL and made_from is not None and made_from.kind == CK.CLASS_TEMPLATE:
        n = decl.get_num_template_arguments()
        kinds = [decl.get_template_argument_kind(i).name for i in range(n)]
        if kinds[:1] != ["TYPE"] or any(x != "INTEGRAL" for x in kinds[1:]):
            refuse(cursor, "a class template used at other than a type and whole numbers")
        it = int_of(decl.get_template_argument_type(0), cursor)
        if it.signed or it.is_bool:
            refuse(cursor, "a class template used at a type that is not an unsigned integer (not yet: "
                           "the template is proved of every type, but a class that uses it is read with unsigned numbers only)")
        at = (it, [decl.get_template_argument_unsigned_value(i) for i in range(1, n)])
        decl = made_from
    if decl.kind not in (CK.CLASS_DECL, CK.CLASS_TEMPLATE) or not decl.is_definition():
        refuse(cursor, "a parameter of a type that is not a class read here")
    said = OPTIONS.get("used_usr", {}).get(decl.spelling)
    if said is not None and said != decl.get_usr():
        refuse(cursor, "a class '%s' that is not the class `uses %s` names (another of its spelling, in another "
                       "namespace): what is proved of that one is not of this" % (decl.spelling, decl.spelling))
    if decl.spelling in USED and USED[decl.spelling].usr != decl.get_usr():
        refuse(cursor, "two classes of one name, '%s', used (the model names a class by its name)" % decl.spelling)
    if decl.spelling not in USED:
        # whole, bodies too: what its methods are, and that it is in the subset; or what its own `only` says
        theirs = OPTIONS.get("of", {}).get(decl.spelling, {})
        mine = OPTIONS["only"], OPTIONS["no_invariant"], OPTIONS.get("used"), OPTIONS.get("vocabulary")
        OPTIONS["only"], OPTIONS["used"] = theirs.get("only"), True
        OPTIONS["vocabulary"] = bool(theirs.get("vocabulary"))      # (a vocabulary used: read as one, its words with no body)
        try:
            USED[decl.spelling] = read_class(decl)
            USED[decl.spelling].usr = decl.get_usr()
        finally:
            OPTIONS["only"], OPTIONS["no_invariant"], OPTIONS["used"], OPTIONS["vocabulary"] = mine
    k = USED[decl.spelling]
    if bool(k.generic) != bool(at) or (at and len(at[1]) != len(k.generic[1])):
        refuse(cursor, "a class template used in a way the generator does not know")
    return ClassT(k, at, t.spelling if at else None)


def throws_said(cursor):
    """What a method, constructor or function says it may throw, by `THROWS( E, ... )` between its
    parameters and its body (REQUIREMENTS_v5): the names it lists, or None. The library this reads
    C++ with sees `noexcept( ... )` there, and not what it names, so its tokens are read, as for
    `pre`: the code's, never a comment's or a string's (the fresh review of QUEUE items 89 to 95,
    2026-12-18: a THROWS in a comment before the real one was read for it). Said twice is refused."""
    if cursor.extent.start.file is None:
        return None
    toks = [x for x in cursor.get_tokens() if x.kind != ci.TokenKind.COMMENT]
    said = []
    for i, x in enumerate(toks):
        if x.kind == ci.TokenKind.PUNCTUATION and x.spelling in ("{", ";"):
            break
        if x.kind == ci.TokenKind.IDENTIFIER and x.spelling == "THROWS" and i + 1 < len(toks) and toks[i + 1].spelling == "(":
            names, part, depth = [], "", 0
            for y in toks[i + 2:]:
                if y.spelling == ")" and depth == 0:
                    break
                depth += {"(": 1, ")": -1}.get(y.spelling, 0)
                if y.spelling == "," and depth == 0:
                    names.append(part)
                    part = ""
                else:
                    part += y.spelling
            said.append([n for n in names + [part] if n])
    if len(said) > 1:
        refuse(cursor, "THROWS said %d times: say it once" % len(said))
    return said[0] if said else None


INLINE = {}     # of each namespace asked (its cursor: Clang's hash and equality of it), whether it is written `inline namespace`


def inline_namespace(p):
    """Whether the namespace `p` begins with the word `inline`: asked of its tokens once for each cursor.
    Clang lexes the whole namespace to give its first token, and every class of std asks of std (28,518
    times, 2.5 s of a 5.7 s reading of a function that says THROWS, 2026-12-30)."""
    if p not in INLINE:
        first = next(iter(p.get_tokens()), None)
        INLINE[p] = first is not None and first.spelling == "inline"
    return INLINE[p]


def qualified(decl):
    """A class's or namespace's name with every scope it is in, `std::logic_error`: an inline namespace
    left out, as C++ finds a name through it."""
    parts, p = [], decl
    while p is not None and p.kind != CK.TRANSLATION_UNIT:
        if not (p.kind == CK.NAMESPACE and inline_namespace(p)):
            parts.append(p.spelling)
        p = p.semantic_parent
    return "::".join(reversed(parts))


def derived(decl):
    """The qualified names of a class and of every class it derives from."""
    decl = decl.get_definition() or decl
    out = {qualified(decl)}
    for b in decl.get_children():
        if b.kind == CK.CXX_BASE_SPECIFIER:
            out |= derived(b.type.get_canonical().get_declaration())
    return out


TYPE_NAMES = (CK.CLASS_DECL, CK.STRUCT_DECL, CK.UNION_DECL, CK.ENUM_DECL, CK.CLASS_TEMPLATE, CK.TYPEDEF_DECL,
              CK.TYPE_ALIAS_DECL, CK.TYPE_ALIAS_TEMPLATE_DECL, CK.TEMPLATE_TYPE_PARAMETER, CK.NAMESPACE_ALIAS)
THROWS_TYPES = {}       # of each method read (by id; the method kept, so that no other takes its id): throws_held's types


def throws_held(cursor, m, body):
    """REQ1/SHAPE-1 (the Fable review of 2026-12-18, 7): what THROWS( E, ... ) lists is what may be thrown.
    Each name must be the name of one class defined in the text read, and of no other type there, so
    that C++'s lookup of it, from any scope, finds that class; each `throw` in the body must be of a class
    that is one of those or derives from one. Kept in THROWS_TYPES (not in the tree): the classes
    listed, by qualified name, and so of a method that says none, those its own throws are of: what its callers are then
    held to (throws_called). A function outside the program that may throw says no type (its contract
    says `throws` alone), and is not held."""
    thrown = [x for x in (body.walk_preorder() if body is not None else []) if x.kind == CK.CXX_THROW_EXPR]
    own = [list(x.get_children())[0].type.get_canonical().get_declaration() for x in thrown if len(list(x.get_children())) == 1]
    THROWS_TYPES[id(m)] = (m, None)
    if m.throws_said is None:
        THROWS_TYPES[id(m)] = (m, {qualified(d) for d in own} if own else None)
        return
    tu = cursor.translation_unit
    if not hasattr(tu, "classes_by_name"):
        tu.classes_by_name = {qualified(c): c for c in tu.cursor.walk_preorder()
                              if c.kind in (CK.CLASS_DECL, CK.STRUCT_DECL) and c.is_definition()}
        tu.types_by_spelling = {}
        for c in tu.cursor.walk_preorder():
            if c.kind in TYPE_NAMES and (c.is_definition() or c.kind not in (CK.CLASS_DECL, CK.STRUCT_DECL, CK.UNION_DECL, CK.ENUM_DECL, CK.CLASS_TEMPLATE)):
                tu.types_by_spelling.setdefault(c.spelling, set()).add((c.kind in (CK.CLASS_DECL, CK.STRUCT_DECL), qualified(c)))
    classes = tu.classes_by_name
    listed = set()
    for n in m.throws_said:
        n = n.lstrip(":")
        # One class of that name in the text read, and no other type of it (an alias, a typedef, a
        # template's parameter): then wherever C++ looks it up, from whatever scope, through whatever
        # `using`, it finds that class or nothing (the fresh review, 2026-12-18: a member `using Err =
        # std::runtime_error` was what C++ found, and ::Err what this found).
        these = tu.types_by_spelling.get(n.split("::")[-1], set())
        found = [q for is_class, q in these if is_class and (q == n or q.endswith("::" + n)) and q in classes]
        if len(these) != 1 or len(found) != 1:
            refuse(cursor, "THROWS( %s ): `%s` is not found as one class defined in the text read, and its name as no other type's"
                   % (", ".join(m.throws_said), n))
        listed.add(found[0])
    for x, d in zip(thrown, own):
        if not derived(d) & listed:
            refuse(x, "a throw of `%s`, which is not what THROWS( %s ) lists, nor derived from it" % (qualified(d), ", ".join(m.throws_said)))
    THROWS_TYPES[id(m)] = (m, listed)


def throws_called(cursor, m, called):
    """What a method called may throw (its types in THROWS_TYPES), held to this one's THROWS, as its own throws
    are (throws_held): each must be one listed or derived from one."""
    mine, theirs = THROWS_TYPES.get(id(m), (m, None))[1], THROWS_TYPES.get(id(called), (called, None))[1]
    if m.throws_said is None or theirs is None:
        return
    for t in sorted(theirs):
        d = cursor.translation_unit.classes_by_name.get(t)
        if d is None or not derived(d) & mine:
            refuse(cursor, "a call of '%s', which may throw `%s`: not what THROWS( %s ) lists, nor derived from it"
                   % (called.name, t, ", ".join(m.throws_said)))


def abi_entry(cursor):
    """A public method, constructor or function that says no `pre` is the ABI: code that is not
    proved may call it (REQUIREMENTS_v5 SHAPE-4). So its declaration says what it throws, `noexcept`
    or `THROWS( E, ... )`, and it takes and gives no raw pointer: what it takes is safe for any
    caller by its type, and a pointer's type says nothing of how many bytes are there (a window,
    `subarray`, does). What is in a namespace `imp` is not the ABI, whatever its access: its callers
    are proved. A class another uses is asked this where it is proved itself, not where it is used.
    Of a class read where it stands in a program whose text is not shaped here (`stands WHY`, its
    ABI that program's as written) a raw pointer is said, each one, and not refused. What is found
    is refused once the class is read whole (read), so that any other refusal, which says more of
    what is wrong, comes first. Under STRONG_ABI=v4 nothing is asked: v4's way in is a `_checked` name."""
    if ABI_V4 or OPTIONS.get("used"):
        return
    p = cursor.semantic_parent
    while p is not None and p.kind != CK.TRANSLATION_UNIT:
        if p.kind == CK.NAMESPACE and p.spelling == "imp":
            return
        p = p.semantic_parent
    if throws_said(cursor) is None and cursor.exception_specification_kind not in (
            ci.ExceptionSpecificationKind.BASIC_NOEXCEPT, ci.ExceptionSpecificationKind.DYNAMIC_NONE):
        ABI_FOUND.append((cursor, "'%s' is the ABI (public, no `pre`), and its declaration does not say what it throws: "
                                  "noexcept, or THROWS( E, ... )" % cursor.spelling))
    raw = (TK.POINTER, TK.MEMBERPOINTER, TK.CONSTANTARRAY, TK.INCOMPLETEARRAY)
    found = [(p, "takes") for p in cursor.get_arguments() if p.type.get_canonical().kind in raw]
    if cursor.kind != CK.CONSTRUCTOR and cursor.result_type.get_canonical().kind in raw:
        found.append((cursor, "gives"))
    for c, how in found:
        if OPTIONS.get("stands"):
            sys.stderr.write("prooc: %s: '%s' %s a raw pointer, said and not refused: it stands as written (%s)\n"
                             % (where(c), cursor.spelling, how, OPTIONS["stands"]))
        else:
            ABI_FOUND.append((c, "'%s' is the ABI (public, no `pre`), and %s a raw pointer: a window (subarray) "
                                 "says how many bytes are there, a pointer does not" % (cursor.spelling, how)))


def pre_of(cursor, body, name):
    """(the conditions at the head of a method's body, whether they are tested). `pre(...)`, as
    with_pre wrote it there, is expected of the caller and tested by nothing. STRONG_CHECK is
    tested when the program runs, and ends the process: only a way in for code that is not proved
    has one, since what is proved is proved to be called rightly."""
    said, kinds = [], set()
    for c in (body.get_children() if body is not None else []):
        if c.kind != CK.CALL_EXPR or c.spelling != "__builtin_assume":
            break
        said.append(list(c.get_children())[-1])
        kinds.add(READ["text"][c.extent.start.offset:].startswith(b"STRONG_CHECK"))      # the word it stands at, in the text read
    if True in kinds and not ABI_V4:
        refuse(cursor, "STRONG_CHECK: REQUIREMENTS_v5 has none. What a weak caller needs is checked where a strong "
                       "value is made, by its type; what is left is a declared throw (THROWS( E, ... ))")
    if len(kinds) > 1:
        refuse(cursor, "pre(...) and STRONG_CHECK on one method: it is either proved of its callers, or tested")
    tested = kinds == {True}
    if tested and "_checked" not in name:
        refuse(cursor, "STRONG_CHECK in '%s', which is not a `_checked` way in: what is proved is called by "
                       "what is proved, and tests nothing when the program runs" % name)
    if said and not tested and throws_said(cursor) is None and cursor.exception_specification_kind in (
            ci.ExceptionSpecificationKind.BASIC_NOEXCEPT, ci.ExceptionSpecificationKind.COMPUTED_NOEXCEPT,
            ci.ExceptionSpecificationKind.DYNAMIC_NONE):
        # (the comparison tests a pre by a throw, which noexcept would make an end: the Fable review of 2c30391)
        refuse(cursor, "'%s' says noexcept and pre( ... ): a contract its caller may break is not noexcept (what "
                       "breaking it does is not said by `nothing is thrown`); say one" % name)
    return said, tested


def buffer_of(t):
    """(data, len) if a type is one the program says is a buffer of bytes it owns; else None."""
    name = t.get_canonical().spelling.split("::")[-1]
    return OPTIONS["buffers"].get(name)


def read_of(c):
    """The expression a value is read from: past parentheses and the implicit reads and conversions
    clang wraps a name in (UNEXPOSED_EXPR of one child)."""
    c = unparen(c)
    while c.kind == CK.UNEXPOSED_EXPR and len(list(c.get_children())) == 1:
        c = unparen(list(c.get_children())[0])
    return c


def buffer_lengths(k, ctor):
    """Each buffer field's number of bytes: what the constructor makes it of, in its initializer
    list, a literal or a constant (of this class or another)."""
    parts = [c for c in ctor.get_children() if c.kind not in (CK.COMPOUND_STMT, CK.PARM_DECL, CK.TYPE_REF, CK.NAMESPACE_REF)]
    for i, c in enumerate(parts):
        if c.kind != CK.MEMBER_REF or c.spelling not in k.field or not k.field[c.spelling].buffer:
            continue
        init = parts[i + 1] if i + 1 < len(parts) and parts[i + 1].kind != CK.MEMBER_REF else None
        made = [length_of(init)] if init is not None else []
        made = [x for x in made if x is not None]
        n = None
        if len(made) == 1 and made[0].kind == CK.INTEGER_LITERAL:
            n = plain_literal(made[0])
        elif len(made) == 1 and made[0].referenced is not None and made[0].referenced.kind == CK.VAR_DECL \
                and made[0].referenced.type.is_const_qualified():
            value = [x for x in made[0].referenced.get_children() if x.kind != CK.TYPE_REF]
            n = plain_literal(value[0]) if len(value) == 1 else None
            t = made[0].referenced.type.get_canonical()
            if n is not None and n >= 1 << (t.get_size() * 8 - (t.kind in SIGNED)):
                n = None        # a constant whose literal C++ converts to its type (`const uint8_t R = 300;` is 44)
        if n is None or n < 0:
            refuse(c, "a buffer made of a number of bytes that is not a literal or a constant")
        k.field[c.spelling].count = n
    for f in k.fields:
        if f.buffer and f.count is None:
            refuse(ctor, "a buffer the constructor does not make: '%s'" % f.name)


def length_of(init):
    """What a buffer is made of, `held( N )`: the literal or the name N, reached through the constructor's
    call and implicit conversions that widen (a number not negative keeps its value); else None
    (docs/QUEUE.md item 69's review: the one literal anywhere under the initializer was taken, through a
    narrowing cast or an operator, `held( static_cast<uint8_t>( 300 ) )` read as 300 bytes, C++'s 44)."""
    e = init
    while e.kind in (CK.UNEXPOSED_EXPR, CK.PAREN_EXPR) and len(list(e.get_children())) == 1 \
            and e.type.get_canonical().kind == TK.RECORD:
        e = list(e.get_children())[0]
    if e.kind == CK.CALL_EXPR and e.referenced is not None and e.referenced.kind == CK.CONSTRUCTOR:
        args = list(e.get_arguments())
        if len(args) != 1:
            return None
        e = args[0]
    while e.kind in (CK.UNEXPOSED_EXPR, CK.PAREN_EXPR) and len(list(e.get_children())) == 1:
        inner = list(e.get_children())[0]
        if e.kind == CK.UNEXPOSED_EXPR:
            a, b = e.type.get_canonical(), inner.type.get_canonical()
            wide = (a.kind in UNSIGNED or a.kind in SIGNED) and (b.kind in UNSIGNED or b.kind in SIGNED) and a.get_size() >= b.get_size()
            if not (a.kind == b.kind or wide):
                return None
        e = inner
    return e if e.kind in (CK.INTEGER_LITERAL, CK.DECL_REF_EXPR) else None


def read_field(cursor, klass):
    # (what a field's declaration says past its type and name is not read: refused, docs/QUEUE.md item 71's
    # review: `uint32_t count : 4;` was read as 32 bits; a default initializer runs before the constructor's
    # body, and what it reads is read nowhere)
    if cursor.is_bitfield():
        refuse(cursor, "a bit-field: its width is not read (a field is of its type's own width)")
    after = [t.spelling for t in cursor.get_tokens()]
    after = after[after.index(cursor.spelling) + 1:] if cursor.spelling in after else []
    if "=" in after or "{" in after:
        refuse(cursor, "a field with a default initializer: it is not read (the constructor gives each field its first value)")
    t = cursor.type.get_canonical()
    if t.kind == TK.RECORD and buffer_of(t):
        # Bytes the class owns, of a number its constructor gives: read as an array of that many,
        # made zeros (what the bytes are before they are written is not read: trusted).
        f = cxx.Field(cursor.spelling, Int(8), None)
        f.buffer = buffer_of(t)
        return f
    if is_gen(klass, cursor.type):
        return cxx.Field(cursor.spelling, GenT())
    if is_cipher(cursor.type):
        if not in_term_h(t.get_declaration()):
            refuse(cursor, "a Strong::Cipher that is not trusted/term.h's")
        return cxx.Field(cursor.spelling, CipherT())     # a handle of the cipher (G4): the key it holds
    if term_of(cursor.type, cursor) is not None:
        return cxx.Field(cursor.spelling, TermT())
    if closed_type(t, cursor) is not None:
        return cxx.Field(cursor.spelling, closed_type(t, cursor))
    if text_of(t, cursor) is not None:
        return cxx.Field(cursor.spelling, text_of(t, cursor))
    if t.kind == TK.WCHAR and getattr(klass, "closed", None):
        return cxx.Field(cursor.spelling, int_of(t, cursor))      # a code point a value of a closed set holds: it never changes
    if t.kind == TK.RECORD:
        # A part: a value of another class read here, which this class has. It is proved apart; here
        # it is given its own invariant, and changed by its own methods alone.
        u = used_class(cursor, t)
        if u.at is not None or klass.generic:
            refuse(cursor, "a part that is of a class template, or in one (not yet)")
        not_checked(cursor, klass.name, u.k.name)
        klass.uses[u.k.name] = u.k
        return cxx.Field(cursor.spelling, u)
    if t.kind == TK.CONSTANTARRAY and t.element_type.get_canonical().kind in (TK.CHAR_S, TK.CHAR_U, TK.SCHAR):
        return cxx.Field(cursor.spelling, Int(8), t.element_count, chars=True)    # bytes, only copied
    if t.kind == TK.CONSTANTARRAY:
        f = cxx.Field(cursor.spelling, int_of(t.element_type, cursor), t.element_count)
        if f.type.signed:
            refuse(cursor, "an array of a signed type")
        return f
    f = cxx.Field(cursor.spelling, int_of(t, cursor))
    if f.type.signed:
        refuse(cursor, "a signed field: its arithmetic can overflow, which is undefined")
    return f


class MethodText:
    """A method as it stands in the text, until its body is read: its cursor, its body's, and its
    conditions'."""

    def __init__(self, cursor, body, pre):
        self.cursor, self.body, self.pre = cursor, body, pre


def bounded_length(n, klass, m):
    """(lo, hi, its C++ type) where a view's length is a bounded number: a value of a proved class
    template of two bounds, at an unsigned 64-bit type, read by `number()`. Else None."""
    u = used_class(n, n.type.get_canonical())
    if not u.k.generic or u.at is None or len(u.at[1]) != 2 or u.at[0].width != 64 or u.at[0].signed \
            or not any(x.name == "number" for x in u.k.methods):
        return None
    not_checked(n, m.name, u.k.name)
    klass.uses[u.k.name] = u.k
    lo, hi = u.at[1]
    return (lo, hi, n.type.get_canonical().spelling)


def read_params(cursor, klass, m):
    """A method's parameters, or a constructor's, into m.params (and a view's length into m.lengths)."""
    parms = [c for c in cursor.get_children() if c.kind == CK.PARM_DECL and not is_caller(c.type)]
    m.declared = [c.spelling for c in parms]       # every one, a view's length too, in order (BodyReader binds the body's to these)
    while parms:
        c = parms.pop(0)
        if not c.spelling:
            refuse(c, "a parameter with no name")
        pt, lent = borrowed(c, cursor)     # the type lent, and whether it is lent for writing
        ct = pt.get_canonical()
        if lent:
            m.lent.append(c.spelling)
        if lent or c.type.get_canonical().kind == TK.LVALUEREFERENCE:
            m.borrowed.append(c.spelling)
        if subarray_of(pt):
            t = BytesT(ctype=subarray_of(pt), written=written_of(pt))
        elif fixed_of(pt):
            t = BytesT(ctype=fixed_of(pt)[0], fixed=fixed_of(pt)[1])
        elif is_bytes(pt):
            t = BytesT()
        elif term_of(c.type, c) is not None:
            t = TermT()
        elif std_held(ct):
            refuse(c, "a parameter that is a value of a closed set, or text (not yet: a closed set is closed because its "
                      "values are made only by what is proved)")
        elif ct.kind == TK.RECORD:
            t = used_class(c, ct)
            if t.k.ctor is not None and (t.k.ctor.throws or any(isinstance(x, BytesT) for _, x in t.k.ctor_params)):     # (it is made by its first)
                refuse(c, "a parameter of a class whose constructor throws or takes a view (not yet: the "
                          "comparison makes each such value by its constructor)")
            not_checked(c, m.name, t.k.name)
            klass.uses[t.k.name] = t.k
        elif ct.kind == TK.POINTER:
            to = ct.get_pointee()
            n = parms.pop(0) if parms else None
            bounds = bounded_length(n, klass, m) if n is not None and n.type.get_canonical().kind == TK.RECORD else None
            if (to.kind not in (TK.UCHAR, TK.CHAR_S, TK.CHAR_U) or not to.is_const_qualified() or n is None
                    or not n.spelling or (bounds is None and n.type.get_canonical().kind not in (TK.ULONG, TK.ULONGLONG))):
                refuse(c, "a pointer parameter that is not to const bytes, with their number (an unsigned "
                          "64-bit parameter, or a bounded one) next after it: the two together are a view")
            t = BytesT(length=n.spelling, readable=to.kind == TK.UCHAR, ctype=to.spelling.replace("const ", ""), bounds=bounds)
            m.lengths[n.spelling] = c.spelling
        else:
            t = typ(klass, pt, c)
            if t.signed and ct.kind != TK.WCHAR:        # (a wchar_t is a code point: a character given)
                refuse(c, "a signed parameter")
        # A `U&` of a value of another class (since 2026-12-30): lent for writing, and changed only by U's own
        # public methods, each a statement of its own (local_do); the model gives it back after the result.
        if lent and isinstance(t, ClassT) and (t.at or cursor.kind == CK.CONSTRUCTOR):
            refuse(c, "a `T&` of a value of a class template, or lent to a constructor (not yet)")
        if lent and not (isinstance(t, (Int, ClassT)) or (isinstance(t, BytesT) and t.written)):
            refuse(c, "a `T&` that is not of a number or of a value of another class")
        m.params.append((c.spelling, t))
    if m.lent and cursor.kind == CK.CONSTRUCTOR:
        refuse(cursor, "a constructor lent something for writing (a `T&`, a written window): not yet")


def lent_uses(body, m, fn):
    """Refuses, in a body, what would let a borrow outlive its call or be reached by another name:
    a lambda (what it captures by reference could outlive the call), a const_cast, a cast of a lent
    name to a pointer or a reference, and its address. Asked before the body is read, so that what
    is refused says why. (A reference kept in a field, a local or a result is refused where its type
    is read: int_of. No dynamic_cast is read: no class here has a base.)"""
    lent = {p for p in fn.get_children() if p.kind == CK.PARM_DECL and p.spelling in m.borrowed}     # their declarations
    for x in body.walk_preorder():
        if x.kind == CK.LAMBDA_EXPR:
            refuse(x, "a lambda: what it captures by reference could outlive the call it was lent for")
        if x.kind == CK.CXX_CONST_CAST_EXPR:
            refuse(x, "a const_cast: what is lent as const is read, never written")
        kids = [unparen(y) for y in x.get_children() if y.kind != CK.TYPE_REF]
        named_lent = [y for y in kids if y.kind == CK.DECL_REF_EXPR and y.referenced in lent]
        if not named_lent:
            continue
        if x.kind == CK.UNARY_OPERATOR and first_token(x) == "&":
            refuse(x, "the address of '%s', which is lent for this call: it is used by its own name only" % named_lent[0].spelling)
        # (an expression's type is never a reference: a cast to one is seen by its words, before what it casts)
        written = [t.spelling for t in x.get_tokens() if t.extent.start.offset < named_lent[0].extent.start.offset]
        if x.kind == CK.CXX_REINTERPRET_CAST_EXPR or (x.kind in (CK.CSTYLE_CAST_EXPR, CK.CXX_STATIC_CAST_EXPR)
                                                      and ("&" in written or "*" in written)):
            refuse(x, "'%s', which is lent for this call, cast to a pointer or a reference: it is used by its own name only"
                      % named_lent[0].spelling)


def borrowed(c, cursor):
    """A parameter at the ABI is lent for one call (docs/STRONG_DOMAINS.md, "The ABI is a borrow"):
    (the type lent, whether it is lent for writing). A `const T&` is read as a T, a value in; a `T&`,
    and a window of bytes that may be written (by value: what it lends is its bytes), as a value in
    and a new value out, given back after the result and written back at the caller. That nothing is
    kept of it after the call, and that it is used only by its own name, the reader holds as it reads
    the body: no reference is a field, a local, a result or a cast's, and no address is taken. A
    reference to a pointer or to a reference, a `T&&`, and a `T&` to a window are refused."""
    ct = c.type.get_canonical()
    if ct.kind == TK.RVALUEREFERENCE:
        refuse(c, "a parameter by `&&`: what it names is moved from, not lent (a borrow is `const T&` or `T&`)")
    if ct.kind != TK.LVALUEREFERENCE:
        return c.type, written_of(c.type)
    if is_term(c.type):
        return c.type, False        # term_of reads it, and refuses one that is not const
    pt = ct.get_pointee()
    if pt.get_canonical().kind in (TK.POINTER, TK.MEMBERPOINTER, TK.LVALUEREFERENCE, TK.RVALUEREFERENCE):
        refuse(c, "a reference to a pointer: a borrow lends a value, not a way to reach one")
    if is_window_type(pt):
        if not pt.is_const_qualified():
            refuse(c, "a window by `T&`: a window is lent by value (what it lends is its elements), or by `const T&`")
        return pt, written_of(pt)
    if cursor.kind == CK.CONSTRUCTOR and pt.get_canonical().kind == TK.RECORD:
        refuse(c, "a constructor's parameter that is a reference to a value of another class (not yet)")
    return pt, not pt.is_const_qualified()


def part_class(call):
    """The class of the part a call is on (`part.method( ... )`, a field of this class's type), read
    as a used class; or None. Read from the call, since a part's field may be declared after the
    methods that call it."""
    callee = next(iter(call.get_children()), None)
    base = [unparen(x) for x in callee.get_children()] if callee is not None and callee.kind == CK.MEMBER_REF_EXPR else []
    field = base[0].referenced if len(base) == 1 and base[0].kind == CK.MEMBER_REF_EXPR else None
    t = field.type.get_canonical() if field is not None and field.kind == CK.FIELD_DECL else None
    if t is None or t.kind != TK.RECORD or buffer_of(t) or is_term(t) or is_cipher(t) or std_held(t):
        return None         # not a part: a buffer of bytes is read as an array (read_field); a term is a value
    return used_class(field, t).k


def post_of(cursor):
    """The windows `post( permutation( w ) )` names in a declaration (REQUIREMENTS_v10, *post*), read
    from its words before the body, as with_pre reads `pre`: (the name, the cursor). Any other
    post is refused: not yet."""
    body = [c for c in cursor.get_children() if c.kind == CK.COMPOUND_STMT]
    stop = body[0].extent.start.offset if body else None
    toks = [t.spelling for t in cursor.get_tokens() if stop is None or t.extent.start.offset < stop]
    said, depth, i = [], 0, 0
    while i < len(toks):
        if toks[i] == "post" and depth == 0 and toks[i + 1:i + 2] == ["("]:
            j, d = i + 1, 0
            while j < len(toks):
                d += {"(": 1, ")": -1}.get(toks[j], 0)
                if d == 0:
                    break
                j += 1
            inside = toks[i + 2:j]
            if len(inside) != 4 or inside[0] != "permutation" or inside[1] != "(" or inside[3] != ")":
                refuse(cursor, "a post that is not `post( permutation( w ) )`, w a window lent for writing (not yet: "
                               "`post( %s )`)" % " ".join(inside))
            said.append(inside[2])
            i = j + 1
            continue
        depth += {"(": 1, ")": -1}.get(toks[i], 0)
        i += 1
    return said


WIPE_USR = "c:@N@Strong@FT@>1#Twipe#&t0.0#v#"        # `template <class T> void Strong::wipe( T& )`, as the prelude says it


def is_wipe(c):
    """Whether a call is of Strong::wipe (trusted/wipe.h; subject.PRELUDE)."""
    r = c.referenced
    # that very template, by Clang's name for it: another function of its spelling (an overload in a file
    # of the program's) is not it
    return c.kind == CK.CALL_EXPR and r is not None and r.kind == CK.FUNCTION_DECL and r.spelling == "wipe" \
        and r.semantic_parent is not None and r.semantic_parent.spelling == "Strong" and usr_of(r) == WIPE_USR


COPY_USR = "c:@N@Strong@F@copy#*v#*1v#l#"       # `void Strong::copy( void*, const void*, std::size_t )`, as trusted/copy.h says it


def is_copy(c):
    """Whether a call is of Strong::copy (trusted/copy.h): that very function, by Clang's name for it, as
    is_wipe's, and defined in the prover's own text of it."""
    r = c.referenced
    if not (c.kind == CK.CALL_EXPR and r is not None and r.kind == CK.FUNCTION_DECL and r.spelling == "copy"
            and r.semantic_parent is not None and r.semantic_parent.spelling == "Strong" and usr_of(r) == COPY_USR):
        return False
    # and the prover's own text of it: in the lines subject.subject_text wrote trusted/copy.h at, in the text
    # read, or the file itself, by its bytes. A function of the program's own of that name and those
    # parameters has Clang's same name, and is not it (it is no call the reader knows: refused).
    d = r.get_definition()
    loc, lines = (d.location if d is not None else None), OPTIONS.get("copy")
    if loc is None or loc.file is None:
        return False
    if lines and loc.file.name == OPTIONS.get("term_file") and lines[0] <= loc.line <= lines[1]:
        return True
    return trusted_file(os.path.realpath(loc.file.name), "copy.h")


def wipes_only(dtor, cursor):
    """A destructor that does something (docs/QUEUE.md item 60): each of its statements is
    `Strong::wipe( FIELD );`, or a call of a method of this class of no arguments each of whose
    statements is. Anything else is refused: a plain store or a memset nothing reads after is dead to a
    compiler, and in a destructor, or what it calls, may be removed (the object ends)."""
    why = ("a destructor that does other than wipe the class's fields by Strong::wipe (trusted/wipe.h), itself "
           "or by a method of no arguments that does only that: a store or a memset nothing reads after is dead "
           "to a compiler, and in a destructor may be removed")
    def stmts(of):
        body = [x for x in of.get_children() if x.kind == CK.COMPOUND_STMT]
        return list(body[0].get_children()) if body else None
    for st in stmts(dtor):
        st = unparen(st)
        if is_wipe(st):
            continue
        m = st.referenced if st.kind == CK.CALL_EXPR else None
        if m is None or m.kind != CK.CXX_METHOD or m.semantic_parent.get_usr() != cursor.get_usr() or list(m.get_arguments()):
            refuse(st, why)
        d = m.get_definition() or m
        inner = stmts(d)
        if inner is None or not all(is_wipe(unparen(x)) for x in inner):
            refuse(st, why)


def read_method(cursor, klass):
    """A method's declaration: (cxx.Method, MethodText). Its body is read after every method's
    declaration is (read_bodies)."""
    rt = cursor.result_type
    # A value of a class given back is not read (piece of what is owed: only that what it is made of is there).
    term = term_of(rt, cursor) or closed_type(rt, cursor)
    if term is None and std_held(rt):
        refuse(cursor, "a method that gives back text (not yet: a copy of it, by value)")
    unread = rt.get_canonical().kind == TK.RECORD and term is None
    if written_of(rt):
        # What is given back is not read, so its model leaves the object as it was; a window that may be
        # written lets the caller write the class's own bytes after, past its invariant (the Fable review of
        # 2cf947c, finding 8: `place()` gave back the byte the invariant keeps below 4, set to 200).
        refuse(cursor, "a method that gives back a window that may be written (`%s`): what it gives back is not "
                       "read, and its caller may write the bytes it reaches, the class's own among them; give "
                       "back a window of `const unsigned char*`, or take one lent" % rt.spelling)
    m = cxx.Method(cursor.spelling, cursor.is_const_method(), cursor.access_specifier == ci.AccessSpecifier.PUBLIC,
                   None if rt.get_canonical().kind == TK.VOID or unread else term or typ(klass, rt, cursor), place=where(cursor))
    m.decl = declared_at(cursor)
    if cursor.access_specifier == ci.AccessSpecifier.PROTECTED:
        m.protected = True
    if unread:
        m.unread = plain_type(rt)
    read_params(cursor, klass, m)
    body = None
    if not any(c.kind == CK.COMPOUND_STMT for c in cursor.get_children()) and cursor.get_definition() is not None:
        declared = [c.spelling for c in cursor.get_children() if c.kind == CK.PARM_DECL]
        cursor = cursor.get_definition()        # defined outside the class (`defined FILE`), after it in the text read
        if [c.spelling for c in cursor.get_children() if c.kind == CK.PARM_DECL] != declared:
            # the model names them as declared; the body reads them as defined (BodyReader binds them by the definition's)
            refuse(cursor, "a method whose parameters are named otherwise where it is defined than where it is declared")
    for c in cursor.get_children():
        if c.kind == CK.COMPOUND_STMT:
            body = c
    if body is None and OPTIONS.get("vocabulary") and cursor.get_definition() is None:
        # A word of a vocabulary: what it takes and gives, and no body. What it does is what the vocabulary's
        # laws say of it, and nothing else is known (REQ19/DOM-5, point 5).
        if cursor.exception_specification_kind != ci.ExceptionSpecificationKind.BASIC_NOEXCEPT or throws_said(cursor) is not None:
            refuse(cursor, "a word of a vocabulary that is not `noexcept` (not yet: one that may throw, or expects something of its caller)")
        said = []       # (its words to its `;`: Clang's extent of it ends before a macro that is nothing)
        for t in cursor.translation_unit.get_tokens(extent=ci.SourceRange.from_locations(cursor.extent.start, cursor.semantic_parent.extent.end)):
            if t.spelling == ";":
                break
            said.append(t.spelling)
        if {"pre", "post"} & set(said):
            # (C++26's pre( ... ), read as nothing where the class is compiled: it is not dropped unsaid)
            refuse(cursor, "a word of a vocabulary that says `pre` or `post` (not yet: what a word expects of its caller is not in a vocabulary's laws)")
        if m.lent or m.unread or any(not isinstance(t, Int) for _, t in m.params) or not (m.result is None or isinstance(m.result, Int)):
            refuse(cursor, "a word of a vocabulary that takes or gives other than numbers (not yet: a window, or a value of a class)")
        abi_entry(cursor)
        m.throws_said = None
        m.usr = cursor.get_usr()
        return m, MethodText(cursor, None, [])
    if body is None:
        refuse(cursor, "a method with no body here: the model is the body")
    term_uses(body, cursor.semantic_parent)
    lent_uses(body, m, cursor)
    pre, m.tested = pre_of(cursor, body, m.name)
    if not pre and (m.public or cursor.kind == CK.FUNCTION_DECL):
        abi_entry(cursor)
    m.throws_said = throws_said(cursor)
    m.usr = cursor.get_usr()
    m.post = post_of(cursor)
    for w in m.post:
        if w not in m.lent or not isinstance(dict(m.params).get(w), BytesT):
            refuse(cursor, "post( permutation( %s ) ), and %s is not a window this is lent for writing" % (w, w))
        if m.post.count(w) > 1:
            refuse(cursor, "post( permutation( %s ) ) said twice" % w)
    m.words = words(body)
    m.throws = any(v.kind == CK.CXX_THROW_EXPR for v in body.walk_preorder())
    throws_held(cursor, m, body)
    no_assert(body)
    m.ends = any(system_call(v, ENDS) is not None for v in body.walk_preorder())
    if m.post and (m.throws or m.ends):
        refuse(cursor, "a post on a method that may throw or end the process (not yet: what it gives back is then an Outcome)")
    lent_decls = {p for p in cursor.get_children() if p.kind == CK.PARM_DECL and p.spelling in m.lent}
    for v in body.walk_preorder():        # a local that is another class's value: that class is used
        # (a local window of the class's own bytes, made and given back, is not this: Twice's `later`)
        if v.kind == CK.VAR_DECL and subarray_of(v.type) is not None and \
                any(x.kind == CK.DECL_REF_EXPR and x.referenced in lent_decls for x in v.walk_preorder()):
            refuse(v, "a window lent for writing, or a part of one, kept in a local: it is lent for one call, as a parameter; "
                      "a part is handed on where it is made (`f( w.sub( j, n ) )`)")
        if v.kind == CK.VAR_DECL and v.type.get_canonical().kind == TK.RECORD and plain_type(v.type) != m.unread and not is_term(v.type) \
                and not std_held(v.type):
            u = used_class(v, v.type.get_canonical())
            not_checked(v, m.name, u.k.name)
            klass.uses[u.k.name] = u.k
            if any(x.throws for x in u.k.ctors):
                made = [x for x in v.get_children() if x.kind not in (CK.TYPE_REF, CK.TEMPLATE_REF, CK.NAMESPACE_REF)]
                if len(made) == 1 and chosen(u, unparen(made[0]), v).throws:
                    m.throws = True     # what its constructor throws, the method throws: it is not caught (no try is read)
                    throws_called(v, m, chosen(u, unparen(made[0]), v))
    for v in body.walk_preorder():        # a call of a method that may throw: what it throws, this throws (no try is read)
        ref = v.referenced if v.kind == CK.CALL_EXPR else None
        if ref is not None and ref.kind == CK.CXX_METHOD:
            owner = ref.semantic_parent.spelling
            o = OPTIONS["outside"].get(ref.spelling)
            if o is not None and o["of"] is not None and owner != klass.name:
                head = next(iter(v.get_children()), None)
                base = [unparen(x) for x in head.get_children()] if head is not None and head.kind == CK.MEMBER_REF_EXPR else []
                if len(base) != 1 or base[0].kind != CK.MEMBER_REF_EXPR or base[0].spelling != o["of"]:
                    refuse(v, "'%s' is called of what is not the field its contract names (%s)" % (ref.spelling, o["of"]))
                m.throws = m.throws or o["throws"]      # a method outside, by its contract: its class is not read
                continue
            if ref.semantic_parent.spelling in CLOSED or any(ref.semantic_parent.spelling in [x.name for x in z.subs] for z in CLOSED.values()):
                continue        # a method of a closed set: noexcept, every one (read_closed)
            # the method called, as C++ binds the call: of this class, a class it takes or makes, or a part's
            called = method_of(klass.methods + [x for u in klass.uses.values() for x in u.methods], ref)
            if called is None and owner != klass.name and owner not in klass.uses:
                of = part_class(v)
                called = method_of(of.methods, ref) if of is not None else None
            if called is not None and called.throws:
                m.throws = True
                throws_called(v, m, called)
        elif ref is not None and ref.kind == CK.FUNCTION_DECL and used_function(ref) is not None:
            if used_function(ref).methods[0].throws:
                m.throws = True     # what a function of the set throws, this throws
                throws_called(v, m, used_function(ref).methods[0])
    if (m.throws or m.ends) and klass.generic:
        refuse(cursor, "a throw, or an end of the process, in a class template")
    if m.lent and (m.throws or m.ends):
        refuse(cursor, "a method lent something for writing (a `T&`, a written window) that may throw or end "
                       "the process (not yet: what it gives back then)")
    return m, MethodText(cursor, body, pre)


def gives_bytes(cursor, k):
    """The field, for a const method whose body is `return FIELD;` of one of the class's arrays of
    bytes, as a pointer to const bytes: where they begin. Else None."""
    rt = cursor.result_type.get_canonical()
    if rt.kind != TK.POINTER or not cursor.is_const_method():
        return None
    to = rt.get_pointee()
    if to.kind not in (TK.UCHAR, TK.CHAR_S, TK.CHAR_U) or not to.is_const_qualified():
        return None
    body = [x for x in cursor.get_children() if x.kind == CK.COMPOUND_STMT]
    only = list(body[0].get_children()) if len(body) == 1 else []
    if len(only) != 1 or only[0].kind != CK.RETURN_STMT or any(x.kind == CK.PARM_DECL for x in cursor.get_children()):
        return None
    value = list(only[0].get_children())
    f = value[0] if len(value) == 1 else None
    # through the array's decay to where it begins, and claims_reader's steps alone (docs/QUEUE.md item 71;
    # the owner, 2026-12-17: no general pointer cast): until then any cast from a pointer to a pointer was
    # stepped, `reinterpret_cast<const unsigned char*>( chars )` read as the bytes of a field of another type
    decayed = []
    while f is not None and only_child(f) is not None and (decays(f) or step(f, []) is not None):
        decayed += [f] if decays(f) else []
        f = only_child(f)
    if f is None or f.kind != CK.MEMBER_REF_EXPR or f.referenced is None or f.referenced.kind != CK.FIELD_DECL:
        return None
    t = f.referenced.type.get_canonical()
    if t.kind != TK.CONSTANTARRAY or t.element_type.get_canonical().kind not in (TK.UCHAR, TK.CHAR_S, TK.CHAR_U, TK.SCHAR):
        return None
    # (what it is read as, the field's bytes from where they begin: the body, the return, the field, its decay)
    no_drop(body[0], [], "the body of %s" % cursor.spelling, also=[body[0], only[0], f] + decayed)
    return f.spelling


def invariant_of(cursor):
    """What `bool invariant() const` says is always true of the class: its conditions in order, each
    ("cond", the condition) or ("sorted", the field, the count, the order, the loop): any number of
    `if ( !( condition ) ) return false;` and loops over neighbours, `for ( T i = 1; i < count; i++ )
    if ( !( field[i - 1] < field[i] ) ) return false;` (or `<=`), and last `return condition;`."""
    body = [c for c in cursor.get_children() if c.kind == CK.COMPOUND_STMT]
    if (not cursor.is_const_method() or cursor.result_type.get_canonical().kind != TK.BOOL
            or any(c.kind == CK.PARM_DECL for c in cursor.get_children()) or len(body) != 1):
        refuse(cursor, "the invariant is `bool invariant() const`, with a body and no parameters")
    term_uses(body[0], cursor.semantic_parent)
    shape = ("the invariant is one `return` of a condition on the fields, after any number of "
             "`if ( !( condition ) ) return false;` and of loops over neighbours, "
             "`for ( T i = 1; i < count; i++ ) if ( !( a[i - 1] < a[i] ) ) return false;`")
    stmts = list(body[0].get_children())
    if not stmts or stmts[-1].kind != CK.RETURN_STMT:
        refuse(cursor, shape)
    items = []
    for s in stmts[:-1]:
        if s.kind == CK.IF_STMT and bare_words(s)[-2:] == ["return", "false"]:
            parts = statement.in_order(s, refuse, "condition", "then", "else")
            test = unparen(parts[0]) if parts[2] is None else None
            if test is not None and test.kind == CK.UNARY_OPERATOR and first_token(test) == "!":
                # (the statement, and what it is read through: the if, its `!`, and `return false;` exactly)
                items.append(("cond", list(test.get_children())[0], s, [s, test] + returns_false(parts[1])))
                continue
        if s.kind == CK.FOR_STMT:
            items.append(every_of(s) or neighbours(s, shape))
            continue
        refuse(s, shape)
    items.append(("cond", list(stmts[-1].get_children())[0], stmts[-1], [stmts[-1]]))
    return items


def returns_false(s):
    """`return false;`, alone or alone in braces: its cursors; else none (what else is there is not read)."""
    ch = list(s.get_children())
    if s.kind == CK.COMPOUND_STMT and len(ch) == 1:
        return [s] + returns_false(ch[0]) if returns_false(ch[0]) else []
    if s.kind == CK.RETURN_STMT and len(ch) == 1 and unparen(ch[0]).kind == CK.CXX_BOOL_LITERAL_EXPR \
            and first_token(unparen(ch[0])) == "false":
        return [s, ch[0], unparen(ch[0])]
    return []


def every_parts(loop):
    """What a loop over every element of text in the invariant (every_of) is read through, but its
    condition: `T i = 0` (its literal and type checked), `i < f.size()`, `i++` (by its words), the `if`,
    its `!` and `return false;`. The condition is read by cond."""
    parts = statement.in_order(loop, refuse, "init", "condition", "step", "body")
    body = parts[3]
    out = [loop] + list(parts[0].walk_preorder()) + list(parts[1].walk_preorder()) + list(parts[2].walk_preorder())
    if body.kind == CK.COMPOUND_STMT and len(list(body.get_children())) == 1:
        out.append(body)
        body = list(body.get_children())[0]
    ifs = statement.in_order(body, refuse, "condition", "then")
    return out + [body, unparen(ifs[0])] + returns_false(ifs[1])


def bare_words(s):
    """A statement's words without its last `;` (Clang's extent of a statement may hold it or not)."""
    w = words(s)
    return w[:-1] if w[-1:] == [";"] else w


def every_of(loop):
    """("every", the field, the loop's variable's declaration, the condition, the loop), of a loop over every element of
    a text field in the invariant (since 2026-12-14), `for ( T i = 0; i < f.size(); i++ ) if ( !( c ) )
    return false;`, read by its cursors; or None, where it does not begin `T i = 0`."""
    parts = statement.in_order(loop, refuse, "init", "condition", "step", "body")
    if any(x is None for x in parts) or parts[0].kind != CK.DECL_STMT:
        return None
    var = [x for x in parts[0].get_children() if x.kind == CK.VAR_DECL]
    first = [x for x in var[0].get_children() if x.kind != CK.TYPE_REF] if len(var) == 1 else []
    if len(first) != 1 or plain_literal(first[0]) != 0:
        return None
    v = var[0].spelling
    shape = ("a loop over every element of text in the invariant is `for ( T %s = 0; %s < f.size(); %s++ ) "
             "if ( !( condition ) ) return false;`" % (v, v, v))
    test, inc, body = unparen(parts[1]), parts[2], parts[3]
    if body.kind == CK.COMPOUND_STMT and len(list(body.get_children())) == 1:
        body = list(body.get_children())[0]
    sides = list(test.get_children()) if test.kind == CK.BINARY_OPERATOR else []
    size = unparen(sides[1]) if len(sides) == 2 else None
    callee = list(size.get_children()) if size is not None and size.kind == CK.CALL_EXPR and size.spelling == "size" else []
    held = list(callee[0].get_children()) if len(callee) == 1 and callee[0].kind == CK.MEMBER_REF_EXPR else []
    field = unparen(held[0]) if len(held) == 1 else None
    if (len(sides) != 2 or tokens_after(test, sides[0]) != "<" or unparen(sides[0]).kind != CK.DECL_REF_EXPR
            or unparen(sides[0]).referenced != var[0] or field is None or field.kind != CK.MEMBER_REF_EXPR
            or not all(x.kind == CK.CXX_THIS_EXPR for x in field.get_children())     # (this object's field, not another's)
            or words(inc) not in ([v, "++"], ["++", v]) or body.kind != CK.IF_STMT
            or bare_words(body)[-2:] != ["return", "false"]):
        refuse(loop, shape)
    tv = int_of(var[0].type, var[0])
    if tv.signed or tv.width != 64:
        refuse(loop, "a loop over every element of text whose variable is not an unsigned number of 64 bits")
    ifs = statement.in_order(body, refuse, "condition", "then", "else")
    neg = unparen(ifs[0]) if ifs[2] is None else None
    if neg is None or neg.kind != CK.UNARY_OPERATOR or first_token(neg) != "!":
        refuse(loop, shape)
    return ("every", field.spelling, var[0], list(neg.get_children())[0], loop)


def neighbours(loop, shape):
    """("sorted", field, count, order, loop), of a loop over neighbours in the invariant, read by its
    words, which must be exactly the shape's: any other loop in an invariant is refused."""
    parts = statement.in_order(loop, refuse, "init", "condition", "step", "body")
    var = [x for x in parts[0].get_children() if x.kind == CK.VAR_DECL] if parts[0] is not None and parts[0].kind == CK.DECL_STMT else []
    if any(x is None for x in parts) or len(var) != 1:
        refuse(loop, shape)
    v = var[0].spelling
    w = bare_words(loop)
    at = next((i for i in range(len(w) - 3) if w[i:i + 4] == [v, "=", "1", ";"]), None)
    if w[:2] != ["for", "("] or at is None:
        refuse(loop, shape)
    rest = w[at:]
    if len(rest) < 11:
        refuse(loop, shape)
    count = rest[6]
    head = [v, "=", "1", ";", v, "<", count, ";", v, "++", ")"]
    body = rest[11:]
    if body[:1] == ["{"] and body[-1:] == ["}"]:
        body = body[1:-1]
    if rest[:11] != head or len(body) < 6:
        refuse(loop, shape)
    a = body[4]
    op = body[10] if len(body) > 10 else None
    if body[-1:] == [";"]:
        body = body[:-1]
    want = ["if", "(", "!", "(", a, "[", v, "-", "1", "]", op, a, "[", v, "]", ")", ")", "return", "false"]
    if body != want or op not in ("<", "<="):
        refuse(loop, shape + "; this loop is not one")
    counted = unparen(list(parts[1].get_children())[1])
    tv, tc = int_of(var[0].type, var[0]), int_of(counted.type, counted)
    if (tv.width, tv.signed) != (tc.width, tc.signed):
        refuse(loop, "a loop over neighbours whose counter is not of the count's type")
    return ("sorted", a, count, op, loop)


ABI_FOUND = []      # what abi_entry found, refused once the class is read whole (abi_entry)


def read(cursor):
    """A class, or a function read as a class, as the command reads it: whole, and then what the
    comparison needs of a class template."""
    del ABI_FOUND[:]
    CLOSED.clear()
    no_volatile(cursor)
    no_assert(cursor)
    if cursor.kind == CK.FUNCTION_DECL:
        k = read_function(cursor)
    else:
        k = read_class_for_read(cursor)
    if ABI_FOUND:
        refuse(*ABI_FOUND[0])
    k.sets = list(CLOSED.values())
    if k.sets and k.generic:
        refuse(cursor, "a closed set in a class template (not yet)")
    import treefile
    for x in treefile.objects(k):
        if isinstance(x, cxx.Klass):
            bind_names(x)
    return k


def bound_to(node, decls):
    """node, its decls (cxx.Node.decls) with these too: {attribute: where its name is declared}."""
    node.decls = dict(node.decls, **decls)
    return node


def nodes_in(x):
    """The nodes x holds, x among them: through lists and tuples, not into what a node names (a method
    called, a class, a type)."""
    if isinstance(x, cxx.Node):
        yield x
        for f in cxx.fields(x):
            yield from nodes_in(getattr(x, f.name))
    elif isinstance(x, (list, tuple)):
        for y in x:
            yield from nodes_in(y)


def bind_names(k):
    """Node.decls of each name of a field of k, or of a parameter of the method it is in, that a node of
    k's own holds as a string (cxx.FIELD_NAMED, PARAM_NAMED; a span of a value given back, Gives; a
    place a function outside is handed, OutCall): each is one declaration's there, so it is bound by
    its name. A name not found is the reader's fault."""
    def bind(node, key, name, table, what):
        if name is None:
            return
        if name not in table:
            raise AssertionError("bind_names: %s %r of %s is not one of its %s" % (key, name, k.name, what))
        node.decls = dict(node.decls, **{key: table[name]})
    fields_ = {f.name: f.decl for f in k.fields}
    for m in [None] + list(k.methods) + list(k.ctors) + list(k.factories):
        params = getattr(m, "param_decls", {}) if m is not None else {}
        roots = [k.inv] if m is None else [m.body, m.pre, m.inits]
        for x in nodes_in(roots):
            for a in cxx.FIELD_NAMED.get(type(x), ()):
                bind(x, a, getattr(x, a), fields_, "fields")
            for a in cxx.PARAM_NAMED.get(type(x), ()):
                bind(x, a, getattr(x, a), params, "parameters")
            if isinstance(x, cxx.Gives):
                for i, (f, v, _, _) in enumerate(x.spans):
                    bind(x, "spans.%d.0" % i, f, fields_, "fields")
                    bind(x, "spans.%d.1" % i, v, params, "parameters")
            if isinstance(x, OutCall):
                for i, (_, kind, place) in enumerate(x.args):
                    if kind in ("read", "write"):
                        bind(x, "args.%d.2.0" % i, place[0], fields_, "fields")
                        bind(x, "args.%d.2.1" % i, place[1], params, "parameters")


def no_volatile(cursor):
    """`volatile` refused wherever it is read. Its settled meaning (docs/STRONG_DOMAINS.md, "Threads: as if
    single-threaded", 2026-11-22): each read of a volatile is an input, any value of its type, and a
    write is not dropped. The model reads one as a plain variable (`x - x` is 0, two reads are one),
    which is false of it, so it is refused until that meaning is modelled (queue item 53). By its word
    and by its type, so a typedef that hides it is refused too. Strong::wipe, whose stores are
    volatile, is read by its declaration as the wipe (reader.wipe), never by its body."""
    for t in cursor.get_tokens():
        if t.spelling == "volatile":
            refuse(t.cursor, "`volatile`: a read of one is an input, any value of its type, which the model "
                             "does not say yet (a thread-safe method, docs/STRONG_DOMAINS.md; queue item 53)")
    for c in cursor.walk_preorder():
        try:
            spelled = c.type.get_canonical().spelling
        except Exception:
            continue
        if re.search(r"\bvolatile\b", spelled):
            refuse(c, "a volatile type (%s): a read of one is an input, any value of its type, which the model "
                      "does not say yet (a thread-safe method, docs/STRONG_DOMAINS.md; queue item 53)" % spelled)


def read_class_for_read(cursor):
    k, texts = read_whole(cursor)
    if k.generic:       # what the comparison with the C++ knows how to drive
        for m, text in zip(k.methods, texts):
            if m.public and any(not isinstance(t, (GenT, Int)) for _, t in m.params):
                refuse(text.cursor, "a class template's method that takes a view or another class")
        if len(k.generic[1]) != 2:
            refuse(cursor, "a class template of other than two values (the comparison knows two: the bounds)")
    return k


def read_class(cursor):
    return read_whole(cursor)[0]


def ctor_copy(c):
    """Whether a constructor is the copy or move constructor."""
    ps = [x for x in c.get_children() if x.kind == CK.PARM_DECL]
    return len(ps) == 1 and ps[0].type.get_canonical().kind in (TK.LVALUEREFERENCE, TK.RVALUEREFERENCE)


def read_whole(cursor, closed=None):
    """A class: its declarations, then its bodies, in the order the generator always read them.
    (the class, the text of each of its methods). `closed`: a subclass of a closed set, (its base's
    cursor, the Closed, the cursors of the base's methods)."""
    k = cxx.Klass(cursor.spelling, qual_of(cursor), place=where(cursor))
    k.decl = declared_at(cursor)
    k.closed = closed
    if cursor.kind == CK.CLASS_TEMPLATE:
        types = [c for c in cursor.get_children() if c.kind == CK.TEMPLATE_TYPE_PARAMETER]
        values = [c for c in cursor.get_children() if c.kind == CK.TEMPLATE_NON_TYPE_PARAMETER]
        if len(types) != 1 or any(v.type.spelling != types[0].spelling for v in values):
            refuse(cursor, "a class template that is not of one type and values of that type: "
                           "`template <typename T, T A, T B>`")
        k.generic = (types[0].spelling, [v.spelling for v in values])
    texts = []
    ctor = inv = dtor = None
    ctors = []          # each constructor's cursor (where it is defined) and its pre( conditions ), as k.ctors
    factories = []      # `static C checked( ... )`: each (Method, the cursor of its body's tests), as k.factories
    only = OPTIONS["only"]
    vocabulary = bool(OPTIONS.get("vocabulary"))
    if vocabulary:
        # A vocabulary (REQ19/DOM-5, point 5; from/V: `FILE vocabulary NAME`): a set of laws with no code. Its
        # class declares its words, each a public method with no body anywhere, and nothing else: no field, no
        # constructor, no invariant (what a state of it keeps is each fitting class's own). It is read as a
        # class read for its methods only is, every one of them.
        if cursor.kind == CK.CLASS_TEMPLATE:
            refuse(cursor, "a vocabulary that is a class template (not yet)")
        # And one constructor, private, of nothing, declared and never written: so no code anywhere can make a value
        # of it, however its words are defined elsewhere (it has no member with a body, no static and no friend to call
        # one from). A vocabulary is never a real object: what is proved over it is of the classes shown to fit.
        makers = [c for c in cursor.get_children() if c.kind == CK.CONSTRUCTOR]
        if len(makers) != 1 or makers[0].access_specifier != ci.AccessSpecifier.PRIVATE or list(makers[0].get_arguments()) \
                or makers[0].get_definition() is not None or "=" in [t.spelling for t in makers[0].get_tokens()]:
            refuse(makers[0] if makers else cursor,
                   "a vocabulary that could be made: it declares one constructor, private, of nothing, with no body "
                   "(`private: %s();`), so that no code can make a value of it: it is a set of laws, never a real object" % cursor.spelling)
        for c in cursor.get_children():
            if c.kind == CK.CXX_ACCESS_SPEC_DECL or c == makers[0]:
                continue
            if c.kind != CK.CXX_METHOD or c.access_specifier != ci.AccessSpecifier.PUBLIC or c.get_definition() is not None \
                    or c.is_static_method() or c.is_virtual_method() or c.spelling == "invariant" or c.spelling.startswith("operator"):
                refuse(c, "in a vocabulary, other than a public method declared with no body: a vocabulary is a set of "
                          "laws with no code (its words, and what its claims file says of them)")
        only = {c.spelling for c in cursor.get_children() if c.kind == CK.CXX_METHOD}
        k.vocabulary = True
    fields = []
    for c in cursor.get_children():
        kind = c.kind
        if only is not None:
            # Read for some methods only: what is owed of them holds from any state (the class says no
            # invariant), so the rest of the class is passed over. A constructor is kept only for the
            # lengths it gives its buffers; a field none of the read methods names is left out.
            if kind == CK.CXX_METHOD and c.spelling == "invariant":
                refuse(c, "`only` of a class that says an invariant: every method is owed to keep it")
            if kind == CK.CXX_METHOD and not named_in(c, only):
                continue
            if kind == CK.CONSTRUCTOR and cursor.spelling in only:
                pass        # the class's own name: its constructors are read too, as they would be whole
            elif kind in (CK.CONSTRUCTOR, CK.DESTRUCTOR, CK.CONVERSION_FUNCTION, CK.FUNCTION_TEMPLATE):
                if kind == CK.CONSTRUCTOR and c.get_definition() is not None and not ctor_copy(c):
                    ctor = c.get_definition()
                continue
            if kind == CK.FIELD_DECL:
                fields.append(c)
                continue
            if kind == CK.VAR_DECL and c.type.is_const_qualified():
                value = [x for x in c.get_children() if x.kind != CK.TYPE_REF]
                lit = plain_literal(value[0]) if len(value) == 1 else None
                try:
                    it = int_of(c.type, c)
                except Unsupported:
                    it = None       # (not a number the model knows: not one a method may read)
                if lit is not None and lit >= 0 and it is not None and (not it.signed or lit < (1 << (it.width - 1))):
                    k.constants[c.spelling] = lit % (1 << it.width)      # as C++ has it in its type (fresh review, 2026-12-16)
                    k.constant_usrs[c.get_usr()] = c.spelling
                continue
        if kind in (CK.CXX_ACCESS_SPEC_DECL, CK.TEMPLATE_TYPE_PARAMETER, CK.TEMPLATE_NON_TYPE_PARAMETER,
                    CK.TYPEDEF_DECL, CK.TYPE_ALIAS_DECL):
            continue        # (a name for a type, in the class: no state)
        if kind == CK.STATIC_ASSERT:
            continue        # the compiler's to check, and nothing here rests on it
        if kind == CK.CXX_FINAL_ATTR and closed:
            continue        # (a subclass of a closed set that nothing may derive from: as the set is read, nothing does)
        if kind == CK.CXX_BASE_SPECIFIER and closed and c.type.get_canonical().get_declaration().get_usr() == closed[0].get_usr():
            continue        # the closed set's base: what it says is read with it (read_closed)
        if kind == CK.CXX_BASE_SPECIFIER:
            refuse(c, "a base class (the spike reads one class alone; a closed set, `std::shared_ptr<const B>` of B's "
                      "subclasses, is read where a class holds one)")
        if kind == CK.FRIEND_DECL:
            refuse(c, "a friend: it could reach the state from outside the class")
        if kind == CK.FIELD_DECL:
            if c.access_specifier != ci.AccessSpecifier.PRIVATE:
                refuse(c, "the field '%s' is not private: anything could change it, and no "
                          "invariant of the class would hold of the program" % c.spelling)
            if c.is_mutable_field():
                refuse(c, "a mutable field: a const method could change the state")
            k.fields.append(read_field(c, k))
            k.fields[-1].decl = declared_at(c)
        elif kind == CK.CONSTRUCTOR:
            if ctor_copy(c):
                # C++'s own (it copies each field), or none: `= default` or `= delete` as the declaration's own
                # end, as Clang says it; not a `default` or `delete` among its tokens (the Fable review of 2cf947c,
                # finding 10: a body's `switch`'s `default:` passed a copy constructor of its own unread)
                if c.is_default_method() or c.is_deleted_method():
                    continue
                refuse(c, "a copy or move constructor written out (not read)")
            # Its parameters as a method's are: numbers, and views (a pointer to const bytes and their number).
            m = cxx.Method("new", False, True, None, place=where(c))
            m.decl = declared_at(c)
            for x in c.get_children():
                if x.kind == CK.PARM_DECL and not x.spelling:
                    refuse(x, "a constructor's parameter that has no name")
                if x.kind == CK.PARM_DECL and is_term(x.type):
                    refuse(x, "a constructor that takes a Strong::Term (not yet: the comparison makes the object from numbers)")
                if x.kind == CK.PARM_DECL and x.type.get_canonical().kind == TK.RECORD and not is_caller(x.type) \
                        and subarray_of(x.type) is None:        # a window is a view, as a pointer and its number are
                    refuse(x, "a constructor's parameter that is a value of another class (not yet)")
            read_params(c, k, m)
            if post_of(c):
                refuse(c, "a post on a constructor: nothing is lent to one for writing")
            d = c.get_definition() or c       # (defined outside the class, after it in the text read: `defined FILE`)
            term_uses(d, cursor)
            m.usr = c.get_usr()
            m.throws = any(v.kind == CK.CXX_THROW_EXPR for v in d.walk_preorder())
            pre, m.tested = pre_of(d, ([x for x in d.get_children() if x.kind == CK.COMPOUND_STMT] or [None])[0], k.name)
            if not pre and c.access_specifier == ci.AccessSpecifier.PUBLIC:
                abi_entry(d)
            m.throws_said = throws_said(d)
            throws_held(d, m, d)
            k.ctors.append(m)
            ctors.append((d, pre))
            ctor = ctor or d
        elif kind == CK.DESTRUCTOR:
            body = [x for x in c.get_children() if x.kind == CK.COMPOUND_STMT]
            if not body:
                refuse(c, "a destructor that does something")
            if list(body[0].get_children()):
                # It wipes (docs/QUEUE.md item 60): read as a method, `destructor`, owed only that it commits
                # no memory error (the object ends: no invariant after), and that a claim may ask of.
                wipes_only(c, cursor)
                if any(x.name == "destructor" for x in k.methods):
                    refuse(c, "a method named `destructor`, and a destructor that does something")
                dtor = c          # read after every method, as the last: it may call any of them
        elif kind == CK.CXX_METHOD and c.is_static_method() and c.spelling == "checked":
            factories.append(read_factory(c, k, cursor))
        elif kind == CK.CXX_METHOD and closed:
            if not c.is_virtual_method() or not c.is_const_method() or c.spelling not in [x.name for x in closed[1].methods]:
                refuse(c, "a method of a subclass of a closed set that is not one of its base's, `const` (not yet)")
            m, text = read_method(c, k)
            k.methods.append(m)
            texts.append(text)
        elif kind == CK.CXX_METHOD:
            if c.is_virtual_method() or c.is_static_method():
                refuse(c, "a virtual or static method (the spike reads plain methods; a closed set's are read through "
                          "`std::shared_ptr<const B>`)")
            if c.spelling == "operator==" and c.is_default_method() and c.is_const_method() \
                    and [x.type.get_canonical().spelling.replace("const ", "").rstrip(" &") for x in c.get_arguments()] \
                    == [cursor.type.get_canonical().spelling]:
                continue        # the class compared whole (docs/QUEUE.md item 56, G5): every field, the model's `=`; owed nothing
            if c.spelling.startswith("operator"):
                refuse(c, "an operator")
            if gives_bytes(c, k) is not None:
                if c.access_specifier == ci.AccessSpecifier.PUBLIC:
                    abi_entry(c)
                if c.spelling in k.gives or c.spelling in [m.name for m in k.methods]:
                    refuse(c, "two methods named '%s' read (an overload): the model names each by its name alone, so it "
                              "would not say which C++ calls" % c.spelling)
                k.gives[c.spelling] = gives_bytes(c, k)      # owed nothing: it reads and writes nothing
                k.gives_usr = getattr(k, "gives_usr", set()) | {c.get_usr()}     # (a call is matched to it by this: object_bytes)
            elif c.spelling == "invariant":
                inv = invariant_of(c)
                k.inv_words = words([x for x in c.get_children() if x.kind == CK.COMPOUND_STMT][0])
            else:
                m, text = read_method(c, k)
                k.methods.append(m)
                texts.append(text)
        elif kind == CK.VAR_DECL:
            if not c.type.is_const_qualified():
                refuse(c, "a static member that is not const: it is state outside the object")
            it = int_of(c.type, c)
            value = [x for x in c.get_children() if x.kind != CK.TYPE_REF]
            lit = plain_literal(value[0]) if len(value) == 1 else None
            if lit is None or it.signed:
                refuse(c, "a constant that is not an unsigned number given by a literal")
            k.constants[c.spelling] = lit % (1 << it.width)
            k.constant_usrs[c.get_usr()] = c.spelling
        else:
            refuse(c, "%s in a model class" % kind.name.lower().replace("_", " "))
    names = [m.name for m in k.methods]
    twice = sorted({n for n in names if names.count(n) > 1} | (set(names) & set(k.gives)))
    if twice:
        refuse(cursor, "two methods named '%s' read (an overload): the model names each by its name alone, so it "
                       "would not say which C++ calls" % twice[0])
    if only is not None:
        missing = {o for o in only if o.split(":")[0] not in {m.name for m in k.methods} | set(k.gives)} - ({cursor.spelling} if k.ctors else set())
        if missing:
            refuse(cursor, "`only` names what is not a method of the class with a body: %s" % ", ".join(sorted(missing)))
        bodies = [t.body for t in texts if t.body is not None] + [d for d, _ in ctors]
        used = {x.spelling for b in bodies for x in b.walk_preorder()
                if x.kind == CK.MEMBER_REF_EXPR and x.referenced is not None and x.referenced.kind == CK.FIELD_DECL
                and x.referenced.semantic_parent == cursor} | set(k.gives.values())
        for c in fields:
            if c.spelling in used and (c.type.get_canonical().kind == TK.POINTER
                                       or c.spelling in {o["of"] for o in OPTIONS["outside"].values()}):
                k.handles.add(c.spelling)       # held for a function outside, or what its methods are of: not state the model reads
                continue
            if c.spelling in used:
                if c.access_specifier != ci.AccessSpecifier.PRIVATE:
                    refuse(c, "the field '%s' is not private" % c.spelling)
                k.fields.append(read_field(c, k))
                k.fields[-1].decl = declared_at(c)
        k.only = True
    elif closed:
        for x, text in zip(closed[1].methods, closed[2]):      # what it does not override, its base's
            if x.name in [m.name for m in k.methods]:
                continue
            if x.pure:
                refuse(cursor, "a subclass of a closed set that does not say '%s'" % x.name)
            m, t = read_method(text, k)
            k.methods.append(m)
            texts.append(t)
        if not k.ctors and k.fields:
            refuse(cursor, "no constructor: the state would begin as anything")
    elif not k.ctors:
        refuse(cursor, "no constructor: the state would begin as anything")
    if len(k.ctors) > 1 and k.generic:
        refuse(cursor, "a class template of more than one constructor (not yet)")
    if len(k.ctors) > 1:        # each is named by what it takes, as the model has it
        for m in k.ctors:
            m.name = "new_" + "_".join(n for n, _ in m.params) if m.params else "new"
        names = [m.name for m in k.ctors]
        if len(set(names)) != len(names):
            refuse(cursor, "two constructors whose parameters have the same names: name them apart")
    if inv is None and not OPTIONS["no_invariant"] and not vocabulary:
        refuse(cursor, "no `bool invariant() const`: what is owed is derived from it, so the class "
                       "must say it (one that claims nothing is `return true;`)")
    k.field = {f.name: f for f in k.fields}
    if dtor is not None:
        m, text = read_method(dtor, k)
        m.name, m.public, m.dtor = "destructor", False, True
        k.methods.append(m)
        texts.append(text)
    k.public = [m for m in k.methods if m.public]
    read_bodies(k, cursor, ctors, inv, texts, buffer_ctor=ctor)
    for m, (fn, tests) in factories:
        read_factory_body(k, cursor, m, tests, fn)
    return k, texts


def read_factory(c, k, kc):
    """`static C checked( P... ) THROWS( E )`: the way in for code that is not proved (REQUIREMENTS_v5
    SHAPE-4), when C's constructor expects something of its caller. Its body is tests, each
    `if ( condition ) { throw E(); }`, then `return C( p... );`, which makes one by the constructor
    from the parameters as they were given. Read as one more constructor, which may throw: what is
    owed of it is owed whatever it is given, for it expects nothing."""
    m = cxx.Method("checked", False, c.access_specifier == ci.AccessSpecifier.PUBLIC, None, place=where(c))
    m.decl = declared_at(c)
    if not m.public:
        refuse(c, "a `checked` that is not public: it is the way in for code that is not proved")
    if [t.spelling for t in c.get_tokens()][:3] != ["static", k.name, "checked"]:
        refuse(c, "a static `checked` that does not give back a value of its own class")
    read_params(c, k, m)
    if any(not isinstance(t, (Int, GenT)) for _, t in m.params):
        refuse(c, "a `checked` that takes other than numbers (not yet)")
    m.usr = c.get_usr()
    m.throws_said = throws_said(c)
    if not m.throws_said:
        refuse(c, "a `checked` that does not say what it throws: THROWS( E )")
    body = [x for x in c.get_children() if x.kind == CK.COMPOUND_STMT]
    if len(body) != 1:
        refuse(c, "a `checked` with no body here")
    stmts = list(body[0].get_children())
    if not stmts or stmts[-1].kind != CK.RETURN_STMT:
        refuse(c, "a `checked` that does not end by `return %s( ... );`" % k.name)
    words = [t.spelling for t in stmts[-1].get_tokens()]
    want = ["return", k.name, "("] + ",".join(n for n, _ in m.params).replace(",", " , ").split() + [")"]
    if words[:len(want)] != want or words[len(want):] not in ([], [";"]):
        refuse(stmts[-1], "a `checked` that does not end by `return %s( %s );`, its parameters as they were given"
               % (k.name, ", ".join(n for n, _ in m.params)))
    # (its last line read by its words alone, each of them: so every cursor under it, through the one walk)
    no_drop(stmts[-1], [], "the last line of %s" % m.name, also=list(stmts[-1].walk_preorder()))
    for x in stmts[:-1]:
        parts = statement.in_order(x, refuse, "condition", "then", "else") if x.kind == CK.IF_STMT else None
        if parts is None or parts[2] is not None or not any(v.kind == CK.CXX_THROW_EXPR for v in parts[1].walk_preorder()):
            refuse(x, "in a `checked`, what is not a test `if ( condition ) { throw E(); }`")
    m.throws = bool(stmts[:-1])
    throws_held(c, m, body[0])
    return m, (c, stmts[:-1])


def read_factory_body(k, kc, m, tests, fn):
    """The tests of a `checked`, read as a constructor's body is (they read its parameters, and no
    field); and the constructor its last line makes one by."""
    if len(k.ctors) != 1:
        refuse(kc, "a `checked` in a class of other than one constructor (not yet)")
    m.makes = k.ctors[0]
    if [t.lean() for _, t in m.makes.params] != [t.lean() for _, t in m.params] or m.makes.throws:
        refuse(kc, "a `checked` that does not take what the constructor takes, or a constructor that throws (not yet)")
    for v in (k.generic[1] if k.generic else []):
        named(v)
    for n, _ in m.params:
        named(n)
    body = BodyReader(k, kc, {}, in_ctor=True, method=m, fn=fn)
    m.body = cxx.Block([body.stmt(x) for x in tests])
    for x, read in zip(tests, m.body.stmts):
        no_drop(x, read, "the tests of %s" % m.name)
    m.words = [w for x in tests for w in words(x)]
    k.factories.append(m)


def read_function(cursor):
    """A function that is not a method, read as a class with no state and one method: what is owed
    of it is that it ends and commits no memory error, for every argument."""
    k = cxx.Klass(cursor.spelling, cursor.spelling, place=where(cursor))
    k.decl = declared_at(cursor)
    k.is_function = True
    if cursor.is_static_method() or cursor.kind != CK.FUNCTION_DECL:
        refuse(cursor, "not a function")
    m, text = read_method(cursor, k)
    m.const = m.public = True
    m.name = "call"            # the structure has the function's name: its one method is the call of it
    k.methods = k.public = [m]
    read_bodies(k, None, [], None, [text])
    return k


def read_bodies(k, kc, ctors, inv, texts, buffer_ctor=None):
    """The invariant, each constructor and each method's body, in that order; and with each, the
    names the model is written with, where it first writes them (see named)."""
    ready = {}                          # the methods read so far: what a call may name
    for f in k.fields:
        named(f.name)
    if not k.is_function and any(f.buffer for f in k.fields):
        if buffer_ctor is None:
            refuse(kc, "a buffer, and no constructor here to say how many bytes it is made of")
        if len(k.ctors) > 1:
            refuse(kc, "a buffer, in a class of more than one constructor (not yet)")
        buffer_lengths(k, buffer_ctor)
    if inv is not None:
        for item in inv:            # (the invariant, where it is defined)
            for x in item:
                if isinstance(x, ci.Cursor):
                    no_volatile(x)
        reader = BodyReader(k, kc, ready, plain=True)
        conds, fits = [], set()
        for item in inv:
            if item[0] == "every":
                _, fname, vd, cc, loop = item
                v = vd.spelling
                if fname not in k.field or not isinstance(k.field[fname].type, TextT):
                    refuse(loop, "a loop over every element of what is not a text field of this class")
                reader.every = (fname, vd)
                reader.bound[vd] = (v, "local")     # (read but as `f[v]`, refused below in its own words)
                c = reader.cond(cc)
                del reader.bound[vd]
                reader.every = None
                if any(isinstance(x, Name) and x.x == v for x in cxx.walk(c)):
                    refuse(loop, "the loop's variable '%s' read but as `%s[%s]`" % (v, fname, v))
                named(fname)
                conds.append(consumes(Every(fname, c, place=where(loop)), *every_parts(loop)))
                no_drop(loop, conds[-1], "the invariant")
                continue
            if item[0] == "cond":
                c = consumes(reader.cond(item[1]), *item[3])
                no_drop(item[2], c, "the invariant")
                conds.append(c)
                bound = bare(c)
                if isinstance(bound, Cmp) and bound.op == "<=" and isinstance(bare(bound.a), Name) \
                        and bare(bound.a).what == "field" and isinstance(bare(bound.b), Lit):
                    fits.add((bare(bound.a).x, bare(bound.b).value))
                continue
            _, a, count, op, loop = item
            fa, fc = k.field.get(a), k.field.get(count)
            if (fa is None or fa.count is None or not isinstance(fa.type, Int) or fa.type.signed
                    or fc is None or fc.count is not None or not isinstance(fc.type, Int) or fc.type.signed):
                refuse(loop, "a loop over neighbours of other than an array field of unsigned numbers, "
                             "counted by an unsigned field")
            if (count, fa.count) not in fits:
                refuse(loop, "a loop over neighbours with no `if ( !( %s <= %d ) ) return false;` before it: "
                             "it could read outside the array" % (count, fa.count))
            named(a)
            named(count)
            conds.append(consumes(Sorted(a, count, op, place=where(loop)), loop, whole=True))      # (read by its words, exactly: neighbours)
        bounded = {bare(c.a).field for c in conds if isinstance(c, Cmp) and c.op in ("<", "<=")
                   and isinstance(bare(c.a), TextSize) and isinstance(bare(c.b), Lit)}
        for f in k.fields:
            if isinstance(f.type, TextT) and f.name not in bounded:
                refuse(kc, "text with no bound: the invariant says, of its own, `if ( !( %s.size() <= N ) ) return false;`, "
                           "N a constant" % f.name)
        if len(conds) > 1 and isinstance(conds[-1], Truth) and conds[-1].value:
            conds.pop()             # `return true;` after the conditions says nothing more
        k.inv = conds[-1]
        for c in reversed(conds[:-1]):
            k.inv = Logic("&&", c, k.inv, place=c.place)
        if can_fail(k.inv, True, parts=True):
            refuse(inv[-1][1], "an invariant that could fail to have a value")
    elif any(isinstance(f.type, TextT) for f in k.fields):
        refuse(kc, "text with no bound: a class that keeps text says its bound in its invariant")
    for v in (k.generic[1] if k.generic else []):
        named(v)
    for m, (ctor, ctor_pre) in zip(k.ctors, ctors):
        read_ctor(k, kc, ready, m, ctor, ctor_pre)
    for m, text in zip(k.methods, texts):
        if text.body is None:       # a word of a vocabulary: no body to read
            ready[m.name] = m
            named(m.name)
            for n, _ in m.params:
                named(n)
            continue
        body = BodyReader(k, kc, ready, method=m, fn=text.cursor)
        m.body = body.stmt(text.body)
        no_drop(text.body, m.body, "the body of %s" % m.name)
        m.fuel = body.count > 0 or body.calls_fuel or m.rec       # (a call of itself is given one less)
        if m.rec and m.world:
            refuse(text.cursor, "a method that calls itself and a function outside the program (not yet: each call's world)")
        ready[m.name] = m
        if text.pre:
            if m.name + "_pre" in ready:
                refuse(text.cursor, "a method named as another's precondition is")
            for v in (k.generic[1] if k.generic else []):
                named(v)
            for n, _ in m.params:
                named(n)
            m.pre = [BodyReader(k, kc, ready, method=m, plain=True, fn=text.cursor).cond(c) for c in text.pre]
            for c, read in zip(text.pre, m.pre):
                no_drop(c, read, "the pre( ... ) of %s" % m.name)
            if any(can_fail(c, True) for c in m.pre):
                refuse(text.pre[0], "a pre( condition ) that could fail to have a value (it reads an array, or calls)")
        named(m.name)
        for v in (k.generic[1] if k.generic else []):
            named(v)
        for n, _ in m.params:
            named(n)


def read_ctor(k, kc, ready, m, ctor, ctor_pre):
    """A constructor's initializer list, its body, and what it expects of its caller."""
    body = BodyReader(k, kc, ready, in_ctor=True, method=m, fn=ctor)
    ctor_body = [c for c in ctor.get_children() if c.kind == CK.COMPOUND_STMT]
    if len(ctor_body) != 1:
        refuse(ctor, "a constructor with no body here")
    m.words = words(ctor_body[0])
    # The initializer list: FIELD( value ), or FIELD() for zeros. None may read a field (expr refuses
    # it in a constructor), so the order C++ runs them in does not matter.
    parts = [c for c in ctor.get_children() if c.kind not in (CK.COMPOUND_STMT, CK.PARM_DECL, CK.TYPE_REF, CK.NAMESPACE_REF)]
    checks, at = [], len(m.inits)       # (each initializer, checked once read: no_drop)
    while parts:
        c = parts.pop(0)
        if c.kind != CK.MEMBER_REF or c.spelling not in k.field:
            refuse(c, "an initializer that is not of a field of this class")
        f = k.field[c.spelling]
        init = parts.pop(0) if parts and parts[0].kind != CK.MEMBER_REF else None
        if f.buffer:
            m.inits.append(cxx.Init(named(f.name), None, place=where(c)))
            body.assigned.update((f.name, i) for i in range(f.count))
            continue
        zeros = init is None or (init.kind == CK.UNEXPOSED_EXPR and not list(init.get_children()))
        if init is not None:
            checks.append((init, f.name))
        if isinstance(f.type, ClosedT):     # `mode( std::make_shared<const S>() )`
            if zeros:
                refuse(c, "a value of a closed set made null: it is made by std::make_shared, and is never null")
            m.inits.append(cxx.Init(named(f.name), body.closed_value(init, f.type.name), place=where(c)))
            body.assigned.add(f.name)
            continue
        if isinstance(f.type, TextT):       # `tag()`: empty
            if not (zeros or (init.kind == CK.CALL_EXPR and not [x for x in init.get_children() if x.kind != CK.TYPE_REF])):
                refuse(c, "text made other than empty, `%s()`" % f.name)
            m.inits.append(consumes(cxx.Init(named(f.name), None, place=where(c)), init, whole=True))     # (empty)
            body.assigned.add(f.name)
            continue
        if isinstance(f.type, TermT):       # `key( Strong::key() )`: a term, made by term.h's functions
            if zeros:
                refuse(c, "a Strong::Term made by its own constructor: a term is made by term.h's functions alone")
            m.inits.append(cxx.Init(named(f.name), body.texpr(init), place=where(c)))
            body.assigned.add(f.name)
            continue
        if isinstance(f.type, ClassT):      # a part, made by its constructor: what that expects is owed here
            made = unparen(init) if init is not None else None
            given = [x for x in made.get_children() if x.kind != CK.TYPE_REF] if made is not None and made.kind == CK.CALL_EXPR else None
            by = chosen(f.type, made, c)
            if any(isinstance(t, BytesT) for _, t in by.params):
                refuse(c, "a part made by a constructor that takes a view (not yet)")
            if given is None or len(given) != len(by.params):
                refuse(c, "a part that is not made by its constructor, `%s( ... )`, with every argument" % f.name)
            if by.throws:
                m.throws = True        # what a part's constructor throws, this one throws
            args = []
            for a, (_, t) in zip(given, f.type.params(by)):
                if int_of(a.type, a).width != t.width:
                    refuse(a, "an argument that is not the parameter's own type")
                args.append(body.expr(a))
            m.inits.append(cxx.Init(named(f.name), consumes(Made(f.type, args, ctor=by, place=where(init)), made), place=where(c)))
            body.assigned.add(f.name)
            continue
        if f.count is not None:
            if not zeros:
                refuse(c, "an array initialised by anything but `()`, which is zeros")
            m.inits.append(consumes(cxx.Init(named(f.name), None, place=where(c)), init, whole=True))     # (`()`: zeros, nothing in it)
            body.assigned.update((f.name, i) for i in range(f.count))
        else:
            if not zeros and not isinstance(f.type, GenT) and not (f.type.is_bool and k.generic) and int_of(init.type, init).width != f.type.width:
                refuse(init, "an initializer that is not the field's own type")
            given = None if zeros else Value(body.cond(init), place=where(init)) if f.type.is_bool and k.generic else body.expr(init)
            if given is not None and k.generic and dependent_paren(init):
                consumes(given, init)       # `value( raw )` in a class template: Clang leaves the parenthesis unresolved
            m.inits.append(consumes(cxx.Init(named(f.name), given, place=where(c)), *([init] if zeros else [])))
            body.assigned.add(f.name)
    for init, name in checks:
        no_drop(init, m.inits[at:], "the initializer of %s" % name)
    m.body = body.stmt(ctor_body[0])
    no_drop(ctor_body[0], m.body, "the body of the constructor")
    for f in k.fields:
        missing = ([f.name] if f.count is None and f.name not in body.assigned else
                   ["%s[%d]" % (f.name, i) for i in range(f.count or 0) if (f.name, i) not in body.assigned])
        if missing:
            refuse(ctor, "the constructor does not assign %s: it would begin as anything" % ", ".join(missing))
    for n, _ in m.params:
        named(n)
    if ctor_pre:
        m.pre = [BodyReader(k, kc, ready, in_ctor=True, method=m, fn=ctor).cond(c) for c in ctor_pre]
        for c, read in zip(ctor_pre, m.pre):
            no_drop(c, read, "the constructor's pre( ... )")
        if any(can_fail(c, False) for c in m.pre):
            refuse(ctor_pre[0], "a pre( condition ) that could fail to have a value (it reads an array, or calls)")


def chosen(u, call, at):
    """The constructor of `u` (a ClassT) that a call making a value of it calls, as Clang says."""
    if len(u.k.ctors) == 1:     # (of a class template, Clang names the constructor of the type it is made at)
        return u.k.ctors[0]
    ref = call.referenced if call is not None else None
    for m in u.k.ctors:
        if ref is not None and ref.get_usr() == m.usr:
            return m
    refuse(at, "a value of %s made by a constructor that is not read" % u.k.name)
