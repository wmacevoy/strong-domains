"""What reads a class out of another program: its own text, the names it is written with, and
the C++26 `pre( condition )` made readable.
"""

import os
import re

import clang.cindex as ci
from clang.cindex import CursorKind as CK

import accepted
from clang_edge import Unsupported, compiler_chosen, directive_marks, in_system, real, system_roots
import claims_reader
from cxxtypes import OPTIONS
from reader import named_as, named_in, no_constant, outer_constant, refuse, spaces_of


PRE_FLAGS = ["-Dpre(x)=", "-Dpost(x)=", "-Dprooc_pre=__builtin_assume"]
COMMAND_LINE = ("pre", "post", "prooc_pre")      # the macros PRE_FLAGS defines

# What stands before a class read from another program. The standard headers a class in the subset
# can need; and the two names a way in for code that is not proved is written with:
#   STRONG_CHECK( condition, from );   as the first statements of a `_checked` constructor or method:
#       the condition is tested when the program runs, and the process ends, saying who called,
#       if it is not so. Here it is read as what the rest of the body may rest on.
#   Strong::caller                     who called: a last parameter, with a default. Not modelled.
PRELUDE = ["#include <cstddef>", "#include <cstdint>", "#include <cstring>", "",
           "namespace Strong { struct caller { caller() {} }; }",
           # Strong::subarray<Iterator, Of>( a, n ): the n elements from a, read by at() and size(). Not modelled
           # as a class: it is the byte view (Prooc.Bytes), and this is the text the comparison runs.
           # That the elements are there, and stay, is whoever makes one to keep. Of says what they are,
           # to the compiler only: every window is the one byte view, whatever its Of.
           "#include <iterator>",
           "#ifdef PROOC_CHECKED", "#include <cstdlib>", "#define PROOC_INSIDE( c ) if ( !( c ) ) std::abort()",
           "#else", "#define PROOC_INSIDE( c )", "#endif",
           "namespace Strong { template <typename Iterator, typename Of = void> class subarray { Iterator first; uint64_t count; public: "
           "subarray( Iterator a, uint64_t n ) : first( a ), count( n ) {} uint64_t size() const { return count; } "
           # data(): where they begin, for the comparison's stand-in of a function outside handed a window it writes
           "Iterator data() const { return first; } "
           "typename std::iterator_traits<Iterator>::value_type at( uint64_t i ) const { PROOC_INSIDE( i < count ); return *( first + i ); } "
           # copy( to, i, n ): n of them from the i-th, as memcpy; read as memcpy from the view (reader.window_copy)
           "void copy( void* to, uint64_t i, uint64_t n ) const { PROOC_INSIDE( i <= count && n <= count - i ); "
           "std::memcpy( to, &*( first + i ), n * sizeof( typename std::iterator_traits<Iterator>::value_type ) ); } "
           # sub( i, n ): n of them from the i-th, a window of their own; read as a view handed on (reader.window_arg)
           "subarray sub( uint64_t i, uint64_t n ) const { PROOC_INSIDE( i <= count && n <= count - i ); "
           "return subarray( first + i, n ); } "
           # set( i, x ) and put( i, from ): a window lent for writing, written; read as Prooc.Bytes.write and put (reader.window_write)
           "void set( uint64_t i, typename std::iterator_traits<Iterator>::value_type x ) const { PROOC_INSIDE( i < count ); *( first + i ) = x; } "
           "template <typename F, typename O> void put( uint64_t i, const subarray<F, O>& from ) const { "
           "PROOC_INSIDE( i <= count && from.size() <= count - i ); if ( from.size() != 0 ) std::memmove( &*( first + i ), &*from.data(), "
           "from.size() * sizeof( typename std::iterator_traits<Iterator>::value_type ) ); } "
           # swap( i, j ): a window lent for writing, two elements exchanged; read as Prooc.Bytes.swap (reader.window_write)
           "void swap( uint64_t i, uint64_t j ) const { PROOC_INSIDE( i < count && j < count ); "
           "typename std::iterator_traits<Iterator>::value_type x = *( first + i ); *( first + i ) = *( first + j ); *( first + j ) = x; } }; }",
           # Strong::aligned<A, Iterator, Of>( a, n ): a subarray said to begin at a multiple of A (the lint's
           # rule an aligned window keeps where one is made). Handed to what is outside the program, read as
           # a window made there (reader.window_made); its alignment is not modelled.
           "namespace Strong { template <uint64_t A, typename Iterator, typename Of = void> class aligned { Iterator first; uint64_t count; public: "
           "aligned( Iterator a, uint64_t n ) : first( a ), count( n ) {} uint64_t size() const { return count; } }; }",
           # Strong::fixed<N, Of>( a ): the N bytes from a. The byte view too, of N bytes by its type: read at
           # an index written out below N, which the reader checks, so a read of one cannot fail.
           "namespace Strong { template <uint64_t N, typename Of = void> class fixed { const unsigned char* first; public: "
           "explicit fixed( const unsigned char* a ) : first( a ) {} uint64_t size() const { return N; } "
           "unsigned char at( uint64_t i ) const { PROOC_INSIDE( i < N ); return first[i]; } }; }",
           # THROWS( E, ... ): what a function may throw, in its declaration (REQUIREMENTS_v5). Read by its
           # words (prooc.throws_in); to the compiler here it is noexcept( false ).
           "#ifndef THROWS", "#define THROWS( ... ) noexcept( false )", "#endif",
           "#ifndef STRONG_CHECK", "#define STRONG_CHECK( condition, from ) prooc_pre( condition )", "#endif",
           # Strong::wipe( field ): every byte of a field 0, by stores a compiler may not drop (trusted/wipe.h, the
           # same body); read as memset( field, 0, sizeof( field ) ), or field = 0 (reader.wipe). On the line that
           # was empty, so that no line of what follows moves.
           "namespace Strong { template <class T> inline void wipe( T& field ) noexcept { "
           "volatile unsigned char* p = reinterpret_cast<volatile unsigned char*>( &field ); "
           "for ( std::size_t i = 0; i < sizeof( field ); i++ ) p[i] = 0; } }"]


TERM_H = os.path.join(os.path.dirname(os.path.abspath(__file__)), "trusted", "term.h")
COPY_H = os.path.join(os.path.dirname(os.path.abspath(__file__)), "trusted", "copy.h")
COPY_INCLUDE = re.compile(r'^[ \t]*#[ \t]*include[ \t]*"(?:[^"\n]*/)?copy\.h"', re.M)
# Where a class is parsed as it stands, the prover's trusted headers are searched after every other
# place (the program's own first): a file that includes "throws.h" as the prover's samples do compiles
# there, as its claims do (prove.sh claims_flags), and the bindings checked are of a unit that compiled.
TRUSTED_LAST = ["-idirafter", os.path.dirname(TERM_H)]
TERM_INCLUDE = re.compile(r'^\s*#\s*include\s*["<](?:[^">]*/)?term\.h[">]', re.M)     # a file that includes a term.h


def with_pre(index, here, text, flags):
    """C++26 says what a method expects of its caller after its parameters: `pre( condition )`. The
    library this reads C++ with does not know that, so the text is read with `pre(...)` as nothing,
    and each condition is found by its words and written again as the first statement of its
    method's body: `prooc_pre( condition );`. Nothing else of the text is changed, and no line
    moves. The text so written, or None if no method says `pre`. What is trusted here: that a
    condition means at the head of the body what it means after the parameters."""
    if "prooc_pre" in text.replace("\n".join(PRELUDE), ""):
        raise Unsupported("%s: the name prooc_pre is the generator's own" % here)
    tu = parse(index, here, flags + PRE_FLAGS, unsaved_files=[(here, text)], options=0x200)
    data = text.encode("utf-8")
    adds = []

    def walk(c):
        for x in c.get_children():
            if not x.location.file or os.path.abspath(x.location.file.name) != here:
                continue
            body = [y for y in x.get_children() if y.kind == CK.COMPOUND_STMT]
            if x.kind in (CK.CXX_METHOD, CK.CONSTRUCTOR, CK.FUNCTION_DECL) and len(body) == 1:
                stop = body[0].extent.start.offset
                toks = [t for t in x.get_tokens() if t.extent.start.offset < stop]
                depth, said, i = 0, [], 0
                while i < len(toks):
                    w = toks[i].spelling
                    if w == "pre" and depth == 0 and i + 1 < len(toks) and toks[i + 1].spelling == "(":
                        j, d = i + 1, 0
                        while j < len(toks):
                            d += {"(": 1, ")": -1}.get(toks[j].spelling, 0)
                            if d == 0:
                                break
                            j += 1
                        if j == len(toks):
                            refuse(x, "a pre( that is not closed")
                        said.append(data[toks[i + 1].extent.end.offset:toks[j].extent.start.offset].decode("utf-8").strip())
                        i = j
                    else:
                        depth += {"(": 1, ")": -1}.get(w, 0)
                    i += 1
                if said:
                    adds.append((stop + 1, "".join(" prooc_pre( %s );" % q for q in said)))
            else:
                walk(x)

    walk(tu.cursor)
    if not adds:
        return None
    for at, more in sorted(adds, reverse=True):
        data = data[:at] + more.encode("utf-8") + data[at:]
    return data.decode("utf-8")


def named_as(spaces, spelling, name):
    """Whether a thing of these namespaces and this spelling is the one `name` says: its own name,
    or its name with the namespaces it is in, every one, outermost first (`Stats::imp::max`). Every one, since
    2026-12-30: its namespace is its domain (prove.sh, domain_of), and `Jars::Spy` said of a class in
    `Evil::Jars` joined the domain Jars (the independent review of 2026-12-30, 1; until then the innermost sufficed)."""
    want = name.split("::")
    return spelling == want[-1] and (len(want) == 1 or tuple(want[:-1]) == tuple(spaces))


def spaces_of(c):
    """The namespaces a declaration is in, outermost first."""
    out, p = [], c.semantic_parent
    while p is not None and p.kind == CK.NAMESPACE:
        out.insert(0, p.spelling)
        p = p.semantic_parent
    return tuple(out)


def find_class(cursor, name, spaces=(), function=False):
    """Every definition of a class (or a function) of this name, with the namespaces it is in."""
    found = []
    for c in cursor.get_children():
        if c.kind == CK.NAMESPACE:
            found += find_class(c, name, spaces + (c.spelling,), function)
        elif (c.kind in (CK.CLASS_DECL, CK.CLASS_TEMPLATE, CK.FUNCTION_DECL) and c.is_definition()
              and named_as(spaces, c.spelling, name) and (c.kind == CK.FUNCTION_DECL) == function):
            found.append((c, spaces))
    return found


NAMES = (CK.TYPEDEF_DECL, CK.TYPE_ALIAS_DECL, CK.TYPE_ALIAS_TEMPLATE_DECL, CK.VAR_DECL)
# what `needs` may name: those, or a class the class read gives back a value of, which is not read, only compiled
NEEDED = NAMES + (CK.CLASS_DECL, CK.STRUCT_DECL)


def needed_text(index, path, name, std, builtin, kinds=None, usrs=None, at=None):
    """A declaration the class read is written with: a name for a type, or for a number; or a class
    it gives back a value of, which is not read. Its own text, as it stands in its file, in its namespaces. The file is read with
    PRELUDE before it, so that a name for a window (a template on Strong::subarray) is not dropped
    for want of the file's includes. `at`, if given, gets where it stands: (the file, the offset of its
    text, the offset of its name, its kind), by which subject_text checks the uses of it and in it."""
    prelude = "\n".join(PRELUDE) + "\n"
    content = prelude + open(path, encoding="utf-8").read()
    tu = parse(index, path, ["-x", "c++", "-std=" + std] + builtin + PRE_FLAGS, unsaved_files=[(path, content)], options=0x201)     # (`path` held as it stands: `parse`)
    here = os.path.abspath(path)

    def find(cursor, spaces):
        found = []
        for c in cursor.get_children():
            if c.kind == CK.NAMESPACE:
                found += find(c, spaces + (c.spelling,))
            elif c.kind == CK.LINKAGE_SPEC:
                found += find(c, spaces)
            elif (c.kind in (kinds or NEEDED) and c.spelling == name and c.location.file and os.path.abspath(c.location.file.name) == here
                  and (c.kind not in (CK.CLASS_DECL, CK.STRUCT_DECL) or c.is_definition())):
                found.append((c, spaces))
        return found

    found = find(tu.cursor, ())
    if not found and (kinds or NEEDED) == NEEDED:     # a class the file only declares (`class PRNG;`): declared so
        found = [(c, sp) for c, sp in find_decl(tu.cursor, (), name, here)]
    if len(found) != 1:
        raise Unsupported("%s: %d declarations of %s that are a name for a type or a number (one is wanted)" % (path, len(found), name))
    c, spaces = found[0]
    carried(tu, here, [c.extent], prelude="\n".join(PRELUDE).count("\n") + 1)     # (PRELUDE's own macros stand before it, in this text)
    if usrs is not None:
        usrs.append(c.get_usr())
    if at is not None:
        shift = len(prelude.encode("utf-8"))
        at.append((os.path.realpath(path), c.extent.start.offset - shift, c.location.offset - shift, c.kind))
    text = content.encode("utf-8")[c.extent.start.offset:c.extent.end.offset].decode("utf-8")
    return ["namespace %s {" % sp for sp in spaces] + [text + ";"] + ["}" for _ in spaces]


# Every name the text read carries from the program is checked against what C++ binds it to where
# it stands, use by use (bound_as_it_stands): the class's own text, the bodies of its `defined` file and
# each declaration `needs` brings are carried byte for byte, so each use in the text read is paired with
# the same use where it stands, and the two must bind to the same declaration. Not by Clang's name for
# it (USR) alone: for a declaration with no linkage, a typedef or a const, that names the main file when
# the declaration is in it, so one typedef was two USRs (2026-12-16, a consumer's typedef of
# Strong::subarray refused); and a name inside a declaration carried may bind elsewhere beside PRELUDE.
REFS = (CK.DECL_REF_EXPR, CK.MEMBER_REF_EXPR, CK.TYPE_REF, CK.TEMPLATE_REF)


def refs_in(cursor, path):
    """The uses in `cursor` written in the file `path`, by (offset, kind): the declarations they bind to
    (more than one where a system macro's expansion puts several at one place)."""
    found = {}
    for x in cursor.walk_preorder():
        if x.kind in REFS and x.location.file and os.path.realpath(x.location.file.name) == path:
            found.setdefault((x.location.offset, x.kind), []).append(x.referenced)
    # and each macro expanded in it there, by its place: the definition expanded (macros_in)
    lo, hi = cursor.extent.start.offset, cursor.extent.end.offset
    for (at, kind), ds in macros_in(cursor.translation_unit, path).items():
        if lo <= at < hi:
            found[(at, kind)] = ds
    return found


def macros_in(tu, path):
    """The macros expanded in the file `path` of a unit (parsed with its preprocessing kept), by (offset,
    kind): the definition each expands. A use is paired by the declaration it binds to; a name the
    preprocessor replaced is no use, so the text read and the text where it stands are paired on their
    macros too, both ways (the Fable review of ba540b1, finding 2: UINT8_MAX was <cstdint>'s 255 behind
    the prover's prelude, and the program's own constant, 1000, where the class stood)."""
    found = {}
    for m in tu.cursor.get_children():
        if m.kind == CK.MACRO_INSTANTIATION and m.location.file and real(m.location.file.name) == path:
            found.setdefault((m.location.offset, m.kind), []).append(m.referenced)
    return found


def next_at(out):
    """The offset in the text read, `out` joined by newlines, of the element appended next."""
    return sum(len(e.encode("utf-8")) + 1 for e in out)


def bound_as_it_stands(index, out, chunks, flags, what, own, compiled=True):
    """Refused: a use in a text carried into the text read (`out`, its elements joined by newlines) that
    binds there to another declaration than the same use binds to where it stands. `chunks`: for
    each text carried, (where it begins and ends in the text read, the file it stands in, its offset
    there, the uses written in it where it stands: refs_in, and who reads them, for the message);
    `own`: where the prover's own text ends in the text read (PRELUDE, trusted/term.h). A use binding,
    in the text read, into a text carried must bind where it stands to the declaration at the same place
    of that file; into a file the text read includes (a program's header compiled, not read), to the
    same place of that file; into the prover's own text or a system header, to a declaration of the
    same name in every unit (a USR with no file in it: a class, a function, a template with linkage);
    anywhere else in the text read (a text carried and not paired), it is refused. A use not found
    where it stands, or bound to nothing there, is refused too: it was not seen. The uses at one place
    (a system macro's expansion puts several there) are paired in order. `compiled`: whether the class's
    file compiles where it stands. Where it does not (a header of its build's not found here), a use that
    binds to nothing there is left unpaired: Clang drops a declaration whose type it did not find
    (`fixed<4> d`), and binds nothing that rests on one (`d`, `std::swap( key, t )`), so the use was not
    seen, as none was before 2026-12-19; every use that does bind there is paired (the Fable review of
    ba540b1, finding 10: a file that did not compile was not paired at all). A macro is expanded whatever
    compiles: one the text read expands and the file does not, where it stands, may be the prover's own
    (THROWS: the header that gives it there is the one not found, trusted to be the prover's: README,
    *What is trusted*), never a system header's."""
    here = os.path.join(os.path.dirname(os.path.abspath(__file__)), "gen", "bound-as-it-stands.hpp")
    GENERATED.add(os.path.realpath(here))
    tu = parse(index, here, flags, unsaved_files=[(here, "\n".join(out) + "\n")], options=0x1)     # (its macros kept: macros_in)
    errors = [d for d in tu.diagnostics if d.severity >= ci.Diagnostic.Error]
    if errors:
        m = re.search(r"no member named 'imp' in namespace '([\w:]+)'|undeclared identifier '(imp)'", errors[0].spelling)
        raise Unsupported("%s: the text read does not compile (line %d: %s), so what its names bind to there cannot be seen%s"
                          % (what, errors[0].location.line, errors[0].spelling,
                             ": the inside of %s is no part of the text a user of it is read with (its ABI is what is in its "
                             "namespace and not under imp)" % (m.group(1) or "a domain (what is under its imp)") if m else ""))

    def in_read(c):
        return c.location.file is not None and os.path.abspath(c.location.file.name) == here

    def source(o):      # where a place in the text read stands in the program: (file, offset), or None
        for a, b, path, offset, _, _ in chunks:
            if a <= o < b:
                return (path, offset + o - a)
        return None

    def placed(rs, place):
        return any(d is not None and d.location.file is not None and
                   (os.path.realpath(d.location.file.name), d.location.offset) == place
                   for d in (rs, rs.canonical, rs.get_definition()))

    def same_macro(mr, ms):
        """A macro expanded in the text read and the one expanded at that place where it stands: a system
        header's, of the same name and the same words; or the prover's own in both (its command line's, its
        prelude's or a trusted header's there; its command line's, a trusted header's or the contracts' shim
        where it stands, all that no_program_macros leaves)."""
        if mr is None or ms is None:
            return mr is None and ms is None
        system_r = mr.location.file is not None and not in_read(mr) and in_system(mr.location)
        system_s = ms.location.file is not None and in_system(ms.location)
        if system_r or system_s:
            return system_r and system_s and mr.spelling == ms.spelling \
                and [t.spelling for t in mr.get_tokens()] == [t.spelling for t in ms.get_tokens()]
        return mr.spelling == ms.spelling

    def same(rr, rs):
        if rr is None or rs is None:     # (a dependent name, bound where its template is made: the same text)
            return rr is None and rs is None
        if rr.kind == CK.NAMESPACE:
            return rs.kind == CK.NAMESPACE and rr.get_usr() == rs.get_usr()
        if rr.location.file is None:        # (a builtin)
            return rs.location.file is None and rr.get_usr() == rs.get_usr()
        if in_read(rr):
            if rr.location.offset < own:
                usr = rr.canonical.get_usr()
                return usr.startswith("c:@") and usr == rs.canonical.get_usr()
            mapped = source(rr.location.offset)
            return mapped is not None and placed(rs, mapped)
        if in_system(rr.location):
            usr = rr.canonical.get_usr()
            return usr == rs.canonical.get_usr() and in_system(rs.canonical.location)
        return placed(rs, (os.path.realpath(rr.location.file.name), rr.location.offset))

    read = {}       # each use in a text carried, by its place where it stands: what it binds to here, in order
    for x in (y for top in tu.cursor.get_children() if in_read(top) for y in top.walk_preorder()):
        if x.kind not in REFS or not in_read(x):
            continue
        o = x.location.offset
        for a, b, path, offset, stand, who in chunks:
            if a <= o < b:
                read.setdefault((path, offset + o - a, x.kind), (x, [], stand, who))[1].append(x.referenced)
                break
    expanded = set()     # each macro expanded in a text carried, by its place where it stands
    for (o, kind), mrs in macros_in(tu, os.path.realpath(here)).items():
        for a, b, path, offset, stand, who in chunks:
            if a <= o < b:
                at = offset + o - a
                expanded.add((path, at))
                mss = stand.get((at, kind))
                line = open(path, "rb").read()[:at].count(b"\n") + 1
                if mss is None and not compiled and all(mr is not None and (mr.location.file is None or in_read(mr)) for mr in mrs):
                    break       # (the prover's own, where the header that gives it was not found)
                if mss is None or len(mss) != len(mrs) or not all(same_macro(mr, ms) for mr, ms in zip(mrs, mss)):
                    raise Unsupported("%s: the macro %s is expanded in the text read (%s) and %s where it stands (%s:%d): "
                                      "the words there are other words than those read"
                                      % (what, mrs[0].spelling if mrs[0] is not None else "?",
                                         "a system header's, behind the prover's own headers" if mrs[0] is not None and not in_read(mrs[0])
                                         else "the prover's own", "not" if mss is None else "is another",
                                         os.path.basename(path), line))
                break
    for a, b, path, offset, stand, who in chunks:
        for (at, kind), mss in stand.items():
            if kind == CK.MACRO_INSTANTIATION and offset <= at < offset + (b - a) and (path, at) not in expanded:
                line = open(path, "rb").read()[:at].count(b"\n") + 1
                raise Unsupported("%s: the macro %s is expanded where it stands (%s:%d) and not in the text read: the words "
                                  "there are other words than those read" % (what, mss[0].spelling if mss and mss[0] is not None else "?",
                                                                             os.path.basename(path), line))
    for (path, at, kind), (x, rrs, stand, who) in read.items():
        line = open(path, "rb").read()[:at].count(b"\n") + 1
        rss = stand.get((at, kind))
        if not compiled and (rss is None or all(rs is None for rs in rss)):
            continue        # (not seen there: Clang binds nothing that rests on what it did not find)
        if rss is None or len(rss) != len(rrs):
            raise Unsupported("%s: `%s` (%s:%d) is not found where it stands, so what it binds to there was not "
                              "seen" % (what, x.spelling, os.path.basename(path), line))
        for rr, rs in zip(rrs, rss):
            if not same(rr, rs):
                raise Unsupported("%s: the text read brings a %s that is not the one %s, as C++ binds it there (%s:%d, "
                                  "bound there to %s)" % (what, rr.spelling if rr is not None else x.spelling, who,
                                  os.path.basename(path), line, "%s:%d" % (os.path.basename(rs.location.file.name), rs.location.line)
                                  if rs is not None and rs.location.file else "nothing"))


def declaration_in(cursor, path, offset, kind, name):
    """The declaration of `name`, of `kind`, whose name stands at `offset` of the file `path`, found in a
    unit as needed_text finds it (in namespaces and linkage specs), or None."""
    for c in cursor.get_children():
        if c.kind in (CK.NAMESPACE, CK.LINKAGE_SPEC):
            d = declaration_in(c, path, offset, kind, name)
            if d is not None:
                return d
        elif (c.kind == kind and c.spelling == name and c.location.offset == offset and c.location.file
              and os.path.realpath(c.location.file.name) == path):
            return c
    return None


def compiles(tu, path, what):
    """Refused: a file that does not compile where it stands (with SUBJECT and CPLUS_INCLUDE_PATH, as
    the program's own build has them). What its names bind to there is what every binding check reads;
    with an error, a name may bind to nothing, or to another declaration than the build's (an #include
    not found), and a check that compared nothing would say yes (2026-12-16)."""
    errors = [d for d in tu.diagnostics if d.severity >= ci.Diagnostic.Error]
    if errors:
        e = errors[0]
        raise Unsupported("%s: %s does not compile where it stands (%s:%d: %s), so what its names bind to there cannot be "
                          "seen: SUBJECT and CPLUS_INCLUDE_PATH must find its includes as its own build does"
                          % (os.path.basename(path), what, os.path.basename(e.location.file.name) if e.location.file else "?",
                             e.location.line, e.spelling))


def find_decl(cursor, spaces, name, here):
    """The declarations of a class that are not its definition, in the file `here`: the first of them."""
    for c in cursor.get_children():
        if c.kind == CK.NAMESPACE:
            got = find_decl(c, spaces + (c.spelling,), name, here)
            if got:
                return got
        elif (c.kind in (CK.CLASS_DECL, CK.STRUCT_DECL) and c.spelling == name and not c.is_definition()
              and c.location.file and os.path.abspath(c.location.file.name) == here):
            return [(c, spaces)]
    return []


# Around the text of each class a subject uses: a user's cache key leaves out the text of one seen by
# its laws (prove.sh; queue item 49), whose own proof and comparison stand for it.
USR_FOUND = []      # Clang's name for each class or function subject_text found, in the order found
USES_BEGIN = "/* uses %s: its text, as it stands */"
USES_END = "/* uses %s: end */"


def subject_text(index, path, name, std, builtin, function=False, uses=(), needs=(), alone=False, chunks=None):
    """A class as it stands in a file of another program: its own text, not one character changed,
    with only the standard headers a class in the subset can need before it and its namespaces
    around it. The file is parsed here to find where the class begins and ends, and what each use in
    it binds to there: what the text read carries of the program (the class, the bodies of its `defined`
    file, what `needs` brings, a used class) is checked against that (bound_as_it_stands), so the file
    must compile where it stands whenever the text read carries a declaration of the program's beside
    the class and the classes it uses (compiles). One that carries none may not (its other includes may
    be missing: Score's sample), and is then not checked. Everything that is owed is then read from this text, which must
    compile alone, with no error."""
    # (with where its includes are, under SUBJECT: a function that takes a window is not found by its
    # declaration where the window's header is not)
    include = ([("-I" + os.environ["SUBJECT"])] if os.environ.get("SUBJECT") else []) + TRUSTED_LAST
    tu = parse(index, path, ["-x", "c++", "-std=" + std] + builtin + include + PRE_FLAGS, options=0x201)     # keep going past errors; and macros
    here = os.path.abspath(path)
    found = [(c, sp) for c, sp in find_class(tu.cursor, name, function=function)
             if c.location.file and os.path.abspath(c.location.file.name) == here]
    if len(found) != 1:
        raise Unsupported("%s: %d definitions of a %s %s (one is wanted)" % (path, len(found), "function" if function else "class", name))
    c, spaces = found[0]
    USR_FOUND.append(c.get_usr())
    no_specialization_of(tu, c)
    carried(tu, here, [c.extent])
    stands = not [d for d in tu.diagnostics if d.severity >= ci.Diagnostic.Error]
    if chunks is None:
        chunks = []     # each text carried as it stands: (begins, ends in the text read, file, offset, its uses; bound_as_it_stands)
    data = open(path, "rb").read()
    text = data[c.extent.start.offset:c.extent.end.offset].decode("utf-8")
    lines = "lines %d to %d of %s" % (c.extent.start.line, c.extent.end.line, os.path.basename(path))
    out = ["/* GENERATED by prover/prooc.py: %s %s, %s, as it stands there. */" % ("function" if function else "class", name, lines)] + PRELUDE
    name = c.spelling
    if not alone and TERM_INCLUDE.search(data.decode("utf-8", "replace")):
        # A Strong::Term (trusted/term.h): the prover's own text of it, whatever copy the file includes,
        # so that what the reader takes for a Term and its functions is that text and nothing else.
        trusted = open(TERM_H, encoding="utf-8").read().rstrip("\n").split("\n")
        OPTIONS["term"] = (len(out) + 1, len(out) + len(trusted))      # its lines in the text read
        out += trusted
    copy_lines = None
    if not alone and any(COPY_INCLUDE.search(open(f, encoding="utf-8", errors="replace").read()) for f in [path] + [u for u, _ in uses]):
        # Strong::copy (trusted/copy.h): the prover's own text of it, as of term.h, where the class's file or one of a
        # class it uses includes it. Not in PRELUDE: a class that does not copy by it is read as it was, to the byte.
        trusted = open(COPY_H, encoding="utf-8").read().rstrip("\n").split("\n")
        copy_lines = (len(out) + 1, len(out) + len(trusted))      # its lines in the text read (reader.is_copy)
        out += trusted
    own = next_at(out)      # (the prover's own text ends here: bound_as_it_stands)
    out += [] if alone else ['#include "%s"' % os.path.abspath(f) for f in OPTIONS.get("includes", [])]     # headers it is written with: compiled, not read
    brought = set()     # the names a class it uses brings (its own needs), each written once, with the first that needs it
    for upath, uname in uses:      # the classes it takes as parameters, each as it stands, before it; and the functions it calls
        ufn = OPTIONS.get("of", {}).get(uname, {}).get("function")
        uneeds = [n for n in OPTIONS.get("of", {}).get(uname, {}).get("needs", []) if n not in brought]
        brought |= set(uneeds)
        theirs = []
        utext = subject_text(index, upath, ufn or uname, std, builtin, function=bool(ufn), alone=True, needs=uneeds, chunks=theirs)[0]     # (its own text: what the class read adds is added once, below)
        # the very class (or function) `uses` names, by Clang's name for it: one of its spelling in another
        # namespace, or an overload of it, is not it (reader.used_class, reader.used_function)
        OPTIONS.setdefault("used_usr", {})[uname] = USR_FOUND[-1]
        out += [USES_BEGIN % uname]
        shift = next_at(out) - len(("\n".join(utext.split("\n")[:1 + len(PRELUDE)]) + "\n").encode("utf-8"))
        chunks += [(a + shift, b + shift, f, o, st, who) for a, b, f, o, st, who in theirs]      # (what it brought, as it stands)
        out += utext.split("\n")[1 + len(PRELUDE):] + [USES_END % uname]
    carries = [n for n in dict.fromkeys(needs) if n not in brought]
    if (carries or brought) and not stands:     # (what `needs` brings is checked by what the class binds where it stands)
        compiles(tu, path, ("the function " if function else "the class ") + name)     # (refuses)
    for npath, nname in carries:     # and the names it is written with, each as it stands, once (a class it uses brought its own)
        got = []
        ntext = needed_text(index, npath, nname, std, builtin, at=got)
        f, offset, noffset, kind = got[0]
        d = declaration_in(tu.cursor, f, noffset, kind, nname) if stands else None
        out += ntext[:len(ntext) // 2]
        if d is not None:       # (one the class's unit does not have is not paired: a use bound to it is refused)
            a = next_at(out)
            chunks.append((a, a + len(ntext[len(ntext) // 2].encode("utf-8")) - 1, f, offset, refs_in(d, f),
                           "the %s `needs` brings reads where it stands" % nname))
        out += ntext[len(ntext) // 2:]
    for oname, o in ([] if alone or name in OPTIONS["buffers"] else OPTIONS["outside"].items()):     # the functions outside, declared
        if o["of"] is None:     # (a method of what a field holds: its class is declared by `needs` or `includes`)
            usrs, got = [], []
            otext = needed_text(index, o["file"], oname, std, builtin, kinds=(CK.FUNCTION_DECL,), usrs=usrs, at=got)
            f, offset, noffset, kind = got[0]
            d = declaration_in(tu.cursor, f, noffset, kind, oname)
            out += otext[:len(otext) // 2]
            if d is not None:
                a = next_at(out)
                chunks.append((a, a + len(otext[len(otext) // 2].encode("utf-8")) - 1, f, offset, refs_in(d, f),
                               "the declaration of %s reads where it stands" % oname))
            out += otext[len(otext) // 2:]
            o["usr"] = usrs[0]      # the very function its contract is of: a call is matched by this, not by spelling (reader.outside_call)
    for bpath, bname in ([] if alone or name in OPTIONS["buffers"] else OPTIONS.get("buffer_files", [])):     # and its buffers' types, as they stand: not read, only compiled
        theirs = []
        btext = subject_text(index, bpath, bname, std, builtin, chunks=theirs)[0]
        shift = next_at(out) - len(("\n".join(btext.split("\n")[:1 + len(PRELUDE)]) + "\n").encode("utf-8"))
        chunks += [(a + shift, b + shift, f, o, st, who) for a, b, f, o, st, who in theirs]
        out += btext.split("\n")[1 + len(PRELUDE):]
    for f in dict.fromkeys([path] + ([OPTIONS["defined"]] if OPTIONS["defined"] and not function and name not in OPTIONS["buffers"] else []) +
                           [OPTIONS.get("of", {}).get(u, {}).get("defined") for _, u in uses]):
        if f and not alone:
            out += standard_headers(f)     # what its own file and the definitions are written with, of the standard library
    for cpath, base in ([] if alone else OPTIONS.get("closed", [])):
        out += standard_headers(cpath)
        classes = []
        ctext = closed_text(index, cpath, base, std, builtin, classes=classes)     # a closed set it holds (`closed FILE BASE`)
        for i, k in classes:
            a = next_at(out + ctext[:i])
            f = os.path.realpath(k.location.file.name)
            chunks.append((a, a + len(ctext[i].encode("utf-8")) - 1, f, k.extent.start.offset, refs_in(k, f),
                           "the closed set's class %s reads where it stands" % k.spelling))
        out += ctext
    out += ["namespace %s {" % sp for sp in spaces]
    a = next_at(out)
    chunks.append((a, a + len(text.encode("utf-8")), os.path.realpath(path), c.extent.start.offset, refs_in(c, os.path.realpath(path)),
                   "the %s reads where it stands" % ("function" if function else "class") if not alone else "%s reads where it stands" % name))
    out += [text + ("" if function else ";")]
    if OPTIONS["defined"] and not function and not alone and name not in OPTIONS["buffers"]:
        bodies = []
        dtext = defined_text(index, OPTIONS["defined"], name, std, builtin, usr=c.get_usr(), bodies=bodies)
        for i, body in bodies:      # each body read, as it stands in the `defined` file
            a = next_at(out + dtext[:i])
            f = os.path.realpath(body.location.file.name)
            chunks.append((a, a + len(dtext[i].encode("utf-8")), f, body.extent.start.offset, refs_in(body, f),
                           "the bodies in %s read where they stand" % os.path.basename(f)))
        out += dtext
    out += ["}" for _ in spaces]
    for upath, uname in ([] if alone else uses):     # and each class it uses that is defined in a source file: those definitions, last
        theirs = OPTIONS.get("of", {}).get(uname, {})
        if theirs.get("defined"):
            uspaces = subject_text(index, upath, uname, std, builtin, alone=True)[2].split("::")[:-1]
            out += [USES_BEGIN % uname] + ["namespace %s {" % sp for sp in uspaces]
            bodies = []
            dtext = defined_text(index, theirs["defined"], uname, std, builtin, only=theirs.get("only"),
                                 usr=OPTIONS["used_usr"][uname], bodies=bodies)
            for i, body in bodies:
                a = next_at(out + dtext[:i])
                f = os.path.realpath(body.location.file.name)
                chunks.append((a, a + len(dtext[i].encode("utf-8")), f, body.extent.start.offset, refs_in(body, f),
                               "the bodies of %s in %s read where they stand" % (uname, os.path.basename(f))))
            out += dtext
            out += ["}" for _ in uspaces] + [USES_END % uname]
    if not alone:     # every use in what is carried as it stands binds as it does there. Whether or not the file compiles
        # there (until 2026-12-19 one that did not was not paired at all: the Fable review of ba540b1, finding 10, a
        # line outside the class that Clang calls an error and g++ a warning): then each use that binds there is paired
        model = os.path.join(os.path.dirname(os.path.abspath(__file__)), "model")
        flags = ["-x", "c++", "-std=" + std, "-Wno-pragma-once-outside-header", "-iquote" + os.path.dirname(os.path.abspath(path)),
                 "-I" + model] + builtin + PRE_FLAGS      # (as prooc.py compiles the text read)
        bound_as_it_stands(index, out, chunks, flags, os.path.basename(path), own, compiled=stands)
    if not alone:
        OPTIONS["copy"] = copy_lines        # (set last, and to None where it is not written: the text returned is the one read, not a buffer's type's above)
    return "\n".join(out) + "\n", lines, "::".join(spaces + (name,))


def compiler_free(tu):
    """The file a TU was parsed from (whatever it is) and every file of the program's it includes (not a
    system header, not the prover's own), each held whole to the lists of accepted.py (its bytes,
    directives and tokens), then to clang_edge.compiler_chosen: no text that the compiler, its flags or a
    header not read chooses (the Fable review of 2c30391, finding 3). Called by `hold` alone."""
    files = [os.path.realpath(i.include.name) for i in tu.get_includes()]
    files = [os.path.realpath(tu.spelling)] + [f for f in dict.fromkeys(files) if not claims_reader.trusted(f)
                                               and not any(f.startswith(r + os.sep) for r in system_roots())]
    for f in files:
        accepted.program_file(tu, f)
    compiler_chosen(tu, files, COMMAND_LINE)
    same_wherever_included(tu, files)
    HELD.update(files)


def same_wherever_included(tu, files):
    """Refused: a macro expanded in a file of the program's (`files`, of this unit) that is defined by another
    file of the program's which that file does not itself include: by whatever includes it, before the #include
    (`#define draw( n ) ...` and then `#include "pull.h"`: the third review of 2026-12-31, P_macro_plain). A
    domain is proved from its file read alone, and its user's file compiles it; so a file of the program's
    means, wherever it is included, what it means alone. A macro defined in the file itself, in a file it
    includes, in a system header, by the prover's own headers or on its command line is as it is alone.
    (`#ifdef X` of a macro so defined is an expansion to Clang, and refused the same.)"""
    held = set(files)
    includes = {}       # each file of the unit: the files it includes, itself
    for i in tu.get_includes():
        if i.source is not None:
            includes.setdefault(os.path.realpath(i.source.name), set()).add(os.path.realpath(i.include.name))

    def reaches(h, f, seen):
        return any(g == f or (g not in seen and not seen.add(g) and reaches(g, f, seen)) for g in includes.get(h, ()))
    for m in tu.cursor.get_children():
        if m.kind != CK.MACRO_INSTANTIATION or m.location.file is None:
            continue
        h = os.path.realpath(m.location.file.name)
        d = m.referenced
        if h not in held or d is None or d.location.file is None:
            continue        # (not the program's text; or a macro of the command line, or the compiler's)
        f = os.path.realpath(d.location.file.name)
        if f == h or f not in held or reaches(h, f, set()):
            continue        # (its own, a system header's or the prover's, or of a file it includes)
        raise Unsupported("%s:%d: the macro %s is expanded here and defined in %s:%d, which this file does not include: a file "
                          "that includes this one defines it before the #include, so this file would mean there what it does "
                          "not mean read alone, as it is proved" % (os.path.basename(h), m.location.line, m.spelling,
                                                                    os.path.basename(f), d.location.line))


# The one way a file is read (the Fable review of 2cf947c, findings 12 and 13: a header `includes FILE`
# names was held to the lists but not to compiler_chosen, and the file of `outside NAME file FILE` to
# neither). Every translation unit a reader makes is made by `parse`, and every file of the program's
# that unit holds (the file parsed, if it is the program's, and every file it includes that is not a
# system header or the prover's own) is held by `hold`: parsed as it stands, by its own path, and held
# with what it includes to accepted.py's lists and compiler_chosen. So a new route to a file (an option,
# a reader) is held because it parses through here; test_prooc.py's `held_parses` asserts that nothing
# under prover/ calls Clang's parse but `hold`, `parse` and the files it names as reading no program file.
HELD = set()            # the files held, by real path, in this process
GENERATED = set()       # the texts the prover writes and reads (the text read, `.read.hpp`): not the program's
OWN_LIST = set()        # a file held to another list where it is parsed (a claims file: accepted.claims_file)


def program_files(tu):
    """The files of the program's in `tu`: the file parsed, if it is one, and each it includes."""
    files = [tu.spelling] + [i.include.name for i in tu.get_includes()]
    return [f for f in dict.fromkeys(os.path.realpath(x) for x in files)
            if f not in GENERATED and f not in OWN_LIST and os.path.isfile(f) and not claims_reader.trusted(f)
            and not any(f.startswith(r + os.sep) for r in system_roots())]


def hold(index, path, args):
    """`path`, a file of the program's, held as it stands (its text on disk, nothing before it), with every
    file of the program's it includes: by accepted.py's lists and compiler_chosen (compiler_free).
    `args`: the flags of the unit it was met in, so that it finds its includes as there."""
    if os.path.realpath(path) in HELD:
        return
    include = ([("-I" + os.environ["SUBJECT"])] if os.environ.get("SUBJECT") else []) + TRUSTED_LAST     # (as subject_text finds a file's includes)
    compiler_free(index.parse(path, args=list(args) + include, options=0x201))     # (keep going past errors; and macros)


def parse(index, path, args, unsaved_files=None, options=0):
    """Clang's translation unit of `path` (its text, or the unsaved one given), as Index.parse makes it,
    after every file of the program's in it is held (`hold`). The one way a reader parses."""
    tu = index.parse(path, args=args, unsaved_files=unsaved_files, options=options)
    for f in program_files(tu):
        hold(index, f, args)
    return tu


def no_specialization_of(tu, c):
    """Refused: of a class template read, a specialization of it, or of a member of it, anywhere in what
    the file read includes (`template <> bool kept_of<uint32_t, 0, 100>::least() ...`): the class is
    proved of every instance from the template's text, and C++ runs the specialization for that one (the
    Fable review of 2c30391, finding 2). A claims file is held to the same (claims_reader.no_specializations)."""
    if c.kind == CK.CLASS_TEMPLATE:
        try:
            claims_reader.no_specializations(tu, {c.get_usr()})
        except claims_reader.Refused as e:
            raise Unsupported(str(e))


def closed_text(index, path, base, std, builtin, classes=None):
    """A closed set (since 2026-12-14; docs/QUEUE.md item 45, gap k): its base, the class `base` of the
    file, and every class of that file whose base it is, each as it stands, in its namespaces, in the
    order of the file. The reader takes the set to be the subclasses in the text read: these."""
    include = ([("-I" + os.environ["SUBJECT"])] if os.environ.get("SUBJECT") else []) + TRUSTED_LAST
    tu = parse(index, path, ["-x", "c++", "-std=" + std] + builtin + include + PRE_FLAGS, options=0x201)
    here = os.path.abspath(path)
    found = [(c, sp) for c, sp in find_class(tu.cursor, base) if c.location.file and os.path.abspath(c.location.file.name) == here]
    if len(found) != 1:
        raise Unsupported("%s: %d definitions of a class %s, the base of a closed set (one is wanted)" % (path, len(found), base))
    usr = found[0][0].get_usr()
    out = ["/* the closed set %s, as it stands in %s */" % (base, os.path.basename(path))]
    data = open(path, "rb").read()

    def walk(c, spaces):
        for x in c.get_children():
            if x.kind == CK.NAMESPACE:
                walk(x, spaces + (x.spelling,))
            elif (x.kind in (CK.CLASS_DECL, CK.STRUCT_DECL) and x.is_definition() and x.location.file
                  and os.path.abspath(x.location.file.name) == here
                  and (x.get_usr() == usr or any(b.kind == CK.CXX_BASE_SPECIFIER and b.type.get_canonical().get_declaration().get_usr() == usr
                                                 for b in x.get_children()))):
                carried(tu, here, [x.extent])
                if classes is not None:     # (each class: its element in what is given back, and its cursor where it stands)
                    classes.append((len(out) + len(spaces), x))
                out.extend(["namespace %s {" % sp for sp in spaces] + [data[x.extent.start.offset:x.extent.end.offset].decode("utf-8") + ";"]
                           + ["}" for _ in spaces])
    walk(tu.cursor, ())
    return out


def standard_headers(path):
    """The standard headers a source file includes (`#include <...>`), as it says them."""
    return [l.strip() for l in open(path, encoding="utf-8") if re.match(r"\s*#\s*include\s*<[^>]+>\s*$", l)]


def no_program_macros(tu, here, extents, prelude=0):
    """Refused: a macro used in the text read, within `extents` of the file `here`, but the prover's own and
    a system header's of accepted.SYSTEM_MACROS: a macro of the program's own, the compiler's, or another
    of the system's (`assert`, which a build with NDEBUG makes nothing). That text is carried as it is written, not as
    the preprocessor makes it, and the macro's definition is not carried: a `#define most 0xFFFFFFFFu`
    beside it would mean one thing to the compiler and another to the reader (fresh review, 2026-12-16)."""
    for m in tu.cursor.get_children():
        if m.kind != CK.MACRO_INSTANTIATION or m.location.file is None or os.path.abspath(m.location.file.name) != here:
            continue
        if not any(e.start.offset <= m.extent.start.offset < e.end.offset for e in extents):
            continue
        d = m.referenced
        f = d.location.file if d is not None else None
        if f is None and m.spelling in COMMAND_LINE:
            continue        # (the prover's own, on its command line: PRE_FLAGS)
        if f is not None and ((in_system(d.location) and m.spelling in accepted.SYSTEM_MACROS) or claims_reader.trusted(f.name)):
            continue        # (a constant of the system's, listed; or the prover's own)
        if f is not None and os.path.abspath(f.name) == here and d.location.line <= prelude:
            continue        # (PRELUDE's, written before the text in the same file)
        toks = [t.spelling for t in d.get_tokens()] if d is not None else []
        if f is not None and m.spelling in ("pre", "post") and ")" in toks and toks.index(")") == len(toks) - 1:
            continue        # (the contracts' shim before C++26, `#define pre( c )` of nothing: read as the prover reads pre and post)
        raise Unsupported("%s:%d: the macro %s, %s, in the text read: it is read as written, and its definition is not "
                          "carried (not yet)" % (os.path.basename(here), m.location.line, m.spelling,
                                                 "a system header's not listed (accepted.SYSTEM_MACROS)" if f is not None and in_system(d.location)
                                                 else "the program's own (%s:%d)" % (os.path.basename(f.name), d.location.line) if f is not None
                                                 else "the compiler's, whose value depends on where it stands, or given on the command line"))


def carried(tu, here, extents, prelude=0):
    """What every text carried as it stands into the text read is held to (the class's, a `needs` name's,
    a function outside's declaration, a closed set's class): no macro of the program's, and no
    preprocessor line (fresh review, 2026-12-16: needed_text and closed_text carried text unchecked)."""
    no_program_macros(tu, here, extents, prelude)
    no_directives(tu, here, extents)


def no_directives(tu, here, extents):
    """Refused: a preprocessor line (a # or %: with nothing but comments before it on its line,
    clang_edge.directive_marks) within `extents` of
    the file `here`, the text carried: it is preprocessed again where the text is read, beside what
    stands before it there (PRELUDE's macros, another directory), and may choose otherwise than where
    the program compiles it (fresh review, 2026-12-16: `#ifdef PROOC_INSIDE` in a body)."""
    for e in extents:
        for _, t in directive_marks(list(tu.get_tokens(extent=tu.get_extent(here, (e.start.offset, e.end.offset))))):
            raise Unsupported("%s:%d: a preprocessor line in the text read: it is preprocessed again where the text is "
                              "read, where it may choose otherwise" % (os.path.basename(here), t.location.line))


def defined_text(index, path, name, std, builtin, only=False, usr=None, bodies=None):
    """The definitions, in a source file, of the methods and constructors of class `name` (the class
    whose USR is `usr`: never another of its spelling) that are read (all of them, or those `only`
    names, and a constructor), each as it stands there. They are written after the class, in its
    namespaces, with the file's using-directives at file scope, which are carried. The file is the
    program's and is read as it stands: what else it declares is not refused, but a body read may
    not be bound to it (bound_here). `bodies`, if given, gets each body read: (its element in what is
    given back, its cursor where it stands), so that subject_text checks what each use binds to (a use
    the file binds to nothing there, not compiling, is refused)."""
    include = ([("-I" + os.environ["SUBJECT"])] if os.environ.get("SUBJECT") else []) + TRUSTED_LAST
    tu = parse(index, path, ["-x", "c++", "-std=" + std] + builtin + include + PRE_FLAGS, options=0x201)
    here = os.path.abspath(path)
    data = open(path, "rb").read()
    out = ["/* defined in %s: */" % os.path.basename(path)]
    # what a name means there: the file's using-directives at file scope (`using namespace Crypto::Imp;`)
    for c in tu.cursor.get_children():
        if c.kind == CK.USING_DIRECTIVE and c.location.file and os.path.abspath(c.location.file.name) == here:
            out.append(data[c.extent.start.offset:c.extent.end.offset].decode("utf-8") + ";")
    def ours(c):
        return c.kind in (CK.CXX_METHOD, CK.CONSTRUCTOR, CK.DESTRUCTOR) and c.is_definition() \
            and c.semantic_parent is not None and c.semantic_parent.get_usr() == usr
    read = []
    for c in tu.cursor.walk_preorder():
        if (c.kind in (CK.CXX_METHOD, CK.CONSTRUCTOR) and c.is_definition() and c.location.file
                and os.path.abspath(c.location.file.name) == here and ours(c) and c.lexical_parent.kind != CK.CLASS_DECL):
            if only is False:
                only = OPTIONS["only"]
            if c.kind == CK.CXX_METHOD and only is not None and not named_in(c, only):
                continue
            read.append(c)
            if bodies is not None:
                bodies.append((len(out), c))
            out.append(data[c.extent.start.offset:c.extent.end.offset].decode("utf-8"))
    no_program_macros(tu, here, [c.extent for c in tu.cursor.walk_preorder() if ours(c) and c.location.file
                                 and os.path.abspath(c.location.file.name) == here])
    no_directives(tu, here, [c.extent for c in read])
    # and the class as it stands where these bodies are compiled: a macro this file defines before it
    # includes the class's header expands in the class there, not where the class is read (fresh review,
    # 2026-12-16: `#define uint32_t int8_t` before the #include)
    for k in tu.cursor.walk_preorder():
        if k.kind in (CK.CLASS_DECL, CK.STRUCT_DECL, CK.CLASS_TEMPLATE) and k.is_definition() and k.get_usr() == usr and k.location.file:
            no_program_macros(tu, os.path.abspath(k.location.file.name), [k.extent])
            break
    bound_here(tu, here, read, usr, name)
    return out


def in_file(c, here):
    return c.location.file is not None and os.path.abspath(c.location.file.name) == here


def bound_here(tu, here, read, usr, name):
    """Refused: a body read from a `defined` file that is bound, in that file's own translation unit,
    to a declaration made in that file other than the class's own members, or through one (a
    using-declaration, or a using-directive not at file scope, which is not carried). The bodies are
    read after the class, where nothing else of that file is: there such a name means something else
    or nothing (fresh reviews, 2026-12-16). Whatever else the file declares and no body read is bound
    to is not refused: the file is the program's, read as it stands (docs/PROPOSAL_allow-list.md).
    Not seen here: a declaration the file's own #includes bring, which the class's header does not
    (open)."""
    spans = [(c.extent.start.offset, c.extent.end.offset) for c in read]

    def inside(c):      # in a body read: its parameters and locals, and what it declares, read with it
        return in_file(c, here) and any(a <= c.extent.start.offset < b for a, b in spans)

    def member(d):      # the class's own, or within it
        p = d
        while p is not None and p.kind != CK.TRANSLATION_UNIT:
            if claims_reader.made_from(p) == usr:
                return True
            p = p.semantic_parent
        return False

    through, nominated = {}, {}     # USR of a declaration a name is found through: the line that makes it so
    for x in tu.cursor.walk_preorder():
        if not in_file(x, here) or inside(x):
            continue
        if x.kind == CK.USING_DECLARATION:
            for r in x.get_children():
                if r.kind == CK.OVERLOADED_DECL_REF:
                    for i in range(ci.conf.lib.clang_getNumOverloadedDecls(r)):
                        through[ci.conf.lib.clang_getOverloadedDecl(r, i).canonical.get_usr()] = x.location.line
                elif r.kind != CK.NAMESPACE_REF and r.referenced is not None:
                    through[r.referenced.canonical.get_usr()] = x.location.line
        elif x.kind == CK.USING_DIRECTIVE and x.semantic_parent is not None and x.semantic_parent.kind != CK.TRANSLATION_UNIT:
            for r in x.get_children():
                if r.kind == CK.NAMESPACE_REF and r.referenced is not None:
                    nominated[r.referenced.get_usr()] = x.location.line
    for body in read:
        for x in body.walk_preorder():
            d = x.referenced
            if d is None or d.kind == CK.NAMESPACE or inside(d):
                continue
            c = d.canonical
            why = None
            if in_file(c, here) and not member(c):
                why = "bound there to a declaration made in that file (line %d)" % c.location.line
            elif c.get_usr() in through:
                why = "found there through a using-declaration made in that file (line %d)" % through[c.get_usr()]
            else:
                p = d.semantic_parent
                while p is not None and p.kind == CK.NAMESPACE:
                    if p.get_usr() in nominated:
                        why = "found there through a using-directive made in that file, not at file scope (line %d)" % nominated[p.get_usr()]
                        break
                    p = p.semantic_parent
            if why:
                raise Unsupported("%s:%d: `%s`, in a body of %s's read from %s, is %s, not one of the class's own "
                                  "members: the bodies are read after the class, where that is not"
                                  % (os.path.basename(here), x.location.line, x.spelling or d.spelling, name,
                                     os.path.basename(here), why))


def file_scope(cursor, here, spaces_allowed):
    """The classes at file scope of the file `here`; anything else beside them is refused."""
    classes = []
    for c in cursor.get_children():
        if not c.location.file or os.path.abspath(c.location.file.name) != here:
            continue
        if OPTIONS.get("term") and OPTIONS["term"][0] <= c.location.line <= OPTIONS["term"][1]:
            continue        # trusted/term.h, as subject_text wrote it: Network.Term and Network.Ops, not a class read here
        if c.kind == CK.CLASS_TEMPLATE and c.spelling in ("subarray", "fixed", "aligned") and c.semantic_parent.spelling == "Strong":
            continue        # the windows on an array (PRELUDE): the byte view, not a class read here
        if c.kind in (CK.CXX_METHOD, CK.CONSTRUCTOR) and c.semantic_parent is not None and c.semantic_parent.kind == CK.CLASS_DECL:
            continue        # a method of a class here, defined outside it (`defined FILE`): read with its class
        if c.kind == CK.FUNCTION_DECL and not c.is_definition() and c.spelling in OPTIONS["outside"]:
            continue        # a function outside the program, declared: called by its contract
        if c.kind == CK.CLASS_DECL and c.spelling in OPTIONS["buffers"]:
            continue        # a buffer the program says it is (read by a person): not a class read here
        if c.kind in (CK.CLASS_DECL, CK.CLASS_TEMPLATE) and c.is_definition():
            classes.append(c)
        elif c.kind in (CK.CLASS_DECL, CK.STRUCT_DECL) and not c.is_definition():
            continue        # a class declared, not defined (`class PRNG;`): a name, and no state
        elif c.kind == CK.FUNCTION_DECL and c.is_definition() and spaces_allowed == "function":
            classes.append(c)
        elif c.kind in (CK.INCLUSION_DIRECTIVE, CK.USING_DIRECTIVE):
            continue        # (a using-directive: what a name means, as the file defining the methods has it; no state)
        elif c.kind == CK.STRUCT_DECL and c.spelling == "caller" and c.semantic_parent.spelling == "Strong":
            continue        # who called (PRELUDE): not modelled
        elif c.kind == CK.FUNCTION_TEMPLATE and c.spelling == "wipe" and c.semantic_parent.spelling == "Strong":
            continue        # a field wiped (PRELUDE, trusted/wipe.h): read where it is called (reader.wipe)
        elif c.kind == CK.FUNCTION_DECL and c.spelling == "copy" and c.semantic_parent.spelling == "Strong":
            continue        # bytes copied, none of them by no call (trusted/copy.h): read where it is called, if it is the prover's (reader.is_copy)
        elif c.kind in NAMES and (c.kind != CK.VAR_DECL or (c.type.is_const_qualified() and outer_constant(c) is not None)):
            continue        # a name for a type, or for a number a literal gives: no state
        elif c.kind == CK.NAMESPACE and spaces_allowed:
            classes += file_scope(c, here, spaces_allowed)
        else:
            if c.kind == CK.VAR_DECL and c.type.is_const_qualified() and no_constant(c):
                refuse(c, no_constant(c))
            refuse(c, "%s at file scope: a model is one class and nothing beside it (a global is "
                      "state outside the class)" % c.kind.name.lower().replace("_", " "))
    return classes
