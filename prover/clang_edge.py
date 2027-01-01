"""
The edge to Clang's library: finding it, the compiler's own include directory, and the few questions asked of a cursor that the Python binding does not answer. Nothing else in the prover sets Clang up.
"""

import re
import ctypes
import os
import subprocess

import clang.cindex as ci


def configure_libclang():
    """
    Prefer the toolchain's own libclang: it has to parse the same standard
    library headers the compiler will, and a pip-installed libclang that is
    older than the installed SDK cannot always do that.  Fall back to whatever
    the `libclang` wheel bundles.
    """
    for path in (
        "/Library/Developer/CommandLineTools/usr/lib/libclang.dylib",
        "/opt/homebrew/opt/llvm/lib/libclang.dylib",
        "/usr/local/opt/llvm/lib/libclang.dylib",
        "/usr/lib/llvm-18/lib/libclang.so.1",
        "/usr/lib/x86_64-linux-gnu/libclang-18.so.1",
    ):
        if os.path.exists(path):
            try:
                ci.Config.set_library_file(path)
                ci.Index.create()
                return
            except Exception:
                ci.Config.loaded = False
    try:
        ci.Index.create()          # the wheel's bundled copy
        return
    except Exception:
        raise SystemExit("prover: no libclang found -- pip install libclang")


def probe(argv, flag):
    """[flag, value] from a compiler query, or [] if the query fails."""
    try:
        out = subprocess.run(argv, capture_output=True, text=True, check=True)
        value = out.stdout.strip()
        return [flag, value] if value and os.path.exists(value) else []
    except Exception:
        return []


class Unsupported(Exception):
    """A construct outside the flattenable subset."""


def where(cursor):
    loc = cursor.location
    return "%s:%d:%d" % (os.path.basename(loc.file.name) if loc.file else "?",
                         loc.line, loc.column)


# A file read as a text other than its own (prooc.py: a class whose methods say pre(...) is read as the
# text with_pre makes of it, written beside it as .read.hpp): {its path: the path of that text}. An
# offset in it is an offset in that text, so declared_at names that text's file.
READ_AS = {}


def declared_at(cursor):
    """Where a declaration stands, as the tree names it (treefile.py): "FILE:OFFSET", the file relative to
    the directory the prover runs in and the offset in bytes, of the text read (READ_AS). Not its USR: a
    program's own forall.h declaring `all<>` gets the USR of the real one."""
    loc = cursor.location
    if not loc.file:
        return "?:%d" % loc.offset
    return "%s:%d" % (os.path.relpath(READ_AS.get(os.path.abspath(loc.file.name), loc.file.name)), loc.offset)


def operator_of(cursor):
    """The spelling of a binary or compound-assignment operator, asked of the library: the words are not where the cursor says, inside a macro's argument. "" if the library gives none."""
    lib = ci.conf.lib
    lib.clang_getCursorBinaryOperatorKind.argtypes = [ci.Cursor]
    lib.clang_getCursorBinaryOperatorKind.restype = ctypes.c_int
    lib.clang_getBinaryOperatorKindSpelling.argtypes = [ctypes.c_int]
    lib.clang_getBinaryOperatorKindSpelling.restype = ci._CXString
    text = lib.clang_getCString(lib.clang_getBinaryOperatorKindSpelling(lib.clang_getCursorBinaryOperatorKind(cursor)))
    text = text.decode("utf-8") if isinstance(text, bytes) else text
    return text or ""


def builtin_args():
    """What the prover passes so that Clang finds the compiler's own headers (as claims.py and prooc.py do)."""
    return probe([os.environ.get("CC", "cc"), "-print-resource-dir"], "-resource-dir") \
        or probe([os.environ.get("CC", "cc"), "-print-file-name=include"], "-isystem")


_ROOTS = []
PROBE_HEADERS = ["cstddef", "cstdint", "cstring", "cstdlib", "cstdio", "cmath", "climits", "limits", "new", "vector",
                 "string", "iterator", "algorithm", "type_traits", "stddef.h", "stdint.h", "string.h", "stdlib.h"]


def system_roots():
    """The directories Clang finds the system's headers in, as the prover runs it: found by parsing a
    file of the prover's own that includes only standard headers, and taking, of each, where it was
    found less the name it was asked for. Clang's own `is_in_system_header` is not enough: a program's
    file can set it of itself (a `# 1 "x" 3` line, `#pragma GCC system_header`; fresh review, 2026-12-16)."""
    if not _ROOTS:
        text = "".join("#include <%s>\n" % h for h in PROBE_HEADERS)
        tu = ci.Index.create().parse("prooc_probe.cpp", args=["-x", "c++", "-std=c++17"] + builtin_args(),
                                     unsaved_files=[("prooc_probe.cpp", text)], options=0x1)
        roots = set()
        # (the unit's own children, not a walk of every declaration under them: an #include, as every
        # preprocessing cursor, is a child of the unit and of nothing else (subject.macros_in reads a macro's
        # use so); the walk was 0.7 s of every run of prooc.py and claims.py, 2026-12-30)
        for c in tu.cursor.get_children():
            if c.kind == ci.CursorKind.INCLUSION_DIRECTIVE and c.get_included_file() is not None:
                path = os.path.realpath(c.get_included_file().name)
                if path.endswith(os.sep + c.spelling):
                    roots.add(path[:-len(c.spelling) - 1])
        _ROOTS.extend(sorted(roots) or ["/nonexistent"])
    return _ROOTS


_REAL = {}


def real(name):
    """os.path.realpath(name), asked of the file system once a process for each name. Clang names the same
    few files at every cursor, and a walk that asks where each is asked 80,000 times, ten lstat each
    (2.5 s of a 7 s reading, 2026-12-30). The prover makes no link, so an answer does not move as it runs."""
    if name not in _REAL:
        _REAL[name] = os.path.realpath(name)
    return _REAL[name]


def in_system(location):
    """Whether a place is in a system header: Clang says so, and the file is where the system's
    headers are (system_roots), not a program's file that says it of itself."""
    f = location.file
    if f is None or not location.is_in_system_header:
        return False
    path = os.path.realpath(f.name)
    return any(path.startswith(r + os.sep) for r in system_roots())


TRIGRAPH = re.compile(rb"\?\?[=/'()!<>-]")


def trigraph_at(data):
    """The line of the first trigraph (`??=`, `??/`, ...) in `data`, the bytes of a file of the program's, or
    None. Clang reads them as written (C++17 has none), but a compiler run with -trigraphs or -std=c++14
    reads `??/` as a backslash and `??=` as `#`: a comment ended a line early, a directive that the text
    read here does not have (the fresh review of QUEUE items 89 to 95, 2026-12-18). So the program's
    text means one thing under every compiler only without them: refused anywhere, a comment's or a
    string's too (`"?\\?="` says the same where it must)."""
    m = TRIGRAPH.search(data)
    return data.count(b"\n", 0, m.start()) + 1 if m else None


def directive_marks(tokens):
    """Of `tokens` (libclang's, as written), each `#` or `%:` (its digraph) that the preprocessor may take
    for a directive's: no token but a comment before it on its line. A comment is a token to libclang and
    whitespace to the preprocessor, so `/* c */ #if` is a directive (the Fable review of 2026-12-18, 3:
    a `#` after a comment was not seen as first). This takes more than the preprocessor does (a `#`
    after a comment that began on a line before, behind other tokens, is not a directive), never less."""
    line = None
    for i, t in enumerate(tokens):
        if t.kind == ci.TokenKind.COMMENT:
            continue
        first, line = t.location.line != line, t.extent.end.line
        if first and t.spelling in ("#", "%:"):
            yield i, t


CONDITIONALS = ("if", "ifdef", "ifndef", "elif", "elifdef", "elifndef")
CONTRACTS = "__cpp_contracts"       # whether C++26's pre is the language's: it chooses only the shim


def _items(tu, f):
    """The file `f` as Clang lexes it: each directive, [its word, the identifiers on its lines, its line],
    and each line of code, ["", the identifiers on it, its line], in order (comments left out)."""
    data = open(f, "rb").read()
    lines = data.split(b"\n")
    toks = [t for t in tu.get_tokens(extent=tu.get_extent(f, (0, len(data)))) if t.kind != ci.TokenKind.COMMENT]
    starts = {i for i, _ in directive_marks(toks)}
    out, i = [], 0
    while i < len(toks):
        t = toks[i]
        if i in starts:
            end = t.location.line
            while end <= len(lines) and lines[end - 1].rstrip().endswith(b"\\"):
                end += 1        # (a directive continued on the next line)
            j = i + 1
            while j < len(toks) and toks[j].location.line <= end and j not in starts:
                j += 1
            words = [x.spelling for x in toks[i + 1:j]]
            out.append([words[0] if words else "", words[1:], t.location.line])
        else:
            j = i
            while j < len(toks) and toks[j].location.line == t.location.line and j not in starts:
                j += 1
            out.append(["", [x.spelling for x in toks[i:j]], t.location.line])
        i = j
    return out


# What <cassert>'s assert calls where its test fails, by the C libraries' names: code that names one is
# an assert, however it is spelled (the macro, assert_perror, a macro of the program's around it, a paste).
ASSERT_FAILS = ("__assert_fail", "__assert_rtn", "_assert", "__assert", "__assert2", "__assert_perror_fail", "_wassert")
NO_ASSERT = ("an assert (<cassert>'s macro): a build with NDEBUG compiles it away, and what follows would rest on a "
             "test not made; a proved class says what it needs with pre( ... ) or THROWS( ... ) (QUEUE 103, the owner, 2026-12-18)")


def compiler_chosen(tu, files, allowed=()):
    """Refused: in `files` (paths of the program's files the text is read from), what the compiler decides
    rather than the text. The prover reads the program as Clang preprocesses it, with no build's flags,
    and another compiler builds it (prove.sh's CXX, the adopter's build): where the text depends on which
    compiler, its version, its target or its flags, what is proved is of one program and what runs is
    another (the Fable review of 2c30391, finding 3: `#ifdef __clang__` around a typedef, `K = __GNUC__`).
    So, in those files:
    - no name of a macro the compiler defines itself (Clang's: its definition is in no file; the list is
      Clang's own, not written here), anywhere;
    - a conditional (`#if`, `#ifdef`, `#elif`, ...) tests only names its own file #defines, outside any
      conditional, on an earlier line, and no file #undefs (but pre, post and the contracts' flags); an
      #undef is of a name a file of the program's #defines (or pre, post), never a system header's, and,
      outside the contracts' shim, of one its own file #defines on an earlier line (a file ends only its own);
      in a conditional on __cpp_contracts, an #undef only of those; `allowed` (the macros the prover gives on the command
      line, pre and post) only in the shim `#ifndef pre` / `#define pre( condition )` / `#endif`: `#ifndef X / #define X 1 / #endif` is a default a
      build's -DX=0 overrides (the fresh review of QUEUE 97 to 102, F4), but for the file's include guard
      (its first directive `#ifndef X`, its second `#define X`, its last the `#endif` of the first);
    - an #include's operand names no macro the compiler defines (`#include NAME( __GNUC__ )`: F3);
    - no `assert`, in code, a #define or a conditional: a build with NDEBUG makes it nothing (QUEUE 103);
    - but for the contracts' shim: a conditional on __cpp_contracts, each of whose groups #defines or
      #undefs only pre, post, or a name with no body that nothing but such a group and its #undef names
      (STRONG_PRE_IS_NOTHING): pre( ... ) and post( ... ) are read by their words either way."""
    files = [os.path.realpath(f) for f in dict.fromkeys(files)]
    builtin = set()
    for m in tu.cursor.get_children():
        if m.kind == ci.CursorKind.MACRO_DEFINITION and m.location.file is None:
            builtin.add(m.spelling)
    builtin -= set(allowed) | {CONTRACTS}
    items = {f: _items(tu, f) for f in files}

    def tested(words):
        return [w for w in words if re.match(r"[A-Za-z_]\w*$", w) and w != "defined"]

    def groups(keys):
        """Each item of each file, with whether it is in a group a conditional on one of `keys` chooses: one
        that tests it, and every later group of the same #if (an #elif or #else after it)."""
        for f in files:
            shim = []
            for it in items[f]:
                word = it[0]
                if word in ("if", "ifdef", "ifndef"):
                    shim.append(bool(keys & set(tested(it[1]))))
                    yield f, it, any(shim[:-1])
                    continue
                if word in ("elif", "elifdef", "elifndef") and shim and keys & set(tested(it[1])):
                    shim[-1] = True
                if word == "endif" and shim:
                    shim.pop()
                    yield f, it, any(shim)
                    continue
                yield f, it, any(shim)
    def defaulted():
        """The names some file #defines only inside a conditional that tests the same name, not its guard."""
        out, kept = set(), set()
        for f in files:
            its = [it for it in items[f] if it[0]]
            guard = None
            if len(its) >= 3 and its[0][0] == "ifndef" and len(its[0][1]) == 1 and its[1][0] == "define" \
                    and its[1][1] == its[0][1] and its[-1][0] == "endif":
                depth = 0
                for n, it in enumerate(its):
                    depth += it[0] in ("if", "ifdef", "ifndef")
                    depth -= it[0] == "endif"
                    if depth == 0:
                        break
                guard = its[0][1][0] if n == len(its) - 1 else None
            stack = []
            for n, it in enumerate(its):
                if it[0] in ("if", "ifdef", "ifndef"):
                    stack.append(set() if (n == 0 and guard) else set(tested(it[1])))
                elif it[0] in ("elif", "elifdef", "elifndef") and stack:
                    stack[-1] |= set(tested(it[1]))
                elif it[0] == "endif" and stack:
                    stack.pop()
                elif it[0] == "define" and it[1]:
                    (out if any(it[1][0] in t for t in stack) else kept).add(it[1][0])
        return out - kept
    for f in files:     # (QUEUE 103, F5: the word, which a build's -DNDEBUG makes nothing, wherever it is written)
        for word, words, line in items[f]:
            if "assert" in words or "assert_perror" in words:
                raise Unsupported("%s:%d: %s" % (os.path.basename(f), line, NO_ASSERT))
    # A conditional on a name the prover gives on the command line (pre, post, prooc_pre: every reading
    # defines them, a build with no flag does not) only as the shim that makes the name nothing where it
    # is not yet a macro, `#ifndef pre` / `#define pre( condition )` / `#endif` and nothing else: then the
    # text after is the same either way. Any other (`#ifdef pre` choosing one class or another) is what a
    # build's flags choose (the Fable review of 2cf947c, finding 11). Until 2026-12-18 such a name could be
    # tested like a name a file defines.
    shims = set()
    for f in files:
        its = [it for it in items[f] if it[0]]
        for n in range(len(its) - 2):
            (w0, a0, l0), (w1, a1, _), (w2, _, _) = its[n], its[n + 1], its[n + 2]
            if w0 == "ifndef" and len(a0) == 1 and a0[0] in allowed and w1 == "define" and a1[:2] == [a0[0], "("] \
                    and a1[-1] == ")" and len(a1) in (3, 4) and w2 == "endif":
                shims.add((f, l0))
    plain, flags = set(), set()
    for f, (word, words, line), inside in groups({CONTRACTS}):
        if word == "define" and words:
            (flags if inside and words[0] not in ("pre", "post") else plain).add(words[0])
    flags -= plain
    dflt = defaulted() - set(allowed)
    plain -= dflt
    # A name a conditional tests is #defined in the same file, outside any conditional, on an earlier line,
    # and no file #undefs it: then the text the prover reads and the text a build compiles take one group,
    # whatever a build's -D says (the file's own #define comes after the flag's and wins) and whatever the
    # compiler (an #undef under __cpp_contracts made a name defined for Clang and not for g++ -fcontracts;
    # a #define after the test was a default a -D overrides: the fresh review of the fixes of 2026-12-18,
    # F1 and F2).
    before = {}
    tests = {w for f in files for (word, words, line) in items[f] if word in CONDITIONALS for w in tested(words)}
    own = {words[0] for f in files for (word, words, line) in items[f] if word == "define" and words}
    for f in files:
        its = [it for it in items[f] if it[0]]
        guard = len(its) >= 2 and its[0][0] == "ifndef" and len(its[0][1]) == 1 and its[1][0] == "define" \
            and its[1][1][:1] == its[0][1] and its[-1][0] == "endif"
        depth, seen = 0, set()
        for n, (word, words, line) in enumerate(its):
            if guard and n == 0:      # (the include guard's own test)
                before[(f, line)] = {words[0]}
                depth = 1
                continue
            if word in ("if", "ifdef", "ifndef", "elif", "elifdef", "elifndef"):
                before[(f, line)] = set(seen)
            if word in ("if", "ifdef", "ifndef"):
                depth += 1
            elif word == "endif":
                depth -= 1
            elif word == "define" and words and depth == (1 if guard else 0):
                seen.add(words[0])
            elif word == "undef" and words and words[0] not in own and words[0] not in ("pre", "post"):
                # (the Fable review of ba540b1, finding 2: `#undef UINT8_MAX` made the name the program's own
                # constant where the class stands, and the system's macro where it is read)
                raise Unsupported("%s:%d: #undef %s, a name no file of the program read here #defines: a system header's, "
                                  "the compiler's or a flag's, which means one thing before it and another after, and the "
                                  "prover reads the class behind headers of its own" % (os.path.basename(f), line, words[0]))
            elif word == "undef" and words and words[0] in tests and words[0] not in ("pre", "post") and words[0] not in flags:
                raise Unsupported("%s:%d: #undef %s, a name a conditional tests: what it chooses changed partway through "
                                  "the text, where the compiler's own names (__cpp_contracts) may choose" % (os.path.basename(f), line, words[0]))
    for f, (word, words, line), inside in groups({CONTRACTS} | flags):
        at = "%s:%d" % (os.path.basename(f), line)
        # A file ends only a macro of its own: one it #defines itself, on an earlier line. An #undef of another
        # file's macro, before an #include of a file whose own includes define it, made that file mean there what
        # it does not mean read alone, as it is proved (subject.same_wherever_included holds the #define the same
        # way; this was its gap, prover/README.md until 2026-12-31). Not in the contracts' shim, whose rule is its own.
        if word == "undef" and words and not inside and not any(w == "define" and ws[:1] == words[:1] and l < line for w, ws, l in items[f]):
            raise Unsupported("%s: #undef %s, a macro this file does not itself #define before it: another file's, which a "
                              "file included after it, whose own includes define it, would then not have: that file would "
                              "mean here what it does not mean read alone, as it is proved" % (at, words[0]))
        # And no other file read defines that name: `#define SPARE 1`, the same as another file's, then `#undef SPARE`
        # before an #include, kept the letter above and ended the other file's macro all the same (the review of
        # a81a8a1, U2; U1, the same of `pre`, outside the shim's conditional).
        if word == "undef" and words and not inside:
            for g in items:
                if g != f and any(w == "define" and ws[:1] == words[:1] for w, ws, _ in items[g]):
                    raise Unsupported("%s: #undef %s, a macro another file read here #defines too (%s): ending it here ends "
                                      "that file's, for a file included after: that file would mean here what it does not "
                                      "mean read alone, as it is proved" % (at, words[0], os.path.basename(g)))
        if word in ("", "define", "undef") or word not in CONDITIONALS:
            for w in (words if word in ("", "include", "include_next") else words[1:] if word == "define" else []):
                if w in builtin:
                    raise Unsupported("%s: %s, a macro the compiler defines: its value is the compiler's (which one, its "
                                      "version, its target, its flags), and the prover reads with Clang's while another "
                                      "compiler may build the program" % (at, w))
                if w in flags:
                    raise Unsupported("%s: %s, which is #defined only under __cpp_contracts: what the compiler chooses" % (at, w))
        if inside and not (word in ("else", "endif") or word in CONDITIONALS
                           or (word == "undef" and words and (words[0] in ("pre", "post") or words[0] in flags))
                           or (word == "define" and words and (words[0] in ("pre", "post") or words[0] in flags)
                               and (len(words) == 1 or (words[1] == "(" and words[-1] == ")" and ")" not in words[:-1])))):
            raise Unsupported("%s: in a conditional on __cpp_contracts, what is not a #define of pre, post or a flag with no "
                              "body: what the compiler chooses there is more than the contracts' shim" % at)
        if word in CONDITIONALS:
            for w in tested(words):
                if w in allowed:
                    if (f, line) in shims:
                        continue
                    raise Unsupported("%s: #%s tests %s, a name the prover defines on its command line and a build with no "
                                      "flag does not: only `#ifndef %s` / `#define %s( condition )` / `#endif` is read, the "
                                      "same text either way" % (at, word, w, w, w))
                if w in builtin:
                    raise Unsupported("%s: #%s tests %s, a macro the compiler defines: the compiler chooses what is read" % (at, word, w))
                if w in dflt:
                    raise Unsupported("%s: #%s tests %s, which a file #defines only where it is not yet defined: a "
                                      "default, which a build's -D%s overrides" % (at, word, w, w))
                if w in plain and w not in before.get((f, line), ()):
                    raise Unsupported("%s: #%s tests %s, which this file does not #define, outside a conditional, before "
                                      "the test: until then a build's -D%s chooses what is read" % (at, word, w, w))
                if w not in plain and w != CONTRACTS and w not in flags:
                    raise Unsupported("%s: #%s tests %s, which no file of the program read here defines: the compiler, a "
                                      "flag or a header not read decides it, and what is read here may not be what is "
                                      "compiled" % (at, word, w))

    no_declared(tu, files, allowed)


def sole_initializer(v, member=False):
    """Of a variable declared outside any class, (the expression its definition is made of, the number Clang
    evaluates it to, converted to the declared type); or (None, why not). THE RULE for a constant read as its
    value (reader.outer_constant, claims_reader's needed constant; the review of a81a8a1, 2026-12-31): it is
    read only from its own definition's initializer. The declaration read is the definition, and the one
    declaration of that name in all that is compiled: `extern const decltype( 568u ) PINT;` beside
    `extern const uint32_t PINT = 0;` in an included file was read as 568, a literal of its TYPE, and what
    was claimed of it PROVED, false of the C++. The expression is Clang's own answer
    (clang_Cursor_getVarDeclInitializer), never a walk of the declaration's children.
    A constant INSIDE a class is held to the same (`member`; the second review, 2026-12-31: `static const bool ON =
    2;` was read as 2, and is 1; `static const decltype( 1337u ) TOP;`, defined elsewhere as 4000000000u, as
    1337): its one declaration is the one in the class, which gives it its value there (C++ calls that a
    declaration, so it need not be a definition); one defined outside the class too is declared twice."""
    lib = ci.conf.lib
    if not getattr(lib, "_prooc_init", False):
        lib.clang_Cursor_getVarDeclInitializer.argtypes, lib.clang_Cursor_getVarDeclInitializer.restype = [ci.Cursor], ci.Cursor
        lib.clang_Cursor_Evaluate.argtypes, lib.clang_Cursor_Evaluate.restype = [ci.Cursor], ctypes.c_void_p
        lib.clang_EvalResult_getKind.argtypes, lib.clang_EvalResult_getKind.restype = [ctypes.c_void_p], ctypes.c_int
        lib.clang_EvalResult_isUnsignedInt.argtypes, lib.clang_EvalResult_isUnsignedInt.restype = [ctypes.c_void_p], ctypes.c_uint
        lib.clang_EvalResult_getAsUnsigned.argtypes, lib.clang_EvalResult_getAsUnsigned.restype = [ctypes.c_void_p], ctypes.c_ulonglong
        lib.clang_EvalResult_getAsLongLong.argtypes, lib.clang_EvalResult_getAsLongLong.restype = [ctypes.c_void_p], ctypes.c_longlong
        lib.clang_EvalResult_dispose.argtypes, lib.clang_EvalResult_dispose.restype = [ctypes.c_void_p], None
        lib._prooc_init = True
    tu = v.translation_unit
    counts = getattr(tu, "_prooc_var_counts", None)
    if counts is None:      # (each variable's declarations in all that is compiled, counted once a unit)
        counts = {}
        for c in tu.cursor.walk_preorder():
            if c.kind == ci.CursorKind.VAR_DECL:
                counts[c.get_usr()] = counts.get(c.get_usr(), 0) + 1
        tu._prooc_var_counts = counts
    n = counts.get(v.get_usr(), 0)
    if n != 1:
        return None, "it is declared %d times in what is compiled, and a constant is read from its one declaration, its definition" % n
    if not member and not v.is_definition():
        return None, "what declares it is not its definition"
    init = lib.clang_Cursor_getVarDeclInitializer(v)
    if init == lib.clang_getNullCursor():
        return None, "its definition gives it no value"
    init._tu = tu
    r = lib.clang_Cursor_Evaluate(v)
    if not r:
        return None, "Clang gives no value of it"
    try:
        if lib.clang_EvalResult_getKind(r) != 1:        # CXEval_Int
            return None, "it is not an integer"
        return init, (lib.clang_EvalResult_getAsUnsigned(r) if lib.clang_EvalResult_isUnsignedInt(r) else lib.clang_EvalResult_getAsLongLong(r))
    finally:
        lib.clang_EvalResult_dispose(r)


def no_declared(tu, files, names):
    """Refused: a declaration in `files` whose name is one of `names`, the macros the prover gives on the
    command line (`-Dpre(x)=`): the prover reads every `pre( x )` as nothing, and a build without that flag
    calls what is declared (`void (pre)( uint32_t v )`, the fresh review of QUEUE 97 to 102, F6)."""
    def walk(c):
        for d in c.get_children():
            f = d.location.file
            if f is None or real(f.name) not in files:
                continue
            if d.kind.is_declaration() and d.spelling in names:
                raise Unsupported("%s:%d: a declaration named %s, which the prover reads as its own macro (it erases "
                                  "`%s( ... )`) and a build calls" % (os.path.basename(f.name), d.location.line, d.spelling, d.spelling))
            walk(d)
    walk(tu.cursor)

TARGET = re.compile(r"__(SIZEOF_\w+|CHAR_BIT|BYTE_ORDER|CHAR_UNSIGNED)__$")


def target_differs(cxx):
    """Where the compiler `cxx` (prove.sh's CXX) and the Clang the prover reads with differ on the target:
    the size of each type both name (__SIZEOF_LONG__, __SIZEOF_SIZE_T__, ...), the bits of a char, whether
    a char is unsigned, the byte order. The model's widths are Clang's (`unsigned long` and `size_t` as
    its target has them): a list of each difference, empty where none (the Fable review of 2c30391,
    finding 7). What it does not cover: a build for another target than CXX's (prover/README.md)."""
    said = subprocess.run([cxx, "-dM", "-E", "-x", "c++", "-std=c++17", os.devnull], capture_output=True, text=True, check=True).stdout
    theirs = {m.group(1): m.group(2).strip() for m in re.finditer(r"^#define (\S+) ?(.*)$", said, re.M) if TARGET.match(m.group(1))}
    configure_libclang()
    tu = ci.Index.create().parse("prooc_target.cpp", args=["-x", "c++", "-std=c++17"] + builtin_args(),
                                 unsaved_files=[("prooc_target.cpp", "")], options=0x201)
    ours = {m.spelling: " ".join(t.spelling for t in list(m.get_tokens())[1:]) for m in tu.cursor.get_children()
            if m.kind == ci.CursorKind.MACRO_DEFINITION and m.location.file is None and TARGET.match(m.spelling)}
    return ["%s: %s %s, Clang %s" % (n, cxx, theirs.get(n, "(none)"), ours.get(n, "(none)")) for n in sorted(set(theirs) | set(ours))
            if (n in theirs and n in ours and theirs[n] != ours[n]) or (n == "__CHAR_UNSIGNED__" and (n in theirs) != (n in ours))]


if __name__ == "__main__":     # python clang_edge.py --target CXX: prove.sh, once a run
    import sys
    if sys.argv[1:2] != ["--target"] or len(sys.argv) != 3:
        sys.exit("usage: python clang_edge.py --target CXX")
    differs = target_differs(sys.argv[2])
    for d in differs:
        print("prover: the target: %s" % d, file=sys.stderr)
    sys.exit(1 if differs else 0)
