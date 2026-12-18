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
        for c in tu.cursor.walk_preorder():
            if c.kind == ci.CursorKind.INCLUSION_DIRECTIVE and c.get_included_file() is not None:
                path = os.path.realpath(c.get_included_file().name)
                if path.endswith(os.sep + c.spelling):
                    roots.add(path[:-len(c.spelling) - 1])
        _ROOTS.extend(sorted(roots) or ["/nonexistent"])
    return _ROOTS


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
    string's too (`"?\?="` says the same where it must)."""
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
