"""What the prover accepts of a C++ file's text, below its syntax: its bytes, its preprocessor lines, and
its tokens, each by a list; anything not on a list is refused (prover/README.md, *What a file read may
be written with*; `python accepted.py --table` prints the lists as the README shows them, and
test_prooc.py holds the two the same).

Every file of the program read (the file a class or function is read from, and every file of the
program's it includes: not a system header, not a header of the prover's own, known by its bytes) is
held to it whole (`program_file`), and so is every claims file (`claims_file`, with only `#include` of
the directives). What each directive and each macro use then means is the readers' to check:
`clang_edge.compiler_chosen` (the names a conditional may test), `subject.no_program_macros` (the macros
the text read may use, of SYSTEM_MACROS), `claims_reader.grammar` (what a claims file may include and
declare). Why: a file's text means one thing to Clang, which the prover reads with, to the compiler
that builds it, and to a person who reviews it, only in the forms listed here; a refusal for each form a
review found (trigraphs, a compiler's macros, a directive after a comment) left the next form unread.
"""

import os
import re
import sys

import clang.cindex as ci

from clang_edge import NO_ASSERT, Unsupported, directive_marks, in_system, real, trigraph_at

# -- bytes --------------------------------------------------------------------------------------------
# UTF-8; a line ends with a newline alone; no control character but the tab; no trigraph (`??=`: a
# compiler run with -trigraphs reads another character); a character beyond ASCII only in a comment,
# and none of the characters that reorder or hide text as an editor shows it (FORMATTING).
FORMATTING = {0x200B, 0x200C, 0x200D, 0x200E, 0x200F, 0x2028, 0x2029, 0x202A, 0x202B, 0x202C, 0x202D, 0x202E,
              0x2060, 0x2061, 0x2062, 0x2063, 0x2064, 0x2066, 0x2067, 0x2068, 0x2069, 0xFEFF, 0x00AD, 0x034F, 0x180E}
# and these ranges, whole: variation selectors, and the tag characters (the review of QUEUE 104, 11)
FORMATTING_RANGES = [(0xFE00, 0xFE0F), (0xE0000, 0xE007F), (0xE0100, 0xE01EF)]


def hidden(c):
    return c in FORMATTING or any(a <= c <= b for a, b in FORMATTING_RANGES)

# -- preprocessor lines -------------------------------------------------------------------------------
# A line is a directive where its first token, comments aside, is `#` (clang_edge.directive_marks). Each
# must be the whole line, as one of these (a trailing `//` or one-line `/* */` comment allowed); every
# other directive (`#if`, `#elif`, `#line`, `# 1 "x"`, `#pragma` but once, `#error`, `#include_next`,
# `#embed`, `#import`, ...), and a directive by `%:`, is refused.
NAME = r"[A-Za-z_][A-Za-z0-9_]*"
HEADER = r"[A-Za-z0-9_./+-]+"
END = r"[ \t]*(?://.*|/\*(?:(?!\*/).)*\*/[ \t]*)?$"
DIRECTIVES = {
    "include": (r"#[ \t]*include[ \t]*(?:<%s>|\"%s\")" % (HEADER, HEADER) + END,
                "a header by its name as written, `<H>` or `\"F\"` (no macro for it); read too, or refused, where it is "
                "the program's; in a claims file, a system header, a file of the set, a header a `needs` line of a member of the set names, or a header of the prover's own"),
    "pragma": (r"#[ \t]*pragma[ \t]+once" + END, "`#pragma once` alone: an include guard"),
    "define": (r"#[ \t]*define[ \t]+%s(?:\([ \t]*(?:%s(?:[ \t]*,[ \t]*%s)*(?:[ \t]*,[ \t]*\.\.\.)?|\.\.\.)?[ \t]*\))?(?:[ \t].*)?$" % (NAME, NAME, NAME),
               "a macro of the program's, its body held to these lists, with no `#` or `##` in it (what it makes "
               "is then only tokens a list has held); where a class is read where it stands, its uses in the text "
               "read refused but for the contracts' shim (subject.no_program_macros); a name tested by a "
               "conditional (clang_edge.compiler_chosen)"),
    "undef": (r"#[ \t]*undef[ \t]+%s" % NAME + END, "a macro of the program's ended"),
    "ifdef": (r"#[ \t]*ifdef[ \t]+%s" % NAME + END, "a conditional on one name, which a file read defines (clang_edge.compiler_chosen)"),
    "ifndef": (r"#[ \t]*ifndef[ \t]+%s" % NAME + END, "the same, or an include guard"),
    "else": (r"#[ \t]*else" + END, "a conditional's other group"),
    "endif": (r"#[ \t]*endif" + END, "a conditional's end"),
}
CLAIMS_DIRECTIVES = ("include",)       # (claims_reader.grammar: of what)
# A line spliced to the next (`\` at its end) only on a #define's lines, or inside a `/* */` comment
# where it joins no `*` to a `/`: in code or a `//` comment it makes the next line other than it looks.

# -- tokens ------------------------------------------------------------------------------------------
# libclang's kinds: a comment (held by its bytes, above), a punctuation, a keyword, an identifier, a literal.
PUNCTUATION = {"{", "}", "[", "]", "(", ")", ";", ":", "::", "...", "?", ".", "->", "~", "!", "+", "-", "*", "/",
               "%", "^", "&", "|", "=", "+=", "-=", "*=", "/=", "%=", "^=", "&=", "|=", "==", "!=", "<", ">", "<=",
               ">=", "&&", "||", "<<", ">>", "<<=", ">>=", "++", "--", ","}
# `#` only as a directive's mark: no `#` (a string made of an argument) or `##` (a name pasted together,
# which no list of this file sees: `__` `GNUC` `__` made `__GNUC__`, the review of QUEUE 104, 3) in a #define
DIRECTIVE_PUNCTUATION = {"#"}
# An attribute: `[[maybe_unused]]` alone (on a parameter: a warning not given, nothing compiled otherwise),
# and `alignas( N )`, N a number written (an array's alignment, which a window `aligned<N>` needs; the
# standard's, which every compiler lays out alike). Any other (`[[gnu::const]]`, which GCC acts on and the
# reading does not; `alignas( T )`) is refused, with comments between its brackets or not (the review of
# QUEUE 104, 1 and 2).
ATTRIBUTES = {"maybe_unused"}
# C++17's keywords, but `asm`, `register`, `export` and the alternative spellings (`and`, `not`, ...): no
# compiler's own (`__attribute__`, `__asm__`, `__builtin_*`, `_Pragma`, `__restrict`, `__declspec`, ...).
KEYWORDS = {"alignas", "alignof", "auto", "bool", "break", "case", "catch", "char", "char16_t", "char32_t", "class",
            "const", "constexpr", "const_cast", "continue", "decltype", "default", "delete", "do", "double",
            "dynamic_cast", "else", "enum", "explicit", "extern", "false", "float", "for", "friend", "goto", "if",
            "inline", "int", "long", "mutable", "namespace", "new", "noexcept", "nullptr", "operator", "private",
            "protected", "public", "reinterpret_cast", "return", "short", "signed", "sizeof", "static",
            "static_assert", "static_cast", "struct", "switch", "template", "this", "thread_local", "throw", "true",
            "try", "typedef", "typeid", "typename", "union", "unsigned", "using", "virtual", "void", "volatile",
            "wchar_t", "while"}
# An identifier: ASCII letters, digits and `_`; none reserved to the compiler (a `__` in it, or `_` and a
# capital first) but these two; none a later standard makes a keyword; none a compiler's GNU mode defines.
IDENTIFIER = re.compile(r"[A-Za-z_][A-Za-z0-9_]*$")
RESERVED_ACCEPTED = {"__VA_ARGS__": "a #define's own arguments",
                     "__cpp_contracts": "the contracts' shim's one test (clang_edge.compiler_chosen)"}
IDENTIFIERS_REFUSED = {"char8_t", "concept", "consteval", "constinit", "co_await", "co_return", "co_yield", "requires",
                       "import", "module", "contract_assert", "linux", "unix"}
# A literal: a number in decimal or hex, its suffix `u`, `l`, `ll` (either case, in either order); a decimal
# fraction; a character or a string of printable ASCII, with only the escapes \n \t \0 \\ \' \" (a
# character may be wide, `L'x'`). No octal, binary, digit separator, exponent, suffix of the program's own,
# prefix (u8, u, U, R), raw string, or other escape.
LITERALS = [
    (re.compile(r"(?:0|[1-9][0-9]*|0[xX][0-9a-fA-F]+)(?:[uU](?:ll|LL|[lL])?|(?:ll|LL|[lL])[uU]?)?$"), "an integer"),
    (re.compile(r"[0-9]+\.[0-9]+$"), "a decimal fraction"),
    (re.compile(r"L?'(?:[ -&(-\[\]-~]|\\[nt0\\'\"])'$"), "a character"),
    (re.compile(r"\"(?:[ !#-\[\]-~]|\\[nt\\'\"]|\\0(?![0-7]))*\"$"), "a string"),       # (`\012` is one character, octal)
]

# -- macros, in the text read ------------------------------------------------------------------------
# A macro of a system header used in the text read (subject.no_program_macros) or in a claim
# (claims_reader.grammar): only these, each the same whatever the build's flags: a constant of <cstdint> or
# <climits>; and <endian.h>'s byte orders, which the reader reads as swaps or as the number (reader.SWAPS,
# KEEPS), of the byte order prove.sh holds the same in Clang and $CXX (clang_edge.target_differs). Any
# other (`assert`, which a build with NDEBUG makes nothing; `errno`; `NULL`) is refused there.
SYSTEM_MACROS = {"INT8_MAX", "INT8_MIN", "INT16_MAX", "INT16_MIN", "INT32_MAX", "INT32_MIN", "INT64_MAX", "INT64_MIN",
                 "UINT8_MAX", "UINT16_MAX", "UINT32_MAX", "UINT64_MAX", "SIZE_MAX", "PTRDIFF_MAX", "PTRDIFF_MIN",
                 "INT_MAX", "INT_MIN", "UINT_MAX", "CHAR_BIT",
                 "htobe16", "htobe32", "htobe64", "be16toh", "be32toh", "be64toh",
                 "htole16", "htole32", "htole64", "le16toh", "le32toh", "le64toh",
                 "stdout", "stderr"}     # (<cstdio>'s streams, which glibc #defines as themselves: written to before an end)


def refuse(path, line, why):
    raise Unsupported("%s:%d: %s (prover/README.md, What a file read may be written with)" % (path, line, why))


def no_bytes(path, data, comments):
    """Refused: bytes outside the list above. `comments`: each comment's [start, end) offsets."""
    try:
        text = data.decode("utf-8")
    except UnicodeDecodeError as e:
        refuse(path, data.count(b"\n", 0, e.start) + 1, "not UTF-8")
    at = trigraph_at(data)
    if at is not None:
        refuse(path, at, "a trigraph (`??` and one of =/'()!<>-), which a compiler run with -trigraphs reads as another character")
    for m in re.finditer(rb"[\x00-\x08\x0b-\x1f\x7f]", data):
        refuse(path, data.count(b"\n", 0, m.start()) + 1, "the control character %r: a line ends with a newline alone, and no "
               "control character but a tab is in a file read" % m.group(0))
    for m in re.finditer(rb"[\x80-\xff]+", data):
        line = data.count(b"\n", 0, m.start()) + 1
        if not any(a <= m.start() and m.end() <= b for a, b in comments):
            refuse(path, line, "a character beyond ASCII outside a comment")
        if any(hidden(ord(ch)) for ch in m.group(0).decode("utf-8")):
            refuse(path, line, "a character that reorders or hides text as an editor shows it (U+202E and its kind)")
    return text


def directive_lines(data, toks):
    """Each directive of the file: (its first line, its last, the word after its #, the token's spelling of its mark)."""
    lines = data.split(b"\n")
    for i, t in directive_marks(toks):
        first = last = t.location.line
        while last <= len(lines) and lines[last - 1].endswith(b"\\"):
            last += 1
        nxt = toks[i + 1].spelling if i + 1 < len(toks) and toks[i + 1].location.line == first else ""
        yield first, last, nxt, t.spelling


def check(tu, path, words):
    """Refused: in the file `path` of `tu` (parsed by Clang), whatever is not on the lists, with the
    directives `words` (of DIRECTIVES) accepted."""
    data = open(path, "rb").read()
    toks = list(tu.get_tokens(extent=tu.get_extent(path, (0, len(data)))))
    comments = [(t.extent.start.offset, t.extent.end.offset) for t in toks if t.kind == ci.TokenKind.COMMENT]
    no_bytes(path, data, comments)
    lines = data.split(b"\n")
    on_directive, defines = set(), set()
    marks = {t.extent.start.offset for _, t in directive_marks(toks)}
    for first, last, word, mark in directive_lines(data, toks):
        if mark != "#":
            refuse(path, first, "a directive by `%s`, the digraph of `#`" % mark)
        if word not in words:
            refuse(path, first, "`#%s`: a directive not on the list (%s)" % (word, ", ".join("#" + w for w in words)))
        text = b"\n".join(lines[first - 1:last]).decode("utf-8")
        if not re.match(DIRECTIVES[word][0], text.lstrip(" \t"), re.S if word == "define" else 0):
            refuse(path, first, "`#%s` not in its listed form: %s" % (word, text.strip()[:80]))
        if word != "define" and last != first:
            refuse(path, first, "`#%s` continued on the next line" % word)
        on_directive.update(range(first, last + 1))
        if word == "define":
            defines.update(range(first, last + 1))
    for m in re.finditer(rb"\\[ \t]*\n", data):     # (`\` and spaces at a line's end splices it too)
        line = data.count(b"\n", 0, m.start()) + 1
        block = next(((a, b) for a, b in comments if a <= m.start() < b), None)
        if block is not None and data[block[0]:block[0] + 2] == b"/*":
            if data[m.start() - 1:m.start()] == b"*" and data[m.end():m.end() + 1] == b"/":
                refuse(path, line, "a line spliced to the next where it makes `*/`, a comment's end the text does not show")
            continue
        if block is not None or line not in defines:
            refuse(path, line, "a line spliced to the next (`\\` at its end) %s: the next line is then other than it looks"
                   % ("in a `//` comment" if block is not None else "outside a #define"))
    for t in toks:
        k, s, line = t.kind, t.spelling, t.location.line
        if k == ci.TokenKind.COMMENT:
            continue
        if k == ci.TokenKind.PUNCTUATION:
            if s not in PUNCTUATION and not (s in DIRECTIVE_PUNCTUATION and t.extent.start.offset in marks):
                refuse(path, line, "`%s`, a punctuation not on the list (no digraph, no `<=>`, `.*`, `->*`; `#` and `##` only "
                       "on a directive's lines)" % s)
        elif k == ci.TokenKind.KEYWORD:
            if s not in KEYWORDS:
                refuse(path, line, "`%s`, a keyword not on the list (C++17's, but asm, register, export and the "
                       "alternative spellings; no compiler's own)" % s)
        elif k == ci.TokenKind.IDENTIFIER:
            if not IDENTIFIER.match(s):
                refuse(path, line, "`%s`, an identifier of other than ASCII letters, digits and `_`" % s)
            if (("__" in s or re.match(r"_[A-Z]", s)) and s not in RESERVED_ACCEPTED) or s in IDENTIFIERS_REFUSED:
                refuse(path, line, "`%s`, a name reserved to the compiler, a later standard's keyword, or one a "
                       "compiler defines: what it means is the compiler's" % s)
        elif k == ci.TokenKind.LITERAL:
            if not any(r.match(s) for r, _ in LITERALS):
                refuse(path, line, "`%s`, a literal not in a listed form (%s)" % (s[:40], "; ".join(w for _, w in LITERALS)))
        else:
            refuse(path, line, "`%s`, a token of no kind listed" % s)
    code = [t for t in toks if t.kind != ci.TokenKind.COMMENT]
    for i, t in enumerate(code):
        if t.spelling == "[" and i + 1 < len(code) and code[i + 1].spelling == "[":
            if [x.spelling for x in code[i + 2:i + 5]] not in [[a, "]", "]"] for a in ATTRIBUTES]:
                refuse(path, t.location.line, "an attribute not on the list (%s): what the compiler does with it, the reading "
                       "does not" % ", ".join("[[%s]]" % a for a in sorted(ATTRIBUTES)))
        if t.spelling == "alignas" and not (len(code) > i + 3 and code[i + 1].spelling == "(" and code[i + 3].spelling == ")"
                                            and re.match(r"[1-9][0-9]*$", code[i + 2].spelling)):
            refuse(path, t.location.line, "`alignas` not in its listed form, `alignas( N )` with N a number written")
    # a macro of a system header used here: only SYSTEM_MACROS (where `tu` keeps its macros: each is parsed so
    # that holds this file, as well as where the class is read, subject.compiler_free and claims.py)
    for c in tu.cursor.get_children():
        if c.kind == ci.CursorKind.MACRO_INSTANTIATION and c.location.file is not None \
                and real(c.location.file.name) == real(path):
            d = c.referenced
            if d is not None and d.location.file is not None and in_system(d.location) and c.spelling not in SYSTEM_MACROS:
                refuse(path, c.location.line, NO_ASSERT if c.spelling in ("assert", "assert_perror") else
                       "the macro %s, a system header's not listed (SYSTEM_MACROS)" % c.spelling)


def program_file(tu, path):
    """Refused: in a file of the program read, whatever is not on the lists."""
    check(tu, path, tuple(DIRECTIVES))


def claims_file(tu, path):
    """Refused: in a claims file, whatever is not on the lists, and every directive but #include."""
    check(tu, path, CLAIMS_DIRECTIVES)


def table():
    """The lists, as prover/README.md shows them."""
    out = ["| Of a file read | Accepted |", "| --- | --- |",
           "| bytes | UTF-8; a line ends with a newline alone; no control character but the tab; no trigraph; a "
           "character beyond ASCII only in a comment, and none of U+%s, nor of U+%s |" % (", U+".join("%04X" % c for c in sorted(FORMATTING)),
           ", U+".join("%04X to U+%04X" % r for r in FORMATTING_RANGES)),
           "| a line spliced to the next (`\\` at its end, spaces after it or not) | on a `#define`'s lines; in a `/* */` comment where it makes no `*/` |"]
    for w, (_, what) in DIRECTIVES.items():
        out.append("| `#%s` | %s%s |" % (w, what, "" if w in CLAIMS_DIRECTIVES else " (not in a claims file)"))
    out += ["| any other directive, or `%:` for `#` | refused |",
            "| punctuation | %s; `#` only as a directive's mark (no `#` or `##` in a `#define`) |" % " ".join("`%s`" % p for p in sorted(PUNCTUATION)),
            "| keywords | %s |" % " ".join("`%s`" % k for k in sorted(KEYWORDS)),
            "| identifiers | ASCII letters, digits and `_`; none with `__` in it or `_` and a capital first but %s; not %s |"
            % (", ".join("`%s` (%s)" % kv for kv in RESERVED_ACCEPTED.items()), ", ".join("`%s`" % i for i in sorted(IDENTIFIERS_REFUSED))),
            "| attributes | %s, and `alignas( N )` with N a number written; no other |" % ", ".join("`[[%s]]`" % a for a in sorted(ATTRIBUTES)),
            "| literals | %s |" % "; ".join(w for _, w in LITERALS) + " (forms in `accepted.LITERALS`)",
            "| a system header's macro, in a file read | %s |" % " ".join("`%s`" % m for m in sorted(SYSTEM_MACROS))]
    return "\n".join(out) + "\n"


if __name__ == "__main__":
    if sys.argv[1:] != ["--table"]:
        sys.exit("usage: python accepted.py --table")
    sys.stdout.write(table())
