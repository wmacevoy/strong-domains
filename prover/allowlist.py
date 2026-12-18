#!/usr/bin/env python3
"""allowlist.py: what a proof file may say, checked before Lean runs on it (docs/QUEUE.md item 78;
prover/README.md, *What a proof file may say*).

    allowlist.py --commands FILE [--any-import] PROOF.lean...

FILE is the words at which Lean begins a command (Commands.lean prints them). A proof file may hold
comments; a header of `import`s, each of the prover's library or of a module another check made (its
text gen/M.lean or proofs/M.lean here); and commands that begin with `theorem`, `def`, `abbrev`, `open`,
`namespace`, `section`, `end`, `variable`, `include`, `set_option` (of OPTIONS) and attributes (of
ATTRIBUTES, by `@[...]` or `attribute [...]`). Every other command, and every other word of FILE, is
refused wherever it stands: Lean may begin a command at any word, not only at a line's start. With
--any-import, an import is not looked for here (a consumer's files read where its gen/ is not).
Prints each refusal, `FILE:LINE: refused: why`; exit 1 if there is any, 0 if none.

How it reads the file without Lean's elaboration, or its parser: comments are found exactly as Lean's
whitespace and comment-body functions find them (nested `/- -/`, doc comments `/--` and `/-!`, `--` to
the line's end) and blanked. Lean looks for one only between tokens, where a token before may have
taken its first character (`<--` is `<-` and `-`, `//-` is `//` and `-`): so a `--` or `/-` that
does not stand after a space, a line's end, the file's start or a comment's end is refused, and every
one taken for a comment here is one to Lean too. Everything else is read as code, so a refused word in it is refused
even where Lean would not see it (inside a name, say). Only what Lean reads as other than code could
hide a word from that, so each such form is refused or made code: a string literal (`"`: refused, with
it `s!"..."` and `r"..."`); a name in «» (a name, so no word in it is a keyword, and it ends at its
`»`, after which Lean may begin a word; only letters,
digits, spaces, `_` and `·` in it, so that `'«'`, a character, which would else seem to open one, is
refused); a character literal holds one character between its quotes, so no comment's mark, nor any
word, can be made of it.
"""
import re
import sys

LIBRARY = {"ProocCore", "Prooc", "Network", "NetworkFacts", "Frames", "Cxx"}
# the commands a proof may begin (`@[`, `attribute` and `set_option` with what follows them read
# below); `/--` and `/-!` are comments, blanked before. `lemma` is no command of Lean without Mathlib.
COMMANDS = {"import", "theorem", "def", "abbrev", "open", "namespace", "section", "end", "variable",
            "include", "set_option", "attribute", "@[", "/--", "/-!",
            # `seal` and `unseal` make a definition irreducible or not, and run nothing; listed since a
            # term's constructor is often named `seal` (`.seal`), and a word after a lone `.` is read as
            # a command where Lean resumes after an error there
            "seal", "unseal"}
# `$` and `?` begin no command a file can hold: an antiquotation outside a quotation is an error, and
# `?` begins only `binder_predicate` (refused); as terms they are Lean's (`f $ x`, `?_`).
NOT_COMMANDS = {"$", "?"}
# A term or tactic of Lean's that runs a term of the proof's own as a program, or reads the world
# (Lean 4.36.0's builtin elaborators that call `evalTerm`/`evalConst` on the syntax they are given, or
# open a file or a socket): `run_tac`, `by_elab` (whose program, typed by a `TacticM` the file could
# declare, is handed Lean's own state), `include_str`, `idbg`. Refused wherever they stand.
TERMS = {"run_tac", "by_elab", "include_str", "idbg"}
# What lets a proof assume, or hand to compiled code, what the kernel has not checked: refused wherever it
# stands, a dotted name's last part too (`Lean.ofReduceBool`). The audit refuses each after Lean, but Lean
# runs before it: a `sorry` of `Unit = IO.RealWorld` makes a world, and `native_decide` then runs IO of
# the proof's own while Lean checks the file (the fresh review of QUEUE items 89 to 95, 2026-12-18).
UNCHECKED = {"sorry", "admit", "sorryAx", "native_decide", "native", "ofReduceBool", "ofReduceNat"}
ATTRIBUTES = {"simp", "reducible", "irreducible"}
OPTIONS = {"maxHeartbeats", "maxRecDepth", "linter.unusedSimpArgs", "linter.unusedVariables"}
IDENT_REST = re.compile(r"[A-Za-z0-9_'!?]")
WORD = re.compile(r"[A-Za-z0-9_'!?]*")


def blank(text):
    """(the text with every comment blanked, as Lean finds comments, newlines kept so that lines are as
    they were; and refusals, as (line, why)): of a string literal, a «» name that is not a plain word,
    and a comment not ended. Past a refusal the reading is a best guess: the file is refused anyway."""
    out = list(text)
    refused = []
    i, n = 0, len(text)
    ended = 0           # where the last comment ended

    def line(at):
        return text.count("\n", 0, at) + 1

    while i < n:
        c = text[i]
        if (text.startswith("--", i) or text.startswith("/-", i)) and not (i == 0 or i == ended or text[i - 1] in " \n\r"):
            # Lean looks for a comment only between tokens, and a token before may take its first
            # character: `x <-- y` is `<-` and `- y` to Lean, code (the Fable review of 2026-12-18, 6). So
            # a comment here begins only after Lean's whitespace (a space, a line's end), the file's
            # start or another comment's end, where no token can reach into it.
            refused.append((line(i), "`%s` right after `%s`: Lean may read its first character as part of the token before "
                                     "it (`<--` is `<-` and `-`), and then what follows as code; begin a comment after a space"
                            % (text[i:i + 2], text[i - 1])))
        if text.startswith("--", i):
            j = text.find("\n", i)
            j = n if j < 0 else j
        elif text.startswith("/-", i):
            start = i
            j = i + (3 if i + 2 < n and text[i + 2] in "-!" else 2)        # a doc comment's body begins after `/--` or `/-!`
            depth = 1
            while depth:
                if j >= n:
                    refused.append((line(start), "a comment that does not end"))
                    break
                if text.startswith("-/", j):
                    depth, j = depth - 1, j + 2
                elif text.startswith("/-", j):
                    depth, j = depth + 1, j + 2
                else:
                    j += 1
            i = start
        elif c == '"':
            refused.append((line(i), "a string literal: a proof has none, and one could hide words from this reading"))
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            j = min(j + 1, n)
        elif c == "«":
            m = re.compile(r"«[A-Za-z0-9_· ]+»").match(text, i)
            if not m:
                refused.append((line(i), "a name in «» that is not letters, digits, spaces, _ and ·"))
                i += 1
                continue
            for k in range(i + 1, m.end() - 1):    # a name, whatever it says: no word in it is a keyword
                out[k] = "x"
            i = m.end()
            continue
        else:
            i += 1
            continue
        for k in range(i, j):
            if out[k] != "\n":
                out[k] = " "
        if text.startswith("--", i) or text.startswith("/-", i):
            ended = j
        i = j
    return "".join(out), refused


def dotted(code, q):
    """Whether the `.` at q is inside a name Lean reads whole (`Network.Ops.seal`, `«w».seal`): each
    part before it a run of name characters that begins with a letter or `_`, or a «» name, back to
    one that nothing of a name stands before. Not after a number (`1.macro`: Lean reads `1.`, then
    the word), `..`, `)` or anything else, where Lean may begin a new token."""
    while True:
        if q > 0 and code[q - 1] == "»":
            start = code.rfind("«", 0, q - 1)
            if start < 0:
                return False
        else:
            start = q
            while start > 0 and IDENT_REST.match(code[start - 1]):
                start -= 1
            if start == q or not re.match(r"[A-Za-z_]", code[start]):
                return False
        if start > 0 and code[start - 1] == ".":
            q = start - 1
            continue
        return start == 0 or not (IDENT_REST.match(code[start - 1]) or code[start - 1] in "«»")


def at(code, word):
    """Each place Lean may read `word` as a token in `code`, and some more: an occurrence is passed
    over only where Lean would read it as part of a name. Before a word, that is a run of name
    characters that begins with a letter or `_` (a run that begins with a digit or a quote may be a
    number or a character, after which Lean begins a new token; a «» name ends at its `»`), or a `.`
    inside a dotted name (`dotted`); after it, any name character."""
    for m in re.finditer(re.escape(word), code):
        p, e = m.start(), m.end()
        if re.match(r"[A-Za-z_]", word):
            k = p
            while k > 0 and IDENT_REST.match(code[k - 1]):
                k -= 1
            if k < p and re.match(r"[A-Za-z_]", code[k]):
                continue
            if p > 0 and code[p - 1] == "." and dotted(code, p - 1):
                continue
            if e < len(code) and IDENT_REST.match(code[e]):
                continue
        yield p


def check(path, text, commands, any_import, exists):
    """The refusals of one proof file, as (line, why)."""
    code, found = blank(text)

    def line(p):
        return code.count("\n", 0, p) + 1

    for word in sorted(commands - COMMANDS - NOT_COMMANDS):
        for p in at(code, word):
            found.append((line(p), "`%s`: a command a proof may not say (it may say %s)" % (word, ", ".join(sorted(COMMANDS - {"/--", "/-!"})))))
    for word in sorted(TERMS):
        for p in at(code, word):
            found.append((line(p), "`%s`: Lean runs a term of the proof's own as a program there, or reads the world" % word))
    for word in sorted(UNCHECKED):
        for m in re.finditer(r"(?<![A-Za-z0-9_'!?])%s(?![A-Za-z0-9_'!?])" % re.escape(word), code):
            found.append((line(m.start()), "`%s`: what the kernel has not checked, which Lean may run as a program before the audit" % word))
    for word in ("prelude", "module"):
        for p in at(code, word):
            found.append((line(p), "`%s`: a header a proof may not have" % word))
    # attributes, of a declaration or of the `attribute` command
    for word, opening in (("@[", ""), ("attribute", "[")):
        for p in at(code, word):
            q = p + len(word)
            while q < len(code) and code[q].isspace():
                q += 1
            if not code.startswith(opening, q):
                found.append((line(p), "`attribute` not followed by `[`"))
                continue
            q += len(opening)
            close = code.find("]", q)
            inside = code[q:close] if close >= 0 else code[q:]
            names = set(re.findall(r"[^\s,\-←]+", inside))
            if close < 0 or names - ATTRIBUTES:
                found.append((line(p), "an attribute not on the list (%s): %s" % (", ".join(sorted(ATTRIBUTES)), " ".join(sorted(names - ATTRIBUTES)) or "not closed")))
    for p in at(code, "set_option"):
        m = re.compile(r"set_option\s+([A-Za-z_][A-Za-z0-9_.]*)\s+(\d+|true|false)(?![A-Za-z0-9_'!?.])").match(code, p)
        if not m or m.group(1) not in OPTIONS:
            found.append((line(p), "a set_option not on the list (%s): %s" % (", ".join(sorted(OPTIONS)), code[p:code.find("\n", p)].strip())))
    # the header: `import`s alone, before anything else
    header = re.compile(r"(?:\s*import(?:[ \t]+[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*)+[ \t]*(?=\n|$))*").match(code).end()
    for p in at(code, "import"):
        if p >= header:
            found.append((line(p), "an import past the header, or one not read here"))
    if not any_import:
        for m in re.finditer(r"[A-Za-z_][A-Za-z0-9_.]*", code[:header]):
            name = m.group(0)
            if name != "import" and name not in LIBRARY and not exists(name):
                found.append((line(m.start()), "import %s: not the prover's library, nor a module another check made (gen/ or proofs/ here)" % name))
    return sorted(set(found))


def main(argv):
    commands, any_import, files = None, False, []
    i = 0
    while i < len(argv):
        if argv[i] == "--commands":
            commands = set(w for w in open(argv[i + 1], encoding="utf-8").read().split("\n") if w)
            i += 2
        elif argv[i] == "--any-import":
            any_import, i = True, i + 1
        else:
            files.append(argv[i])
            i += 1
    if not commands or not files:
        print("allowlist: cannot start: give --commands FILE (Commands.lean's words) and the proof files", file=sys.stderr)
        return 2

    def exists(m):
        import os
        rel = m.replace(".", "/") + ".lean"
        return os.path.isfile(os.path.join("gen", rel)) or os.path.isfile(os.path.join("proofs", rel))

    bad = 0
    for path in files:
        try:
            text = open(path, "rb").read().decode("utf-8")
        except UnicodeDecodeError:
            print("%s:1: refused: not UTF-8" % path)
            bad += 1
            continue
        for n, why in check(path, text, commands, any_import, exists):
            print("%s:%d: refused: %s" % (path, n, why))
            bad += 1
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
