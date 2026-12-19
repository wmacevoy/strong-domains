"""A statement's parts, by its own tokens (docs/QUEUE.md items 125 and 127; the Fable review of ba540b1,
findings 7 and 9). libclang gives a statement's parts as a list of children, with no names: an
`if ( c ) a else b` and an `if ( init; c ) a` both have three, and the init-statement of a range-for
has no cursor at all. So no reader takes a statement's children by their place in that list. `statement.parts`
names them from the tokens: the statement's tokens that lie in no child are its own words, and they
must be exactly the words of one of the kind's listed shapes, each child where the shape has a part.
A token no child covers and no shape has (a part libclang gave no cursor), a child with no token of
its own (a part C++ made unasked), a kind not listed: each is `Unread`, and the reader refuses.

Every reader asks here before it reads a statement by its parts, and claims_reader.held asks of every
statement under every body read, whoever read it. `python statement.py --table` prints the list as
prover/README.md shows it. Expressions are not here: their parts are read by each reader's own rules
and held by claims_reader.NO_DROP."""
import sys

import clang.cindex as ci

K = ci.CursorKind


class Unread(Exception):
    """A statement that is not of a listed shape: its message says what was found."""


# Each kind's shapes: its own words in order, `#name` a part (one child), `;?` a `;` that may stand
# there (after a part that is an expression, where Clang's extent of the statement holds it). FOR_STMT,
# COMPOUND_STMT and DECL_STMT are read by functions of their own (below): their shapes here are for the table.
SHAPES = {
    K.IF_STMT: ("if ( #condition ) #then ;?", "if ( #condition ) #then ;? else #else ;?"),
    K.WHILE_STMT: ("while ( #condition ) #body ;?",),
    # (Clang's extent of a range-for's variable holds the `:`, where the variable's first value is made; in a template it does not)
    K.CXX_FOR_RANGE_STMT: ("for ( #variable #range ) #body ;?", "for ( #variable : #range ) #body ;?"),
    K.RETURN_STMT: ("return ;?", "return #value ;?"),
    K.BREAK_STMT: ("break ;?",),
    K.CONTINUE_STMT: ("continue ;?",),
}
BY_FUNCTION = {
    K.FOR_STMT: "for ( #init ; #condition ; #step ) #body ;?  (#init a declaration holds its own `;`; a part left out is None)",
    K.COMPOUND_STMT: "{ #statement ;? ... }",
    K.DECL_STMT: "#declaration , #declaration ... ;?",
}


def skeleton(c):
    """`c`'s tokens in order (comments aside), each run of them that lies in one child's extent given as
    that child: a list of strings (`c`'s own words) and cursors. Unread: a child with no token of its
    own, or one whose tokens are not one run."""
    children = list(c.get_children())
    spans = [(x.extent.start.offset, x.extent.end.offset) for x in children]
    lo, hi = c.extent.start.offset, c.extent.end.offset
    out, seen = [], set()
    for t in c.get_tokens():
        at = t.extent.start.offset
        if t.kind == ci.TokenKind.COMMENT or not lo <= at < hi:      # (Clang may give one token past the extent)
            continue
        i = next((i for i, (a, b) in enumerate(spans) if a <= at < b), None)
        if i is None:
            out.append(t.spelling)
        elif out and not isinstance(out[-1], str) and out[-1] == children[i]:
            continue
        elif i in seen:
            raise Unread("a part (`%s`) whose words are not together" % " ".join(w.spelling for w in children[i].get_tokens()))
        else:
            seen.add(i)
            out.append(children[i])
    if len(seen) != len(children):
        raise Unread("a part with no words of its own (%s): made by C++ unasked, or within another part"
                     % ", ".join(x.kind.name for i, x in enumerate(children) if i not in seen))
    return out


def is_word(x, w):
    """Whether a skeleton's item is the word `w` (a cursor is never compared with a string: Clang's == refuses)."""
    return isinstance(x, str) and x == w


def words(sk):
    return " ".join(x if isinstance(x, str) else "#" for x in sk)


def match(sk, shape):
    """The parts of a skeleton that is of `shape`, by name; or None."""
    got, i = {}, 0
    for w in shape.split():
        here = sk[i] if i < len(sk) else None
        if w == ";?":
            i += is_word(here, ";")
        elif w.startswith("#"):
            if here is None or isinstance(here, str):
                return None
            got[w[1:]] = here
            i += 1
        elif not is_word(here, w):
            return None
        else:
            i += 1
    return got if i == len(sk) else None


def for_parts(c, sk):
    """`for ( init ; condition ; step ) body`: the parts between the header's two `;`. A declaration as
    init holds the first `;` in its own extent."""
    if len(sk) < 4 or not is_word(sk[0], "for") or not is_word(sk[1], "(") or not any(is_word(x, ")") for x in sk):
        return None
    close = max(i for i, x in enumerate(sk) if is_word(x, ")"))
    head, tail = sk[2:close], sk[close + 1:]
    if head and not isinstance(head[0], str) and head[0].kind == K.DECL_STMT:
        head = [head[0], ";"] + head[1:]
    groups = [[]]
    for x in head:
        if is_word(x, ";"):
            groups.append([])
        else:
            groups[-1].append(x)
    if len(groups) != 3 or any(len(g) > 1 or (g and isinstance(g[0], str)) for g in groups):
        return None
    if tail and is_word(tail[-1], ";"):
        tail = tail[:-1]
    if len(tail) != 1 or isinstance(tail[0], str):
        return None
    init, cond, step = [g[0] if g else None for g in groups]
    return {"init": init, "condition": cond, "step": step, "body": tail[0]}


def compound_parts(c, sk):
    if len(sk) < 2 or not is_word(sk[0], "{") or not is_word(sk[-1], "}") or any(isinstance(x, str) and x != ";" for x in sk[1:-1]):
        return None
    return {"statements": [x for x in sk[1:-1] if not isinstance(x, str)]}


def decl_parts(c, sk):
    body = sk[:-1] if sk and is_word(sk[-1], ";") else sk
    got = [x for x in body if not isinstance(x, str)]
    # (its own words: the `,` between two declarations, and no other)
    if not got or any(not is_word(x, ",") or i == 0 or i + 1 == len(body) or isinstance(body[i - 1], str)
                      for i, x in enumerate(body) if isinstance(x, str)):
        return None
    return {"declarations": got}


FUNCTIONS = {K.FOR_STMT: for_parts, K.COMPOUND_STMT: compound_parts, K.DECL_STMT: decl_parts}


def parts(c):
    """The parts of the statement `c`, by name (a part its shape may leave out, and does, is absent, or
    None in a `for`). Unread, with why: a kind not listed, or words that are of none of its shapes."""
    if c.kind not in SHAPES and c.kind not in FUNCTIONS:
        raise Unread("a statement of a kind with no shape listed (%s)" % c.kind.name)
    sk = skeleton(c)
    if c.kind in FUNCTIONS:
        got = FUNCTIONS[c.kind](c, sk)
        shapes = (BY_FUNCTION[c.kind].split("  ")[0],)
    else:
        shapes = SHAPES[c.kind]
        got = next((g for g in (match(sk, s) for s in shapes) if g is not None), None)
    if c.kind == K.CXX_FOR_RANGE_STMT and got is not None and got["variable"].kind != K.VAR_DECL:
        got = None
    if got is None:
        raise Unread("a statement whose words, its parts aside, are `%s`, not %s: a part of it would be read as "
                     "another, or by nothing" % (words(sk), " or ".join("`%s`" % s for s in shapes)))
    return got


def read(c, refuse):
    """`parts( c )`, or refused by the reader's own `refuse( cursor, why )`."""
    try:
        return parts(c)
    except Unread as e:
        refuse(c, str(e))


def in_order(c, refuse, *names):
    """The parts of `c` named, in that order, for a reader that takes them so; one left out is None."""
    got = read(c, refuse)
    return [got.get(n) for n in names]


def table():
    out = ["| Statement | Its shapes: its own words, and its parts by name |", "| --- | --- |"]
    for k in sorted(list(SHAPES) + list(BY_FUNCTION), key=lambda k: k.name):
        out.append("| %s | %s |" % (k.name, "; ".join("`%s`" % s for s in SHAPES[k]) if k in SHAPES else BY_FUNCTION[k]))
    return "\n".join(out) + "\n"


if __name__ == "__main__":
    if sys.argv[1:] == ["--table"]:
        sys.stdout.write(table())
