"""
one end    An end of an exchange of any form (EXCHANGE_ENDS: the names of its classes, by ':') is
  one      one state from its constructor on: nothing copies or moves one (a constructor of it
  state    handed one, `operator=` of it), outside the claims (`*.claims.cpp`), which copy an end
           to say what a run holds and are compiled into no program. What is claimed of an
           exchange is of one end of each name; a copy is a second sender with the first's count,
           and seals its nonces again (the fresh review of QUEUE 97 to 102, F1; QUEUE 103). Refused
           anywhere else. Not seen here: a copy made inside a template of a system header's (a
           container's), bytes copied over an end, and a program linted without EXCHANGE_ENDS.
           An end over Strong::Frames is held to more by `through frames` (FRAMED_ENDS).
"""
import os

from .names import line_at

RULE = "an end of an exchange is one state from its constructor on"


def bare(t):
    """A type's name as a class is named: no const, no reference, no namespace."""
    return t.get_canonical().spelling.replace("const ", "").replace("volatile ", "").rstrip(" &").split("::")[-1]


class OneEnd:
    STATE = ("refused",)

    def __init__(self, program):
        self.program = program
        self.refused = []
        self.ends = {n for n in os.environ.get("EXCHANGE_ENDS", "").split(":") if n}

    def refuse(self, c, what):
        rel, line = self.program.at(c)
        self.refused.append("%s:%d: %s (%s):\n    %s" % (rel, line, what, RULE, line_at(c.location.file.name, line)[:150]))

    def see_call(self, c):
        pass

    def see(self, c, path):
        if not self.ends or c.location.file is None or c.location.file.name.endswith(".claims.cpp"):
            return
        K = c.kind
        r = c.referenced
        if r is None or r.semantic_parent is None or r.semantic_parent.spelling not in self.ends:
            return
        end = r.semantic_parent.spelling
        if K.name == "CALL_EXPR" and r.kind.name == "CONSTRUCTOR" and any(bare(a.type) == end for a in c.get_arguments()):
            self.refuse(c, "%s, an end of an exchange, copied or moved" % end)
        elif K.name in ("DECL_REF_EXPR", "MEMBER_REF_EXPR") and r.kind.name == "CXX_METHOD" and r.spelling == "operator=":
            self.refuse(c, "%s::operator=, an end of an exchange assigned" % end)

    def found(self):
        return self.refused, {}
