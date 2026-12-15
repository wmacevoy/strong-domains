"""
through    An end over Strong::Frames (FRAMED_ENDS: the names of its classes, by ':') is handed
  frames   bytes and sends bytes only through the wrapper (trusted/frames.h), and its state changes
           only there: outside frames.h nothing names a method of it that is not const (its
           `receive`, its `act`, any other: a call, a member pointer, `operator=`), nothing copies
           or moves one (a constructor of it handed anything), no template calls a `receive` or
           an `act` it cannot resolve (it may be an end's), and the wrapper's `take` and `act` drive
           no end but one named. So what an end is handed is what a frame opened to, what it gives
           back is sealed and framed by the wrapper, and each end is one state from its
           constructor on: the run `Network.Frames.bytes` says (the rule: an end's bytes only
           through Strong::Frames). Refused anywhere else. Not seen here: what the program does
           with what a const method gives back (the claims are of what the ends send), and a
           program linted without FRAMED_ENDS.
"""
import os

from .names import line_at

RULE = "the rule: an end's bytes only through Strong::Frames"


class ThroughFrames:
    STATE = ("refused",)

    def __init__(self, program):
        self.program = program
        self.refused = []
        self.ends = {n for n in os.environ.get("FRAMED_ENDS", "").split(":") if n}

    def trusted(self, c):
        return os.path.basename(c.location.file.name) == "frames.h" and self.program.under_strong(c)

    def refuse(self, c, what):
        rel, line = self.program.at(c)
        self.refused.append("%s:%d: %s (%s):\n    %s" % (rel, line, what, RULE, line_at(c.location.file.name, line)[:150]))

    def see_call(self, c):
        pass

    def see(self, c, path):
        if not self.ends or c.location.file is None or self.trusted(c):
            return
        K = c.kind
        r = c.referenced
        if K.name in ("DECL_REF_EXPR", "MEMBER_REF_EXPR") and r is not None and r.kind.name == "CXX_METHOD" \
                and r.semantic_parent is not None and r.semantic_parent.spelling in self.ends and not r.is_const_method():
            self.refuse(c, "%s::%s, a method of an end over Strong::Frames that changes it, named other than by the "
                           "wrapper (hand the datagram to `take`, what its user gives to `act`)" % (r.semantic_parent.spelling, r.spelling))
        elif K.name == "CALL_EXPR" and r is not None and r.kind.name == "CONSTRUCTOR" and r.semantic_parent is not None \
                and r.semantic_parent.spelling in self.ends and len(list(c.get_arguments())) > 0:
            self.refuse(c, "%s, an end over Strong::Frames, copied or moved (one state from its constructor on)"
                        % r.semantic_parent.spelling)
        elif K.name == "MEMBER_REF_EXPR" and r is None:
            toks = [t.spelling for t in c.get_tokens()]
            if toks and toks[-1] in ("receive", "act"):
                self.refuse(c, "a call of `%s` in a template that may be an end's over Strong::Frames" % toks[-1])
        elif K.name == "CALL_EXPR" and r is not None and r.spelling in ("take", "act") and r.semantic_parent is not None \
                and r.semantic_parent.spelling == "Frames" and r.location.file is not None \
                and os.path.basename(r.location.file.name) == "frames.h":
            args = list(c.get_arguments())
            t = args[0].type.get_canonical().spelling.replace("const ", "").rstrip(" &") if args else ""
            if t.split("::")[-1] not in self.ends:
                self.refuse(c, "Strong::Frames::%s drives `%s`, which is not an end named (FRAMED_ENDS)" % (r.spelling, t))

    def found(self):
        return self.refused, {}
