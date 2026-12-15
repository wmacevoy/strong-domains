"""
through    An end over Strong::Frames (FRAMED_ENDS: the names of its classes, by ':') is handed
  frames   bytes and sends bytes only through the wrapper (trusted/frames.h): its `receive` and its
           `act` are called by frames.h's `take` and `act` and nowhere else, proved or not. So what
           it is handed is what a frame opened to, and what it gives back is sealed and framed by the
           wrapper: the bytes it puts on the network are those `Network.Frames.bytes` says (the
           rule: an end's bytes only through Strong::Frames). Refused anywhere else. What else the
           program sends is not seen here: the claims are of what the ends send.
"""
import os

from .names import callee, line_at


class ThroughFrames:
    STATE = ("refused",)

    def __init__(self, program):
        self.program = program
        self.refused = []
        self.ends = {n for n in os.environ.get("FRAMED_ENDS", "").split(":") if n}

    def see_call(self, c):
        f = callee(c)
        if f is None or f.spelling not in ("receive", "act") or f.semantic_parent is None \
                or f.semantic_parent.spelling not in self.ends:
            return
        if os.path.basename(c.location.file.name) == "frames.h" and self.program.under_strong(c):
            return          # the wrapper's own take and act
        rel, line = self.program.at(c)
        self.refused.append("%s:%d: %s::%s is called other than by Strong::Frames (the rule: an end's bytes only "
                            "through Strong::Frames; hand the datagram to `take`, what its user gives to `act`):\n    %s"
                            % (rel, line, f.semantic_parent.spelling, f.spelling, line_at(c.location.file.name, line)[:150]))

    def see(self, c, path):
        pass

    def found(self):
        return self.refused, {}
