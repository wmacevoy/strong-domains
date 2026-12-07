"""
an aligned A window whose first element is said to be aligned (aligned, of STRONG's subarray.h) is
  window   made only in the files the program names (ALIGNED_MAKERS: paths under SUBJECT, by ':'),
           where what it is made of is memory allocated so aligned, read by a person; each place is
           said. Refused anywhere else, proved or not: an alignment is a claim no length shows, so it
           is made where the memory is, and carried by the type from there. (One made of another,
           of elements that may be written, is not made: it is the same claim.)
"""
import os

from clang.cindex import CursorKind as K

from .names import callee, line_at, real


class AnAligned:
    STATE = ("refused", "aligned")

    def __init__(self, program):
        self.program = program
        self.refused = []
        self.aligned = []
        self.allowed = {real(os.path.join(program.subject, p)) for p in os.environ.get("ALIGNED_MAKERS", "").split(":") if p}

    def see_call(self, c):
        f = callee(c)
        if f is None or f.kind != K.CONSTRUCTOR or f.spelling != "aligned" or not self.program.under_strong(f) \
                or os.path.basename(f.location.file.name) != "subarray.h":
            return
        if f.is_copy_constructor() or f.is_move_constructor() or len(list(f.get_arguments())) != 2:
            return
        if os.path.basename(c.location.file.name) == "subarray.h":
            return
        rel, line = self.program.at(c)
        text = line_at(c.location.file.name, line)[:150]
        if real(c.location.file.name) in self.allowed:
            self.aligned.append("%s:%d: %s" % (rel, line, text))
        else:
            self.refused.append("%s:%d: an aligned window is made in a file the program does not name for it "
                                "(ALIGNED_MAKERS): there its alignment is a claim nothing keeps:\n    %s" % (rel, line, text))

    def see(self, c, path):
        pass

    def found(self):
        return self.refused, {"aligned": sorted(set(self.aligned))}
