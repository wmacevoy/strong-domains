"""
a pointer A window's pointer (data(), of STRONG's subarray.h) is taken only in the files the program
  out      names (WINDOW_POINTERS: paths under SUBJECT, by ':'), where a window is handed to what
           cannot take one, as a C library's function; there what is handed reads or writes no more
           than the window's size, read by a person. Each place it is taken is said. Refused anywhere
           else, in what is proved as in what is not: so a window's bounds are not lost but there.
"""
import os

from .names import callee, line_at, real


class APointer:
    STATE = ("refused", "taken")

    def __init__(self, program):
        self.program = program
        self.refused = []
        self.taken = []
        self.allowed = {real(os.path.join(program.subject, p)) for p in os.environ.get("WINDOW_POINTERS", "").split(":") if p}

    def see_call(self, c):
        f = callee(c)
        if f is None or f.spelling != "data" or not self.program.under_strong(f) \
                or os.path.basename(f.location.file.name) != "subarray.h":
            return
        if os.path.basename(c.location.file.name) == "subarray.h":
            return          # the trusted file's own (one window made of another)
        rel, line = self.program.at(c)
        text = line_at(c.location.file.name, line)[:150]
        if real(c.location.file.name) in self.allowed:
            self.taken.append("%s:%d: %s" % (rel, line, text))
        else:
            self.refused.append("%s:%d: a window's pointer is taken (data()) in a file the program does not name for it "
                                "(WINDOW_POINTERS): there a window is handed whole, and its bounds go with it:\n    %s" % (rel, line, text))

    def see(self, c, path):
        pass

    def found(self):
        return self.refused, {"taken": sorted(set(self.taken))}
