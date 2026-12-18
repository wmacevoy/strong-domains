"""
one end    An end of an exchange of any form (EXCHANGE_ENDS: the names of its classes, by ':') is
  one      one state from its constructor on: nothing copies or moves one, nor a value that holds
  state    one (a class with an end as a field, an array element or a base, at any depth: "holds
           an end" below), outside the claims files under the directories CLAIMS names (by ':',
           under SUBJECT), which copy an end to say what a run holds and are compiled into no
           program. What is claimed of an exchange is of one end of each name; a copy is a second
           sender with the first's count, and seals its nonces again (the fresh review of QUEUE 97
           to 102, F1; QUEUE 103). Refused: a constructor of what holds an end handed what holds
           one; `operator=` of what holds an end; a variable that holds an end (not a reference)
           made from other than a fresh value, and an element of a braced list so made; a
           structured binding that copies what holds an end; a lambda that captures by value what
           holds an end; what holds an end handed to a function template (`std::swap`, the program's
           own: what it copies is in a body no call names); a variable or a field of a system
           header's class template made of what holds an end (`std::optional<E>`, `std::vector<E>`);
           and a class derived from what holds an end. Not seen here: a copy made in a template of a
           system header's reached otherwise, bytes copied over an end (`own bytes` refuses the
           ways it reads), two ends of one name each made fresh (one session, one pair of ends: a
           K4, stated), and a program linted without EXCHANGE_ENDS.
           An end over Strong::Frames is held to more by `through frames` (FRAMED_ENDS).
"""
import os

from clang_edge import in_system

from .names import line_at

RULE = "an end of an exchange is one state from its constructor on"
REFERENCES = ("LVALUEREFERENCE", "RVALUEREFERENCE")


class OneEnd:
    STATE = ("refused",)

    def __init__(self, program):
        self.program = program
        self.refused = []
        self.ends = {n for n in os.environ.get("EXCHANGE_ENDS", "").split(":") if n}
        self.claims = [os.path.realpath(os.path.join(program.subject, d)) + os.sep
                       for d in os.environ.get("CLAIMS", "").split(":") if d]
        self.held = {}

    def refuse(self, c, what):
        rel, line = self.program.at(c)
        self.refused.append("%s:%d: %s (%s):\n    %s" % (rel, line, what, RULE, line_at(c.location.file.name, line)[:150]))

    def holds(self, t):
        """Whether a value of the type t holds an end: is one, or has one as a field, an element or a base."""
        t = t.get_canonical()
        if t.kind.name in REFERENCES:
            t = t.get_pointee().get_canonical()
        while t.kind.name in ("CONSTANTARRAY", "INCOMPLETEARRAY"):
            t = t.element_type.get_canonical()
        if t.kind.name != "RECORD":
            return False
        d = t.get_declaration()
        key = d.get_usr() or d.spelling
        if key not in self.held:
            self.held[key] = False      # (a class within itself: not by this path)
            self.held[key] = d.spelling in self.ends or any(
                x.kind.name in ("FIELD_DECL", "CXX_BASE_SPECIFIER") and self.holds(x.type) for x in d.get_children())
        return self.held[key]

    def held_by_system(self, t):
        """Whether t is (an array of) a system header's class template made of what holds an end (`std::optional<E>`,
        `std::vector<E>`)."""
        t = t.get_canonical()
        while t.kind.name in ("CONSTANTARRAY", "INCOMPLETEARRAY"):
            t = t.element_type.get_canonical()
        d = t.get_declaration()
        if t.kind.name != "RECORD" or d.location.file is None or not in_system(d.location):
            return False
        return any(self.holds(t.get_template_argument_type(i)) for i in range(max(t.get_num_template_arguments(), 0)))

    def fresh(self, e):
        """Whether e makes a value of its own: a constructor handed nothing that holds an end, a call that gives
        back by value, a braced list (its elements are looked at where it is seen)."""
        while e.kind.name in ("UNEXPOSED_EXPR", "PAREN_EXPR") and len(list(e.get_children())) == 1:
            e = list(e.get_children())[0]
        if e.kind.name in ("INIT_LIST_EXPR", "LAMBDA_EXPR"):
            return True
        r = e.referenced
        if e.kind.name == "CALL_EXPR" and r is not None:
            if r.kind.name == "CONSTRUCTOR":
                return not any(self.holds(a.type) for a in e.get_arguments())
            return r.result_type.get_canonical().kind.name not in REFERENCES
        return False

    def see_call(self, c):
        pass

    def see(self, c, path):
        if not self.ends or c.location.file is None:
            return
        if any(os.path.realpath(c.location.file.name).startswith(d) for d in self.claims):
            return
        K = c.kind.name
        r = c.referenced
        if K == "CALL_EXPR" and r is not None and r.kind.name == "CONSTRUCTOR" and r.semantic_parent is not None \
                and self.holds(r.semantic_parent.type) and any(self.holds(a.type) for a in c.get_arguments()):
            self.refuse(c, "%s, which holds an end of an exchange, copied or moved" % r.semantic_parent.spelling)
        elif K in ("CALL_EXPR", "DECL_REF_EXPR", "MEMBER_REF_EXPR") and r is not None and r.kind.name == "CXX_METHOD" \
                and r.spelling == "operator=" and r.semantic_parent is not None and self.holds(r.semantic_parent.type):
            self.refuse(c, "%s::operator=, which holds an end of an exchange, assigned" % r.semantic_parent.spelling)
        elif K in ("VAR_DECL", "FIELD_DECL") and self.held_by_system(c.type):
            self.refuse(c, "`%s`, of a system header's template holding an end of an exchange (what it copies or makes "
                           "again is in its code, not seen here)" % c.spelling)
        elif K == "VAR_DECL" and self.holds(c.type) and c.type.get_canonical().kind.name not in REFERENCES:
            init = [x for x in c.get_children() if x.kind.is_expression()]
            if init and not self.fresh(init[-1]):
                self.refuse(c, "`%s`, which holds an end of an exchange, made from one that is there already" % c.spelling)
        elif K == "INIT_LIST_EXPR":
            for x in c.get_children():
                if x.kind.is_expression() and self.holds(x.type) and not self.fresh(x):
                    self.refuse(x, "what holds an end of an exchange copied into a braced list")
        elif K == "UNEXPOSED_DECL":
            toks = [t.spelling for t in c.get_tokens()]
            init = [x for x in c.get_children() if x.kind.is_expression()]
            if "[" in toks[:3] and init and self.holds(init[-1].type) and "&" not in toks[:toks.index("[")] \
                    and not self.fresh(init[-1]):
                self.refuse(c, "a structured binding that copies what holds an end of an exchange")
        elif K == "LAMBDA_EXPR":
            self.lambda_copies(c)
        elif K == "CALL_EXPR" and r is not None and r.kind.name in ("FUNCTION_DECL", "CXX_METHOD") \
                and r.get_num_template_arguments() > 0 and any(self.holds(a.type) for a in c.get_arguments()):
            self.refuse(c, "%s, a function template, handed what holds an end of an exchange (what it does with it is in "
                           "a body no call names: `std::swap`, `dup( s )`)" % r.spelling)
        elif K == "CXX_BASE_SPECIFIER" and self.holds(c.type):
            self.refuse(c, "a class derived from what holds an end of an exchange (it reaches what is protected, and "
                           "copies the end with itself)")

    def lambda_copies(self, c):
        """A lambda that captures by value what holds an end: by its name, by `=`, or `*this`."""
        toks = [t.spelling for t in c.get_tokens()]
        if not toks or toks[0] != "[":
            return
        items, cur, depth = [], [], 0
        for t in toks[1:]:
            if depth == 0 and t == "]":
                break
            depth += {"[": 1, "(": 1, "{": 1, "]": -1, ")": -1, "}": -1}.get(t, 0)
            if depth == 0 and t == ",":
                items.append(cur)
                cur = []
            else:
                cur.append(t)
        items.append(cur)
        start, stop = c.extent.start.offset, c.extent.end.offset
        for it in items:
            if not it or it[0] == "&" or it == ["this"]:
                continue
            if it[:2] == ["*", "this"]:
                p = c.semantic_parent
                while p is not None and p.kind.name not in ("CLASS_DECL", "STRUCT_DECL", "CLASS_TEMPLATE"):
                    p = p.semantic_parent
                if p is not None and self.holds(p.type):
                    self.refuse(c, "a lambda that captures *this, which holds an end of an exchange, by value")
                continue
            if len(it) > 1:
                continue        # (an init capture, `c = s`: a variable, held to the rule for variables)
            for x in c.walk_preorder():
                d = x.referenced if x.kind.name in ("DECL_REF_EXPR", "VARIABLE_REF") else None
                if d is None or d.kind.name not in ("VAR_DECL", "PARM_DECL") or not self.holds(d.type) \
                        or start <= d.extent.start.offset < stop:
                    continue
                if it == ["="] or d.spelling == it[0]:
                    self.refuse(c, "a lambda that captures `%s`, which holds an end of an exchange, by value" % d.spelling)
                    return

    def found(self):
        return self.refused, {}
