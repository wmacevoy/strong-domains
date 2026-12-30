"""What compares the model with the running C++: the two programs that drive both by one script,
their variants for a class template, and the script.
"""

import re
from cxx import OutCall
from cxxtypes import BytesT, ClassT, GenT, Int, TermT, lean_name
import treefile


# The model and the C++ are driven by one script: a line is a method's number, then its arguments,
# a number in decimal or a view's bytes in hex ("-" for none). Each prints the method, its result,
# and whether the invariant holds after it: the invariant is read from the C++ too, and compared.

def diff_words(t, j):
    """The names of a parameter's words in a line of the script: one, or for a value of another
    class, what its constructor takes."""
    if isinstance(t, ClassT):
        return ["a%d_%d" % (j, i) for i in range(len(t.k.ctor_params))]
    return ["a%d" % j]


def lean_int(t, word):
    if isinstance(t, TermT):
        return "(term %s)" % word
    return "(BitVec.ofNat %d %s.toNat!)" % (t.width, word)


# A Strong::Term crosses as a word: `p5` (pub 5), `s0` (the key; `s1` and on, what a user hands an end),
# `P.a.b` (a pair), `S.k.n.p` (p sealed under k and n). The model reads and prints it as Network.Term; the
# C++ makes it by term.h's functions (a secret but the key by Term::make, as no end can) and prints it
# by what a Term is made of.
TERM_LEAN = ["/-- A term as a word of the script, and as both print it. -/",
             "def termWord : Network.Term → String",
             "  | .pub n => s!\"p{n}\"",
             "  | .secret n => s!\"s{n}\"",
             "  | .pair a b => s!\"P.{termWord a}.{termWord b}\"",
             "  | .seal k n p => s!\"S.{termWord k}.{termWord n}.{termWord p}\"", "",
             "partial def termOf : List String → Option (Network.Term × List String)",
             "  | \"P\" :: r => do",
             "    let (a, r) ← termOf r", "    let (b, r) ← termOf r", "    pure (.pair a b, r)",
             "  | \"S\" :: r => do",
             "    let (k, r) ← termOf r", "    let (n, r) ← termOf r", "    let (p, r) ← termOf r", "    pure (.seal k n p, r)",
             "  | w :: r =>",
             "    match w.toList with",
             "    | 'p' :: d => some (.pub (String.ofList d).toNat!, r)",
             "    | 's' :: d => some (.secret (String.ofList d).toNat!, r)",
             "    | _ => none",
             "  | [] => none", "",
             "def term (w : String) : Network.Term :=",
             "  match termOf (w.splitOn \".\") with",
             "  | some (t, []) => t",
             "  | _ => .pub 0", ""]
TERM_CPP = ["[[maybe_unused]] static Strong::Term prooc_term(std::istringstream &w) {",
            "  std::string t; std::getline(w, t, '.');",
            "  if (t == \"P\") { Strong::Term a = prooc_term(w); Strong::Term b = prooc_term(w); return Strong::pair(a, b); }",
            "  if (t == \"S\") { Strong::Term k = prooc_term(w); Strong::Term n = prooc_term(w); Strong::Term p = prooc_term(w);",
            "                    return Strong::Term::make(Strong::Term::SEAL, k, n, p); }",     # any seal, as the network may hand one (Ops.seal refuses some)
            "  uint64_t n = std::stoull(t.substr(1));",
            "  if (t[0] == 'p') return Strong::pub(n);",
            "  return n == 0 ? Strong::key() : Strong::Term::make(Strong::Term::SECRET, n);", "}", "",
            "[[maybe_unused]] static std::string prooc_word(const Strong::Term &t) {",
            "  switch (t.kind()) {",
            "  case Strong::Term::PUB: return \"p\" + std::to_string(t.n());",
            "  case Strong::Term::SECRET: return \"s\" + std::to_string(t.n());",
            "  case Strong::Term::PAIR: return \"P.\" + prooc_word(t.part(0)) + \".\" + prooc_word(t.part(1));",
            "  default: return \"S.\" + prooc_word(t.part(0)) + \".\" + prooc_word(t.part(1)) + \".\" + prooc_word(t.part(2));",
            "  }", "}", ""]


def has_terms(k):
    """Whether a script's line hands a method a Strong::Term, or one is given back."""
    return any(isinstance(t, TermT) for m in k.public for t in [m.result] + [t for _, t in m.params])


def cpp_type(t):
    return "bool" if t.is_bool else "uint%d_t" % t.width


def waits(k):
    """Whether there is no object until a line of the script makes one: a constructor expects
    something of its caller, may throw, or takes a view."""
    return any(c.pre or c.throws or any(isinstance(t, BytesT) for _, t in c.params) for c in k.ctors + k.factories)


def lined(k):
    """The constructors a line of the script may make the object by, after the public methods' lines:
    the one, if it takes anything; or every one, of a class of several."""
    if len(k.ctors) == 1:
        return (k.ctors if k.ctor_params or k.generic else []) + k.factories
    return k.ctors + k.factories


def new_line(k, c, which, made, again):
    """The model's lines for a line of the script that makes the object anew by the constructor
    `c`, the line's number `which`, from what it takes; `again` goes on from a line that made none."""
    n = k.name
    words = ["c%d" % i for i in range(len(c.params))]
    args = "".join(" (Prooc.Bytes.ofHex %s)" % w if isinstance(t, BytesT) else " " + lean_int(t, w) for (_, t), w in zip(c.params, words))
    L = ["  | [%s] =>" % ", ".join(['"%d"' % which] + words),
         "    match %s.%s%s with" % (n, c.name, args),
         "    | some %s =>" % ("(.gave me)" if c.throws else "me"), "      IO.println %s" % made, "      run me stdin"]
    if c.throws:
        L += ["    | some .thrown =>", "      IO.println \"new thrown\"", "      " + again,
              "    | some _ =>", "      IO.println \"new ended\"", "      " + again]
    L += (["    | none =>", "      IO.println \"new pre\"", "      " + again] if c.pre else
          ["    | none => IO.println \"new MEMORY ERROR\""])
    return L


def lent_said(m):
    """What the model prints, after the result, of each parameter lent for writing: what it is when
    the method returns, a number or a window's bytes in hex after an `x`. The C++ prints the same, of
    what it lent: so the comparison checks what is written back, not only what is given back."""
    out = ""
    for j, (p, t) in enumerate(m.params):
        if p in m.lent and isinstance(t, ClassT):      # a value of another class: what each of its getters answers
            for g in lent_getters(t):
                out += " %s.%s={((%s.%s%s l%d).map (fun x => x.2.toNat)).getD 0}" % (p, g, t.k.name, lean_name(g), t.ga, j)
        elif p in m.lent:
            out += " %s=%s" % (p, "x{Prooc.Bytes.toHex l%d}" % j if isinstance(t, BytesT) else "{l%d.toNat}" % j)
    return out


def lent_getters(t):
    """The public const methods of a class's value that take nothing, expect nothing and give a number: what
    the comparison asks a value lent for writing when it comes back, of the C++ and of the model."""
    return [g.name for g in t.k.public if g.const and not g.params and isinstance(g.result, Int)
            and not (g.pre or g.throws or g.ends or g.fuel)]


def lent_print(m):
    """The C++'s lines that print, after the result, what each parameter lent for writing is now."""
    L = []
    for j, (p, t) in enumerate(m.params):
        if p not in m.lent:
            continue
        if isinstance(t, ClassT):
            L += ['      std::printf(" %s.%s=%%llu", (unsigned long long)a%d.%s());' % (p, g, j, g) for g in lent_getters(t)]
        elif isinstance(t, BytesT):
            L += ['      std::printf(" %s=x");' % p,
                  '      for (uint8_t x : b%d) std::printf("%%02x", (unsigned)x);' % j]
        else:
            L.append('      std::printf(" %s=%%llu", (unsigned long long)a%d);' % (p, j))
    return L


def emit_diff_lean(k):
    n = k.name
    made = 's!"new inv={if %s.Inv%s me then 1 else 0}"' % (n, k.ga)
    L = ["import %sModel" % n, "",
         "/-! GENERATED by prover/prooc.py. The model of %s, driven by the script on standard input. -/" % n, ""]
    L += TERM_LEAN if has_terms(k) else []
    L += ["partial def run (me : %s) (stdin : IO.FS.Stream) : IO Unit := do" % k.me_t,
         "  let line ← stdin.getLine",
         "  if line.isEmpty then return",
         "  match (line.splitOn \"\\n\").head!.splitOn \" \" with"]
    for i, m in enumerate(k.public):
        pats, args, objects = [], "", []
        for j, (p, t) in enumerate(m.params):
            words = diff_words(t, j)
            pats += words
            if isinstance(t, BytesT):
                args += " (Prooc.Bytes.ofHex a%d)" % j
            elif isinstance(t, ClassT):       # made as the C++ makes it: by its constructor
                objects.append(("o%d" % j, "%s.new%s%s" % (t.k.name, t.ga, "".join(" " + lean_int(ct, w) for (_, ct), w in zip(t.params(), words)))))
                args += " o%d" % j
            else:
                args += " " + lean_int(t, "a%d" % j)
        said = "-" if m.result is None else "{termWord r}" if isinstance(m.result, TermT) else "{r.toNat}"
        if m.throws or m.ends:      # a Prooc.Outcome: what it gave, that it threw, or that the process ended
            said = "{said}"
        said += lent_said(m)
        show = 's!"%s %s inv={if %s.Inv%s me then 1 else 0}"' % (m.name, said, n, k.ga)
        L.append("  | [%s] =>" % ", ".join(['"%d"' % i] + pats))
        pad = "    "
        for (name, new), u in zip(objects, [t.k for _, t in m.params if isinstance(t, ClassT)]):
            L += ["%smatch %s with" % (pad, new)]
            L += (["%s| none =>" % pad, "%s  IO.println \"%s pre\"" % (pad, m.name), "%s  run me stdin" % pad] if u.ctor_pre else
                  ["%s| none => IO.println \"%s MEMORY ERROR\"" % (pad, m.name)])
            L += ["%s| some %s =>" % (pad, name)]
            pad += "  "
        if m.pre:           # not what its caller owes it: the C++ is not called either
            L += ["%sif ¬ (%s.%s%s me%s) then" % (pad, n, lean_name(m.name + "_pre"), k.ga, args),
                  "%s  IO.println \"%s pre\"" % (pad, m.name), "%s  run me stdin" % pad, "%selse" % pad]
            pad += "  "
        if m.world:         # the world the C++'s stand-in answers by
            args = " Prooc.seeded" + args
        got = "r" if m.throws or m.ends or m.result is not None else "_"
        if m.lent:          # a borrow for writing: what each is when it returns, after the result
            got = "(%s)" % ", ".join([got] + ["l%d" % j for j, (p, _) in enumerate(m.params) if p in m.lent])
        L += ["%smatch %s.%s%s%s me%s with" % (pad, n, lean_name(m.name), k.ga, " 4294967296" if m.fuel else "", args),
              "%s| some (me, %s) =>" % (pad, got)]
        if m.ends:          # the C++ has ended too: nothing more is run of either
            L += ["%s  if r matches Prooc.Outcome.ended then" % pad, "%s    IO.println \"%s ended\"" % (pad, m.name),
                  "%s    return" % pad]
        if m.throws or m.ends:
            # each kind of outcome its own word: an end read as a throw, or a throw as an end, is seen
            L += ['%s  let said : String := match r with | Prooc.Outcome.gave %s | Prooc.Outcome.thrown => "thrown" | Prooc.Outcome.ended => "ended"'
                  % (pad, '_ => "-"' if m.result is None else "r => termWord r" if isinstance(m.result, TermT) else "r => toString r.toNat")]
        L += ["%s  IO.println %s" % (pad, show), "%s  run me stdin" % pad,
              "%s| none => IO.println \"%s MEMORY ERROR\"" % (pad, m.name)]
    for i, c in enumerate(lined(k)):       # a line that makes the object anew, from what a constructor takes
        L += new_line(k, c, len(k.public) + i, made, "run me stdin")
    L += ["  | _ => IO.println \"a line the script should not have\"", ""]
    if waits(k):
        # There is no object until a line makes one from what its constructor expects.
        L += ["partial def start (stdin : IO.FS.Stream) : IO Unit := do",
              "  let line ← stdin.getLine",
              "  if line.isEmpty then return",
              "  match (line.splitOn \"\\n\").head!.splitOn \" \" with"]
        for i, c in enumerate(lined(k)):
            L += new_line(k, c, len(k.public) + i, made, "start stdin")
        L += ["  | _ =>", "    IO.println \"no object\"", "    start stdin", "",
              "def main : IO Unit := do", "  start (← IO.getStdin)"]
    else:
        L += ["def main : IO Unit := do",
              "  match %s.%s%s%s with" % (n, k.ctor.name if k.ctor else "new", k.ga, "".join(" 0#%d" % t.width for _, t in k.ctor_params)),
              "  | some me =>",
              "    IO.println %s" % made,
              "    run me (← IO.getStdin)",
              "  | none => IO.println \"new MEMORY ERROR\""]
    return "\n".join(L) + "\n"


def outside_called(k):
    """Each function outside the program that the tree k calls, by name: its contract as the tree holds
    it (OutCall.contract), in the order the contracts were given."""
    called = {}
    for x in treefile.objects(k):
        if isinstance(x, OutCall):
            called.setdefault(x.name, x.contract)
    return dict(sorted(called.items(), key=lambda c: c[1]["index"]))


def outside_stand_ins(k):
    """For each function outside the program the class calls: a stand-in that keeps its contract,
    answering by the world the model is handed here (Prooc.seeded): it writes what the contract
    says it may, and gives back what it may give."""
    if not outside_called(k):
        return []
    L = ["static uint64_t prooc_seeded(uint64_t i) {",
         "  uint64_t z = (i + 1) * 0x9E3779B97F4A7C15ULL; z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;",
         "  z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL; return z ^ (z >> 31);", "}",
         "static uint64_t prooc_calls = 0;     /* calls outside made in the method driven: the j-th answers by its own world (Prooc.nth) */"]
    for name, o in outside_called(k).items():
        if o["of"] is not None:
            continue        # a method of what a field holds: no stand-in can be made of it here, and the class is
                            # not compared (from/: `compared no REASON`); were it, its link would fail, loudly
        rt, params, spaces, noexcept = o["sig"]
        L += ["namespace %s {" % sp for sp in spaces]
        L.append("%s %s(%s)%s {" % (rt, name, ", ".join("%s %s" % (t, p) for t, p in params), " noexcept" if noexcept else ""))
        L += ["  (void)%s;" % p for _, p in params]
        L.append("  uint64_t prooc_at = (prooc_calls++) << 62;")
        windows = {p for t, p in params if re.match(r"(?:const )?(?:Strong::)?(?:subarray|fixed|aligned)<", t)}
        for p, count in o["writes"]:
            at, count = ("%s.data()" % p, "%s.size()" % p) if p in windows else ("((unsigned char *)%s)" % p, count)
            L.append("  for (int64_t i = 0; i < (int64_t)(%s); i++) %s[i] = (unsigned char)prooc_seeded(prooc_at + 1 + i);" % (count, at))
        if rt != "void":
            if o["gives"]:
                # (the world's word read as the answer's type reads it, signed or not: Prooc.pick; QUEUE item 92)
                L += ["  uint64_t w = prooc_seeded(prooc_at);",
                      "  __int128 v = ((%s)(-1) < (%s)0) ? (__int128)(int64_t)w : (__int128)w;" % (rt, rt),
                      "  if (!((__int128)(%s) <= v && v <= (__int128)(%s))) v = (__int128)(%s);" % (o["gives"][0], o["gives"][1], o["gives"][0]),
                      "  return (%s)v;" % rt]
            else:
                L.append("  return (%s)prooc_seeded(prooc_at);" % rt)
        L.append("}")
        L += ["}" for _ in spaces]
    return L + [""]


def emit_diff_cpp(k, header):
    n = k.name
    me = "(*at)" if waits(k) else "me"
    inv = "(int)%s.invariant()" % me if k.inv is not None else "1"
    zeros = "(%s)" % ", ".join("0" for _ in k.ctor_params) if k.ctor_params else ""
    L = ["/* GENERATED by prover/prooc.py. %s itself, driven by the script on standard input. */" % n]
    if header.endswith(".read.hpp"):
        L += ["#define pre(x)"]
    pre = True  # what a method expects of its caller, or tests, is tested here: so that the script may ask anything
    L += ["#define post(x)"]     # what a call guarantees when it returns: proved, never run (REQUIREMENTS_v10)
    L += ["#define prooc_pre(x) do { if (!(x)) throw 0; } while (0)", "#define STRONG_CHECK( condition, from ) do { (void)( from ); if ( !( condition ) ) throw 0; } while ( 0 )", "#include <new>"]
    L += ['#include "%s"' % header, "#include <cstdint>", "#include <cstdio>", "#include <cstdlib>",
         "#include <sstream>", "#include <iostream>", "#include <string>", "#include <vector>", ""]
    L += outside_stand_ins(k)
    L += TERM_CPP if has_terms(k) else []
    L += [
         "[[maybe_unused]] static std::vector<uint8_t> unhex(const std::string &h) {",
         "  std::vector<uint8_t> out;",
         "  out.reserve(h.size() / 2 + 1);   // never a null data(): memcpy( to, nullptr, 0 ) is undefined (UBSan)",
         "  for (size_t i = 0; i + 1 < h.size(); i += 2) out.push_back((uint8_t)std::stoul(h.substr(i, 2), 0, 16));",
         "  return out;", "}", "",
         "int main() {", "  std::string line;"]
    if any(m.ends for m in k.public):
        # assert ends by abort, exit by exit: either way the method that was called says so, once
        L[L.index("int main() {"):L.index("int main() {")] = [
            "#include <csignal>", "#include <unistd.h>",
            "static const char *prooc_at = nullptr;",
            "static void prooc_ended() { if (prooc_at) { std::printf(\"%s ended\\n\", prooc_at); std::fflush(stdout); _exit(0); } }",
            "static void prooc_aborted(int) { prooc_ended(); _exit(1); }", ""]
        L += ["  std::signal(SIGABRT, prooc_aborted);", "  std::atexit(prooc_ended);"]
    if waits(k):      # no object until a line makes one
        L += ["  alignas(%s) static unsigned char store[sizeof(%s)];" % (k.qual, k.qual), "  %s *at = nullptr;" % k.qual]
    elif not k.is_function:
        L += ["  %s me%s;" % (k.qual, zeros)]
    if not waits(k):
        L += ['  std::printf("new inv=%%d\\n", %s);' % inv]
    L += ["  while (std::getline(std::cin, line)) {",
          "    std::istringstream in(line);", "    int which; in >> which;"]
    if waits(k):
        L += ['    if (!at && which < %d) { std::printf("no object\\n"); continue; }' % len(k.public)]
    for i, m in enumerate(k.public):
        L.append("    if (which == %d) {" % i)
        if any(o["of"] is None for o in outside_called(k).values()):
            L.append("      prooc_calls = 0;")
        L.append("      try {" if pre else "      {")
        args = []
        for j, (p, t) in enumerate(m.params):
            if isinstance(t, ClassT):       # a value of another class: made by its constructor
                made = []
                for i2, (_, ct) in enumerate(t.params()):
                    L.append("      unsigned long long n%d_%d; in >> n%d_%d;" % (j, i2, j, i2))
                    made.append("(%s)n%d_%d" % (cpp_type(ct), j, i2))
                L.append("      %s a%d%s;" % (t.qual, j, "(%s)" % ", ".join(made) if made else ""))
            elif isinstance(t, BytesT):
                L += ["      std::string h%d; in >> h%d;" % (j, j),
                      "      std::vector<uint8_t> b%d = unhex(h%d);" % (j, j)]
                if t.length:        # a pointer and its length (or a bounded number of them): two arguments
                    n = "%s(b%d.size())" % (t.bounds[2], j) if t.bounds else "b%d.size()" % j
                    args.append("reinterpret_cast<const %s *>(b%d.data()), %s" % (t.ctype, j, n))
                    continue
                if t.fixed:                 # a fixed window: made of where they begin; the script gives it its length
                    L += ["      %s a%d(b%d.data());" % (t.ctype, j, j)]
                    args.append("a%d" % j)
                    continue
                if t.ctype != "Bytes":      # a window on the bytes
                    L += ["      %s a%d(b%d.data(), b%d.size());" % (t.ctype, j, j, j)]
                    args.append("a%d" % j)
                    continue
                L += ["      Bytes a%d(b%d.data(), b%d.size());" % (j, j, j)]
            elif isinstance(t, TermT):
                L += ["      std::string w%d; in >> w%d;" % (j, j), "      std::istringstream t%d(w%d);" % (j, j),
                      "      Strong::Term a%d = prooc_term(t%d);" % (j, j)]
            else:
                L += ["      unsigned long long n%d; in >> n%d;" % (j, j),
                      "      %s a%d = (%s)n%d;" % (cpp_type(t), j, cpp_type(t), j)]
            args.append("a%d" % j)
        call = "%s(%s)" % (k.qual if k.is_function else me + "." + m.name, ", ".join(args))
        if m.ends:
            L.append('      prooc_at = "%s";' % m.name)
        if m.lent and isinstance(m.result, TermT):     # a term given back, then what each lent is now
            L += ["      std::string r = prooc_word(%s);" % call, '      std::printf("%s %%s", r.c_str());' % m.name] \
                + lent_print(m) + ['      std::printf(" inv=%%d\\n", %s);' % inv]
        elif m.lent:          # what it gives back, then what each it was lent for writing is now
            L += ["      %s%s;" % ("" if m.result is None else "unsigned long long r = ", call),
                  '      std::printf("%s -");' % m.name if m.result is None else '      std::printf("%s %%llu", r);' % m.name] + lent_print(m) + ['      std::printf(" inv=%%d\\n", %s);' % inv]
        elif m.result is None:
            L += ["      %s;" % call, '      std::printf("%s - inv=%%d\\n", %s);' % (m.name, inv)]
        elif isinstance(m.result, TermT):
            L += ["      std::string r = prooc_word(%s);" % call,
                  '      std::printf("%s %%s inv=%%d\\n", r.c_str(), %s);' % (m.name, inv)]
        else:       # (a signed result, a wchar_t, as its bits: as the model prints it)
            L += ["      unsigned long long r = %s;" % ("(uint%d_t)(%s)" % (m.result.width, call) if m.result.signed else call),
                  '      std::printf("%s %%llu inv=%%d\\n", r, %s);' % (m.name, inv)]
        L.append('      } catch (int) { std::printf("%s pre\\n"); }' % m.name if pre else "      }")
        if m.throws:        # what it throws is a value of a class (the generator checked): never the int a pre throws here
            L[-1] += ' catch (...) { std::printf("%s thrown inv=%%d\\n", %s); }' % (m.name, inv)
        if m.ends:
            L.append("      prooc_at = nullptr;")
        L.append("    }")
    for i, c in enumerate(lined(k)):
        L.append("    if (which == %d) {" % (len(k.public) + i))
        made = []
        for i2, (_, ct) in enumerate(c.params):
            if isinstance(ct, BytesT):
                L += ["      std::string h%d; in >> h%d;" % (i2, i2), "      std::vector<uint8_t> c%d = unhex(h%d);" % (i2, i2)]
                if ct.fixed:                # a fixed window: made of where they begin
                    L += ["      %s w%d(c%d.data());" % (ct.ctype, i2, i2)]
                    made.append("w%d" % i2)
                elif not ct.length and ct.ctype != "Bytes":     # a window on the bytes, as a method is given one
                    L += ["      %s w%d(c%d.data(), c%d.size());" % (ct.ctype, i2, i2, i2)]
                    made.append("w%d" % i2)
                else:                       # a pointer and its length: two arguments
                    made.append("reinterpret_cast<const %s *>(c%d.data()), c%d.size()" % (ct.ctype, i2, i2))
                continue
            L.append("      unsigned long long c%d; in >> c%d;" % (i2, i2))
            made.append("(%s)c%d" % (cpp_type(ct), i2))
        given = "(%s)" % ", ".join(made) if made else ""
        if waits(k):
            L += ["      try {", ("        %s made = %s::checked%s;" % (k.qual, k.qual, given or "()")) if c in k.factories else
                  "        %s made%s;" % (k.qual, given),
                  "        if (at) *at = made; else at = new (store) %s(made);" % k.qual,
                  '        std::printf("new inv=%%d\\n", %s);' % inv,
                  '      } catch (int) { std::printf("new pre\\n"); }' +
                  (' catch (...) { std::printf("new thrown\\n"); }' if c.throws else ""), "    }"]
        else:
            L += ["      me = %s%s;" % (k.qual, given or "()"), '      std::printf("new inv=%%d\\n", %s);' % inv, "    }"]
    L += ["  }", "  return 0;", "}"]
    return "\n".join(L) + "\n"


# A class template is proved once, of every type. Its model is compared with the C++ at four: an
# unsigned and a signed integer, and the two floating types, each with bounds of its own. A value
# crosses as its 64 (or 32) bits, so that what is not a number, and the infinities, are tried too.
# (tag, the C++ type, Lean's, the values of the template's parameters in each, bits to a value, and back)
AT = [("uint64_t", "uint64_t", "BitVec 64", ["5", "1000"], ["5#64", "1000#64"],
       "(BitVec.ofNat 64 w)", "r.toNat"),
      ("int64_t", "int64_t", "Int64", ["-5", "1000"], ["(-5 : Int64)", "(1000 : Int64)"],
       "(UInt64.ofNat w).toInt64", "r.toUInt64.toNat"),
      ("double", "double", "Float", ["-1.5", "2.5"], ["(-1.5 : Float)", "(2.5 : Float)"],
       "(Float.ofBits (UInt64.ofNat w))", "r.toBits.toNat"),
      ("float", "float", "Float32", ["-1.5f", "2.5f"], ["(-1.5 : Float32)", "(2.5 : Float32)"],
       "(Float32.ofBits (UInt32.ofNat w))", "r.toBits.toNat")]


def emit_diff_lean_generic(k):
    # (a class template whose methods take a view or another class, or of other than two values,
    # the reader refused: this compares at two bounds, with numbers only)
    n, T = k.name, k.generic[0]
    inv = "{if %s.Inv%s me then 1 else 0}" % (n, k.ga)
    again = "run%s rd wr %%s rest" % k.ga

    def value(t, word):
        return "(rd %s.toNat!)" % word if isinstance(t, GenT) else lean_int(t, word)

    L = ["import %sModel" % n, "",
         "/-! GENERATED by prover/prooc.py. The model of %s, at one type, driven by the script. -/" % n, "",
         "partial def run%s (rd : Nat → %s) (wr : %s → Nat) (me? : Option (%s)) (lines : List String) : IO Unit := do"
         % (k.gb, T, T, k.lt),
         "  match lines with",
         "  | [] => return",
         "  | line :: rest =>",
         "  match line.splitOn \" \", me? with"]
    words = ["c%d" % i for i in range(len(k.ctor_params))]
    L += ["  | [%s], _ =>" % ", ".join(['"%d"' % len(k.public)] + words),
          "    match %s.new%s%s with" % (n, k.ga, "".join(" " + value(t, w) for (_, t), w in zip(k.ctor_params, words))),
          "    | some me =>", "      IO.println s!\"new inv=%s\"" % inv, "      " + again % "(some me)",
          "    | none =>", "      IO.println \"new %s\"" % ("pre" if k.ctor_pre else "MEMORY ERROR"), "      " + again % "me?"]
    for c in k.factories:       # `checked`: the line after the constructor's
        words = ["c%d" % i for i in range(len(c.params))]
        L += ["  | [%s], _ =>" % ", ".join(['"%d"' % (len(k.public) + 1)] + words),
              "    match %s.checked%s%s with" % (n, k.ga, "".join(" " + value(t, w) for (_, t), w in zip(c.params, words))),
              "    | some (.gave me) =>", "      IO.println s!\"new inv=%s\"" % inv, "      " + again % "(some me)",
              "    | some .thrown =>", "      IO.println \"new thrown\"", "      " + again % "me?",
              "    | some _ =>", "      IO.println \"new ended\"", "      " + again % "me?",
              "    | none =>", "      IO.println \"new MEMORY ERROR\"", "      " + again % "me?"]
    for i, m in enumerate(k.public):
        pats = ["a%d" % j for j in range(len(m.params))]
        args = "".join(" " + value(t, "a%d" % j) for j, (_, t) in enumerate(m.params))
        r = "-" if m.result is None else "{wr r}" if isinstance(m.result, GenT) else "{r.toNat}"
        L += ["  | [%s], some me =>" % ", ".join(['"%d"' % i] + pats),
              "    match %s.%s%s%s me%s with" % (n, lean_name(m.name), k.ga, " 4294967296" if m.fuel else "", args),
              "    | some (me, %s) =>" % ("_" if m.result is None else "r"),
              "      IO.println s!\"%s %s inv=%s\"" % (m.name, r, inv), "      " + again % "(some me)",
              "    | none =>", "      IO.println \"%s %s\"" % (m.name, "pre" if m.pre else "MEMORY ERROR"), "      " + again % "(some me)"]
    L += ["  | _, none =>", "    IO.println \"no object\"", "    " + again % "none",
          "  | _, _ => IO.println \"a line the script should not have\"", "",
          "partial def all (stdin : IO.FS.Stream) (sofar : Array String) : IO (List String) := do",
          "  let line ← stdin.getLine",
          "  if line.isEmpty then return sofar.toList",
          "  all stdin (sofar.push (line.splitOn \"\\n\").head!)", "",
          "def main : IO Unit := do",
          "  let lines ← all (← IO.getStdin) #[]"]
    for tag, _, lean_t, _, bounds, rd, wr in AT:
        L += ["  IO.println \"%s\"" % tag,
              "  run %s (fun w => %s) (fun (r : %s) => %s) none lines" % (" ".join(bounds), rd, lean_t, wr)]
    return "\n".join(L) + "\n"


def emit_diff_cpp_generic(k, header):
    n, T = k.name, k.generic[0]
    pre = header.endswith(".read.hpp")
    q = "%s<%s, A, B>" % (k.qual, T)
    inv = "(int)at->invariant()" if k.inv is not None else "1"
    L = ["/* GENERATED by prover/prooc.py. %s itself, at four types, driven by the script on standard input. */" % n]
    if pre:
        L += ["#define pre(x)"]
    L += ["#define post(x)"]     # (as above)
    L += ["#define prooc_pre(x) do { if (!(x)) throw 0; } while (0)", "#define STRONG_CHECK( condition, from ) do { (void)( from ); if ( !( condition ) ) throw 0; } while ( 0 )"]
    L += ['#include "%s"' % header, "#include <cstdint>", "#include <cstdio>", "#include <cstring>", "#include <new>",
          "#include <sstream>", "#include <iostream>", "#include <string>", "#include <type_traits>", "#include <vector>", "",
          "template <typename T> static T rd(unsigned long long w) {",
          "  if constexpr (std::is_floating_point_v<T>) {",
          "    T v; if (sizeof(T) == 4) { uint32_t b = (uint32_t)w; std::memcpy(&v, &b, 4); } else { uint64_t b = w; std::memcpy(&v, &b, 8); }",
          "    return v;", "  } else return (T)w;", "}", "",
          "template <typename T> static unsigned long long wr(T r) {",
          "  if constexpr (std::is_floating_point_v<T>) {",
          "    if (sizeof(T) == 4) { uint32_t b; std::memcpy(&b, &r, 4); return b; }",
          "    uint64_t b; std::memcpy(&b, &r, 8); return b;",
          "  } else return (unsigned long long)(uint64_t)r;", "}", "",
          "template <typename %s, %s A, %s B> static void run(const char *tag, const std::vector<std::string> &lines) {" % (T, T, T),
          '  std::printf("%s\\n", tag);',
          "  alignas(%s) unsigned char store[sizeof(%s)];" % (q, q), "  %s *at = nullptr;" % q,
          "  for (const std::string &line : lines) {",
          "    std::istringstream in(line);", "    int which; in >> which;",
          '    if (!at && which < %d) { std::printf("no object\\n"); continue; }' % len(k.public)]

    def read(params, L):
        args = []
        for j, (_, t) in enumerate(params):
            L.append("      unsigned long long n%d; in >> n%d;" % (j, j))
            args.append("rd<%s>(n%d)" % (T, j) if isinstance(t, GenT) else "(%s)n%d" % (cpp_type(t), j))
        return ", ".join(args)

    for i, m in enumerate(k.public):
        L += ["    if (which == %d) {" % i, "      try {"]
        call = "at->%s(%s)" % (m.name, read(m.params, L))
        if m.result is None:
            L += ["      %s;" % call, '      std::printf("%s - inv=%%d\\n", %s);' % (m.name, inv)]
        else:
            L += ["      unsigned long long r = %s;" % ("wr<%s>(%s)" % (T, call) if isinstance(m.result, GenT) else call),
                  '      std::printf("%s %%llu inv=%%d\\n", r, %s);' % (m.name, inv)]
        L += ['      } catch (int) { std::printf("%s pre\\n"); }' % m.name, "    }"]
    L += ["    if (which == %d) {" % len(k.public), "      try {"]
    made = read(k.ctor_params, L)
    L += ["        %s made%s;" % (q, "(%s)" % made if made else ""),
          "        if (at) *at = made; else at = new (store) %s(made);" % q,
          '        std::printf("new inv=%%d\\n", %s);' % inv,
          '      } catch (int) { std::printf("new pre\\n"); }', "    }"]
    for c in k.factories:
        L += ["    if (which == %d) {" % (len(k.public) + 1), "      try {"]
        made = read(c.params, L)
        L += ["        %s made = %s::checked(%s);" % (q, q, made),
              "        if (at) *at = made; else at = new (store) %s(made);" % q,
              '        std::printf("new inv=%%d\\n", %s);' % inv,
              '      } catch (int) { std::printf("new pre\\n"); } catch (...) { std::printf("new thrown\\n"); }', "    }"]
    L += ["  }", "}", "",
          "int main() {", "  std::vector<std::string> lines;", "  std::string line;",
          "  while (std::getline(std::cin, line)) lines.push_back(line);"]
    for tag, cpp_t, _, bounds, _, _, _ in AT:
        L.append('  run<%s, %s>("%s", lines);' % (cpp_t, ", ".join(bounds), tag))
    L += ["  return 0;", "}"]
    return "\n".join(L) + "\n"


SPECIAL = [0x3ff0000000000000, 0xbff8000000000000, 0x4004000000000000, 0x4004000000000001, 0x7ff8000000000000,
           0x7ff0000000000000, 0xfff0000000000000, 0x8000000000000000, 0x3f800000, 0xbfc00000, 0x40200000, 0x40200001,
           0x7fc00000, 0x7f800000, 0xff800000, 0x80000000, 5, 4, 1000, 1001, (1 << 64) - 5, (1 << 64) - 6]


def emit_script(k, steps):
    """A seeded script of calls: half the numbers small, so that edges are met."""
    import random
    rng = random.Random(12345)

    def term(depth):
        """A term made of what term.h makes: small numbers, the key and what a user hands an end, in
        pairs and seals. Half the time at the top, the shape an end of an exchange sends: a public
        number beside a term sealed under the key with that number as its nonce."""
        if depth == 0 or rng.random() < 0.4:
            return rng.choice(["p%d" % rng.randrange(3), "s0", "s%d" % rng.randrange(1, 3), "p%d" % rng.randrange(1 << 64)])
        if rng.random() < 0.5:
            return "P.%s.%s" % (term(depth - 1), term(depth - 1))
        return "S.%s.%s.%s" % (term(depth - 1), term(depth - 1), term(depth - 1))

    def number(t):
        if isinstance(t, TermT):
            if rng.random() < 0.5:
                n = "p%d" % (rng.randrange(4) if rng.random() < 0.9 else (1 << 64) - 1)
                return "P.%s.S.s0.%s.%s" % (n, n, term(2))
            return term(3)
        if isinstance(t, GenT):     # its bits: small, or an edge of one of the four types, or anything
            return str(rng.choice([rng.randrange(8), rng.choice(SPECIAL), rng.randrange(1 << 64)]))
        if t.signed and t.width == 32 and rng.random() < 0.8:      # a code point (a wchar_t): the brackets, a mark, letters, controls, past the edges
            return str(rng.choice([0x5b, 0x5d, 0x21, 0x61, 0x7a, 0x20, 0x1f, 0x0, 0x7f, 0x1b, 0x7, 0x10ffff, (1 << 32) - 1, 1 << 31]))
        return str(rng.randrange(2) if t.is_bool else rng.randrange(8) if rng.random() < 0.5 else rng.randrange(1 << t.width))

    lines = []
    made = lined(k) if not k.generic else k.ctors + k.factories
    kinds = len(k.public) + len(made)
    for _ in range(steps if kinds else 0):
        i = rng.randrange(kinds)
        words = [str(i)]
        for _, t in (k.public[i].params if i < len(k.public) else made[i - len(k.public)].params):
            if isinstance(t, ClassT):
                words += [number(ct) for _, ct in t.params()]
            elif isinstance(t, BytesT) and i == len(k.public):     # a constructor's: often of a length it may test for
                n = rng.randrange(12) if rng.random() < 0.5 else rng.randrange(48)
                words.append(bytes(rng.randrange(256) for _ in range(n)).hex() or "-")
            elif isinstance(t, BytesT) and t.bounds:      # as many bytes as the bounds allow
                n = rng.randrange(t.bounds[0], min(t.bounds[1], t.bounds[0] + 48) + 1)
                words.append(bytes(rng.randrange(256) for _ in range(n)).hex() or "-")
            elif isinstance(t, BytesT):
                n = t.fixed if t.fixed else rng.randrange(48)
                words.append(bytes(rng.randrange(256) for _ in range(n)).hex() or "-")
            else:
                words.append(number(t))
        lines.append(" ".join(words))
    return "\n".join(lines + edge_lines(k, made)) + "\n"


# Numbers at an edge (docs/MEASURE_comparison.md, "values never hit the edge"): every bit set (-1 of
# a signed type), only the top bit (a signed type's least), and 256 (not 0, its low byte 0). A
# random number of 32 bits or more is almost never one of them, and a meaning wrong only there (a
# literal's top bit, a widening, a shift of a top bit, a number tested on its low byte, a wrap)
# was not seen. Each is a line per method and constructor, every number it takes at that edge and its
# bytes the edge's low byte, after the seeded lines (which are as they were).
EDGES = ("all", "top", "256")


def edge_lines(k, made):
    if k.generic:       # a template's numbers are its four types' bits, edges among them already (SPECIAL)
        return []

    def at(edge, width):
        return {"all": (1 << width) - 1, "top": 1 << (width - 1), "256": 256 % (1 << width)}[edge]

    def word(edge, t):
        if isinstance(t, BytesT):
            n = t.fixed if t.fixed else t.bounds[0] if t.bounds and t.bounds[0] > 0 else min(8, t.bounds[1]) if t.bounds else 8
            return (bytes([at(edge, 8)]) * n).hex() or "-"
        return "1" if t.is_bool else str(at(edge, t.width))

    lines = []
    for i, f in enumerate(list(k.public) + list(made)):
        if any(isinstance(t, (TermT, GenT)) for _, t in f.params):
            continue
        for edge in EDGES:
            words = [str(i)]
            for _, t in f.params:
                words += [word(edge, ct) for _, ct in t.params()] if isinstance(t, ClassT) else [word(edge, t)]
            lines.append(" ".join(words))
    return lines
