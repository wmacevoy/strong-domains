#!/usr/bin/env python3
"""Two ends of an exchange, as Network.End (prover/Network.lean; docs/PROPOSAL_protocol-claims.md):
from the models the generator wrote of two classes, gen/AModel.lean and gen/BModel.lean, it writes
gen/A_BExchange.lean. An end is a class with a constructor and

    Strong::Term receive( const Strong::Term& got )     what it does when the network hands it a term
    Strong::Term act( const Strong::Term& given )       what it does when its user hands it a term

each giving back the one term it sends (one that tells the network nothing, such as pub( 0 ), when
it has nothing to say). What its user hands it is Network.given i, a value the network does not
know. An end that reads where what it is handed came from (docs/QUEUE.md item 56, G3) has instead

    Strong::Term receive( uint64_t from, const Strong::Term& got )

`from` the address the network hands it from (any it likes); an end of the first form ignores it. It
refuses a class without those methods of those types, and writes nothing then.

With `--codec C`, the two ends are also wire ends (Network.Wire), reading datagrams through the
codec C, a class proved earlier with a constructor of no arguments, `void load( Strong::fixed<N> )`
and `uint64_t number() const`. Each end then has

    Strong::Term take( Strong::fixed<N> head, const Strong::Term& body, Strong::subarray<unsigned char*> out )
                                                       handed a datagram (or, as receive, with
                                                       `uint64_t from` first)
    Strong::Term send( const Strong::Term& given, Strong::subarray<unsigned char*> out )
                                                       when its user hands it a term, as a wire end

with N the same for both.

With `--frames`, the two ends are ends over Strong::Frames (trusted/frames.h; prover/Frames.lean):
each is handed what a frame opened to and gives back what the wrapper seals. The wrapper asks, then
commits, so each step is two methods, a const one saying what it gives back and one taking the step:

    Strong::Term receive_gives( [uint64_t from,] const Strong::Term& got ) const
    void receive( [uint64_t from,] const Strong::Term& got )
    Strong::Term act_gives( const Strong::Term& given ) const
    void act( const Strong::Term& given )

and the step is the pair: what the first gives back of the state before, the state the second
leaves. What the generator read so is the end's inner end, and its end of terms is `Network.Frames.terms` of that,
its bytes `Network.Frames.bytes F` (proved one the other's over the wrapper once, `Frames.is`). THE
RULE, an end's bytes only through Strong::Frames: it refuses such an end that holds a key or a
handle of the cipher, or whose methods take or give a byte window (it would read or write bytes
beside the wrapper's). The codec reads a head of N bytes as C reads it (load, then number), and
any other head as none; a datagram whose head is none is not handed to the end (the step does not
happen). What a wire end sends is a datagram written by its own code (since 2026-12-14, docs/QUEUE.md
item 56, G1): the head it writes into `out`, a window of N bytes lent for the call, each 0 when lent,
and the body it gives back. That this is, read through the codec, what its end of terms sends is
owed of the exchange (Network.Codec.Is), not taken.

With `--frames P`, P is the payload codec the wrapper is built with (trusted/frames.h, THE CODEC), a
class proved earlier, and it writes gen/PPayloadOwed.lean too: what is owed of the codec, that its C++
is some pe and pd that keep the codec's two laws (Network.Frames.Codes; the fresh review, 2).

    python exchange.py A B [--codec C | --frames P] -o gen
"""
import os
import re
import sys


def method(model, cls, name, addressed=False, gives="Network\\.Term"):
    """Whether the generator wrote `name` as taking a term (after an address, if `addressed`), and
    giving back `gives` (a term; `Unit`, nothing)."""
    m = re.search(r"^def %s \(me : %s\) %s\((?:«)?(\w+)(?:»)? : Network\.Term\) : Option \(%s × %s\) := do$"
                  % (re.escape(name), cls, r"\((?:«)?\w+(?:»)? : BitVec 64\) " if addressed else "", cls, gives), model, re.M)
    return m is not None


def addressed(gen, cls):
    """Whether the end's receive takes the address first (G3), as the generator read it."""
    return method(open(os.path.join(gen, cls + "Model.lean"), encoding="utf-8").read(), cls, "receive", True)


def parts(gen, cls):
    """The end's model and every model it imports, a part's: (class, text) of each."""
    seen, todo = set(), [cls]
    while todo:
        m = todo.pop()
        if m in seen:
            continue
        seen.add(m)
        text = open(os.path.join(gen, m + "Model.lean"), encoding="utf-8").read()
        yield m, text
        todo += [u for u in re.findall(r"^import (\w+)Model$", text, re.M) if os.path.exists(os.path.join(gen, u + "Model.lean"))]


# trusted/term.h's functions a payload codec may call and an end may not: each is proved not sound
# (Sound.lean, `Ops.<name>_unsound`); every other the generator reads (reader.py's TERM_OPS) is a field
# of Sound.lean's `Network.Sound`, proved of every renaming (frames/listed.py checks both).
CODEC_ONLY = ("secret", "secret_number")


def keeps_secrets(gen, cls):
    """Refuse an end that, or a part of which, calls `secret` or `secret_number` (trusted/term.h): a
    payload codec's alone. Network.Knows relates no `pub n` to a `secret n`, so an end could send a
    user's value's number in the clear, or make a secret of a number the network chose, and the model
    would hold the network knows nothing of it (docs/reviews/2026-12-15-fresh-review-frames.md, 1)."""
    for m, text in parts(gen, cls):
        if re.search(r"Network\.Ops\.(%s)\b" % "|".join(CODEC_ONLY), text):
            sys.exit("exchange: refused: %s calls secret or secret_number%s (a payload codec's alone: an end "
                     "that did could send a secret's number, which the network model does not follow)"
                     % (cls, "" if m == cls else ", in its part " + m))


def end(gen, cls):
    path = os.path.join(gen, cls + "Model.lean")
    model = open(path, encoding="utf-8").read()
    for name in ("receive", "act"):
        if not method(model, cls, name) and not (name == "receive" and method(model, cls, name, True)):
            sys.exit("exchange: refused: %s has no `Strong::Term %s( const Strong::Term& )`%s (as %s reads it)"
                     % (cls, name, " nor `receive( uint64_t, const Strong::Term& )`" if name == "receive" else "", path))
    if not re.search(r"^def new : Option %s := do$" % cls, model, re.M):
        sys.exit("exchange: refused: %s has no constructor of no arguments" % cls)
    return ("""def %(lc)s : Network.End %(c)s where
  start := %(c)s.new
  receive s %(xn)s t := (%(c)s.receive s %(x)st).map fun r => (r.1, [r.2])
  act s i := (%(c)s.act s (Network.given i)).map fun r => (r.1, [r.2])
""" % {"c": cls, "lc": cls[0].lower() + cls[1:], "x": "(BitVec.ofNat 64 x) " if addressed(gen, cls) else "", "xn": "x" if addressed(gen, cls) else "_"})


def framed(gen, cls):
    """An end over Strong::Frames: its inner end, as `end` writes it, its end of terms and its bytes;
    refused if it holds a key or a handle, or has a byte window (the rule: an end's bytes only through
    Strong::Frames)."""
    path = os.path.join(gen, cls + "Model.lean")
    model = open(path, encoding="utf-8").read()
    # The key, in the end's model or in any model it imports, a part's (docs/reviews/2026-12-15-codex-frames.md, 7).
    for m, text in parts(gen, cls):
        if "Network.Ops.key" in text:
            sys.exit("exchange: refused: %s, an end over Strong::Frames, holds the key or a handle of the cipher%s "
                     "(the rule: an end's bytes only through Strong::Frames; the key is the binding's)"
                     % (cls, "" if m == cls else ", in its part " + m))
    if "Prooc.Bytes" in model:
        sys.exit("exchange: refused: %s, an end over Strong::Frames, takes or gives a byte window "
                 "(the rule: an end's bytes only through Strong::Frames)" % cls)
    lc = cls[0].lower() + cls[1:]
    # Ask, then commit (trusted/frames.h): each step a const method saying what it gives back and one
    # taking it, giving back nothing; the step is the pair, what is sent asked of the state before.
    for x in (False, True):
        if method(model, cls, "receive_gives", x) and method(model, cls, "receive", x, "Unit"):
            break
    else:
        sys.exit("exchange: refused: %s, an end over Strong::Frames, has no `Strong::Term receive_gives( [uint64_t,] const Strong::Term& ) const`"
                 " and `void receive( [uint64_t,] const Strong::Term& )` of the same arguments (as %s reads it)" % (cls, path))
    if not (method(model, cls, "act_gives") and method(model, cls, "act", gives="Unit")):
        sys.exit("exchange: refused: %s, an end over Strong::Frames, has no `Strong::Term act_gives( const Strong::Term& ) const`"
                 " and `void act( const Strong::Term& )` (as %s reads it)" % (cls, path))
    if not re.search(r"^def new : Option %s := do$" % cls, model, re.M):
        sys.exit("exchange: refused: %s has no constructor of no arguments" % cls)
    inner = """def %(lc)sInner : Network.End %(c)s where
  start := %(c)s.new
  receive s %(xn)s t := (%(c)s.receive_gives s %(x)st).bind fun r => (%(c)s.receive s %(x)st).map fun q => (q.1, [r.2])
  act s i := (%(c)s.act_gives s (Network.given i)).bind fun r => (%(c)s.act s (Network.given i)).map fun q => (q.1, [r.2])
""" % {"c": cls, "lc": lc, "x": "(BitVec.ofNat 64 x) " if x else "", "xn": "x" if x else "_"}
    return inner + """
/-- %(c)s over the wrapper, as an end of terms: what its claims are proved of. -/
def %(lc)s : Network.End %(c)s := Network.Frames.terms %(lc)sInner

/-- %(c)s over the wrapper, as its bytes run (frames.h's `take` and `act`). -/
noncomputable def bytes%(c)s (F : Network.Frames.Spec) : Network.Frames.End %(c)s := Network.Frames.bytes F %(lc)sInner
""" % {"c": cls, "lc": lc}


def take_width(gen, cls):
    """N of the end's `take( Strong::fixed<N>, const Strong::Term&, Strong::subarray<unsigned char*> )`,
    as the generator read it; and the end has `send` as a wire end."""
    model = open(os.path.join(gen, cls + "Model.lean"), encoding="utf-8").read()
    x = r"\((?:«)?\w+(?:»)? : BitVec 64\) " if addressed(gen, cls) else ""
    if not re.search(r"^def take \(me : %s\) %s\(\w+ : Prooc\.Bytes\) \(\w+ : Network\.Term\) \(\w+ : Prooc\.Bytes\) "
                     r": Option \(%s × Network\.Term × Prooc\.Bytes\) := do$" % (cls, x, cls), model, re.M):
        sys.exit("exchange: refused: %s has no `Strong::Term take( %sStrong::fixed<N>, const Strong::Term&, "
                 "Strong::subarray<unsigned char*> )`" % (cls, "uint64_t, " if x else ""))
    if not re.search(r"^def send \(me : %s\) \((?:«)?\w+(?:»)? : Network\.Term\) \(\w+ : Prooc\.Bytes\) "
                     r": Option \(%s × Network\.Term × Prooc\.Bytes\) := do$" % (cls, cls), model, re.M):
        sys.exit("exchange: refused: %s has no `Strong::Term send( const Strong::Term&, Strong::subarray<unsigned char*> )`" % cls)
    text = open(os.path.join(gen, cls + ".subject.hpp"), encoding="utf-8").read()
    m = re.findall(r"Strong::Term\s+take\s*\(\s*(?:(?:\[\[maybe_unused\]\]\s*)?uint64_t\s+\w+\s*,\s*)?(?:\[\[maybe_unused\]\]\s*)?Strong::fixed<\s*(\d+)\s*>", text)
    if len(m) != 1:
        sys.exit("exchange: refused: %s's take does not take a Strong::fixed<N> head" % cls)
    return int(m[0])


def codec(gen, c, n):
    model = open(os.path.join(gen, c + "Model.lean"), encoding="utf-8").read()
    for sig in (r"^def new : Option %s := do$" % c,
                r"^def load \(me : %s\) \(\w+ : Prooc\.Bytes\) : Option \(%s × Unit\) := do$" % (c, c),
                r"^def number \(me : %s\) : Option \(%s × BitVec 64\) := do$" % (c, c)):
        if not re.search(sig, model, re.M):
            sys.exit("exchange: refused: the codec %s has no constructor of no arguments, `void load( Strong::fixed<N> )`"
                     " or `uint64_t number() const`" % c)
    return """/-- The codec, %(c)s: a head of %(n)d bytes is the number %(c)s reads it as (`load`, then `number`);
any other head is none. -/
def decode (bs : List (BitVec 8)) : Option Nat :=
  if h : bs.length = %(n)d then
    ((%(c)s.new >>= fun me => %(c)s.load me ⟨bs.toArray, by simp [h]⟩) >>= fun r => %(c)s.number r.1).map (·.2.toNat)
  else none

def codec : Network.Codec where
  decode := decode

/-- The window a wire end is lent to write the head of what it sends: %(n)d bytes, each 0. -/
def blank : Prooc.Bytes := ⟨Array.replicate %(n)d 0#8, by decide⟩
""" % {"c": c, "n": n}


def wire(gen, cls, n):
    return ("""def wire%(C)s : Network.Wire %(c)s where
  start := %(c)s.new
  receive s %(xn)s d := if h : d.1.length = %(n)d then
    (%(c)s.take s %(x)s⟨d.1.toArray, by simp [h]⟩ d.2 blank).map fun r => (r.1, [(r.2.2.bytes.toList, r.2.1)]) else none
  act s i := (%(c)s.send s (Network.given i) blank).map fun r => (r.1, [(r.2.2.bytes.toList, r.2.1)])
""" % {"c": cls, "C": cls, "n": n, "x": "(BitVec.ofNat 64 x) " if addressed(gen, cls) else "", "xn": "x" if addressed(gen, cls) else "_"})


def payload_owed(gen, p):
    """What is owed of the payload codec P of an exchange over Strong::Frames: its own file, proved by
    proofs/PPayloadProof.lean and audited as any proof (prove.sh)."""
    text = """import Frames
import %(p)sModel

/-! GENERATED by prover/exchange.py for an exchange over Strong::Frames whose payload codec is %(p)s. Do
not edit. WHAT MUST BE PROVEN of that codec (trusted/frames.h, THE CODEC): its C++, as the generator read
it (%(p)sModel.lean), is some pe and pd from any state (Network.Frames.Codes), and they keep the
codec's two laws (Network.Frames.Laws.writes and .reads), which Network.Frames.framed_reach asks of every
wrapper it carries an exchange's claims to. -/

structure %(p)sPayload.Owed : Prop where
  «the codec is some lawful pe and pd» :
    ∃ (pe : Network.Term → Option Network.Frames.Bytes) (pd : Network.Frames.Bytes → Option Network.Term),
      (∀ p x, pe p = some x → pd x = some p) ∧ (∀ x p, pd x = some p → pe p = some x) ∧
      ∀ me : %(p)s, Network.Frames.Codes pe pd me %(p)s.has %(p)s.size %(p)s.write %(p)s.reads %(p)s.read
""" % {"p": p}
    out = os.path.join(gen, "%sPayloadOwed.lean" % p)
    with open(out, "w", encoding="utf-8") as f:
        f.write(text)
    print("exchange: wrote %s" % out)


def main():
    args = sys.argv[1:]
    c = None
    frames = "--frames" in args
    payload = None
    if frames:
        i = args.index("--frames")
        if i + 1 >= len(args) or args[i + 1].startswith("-") or not os.path.exists(os.path.join(args[-1], args[i + 1] + "Model.lean")):
            sys.exit("exchange: refused: --frames names no payload codec P proved before (gen/PModel.lean): "
                     "what is owed of it is the codec's own (the fresh review, 2)")
        payload = args[i + 1]
        args = args[:i] + args[i + 2:]
    if len(args) == 6 and args[2] == "--codec":
        c = args[3]
        args = args[:2] + args[4:]
    if len(args) != 4 or args[2] != "-o":
        sys.exit("usage: python exchange.py A B [--codec C | --frames P] -o GEN")
    a, b, gen = args[0], args[1], args[3]
    keeps_secrets(gen, a)
    keeps_secrets(gen, b)
    if frames and c is not None:
        sys.exit("exchange: refused: an end over Strong::Frames and a codec: the wrapper writes the head")
    wires = ""
    if c is not None:
        n = take_width(gen, a)
        if take_width(gen, b) != n:
            sys.exit("exchange: refused: %s and %s take heads of different lengths" % (a, b))
        wires = "\n" + codec(gen, c, n) + "\n" + wire(gen, a, n) + "\n" + wire(gen, b, n)
    text = """import Network
%(fimp)simport %(a)sModel
import %(b)sModel
%(imp)s
/-! GENERATED by prover/exchange.py from %(a)sModel.lean and %(b)sModel.lean. Do not edit.
The two ends of an exchange, each its class's `receive` and `act` as the generator read them, and
its constructor; what one sends is the term its method gives back.%(wiredoc)s -/

namespace %(a)s_%(b)s

%(ea)s
%(eb)s%(wires)s
end %(a)s_%(b)s
""" % {"a": a, "b": b, "ea": framed(gen, a) if frames else end(gen, a), "eb": framed(gen, b) if frames else end(gen, b),
       "fimp": "import Frames\n" if frames else "", "wires": wires,
       "imp": "" if c is None else "import %sModel\n" % c,
       "wiredoc": "" if c is None else (" As wire ends, each its `take` and `send`: what one sends\n"
                                        "is the head its method writes into the window it is lent, beside the body it gives back.")}
    out = os.path.join(gen, "%s_%sExchange.lean" % (a, b))
    with open(out, "w", encoding="utf-8") as f:
        f.write(text)
    print("exchange: wrote %s" % out)
    if payload is not None:
        payload_owed(gen, payload)


if __name__ == "__main__":
    main()
