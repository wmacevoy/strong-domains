# trusted

What a program's proofs rest on, owned here and nowhere else. A program that is proved by this
prover keeps an exact copy of each file it uses, under its own `src/strong/`: it must build without
this project, and the copy is checked, byte for byte, against this one at the prover's commit it is
proved with (gosh: `tools/proofs.sh`, at `tools/prover.commit`). The names were chosen by the owner,
2026-11-26: "call it trusted".

| File | What it is | Held by |
| --- | --- | --- |
| `bounded.h` | `bounded<a, b, type>`: a number from a to b as a type, made by a proved class by its constructor, which owes the bounds, or by anyone by `bounded_of::checked( raw )`, which tests and throws `out_of_bounds` | **proved** here, once for every type and bounds: `from/bounded_of`, `proofs/`, and the red cases in `test_prooc.py`. A class that takes one rests on that proof (gosh's `CounterWindow`) |
| `caller.h` | who called a way in, and the end of the process when what it tests is not so: REQUIREMENTS_v4's, kept until gosh moves to v5 | read by a person: it writes to standard error and ends the process |
| `throws.h` | `THROWS( E, ... )`: what a function may throw, in its declaration (REQUIREMENTS_v5) | read by a person, and by the compiler, which checks each is a `std::exception` |
| `term.h` | `Strong::Term`, what an end of an exchange sends, receives and seals, and the only functions that may be applied to one (`pub`, `key`, `pair`, `first`, `second`, `is_pub`, `number`, `seal`, `opens`, `opened`, which take only a `pub` as a nonce and the key or a `pub` as a key (`sealable`); and for a codec, `secret`, `is_pair`, `is_secret`, `secret_number`, the first and last of which exchange.py refuses in an end or a part of one); the bodies are terms as trees, for running and the comparison | read by the generator as `Network.Term` and `Network.Ops` (`../Network.lean`), the prover's own text of it written into what is read; that the two mean the same is read by a person, and tested by the comparison (`Sender`, `Receiver`, `Fields`) |
| `frames.h` | `Strong::Frames<C>`: the one place an end's terms meet the bytes (since 2026-12-15), the bytes opaque (round 7): a datagram handed to the adopter's frame codec `C` to open, and what it opens to handed to an end as a term (`take`); what an end gives back handed to `C` to seal into the caller's window (`take`, `act`); the window wiped once opened; nothing else of it public; each step asked, sealed, then committed, so a step it cannot finish is refused by returning false, the end as it was, and the codec handed nonces only rising, so never one twice. It parses no byte: the codec (head, layout, cipher binding, key) is the adopter's, proved or assumed by it | read by a person against `../Frames.lean` (`Network.Frames`: `frames`, `got`, `toSend`, `bytes`), whose theorems `Frames.is` and `Frames.reach` are proved there, on Lean's axioms only, under the one K4 (`Frames.Reach`), of every codec keeping `Frames.Laws`; and run (`../frames/run.cpp`, over the sample codec `../sample/frames/framing.h`) |
| `subarray.h` | a window on elements one after another (`subarray`: `at`, `size`, `copy` and `sub`; and `data`, its pointer, only where the program names: the lint's rule a pointer out), one said to begin aligned, made only where the program names (`aligned`: the lint's rule an aligned window), and one whose length is its type (`fixed`) | read by a person, and by the lint: each keeps a pointer, which no proved class may |

The samples use them where they stand (`sample/strong/bounded.h`, `caller.h`, `frames.h`, `subarray.h` and `term.h` are links here).
A change to one is a change to every program that copies it: it is proved here first, and a program
takes it by moving its prover commit and its copy together.
