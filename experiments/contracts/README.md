# contracts: a domain's laws over an abstract interface, and a language jump

An experiment (branch `strong-domains-kotlin`, 2026-12-13), not part of the prover. Lean 4.36.0
(the version the project pins; `sh build.sh` checks every file, `contracts: PASS`). Every theorem
rests on `propext`, `Classical.choice` and `Quot.sound` only, the prover's audit's three.

| File | What |
| ---- | ---- |
| `Contract.lean` | Credit's ABI as operations on an opaque state (`CreditABI S`), and its laws (`CreditLaws`). No model, no language |
| `User.lean` | `buyWith`: a credit, coins put in by a recursion, a price paid. Proved from `CreditLaws` alone (`insertAll_takes`, `buyWith_change`) |
| `Cpp.lean`, `Kotlin.lean`, `Python.lean`, `JS.lean` | Credit in each language's numbers, each proved to keep `CreditLaws` |
| `All.lean` | the one user proof, used of all four with nothing proved again; each model run |
| `Jump.lean` | a language jump: C++ Credit's claims (`uint32_t`) and a Kotlin caller's (`Int`) proved equivalent over the bits; and a claim (WaterTank) that does not survive a jump |

## What each language's model says its numbers are

| | numbers | the language's failure, owed never to happen | what the edge must refuse first |
| --- | --- | --- | --- |
| C++ | `BitVec 32`, unsigned, wraps | a memory error (none possible in Credit) | nothing: the type is the range |
| Kotlin | `Int`, wrapped to 32 bits after each `+`/`-` (defined) | an exception (none here) | nothing; negatives are refused by branches |
| Python | `Int`, no bound, never wraps | an exception | anything not exactly an `int`: `5.0 in (5, 10, 25, 100)` and `True == 1` are true |
| JavaScript | `Int`, but a result past 2^53 - 1 is `none` | a number no longer exact: silent rounding | anything not a number, and a non-integer |

The laws are the same in all four. What differs is in each model, and in what its edge refuses
before the domain is reached.

## Claims across a language jump

Claims are written in the domain's own language, for its authors (the owner, 2026-12-13). A
caller in another language writes its own, and a proof says the two are the same claims
(`Jump.jump : CppLaws A ↔ KtLaws (bridge A)`). It holds for Credit because every negative Kotlin
`Int` becomes a `uint32_t` above 2^31, and Credit refuses those too. It does not hold for a claim
a Kotlin author would write of WaterTank ("a negative pours nothing"): through the same bits,
`fill(-100)` fills the C++ tank (`Jump.lean`, last section, by `decide`).

The same jump from JavaScript or Python is a different bridge, and so a different proof:
JavaScript's `ToUint32` truncates (`5.5` is taken as `5`), and Python's `ctypes.c_uint32(-5)`
wraps silently but refuses a `float`. *(From the languages' specifications as remembered; not run
here.)*
