import Lean
open Lean

/-! The words that begin a command, as this Lean reads a proof file: `lean --run Commands.lean M...`,
with the prover's library M... on LEAN_PATH, prints each first token of a parser of the `command`
category in the environment they and Init make, one a line. A proof imports nothing else that
declares syntax (its other imports are generated, or proofs held to the same list), so these are every
word at which Lean may begin a command in it. allowlist.py refuses each of them but the few a proof
may say (prover/README.md, *What a proof file may say*). Made once for each Lean and text of the
library, with the audit (prove.sh), so that a Lean that adds a command adds a refusal. -/

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  -- the library's syntax is in the parser extension's entries, read when its modules are loaded
  enableInitializersExecution
  let env ← importModules ((`Init :: args.map String.toName).map ({ module := · })).toArray {} (loadExts := true)
  let some cat := (Parser.parserExtension.getState env).categories.find? `command
    | do IO.eprintln "Commands.lean: no command category"; return 1
  -- a parser with no first token would be tried at every word: none may be, or this list says too little
  unless cat.tables.leadingParsers.isEmpty do
    IO.eprintln s!"Commands.lean: {cat.tables.leadingParsers.length} command parsers have no first token"
    return 1
  for (tk, _) in cat.tables.leadingTable.toList do
    IO.println (tk.toString (escape := false))
  return 0
