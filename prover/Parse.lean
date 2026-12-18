import Lean
open Lean Elab

/-! A proof file as Lean's own parser reads it, for allowlist.py (docs/QUEUE.md item 81; prover/README.md,
*What a proof file may say*): `parse FILE M...` (Parse.lean compiled, as prove.sh makes it), with the prover's library M... on LEAN_PATH, prints
one JSON array a line:

    ["error", LINE, MESSAGE]        each error of Lean's parser, in the header or a command
    ["command", LINE, KIND]         the header (`Lean.Parser.Module.header`), then each command, by its
                                    syntax kind; after each, every piece of it in order:
    ["node", LINE, KIND, DEPTH]     a node of its tree, by its syntax kind, DEPTH below the command
    ["atom", LINE, TEXT, DEPTH]     a token Lean reads as written (a keyword, a symbol, a literal's text)
    ["ident", LINE, NAME, DEPTH]    a name
    ["end", LINE, KIND]             the command's end

Nothing of the file is elaborated, but for the commands that change what Lean's parser reads next:
`open`, `namespace`, `section` and `end` (a scope opened activates its scoped syntax), each elaborated
as Lean's frontend does, its errors not printed (a namespace of a generated module is not in this
environment, and declares no syntax). The environment is Init's and the library's: a proof imports
nothing else that declares syntax (its other imports are generated, or proofs held to the same list).
So each command is parsed as `lean` parses it, by the same parser in the same token table. Exit 0 once
printed; 1 if the file cannot be read. -/

def line (fm : FileMap) (stx : Syntax) (dflt : Nat) : Nat :=
  match stx.getPos? with
  | some p => (fm.toPosition p).line
  | none   => dflt

def say (kind : String) (n : Nat) (what : String) (depth : Nat := 0) : IO Unit :=
  IO.println (Json.arr #[Json.str kind, Json.num n, Json.str what, Json.num depth]).compress

partial def dump (fm : FileMap) (at_ : Nat) (depth : Nat) : Syntax → IO Unit
  | stx@(.node _ kind args) => do
    let n := line fm stx at_
    say "node" n (toString kind) depth
    for a in args do dump fm n (depth + 1) a
  | stx@(.atom _ val) => say "atom" (line fm stx at_) val depth
  | stx@(.ident _ _ val _) => say "ident" (line fm stx at_) (val.toString (escape := false)) depth
  | .missing => say "node" at_ "missing" depth

def errors (msgs : MessageLog) : IO Unit := do
  for m in msgs.toList do
    if m.severity == .error then
      say "error" m.pos.line ((← m.data.toString).replace "\n" " ")

/-- The commands whose elaboration changes how what follows is parsed: the scopes. -/
def scoping : List Name :=
  [``Parser.Command.open, ``Parser.Command.namespace, ``Parser.Command.section, ``Parser.Command.end]

unsafe def main (args : List String) : IO UInt32 := do
  let some file := args.head? | do IO.eprintln "Parse.lean: give the proof file, then the library's modules"; return 1
  -- Lean's own directory, from the `lean` prove.sh runs (LEAN_SYSROOT), or the `lean` on PATH
  initSearchPath (← match (← IO.getEnv "LEAN_SYSROOT") with | some d => pure (System.FilePath.mk d) | none => findSysroot)
  -- the library's syntax (Cxx.lean's `cxx_agree`) is in the parser extension's entries, read when its modules are loaded
  enableInitializersExecution
  let env ← importModules ((`Init :: args.tail.map String.toName).map ({ module := · })).toArray {} (loadExts := true)
  let input ← IO.FS.readFile file
  let ictx := Parser.mkInputContext input file
  let fm := ictx.fileMap
  let (header, mps, msgs) ← Parser.parseHeader ictx
  errors msgs
  say "command" 1 (toString header.raw.getKind)
  dump fm 1 0 header.raw
  say "end" 1 (toString header.raw.getKind)
  let mut st := Command.mkState env {} {}
  let mut mps := mps
  repeat
    let scope := st.scopes.head!
    let pmctx := { env := st.env, options := scope.opts, currNamespace := scope.currNamespace, openDecls := scope.openDecls }
    let (cmd, ps, parsed) := Parser.parseCommand ictx pmctx mps {}
    errors parsed
    let n := line fm cmd 0
    say "command" n (toString cmd.getKind)
    dump fm n 0 cmd
    say "end" n (toString cmd.getKind)
    mps := ps
    if Parser.isTerminalCommand cmd then break
    if scoping.contains cmd.getKind then
      let ctx : Command.Context := { fileName := file, fileMap := fm, cmdPos := cmd.getPos?.getD 0, snap? := none, cancelTk? := none }
      match ← (((Command.elabCommandTopLevel cmd) ctx).run { st with messages := {} }).toIO' with
      | .ok ((), s) => st := { s with messages := {} }
      | .error _ => pure ()
  return 0
