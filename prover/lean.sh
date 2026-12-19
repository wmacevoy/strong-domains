#!/bin/sh
# lean.sh DIR LEAN [--draft] [--axioms NAME] ARGS...: every run of Lean on a file, but the prelude's compile of the prover's own
# Lean (prove.sh, LEAN_OWN): each FILE.lean among ARGS that is not the prover's own text (a file under a
# gen/ directory, which prooc.py writes in this run; or the prover's library, byte for byte) is held to
# the allow-list first (allowlist.py --any-import, by Lean's own parser: prover/README.md, What a proof
# file may say), then Lean runs sealed: capped.sh --writes DIR, every file read-only but DIR.
# Why one script: the Fable review of 2cf947c (finding 14) found draft.py's check.sh running Lean
# unsealed and unlisted, on agent-written text, beside prove.sh's sealed runs; a rule applied where each
# caller remembers it is applied in too few places. test_prooc.py's held_parses holds every caller to it.
# --axioms NAME: Lean runs on the last FILE.lean held, with `#print axioms NAME` after it (a command the
# list refuses in a proof: draft.py's check.sh, which says what a statement rests on), written in DIR.
# --draft: `sorry` allowed (allowlist.py --sorry): draft.py's runs alone, which leave a statement as sorry and give no
# verdict; prove.sh never passes it, and its audit refuses sorryAx.
# PROVER_PARSE: Parse.lean compiled (prove.sh's cache); without it, a file to hold is refused.
set -e
dir=$1; lean=$2; shift 2
axioms="" sorry=""
if [ "$1" = --draft ]; then sorry=--sorry; shift; fi
if [ "$1" = --axioms ]; then axioms=$2; shift 2; fi
last=""
home=$(cd "$(dirname "$0")" && pwd)
for a in "$@"; do
    case "$a" in
        *.lean) ;;
        *) continue ;;
    esac
    case "$a" in
        gen/*|*/gen/*) continue ;;
    esac
    own=""
    for l in "$home"/*.lean; do cmp -s "$a" "$l" && own=1 && break; done
    [ -z "$own" ] || continue
    last=$a
    [ -n "$PROVER_PARSE" ] && [ -x "$PROVER_PARSE" ] || { echo "lean.sh: cannot hold $a to the allow-list: PROVER_PARSE is not Parse.lean compiled (prove.sh makes it)" >&2; exit 1; }
    LEAN_SYSROOT=$(cd "$(dirname "$(command -v "$lean")")/.." && pwd -P) "${PYTHON:-python3}" "$home/allowlist.py" --parse "$PROVER_PARSE" --any-import $sorry "$a" >&2 \
        || { echo "lean.sh: $a says what a proof may not (prover/README.md, What a proof file may say)" >&2; exit 1; }
done
if [ -n "$axioms" ]; then
    [ -n "$last" ] || { echo "lean.sh: --axioms with no file held" >&2; exit 1; }
    case "$axioms" in *[!A-Za-z0-9_.]*) echo "lean.sh: --axioms $axioms: not a name" >&2; exit 1 ;; esac
    { cat "$last"; printf '\n#print axioms %s\n' "$axioms"; } > "$dir/.check.lean"
    exec sh "$home/capped.sh" --writes "$dir" "$lean" "$dir/.check.lean"
fi
exec sh "$home/capped.sh" --writes "$dir" "$lean" "$@"
