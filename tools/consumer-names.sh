#!/bin/sh
# tools/consumer-names.sh: no consumer is named under prover/ outside its history (REQ13/CON-1). A
# consumer may be named only where a source must be checkable: prover/FINDINGS.md and prover/CHANGELOG.md
# here (a changelog is history, and REQ13/CON-2's announcements name the consumer; the principal, 2026-12-17)
# (and outside prover/, docs/ and commit messages); never in the prover's code, samples, tests, trusted files,
# generated files or README (the owner, 2026-12-17: "yes, history only, do it", QUEUE row 68).
# Reads the files git tracks under prover/; prints each line that names one and exits 1, else 0.
#
# The names, in one place. A new consumer adds a line to WORDS (its name, matched as a word in any
# case) and its parts' names that identify it to PARTS (matched as written); a part's name too common
# to identify anyone (Session, Header) is left out.
WORDS='gosh goshlib mosh lwext4'
PARTS='CounterWindow Meetup Registrations CryptoException link_state LinkState put\.h sealed\.h'
HISTORY='prover/FINDINGS.md prover/CHANGELOG.md'
set -e
cd "$(dirname "$0")/.."
pattern="\\b($(echo "$WORDS" | tr ' ' '|'))\\b"
parts="$(echo "$PARTS" | tr ' ' '|')"
files=$(git ls-files prover | grep -v -x -F "$(echo "$HISTORY" | tr ' ' '\n')")
found=$( { echo "$files" | xargs grep -n -I -i -E "$pattern" -- || true; echo "$files" | xargs grep -n -I -E "$parts" -- || true; } | sort -u)
if [ -n "$found" ]; then
    echo "$found"
    echo "consumer-names: FAIL: a consumer is named under prover/ outside its history, $HISTORY (REQ13/CON-1): say \"a consumer\", and give the origin in prover/FINDINGS.md"
    exit 1
fi
echo "consumer-names: no consumer named under prover/ outside its history, $HISTORY"
