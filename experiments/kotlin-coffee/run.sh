#!/bin/sh
# The experiment, whole: the mimed prover's reader on the domains and on each red case, a compile,
# the claim generator (what is owed and what is claimed, run small, kept by key), then conformance
# and the measurement. Needs `pixi install` here once.
# Usage: sh run.sh [seed] [commands]
set -eu
cd "$(dirname "$0")"
run() { pixi run --quiet "$@"; }

echo "== mime: the borrow rules, on src/strong"
python3 mime/borrow_check.py src/strong/*.kt --trusted src/trusted/*.kt && echo "mime: PASS (nothing refused)"

echo "== mime: each red case refused, by the rule it names"
for f in mime/red/*.kt; do
  want=$(sed -n 's#^// refuse: \(M[0-9]\).*#\1#p' "$f")
  if python3 mime/borrow_check.py "$f" | grep -q ": $want:"; then echo "  refused ($want): $f"
  else echo "red: FAIL: $f was not refused by $want"; exit 1; fi
done
echo "red: PASS ($(ls mime/red/*.kt | wc -l | tr -d ' ') refused)"

echo "== compile (the red cases too: Kotlin accepts every one; only the rules refuse them)"
mkdir -p build
run kotlinc -nowarn mime/red/*.kt -d build/red >/dev/null
run kotlinc -nowarn src -include-runtime -d build/coffee.jar

echo "== claims: generated from src/strong, and claims/, run small (generator/generate.py; its cache)"
python3 generator/generate.py ${1:-20261213}

echo "== conformance and measurement"
run java -cp build/coffee.jar ExperimentKt ${1:-20261213} ${2:-200000}
