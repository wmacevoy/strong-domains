#!/bin/sh
# Checks every file, each after what it imports, into build/. Lean is the version the project pins
# (4.36.0; elan fetches it). A file is checked again only when it, or what it imports, changed:
# what it imports is its .olean, so a change inside Cpp.lean checks Cpp and All, never User.
set -eu
cd "$(dirname "$0")"
mkdir -p build
for f in Contract User Cpp Kotlin Python JS Jump All; do
  LEAN_PATH=build lean -o build/$f.olean $f.lean
done
echo "contracts: PASS"
