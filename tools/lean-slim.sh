#!/bin/sh
# lean-slim.sh FROM TO: of the Lean release unpacked at FROM, what the prover uses, copied to TO:
# lean and leanchecker, the shared libraries they load, and the compiled libraries Init, Std and
# Lean (the audit imports Lean), without their editor indexes (.ilean); and leanc, which prove.sh
# uses to compile the audit to a program (since 8ce1ff1), with the clang, linker, C headers and
# libraries it links. Left out: Lake's program, the sources, the other tools. For the image
# (tools/image/Dockerfile); that this is enough is shown by gosh's proofs passing in it. (The image
# of 2026-11-21 had no leanc, and gosh's proofs failed in it from 2026-12-07: "leanc: not found".)
set -e
from=$1; to=$2
[ -x "$from/bin/lean" ] || { echo "lean-slim: no Lean at $from" >&2; exit 2; }
mkdir -p "$to/bin" "$to/lib/lean"
cp "$from/bin/lean" "$from/bin/leanchecker" "$to/bin/"
cp -P "$from"/lib/lean/*.so "$to/lib/lean/"
cp "$from/bin/leanc" "$from/bin/clang" "$from/bin/ld.lld" "$to/bin/"
cp -r "$from/include" "$to/"
cp "$from"/lib/lean/*.a "$to/lib/lean/"
for f in "$from"/lib/*; do      # clang's own libraries, the C library it links against, crt*.o
    case "${f##*/}" in lean|lean-beam) ;; *) cp -a "$f" "$to/lib/" ;; esac
done
for m in Init Std Lean; do
    (cd "$from/lib/lean" && find "$m" "$m.olean"* "$m.ir"* -type f ! -name '*.ilean' 2>/dev/null) | while read -r f; do
        mkdir -p "$to/lib/lean/$(dirname "$f")"
        cp "$from/lib/lean/$f" "$to/lib/lean/$f"
    done
done
cp "$from/LICENSE" "$to/" 2>/dev/null || true
cp -r "$from/LICENSES" "$to/" 2>/dev/null || true
