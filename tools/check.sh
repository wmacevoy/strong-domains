#!/bin/sh
# The check: the prover's own tests (what it reads, refuses and proves of the classes written for
# them, and the audit refusing claims made to cheat); then gosh's proofs, run by this prover, of gosh
# at the commit tools/gosh.commit names, from the checkout beside this project. Success prints "check: PASS". It refuses to start without what it
# needs (SE1/T2).
#
#     tools/check.sh             everything: the prover's own tests, and gosh's proofs by this prover
#     tools/check.sh --lite      the prover's own tests alone
#     tools/check.sh --gosh-lint gosh's lint by this prover: gosh read and linted, nothing proved, no Lean
#     tools/check.sh --gosh      gosh's proofs by this prover alone: with --lite, the whole check in two
#                                runs, for a machine that cannot hold both lanes at once (2026-12-13: the
#                                whole check was killed at a 4 GB cap with the two lanes side by side)
#
# What a merge is held to: --lite and --gosh-lint (the owner, 2026-12-13: "yes, merge on lint and
# lite"). gosh's proofs by a new prover run when gosh moves its prover pin, in gosh's own check, not
# twice. Measured 2026-12-13: --lite 900 s, 1.1 GB peak; --gosh-lint 36 s warm (160 s cold), 300 MB.
#
# gosh's proofs stand in gosh, beside its classes, and gosh runs them by its tools/proofs.sh with
# its own copy of the prover (since 2026-11-21). Here the same proofs are run by this prover, so
# that a change to it is seen on gosh before gosh takes it. gosh is read, never changed (a copy of it is built here): what the
# prover writes goes to build/gosh here.
set -e
cd "$(dirname "$0")/.."
MODE=heavy
for a in "$@"; do
    case "$a" in
        --lite) MODE=lite ;;
        --gosh) MODE=gosh ;;
        --gosh-lint) MODE=gosh-lint ;;
        *) echo "check: cannot start: $a is not --lite, --gosh or --gosh-lint"; exit 2 ;;
    esac
done
LEAN_VERSION=4.36.0
: "${LEAN:=$PWD/.tools/lean-$LEAN_VERSION-linux/bin/lean}" "${PYTHON:=$PWD/.pixi/envs/default/bin/python}" "${GOSH:=$PWD/../gosh}"
export LEAN PYTHON
[ -x "$LEAN" ] || { echo "check: cannot start: no Lean at $LEAN (tools/lean.sh fetches it; or set LEAN)"; exit 2; }
case "$("$LEAN" --version)" in
    *"version $LEAN_VERSION,"*) ;;
    *) echo "check: cannot start: $LEAN is not Lean $LEAN_VERSION, the version pinned"; exit 2 ;;
esac
"$PYTHON" -c 'import clang.cindex' 2>/dev/null || { echo "check: cannot start: $PYTHON has no libclang (pixi install makes one; or set PYTHON)"; exit 2; }

# Two lanes, which share nothing: (1) the prover's own tests and the tutorial, in this checkout;
# (2) gosh's proofs, in a copy of gosh and a copy of the prover of their own (build/gosh-at-COMMIT,
# build/prover-for-gosh). The whole check runs them at once, each with its own log, waits for both
# and says how each ended: on a machine of two cores it takes the longer lane's time, not the sum.
# The prelude and the compiled audit, made once and used by every run of prove.sh in both lanes
# (prover/prove.sh): the same texts make the same entry, whichever lane makes it first.
PROVER_CACHE=$PWD/build/cache; export PROVER_CACHE
prover_lane() {
    # 1. The prover's own tests: first the judge (what it writes of its own classes is what is committed;
    # not run here until 2026-11-29, when it was found failing on main), then the red cases.
    mkdir -p build
    PATH="$(dirname "$LEAN"):$PATH" sh prover/judge.sh || { echo "check: FAIL: the judge (prover/judge.sh)"; exit 1; }
    PATH="$(dirname "$LEAN"):$PATH" "$PYTHON" prover/test_prooc.py > build/prover-tests.log 2>&1 || { tail -n 20 build/prover-tests.log; echo "check: FAIL: the prover's own tests (log: build/prover-tests.log)"; exit 1; }
    echo "prover: its own tests pass ($(grep -c . build/prover-tests.log) lines: build/prover-tests.log)"
    LEAN=$LEAN sh prover/network-spike/check.sh || { echo "check: FAIL: the network spike (prover/network-spike)"; exit 1; }
    LEAN=$LEAN PYTHON=$PYTHON sh prover/exchange/check.sh || { echo "check: FAIL: the exchange (prover/exchange)"; exit 1; }
    # The tutorial's project (course/00-hello.md) proves as the tutorial says, so the tutorial stays true.
    STRONG_DOMAINS=$PWD LEAN=$LEAN PYTHON=$PYTHON sh course/hello/tools/proofs.sh > build/hello.log 2>&1 \
        || { tail -n 20 build/hello.log; echo "check: FAIL: the tutorial's project (course/hello; log: build/hello.log)"; exit 1; }
    echo "hello: the tutorial's project proves (course/hello)"
}

gosh_lane() {
    # 2. gosh's proofs, by this prover: every domain, the lint of all of gosh, and each broken. Of gosh at
    # the commit tools/gosh.commit names, in a copy of its own (build/gosh-at-COMMIT: a clone sharing the
    # objects of the checkout at $GOSH, and of its core), built once per commit: so gosh may be worked on
    # while this runs, and a result here names the gosh it was had of. A prover change gosh needs moves
    # both pins, this one and gosh's tools/prover.commit.
    [ -d "$GOSH/.git" ] || { echo "check: cannot start: no checkout of gosh at $GOSH (set GOSH)"; exit 2; }
    GOSH_COMMIT=$(cat tools/gosh.commit)
    git -C "$GOSH" cat-file -e "$GOSH_COMMIT^{commit}" 2>/dev/null || git -C "$GOSH" fetch -q origin "$GOSH_COMMIT" \
        || { echo "check: cannot start: $GOSH has no commit $GOSH_COMMIT (tools/gosh.commit), and could not fetch it"; exit 2; }
    G=$PWD/build/gosh-at-$GOSH_COMMIT
    if [ ! -f "$G/.built" ]; then
        rm -rf "$G"
        git clone -q --shared --no-checkout "$GOSH" "$G"
        git -C "$G" checkout -q --detach "$GOSH_COMMIT"
        git clone -q --shared --no-checkout "$GOSH/core" "$G/core.part" && mv "$G/core.part/.git" "$G/core/.git" && rmdir "$G/core.part"
        git -C "$G/core" checkout -q --detach "$(git -C "$G" rev-parse HEAD:core)"
        [ ! -d "$GOSH/.deps" ] || ln -s "$GOSH/.deps" "$G/.deps"     # what the core builds with, where gosh fetched it (tools/deps.sh): the machine's, not a commit's
        # (GOSH unset: gosh's own scripts take it for the gosh they work on, which would be the checkout,
        # not this copy of it)
        (cd "$G" && env -u GOSH tools/build.sh) > build/gosh-build.log 2>&1 || { tail -n 20 build/gosh-build.log; echo "check: FAIL: gosh at $GOSH_COMMIT does not build (log: build/gosh-build.log)"; exit 1; }
        touch "$G/.built"
    fi
    [ -x "$G/tools/proofs.sh" ] || { echo "check: cannot start: gosh at $GOSH_COMMIT has no tools/proofs.sh"; exit 2; }
    # gosh is proved by this prover with the trusted files as they stand at the prover gosh names, of
    # which gosh keeps exact copies: prover/trusted/ and the trusted domain's proof (bounded_of). By
    # v5's rule since 2026-12-07 (queue item 48, its last batch; until then STRONG_ABI=v4).
    GP=$PWD/build/prover-for-gosh
    GOSH_PROVER=$(git -C "$G" show HEAD:tools/prover.commit)
    rm -rf "$GP" && mkdir -p "$GP" && cp -R prover/. "$GP/" && rm -rf "$GP/trusted" "$GP/gen" "$GP/build"
    git archive "$GOSH_PROVER" prover/trusted prover/proofs/bounded_ofProof.lean \
        | tar -x -C "$GP" --strip-components=1 || { echo "check: cannot start: no prover $GOSH_PROVER (gosh's tools/prover.commit) here"; exit 2; }
    if [ "$MODE" = gosh-lint ]; then
        # gosh's tools/proofs.sh up to its step 3 (prove): compile, read, ingress, the lint of gosh and of its core
        mark='# 3. prove. Each domain of gosh is proved'
        grep -q "^$mark" "$G/tools/proofs.sh" || { echo "check: cannot start: gosh's tools/proofs.sh at $GOSH_COMMIT has no line '$mark' to stop at"; exit 2; }
        sed "s|^$mark.*|echo 'gosh: read and linted, nothing proved'; exit 0|" "$G/tools/proofs.sh" > "$G/tools/.lint-only.sh"
        (cd "$G" && env -u GOSH PROVER=$GP PROOFS_OUT=$OLDPWD/build/gosh sh tools/.lint-only.sh) || { rm -f "$G/tools/.lint-only.sh"; echo "check: FAIL: gosh's lint (at $GOSH_COMMIT), by this prover"; exit 1; }
        rm -f "$G/tools/.lint-only.sh"
        return 0
    fi
    (cd "$G" && env -u GOSH PROVER=$GP PROOFS_OUT=$OLDPWD/build/gosh tools/proofs.sh) || { echo "check: FAIL: gosh's proofs (at $GOSH_COMMIT), by this prover"; exit 1; }
    echo "gosh: its proofs pass, by this prover (at $GOSH_COMMIT)"
}

if [ "$MODE" = lite ]; then
    prover_lane
    echo "check: PASS (lite: the prover's own tests; NOT run: gosh's proofs by this prover. The whole check is tools/check.sh)"
    exit 0
fi
mkdir -p build
if [ "$MODE" = gosh ]; then
    gosh_lane
    echo "check: PASS (gosh: gosh's proofs by this prover; NOT run here: the prover's own tests, which are --lite)"
    exit 0
fi
if [ "$MODE" = gosh-lint ]; then
    gosh_lane
    echo "check: PASS (gosh-lint: gosh read and linted by this prover, nothing proved; with --lite, what a merge is held to)"
    exit 0
fi
( gosh_lane ) > build/gosh-lane.log 2>&1 &
gosh_pid=$!
set +e
( set -e; prover_lane ); prover_rc=$?
wait "$gosh_pid"; gosh_rc=$?
set -e
tail -n 1 build/gosh-lane.log
[ "$gosh_rc" -eq 0 ] || { tail -n 20 build/gosh-lane.log; echo "check: FAIL: the gosh lane (log: build/gosh-lane.log)"; }
[ "$prover_rc" -eq 0 ] && [ "$gosh_rc" -eq 0 ] || exit $(( prover_rc > gosh_rc ? prover_rc : gosh_rc ))
echo "check: PASS"
