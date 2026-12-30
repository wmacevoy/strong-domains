#!/bin/sh
# green: main is held by prediction (REQ16/CON-2): a merge is made on the change's own cases, and this
# checks origin/main behind the merges and moves a marker, origin's branch green, to each commit of main
# where the checks pass. A consumer's pin moves only to a green commit, and work branches from green.
#
#     tools/green.sh                  started by hand, or by whoever just merged, detached; nobody waits on it
#     GREEN_BASE=COMMIT tools/green.sh     the first run, when origin has no branch green (below)
#
# One run at a time in a checkout (a lock on build/green.lock): a second start says one is running and
# exits 0. Each turn: git fetch; if origin/green is origin/main, it says so and exits 0. Else, in a clone
# of its own (build/green/work, kept with its build/ from one run to the next) at origin/main's commit:
#     ./se --doctor
#     tools/check.sh --narrow NAME... the NAMEs: every member of each domain whose own text the commits
#                                     since green touched (tools/touched.sh, by prover/domains.py), so that
#                                     their proofs and red cases are run here, behind the merge; none where
#                                     no domain's text changed. (Until 2026-12-30 always with no NAME: no proof
#                                     was run here.) A lesson's class is not derived: the merger ran it (CONTRIBUTING.md)
#     tools/check.sh --consumers      where prover/ differs from green's, with BASE = green: each consumer's
#                                     classes at its pin read by the prover at green and at this commit
#     tools/check.sh --gosh, --goshlib    each consumer the consumers lane says is not read as it was: its
#                                     proofs at its pin, by this prover
# All pass: this commit is pushed to origin's refs/heads/green (a fast-forward, never forced), it prints
# "green: COMMIT (S s)", and takes another turn, in case main moved meanwhile. Anything red: green is not
# moved; it prints "green: RED at COMMIT: <the failing check's last line>; commits since green: <list>",
# writes the same to build/green.red (removed when green next moves) and exits 1. It never edits main,
# never reverts and files nothing: a person or an agent patches (CONTRIBUTING.md, Check it).
#
# The first run. Green says the checks passed at a commit, and each turn checks what changed since the
# last green; with no green there is no commit the consumers were read at, and none is guessed:
# GREEN_BASE names the last commit of main held by the checks before a merge (the rule until v16), and
# what is checked is what changed since it. Read only while origin has no green.
#
# Also read: LEAN, PYTHON, GOSH, GOSHLIB (as tools/check.sh; default this checkout's .tools and .pixi,
# which the clone does not have, and ../gosh, ../goshlib beside this checkout). The logs: build/green/logs.
# Exit: 0 green is at main (or another run is at it); 1 RED; 2 it could not start, or could not push.
cd "$(dirname "$0")/.." || exit 2
ROOT=$PWD
mkdir -p build/green/logs || exit 2
exec 9> build/green.lock
flock -n 9 || { echo "green: one is running here (build/green.lock); its logs: build/green/logs"; exit 0; }
: "${LEAN:=$ROOT/.tools/lean-4.36.0-linux/bin/lean}" "${PYTHON:=$ROOT/.pixi/envs/default/bin/python}" "${GOSH:=$ROOT/../gosh}" "${GOSHLIB:=$ROOT/../goshlib}"
export LEAN PYTHON GOSH GOSHLIB
[ -x "$LEAN" ] && [ -x "$PYTHON" ] || { echo "green: cannot start: no Lean at $LEAN, or no Python at $PYTHON (set LEAN, PYTHON)"; exit 2; }
LOGS=$ROOT/build/green/logs
WORK=$ROOT/build/green/work

# red COMMIT BASE LINE: say it, keep it, and stop; green stays where it was.
red() {
    line="green: RED at $1: $3; commits since green: $(git log --format=%h "$2..$1" | tr '\n' ' ')"
    echo "$line"; echo "$line" > build/green.red
    exit 1
}
# run LANE COMMAND...: the command in the clone, its output to the lane's log (without the lock: what it
# leaves running must not hold the next run out)
run() {
    lane=$1; shift
    ( cd "$WORK" && mkdir -p build/tmp && TMPDIR=$PWD/build/tmp "$@" ) > "$LOGS/$lane.log" 2>&1 9>&-
}

while :; do
    git fetch -q --prune origin || { echo "green: cannot start: git fetch origin failed"; exit 2; }
    main=$(git rev-parse -q --verify "refs/remotes/origin/main^{commit}") || { echo "green: cannot start: origin has no branch main"; exit 2; }
    if base=$(git rev-parse -q --verify "refs/remotes/origin/green^{commit}"); then
        [ "$base" != "$main" ] || { echo "green: at main already ($(git rev-parse --short "$main")): nothing to check"; exit 0; }
        git merge-base --is-ancestor "$base" "$main" || { echo "green: cannot start: origin/green ($(git rev-parse --short "$base")) is not an ancestor of origin/main: main was rewritten, or green moved by hand"; exit 2; }
    else
        [ -n "$GREEN_BASE" ] || { echo "green: cannot start: origin has no branch green: name the last commit of main held by the checks before a merge (GREEN_BASE=COMMIT; this file's head)"; exit 2; }
        base=$(git rev-parse -q --verify "$GREEN_BASE^{commit}") && git merge-base --is-ancestor "$base" "$main" \
            || { echo "green: cannot start: GREEN_BASE=$GREEN_BASE is not a commit of origin/main"; exit 2; }
        echo "green: origin has no branch green: checked from GREEN_BASE $(git rev-parse --short "$base")"
    fi
    start=$(date +%s)
    short=$(git rev-parse --short "$main")
    [ ! -e "$WORK" ] || [ -d "$WORK/.git" ] || { echo "green: cannot start: $WORK is there and is not a clone"; exit 2; }
    [ -d "$WORK/.git" ] || git clone -q --shared --no-checkout "$ROOT" "$WORK" || exit 2
    git -C "$WORK" checkout -q -f --detach "$main" && git -C "$WORK" clean -q -fd || { echo "green: cannot start: no checkout of $short in $WORK"; exit 2; }
    rm -f "$LOGS"/*.log
    echo "green: checking $short ($(git rev-list --count "$base..$main") commits since $(git rev-parse --short "$base")); logs: build/green/logs"

    run doctor ./se --doctor || red "$short" "$base" "./se --doctor: $(tail -n 1 "$LOGS/doctor.log")"
    # (the narrow check runs the ingress cases where ingress.py or a sample differs from origin/main, which
    # in the clone is this commit: said here, of what changed since green)
    ingress=""; git diff --quiet "$base" "$main" -- prover/ingress.py prover/sample || ingress=1
    # (the names of the domains touched since green, by the commit's own tools: what is proved here, not only read)
    names=$(cd "$WORK" && PYTHON=$PYTHON sh tools/touched.sh "$base" "$main" 2> "$LOGS/touched.log") || red "$short" "$base" "tools/touched.sh: $(tail -n 1 "$LOGS/touched.log")"
    cat "$LOGS/touched.log" | sed 's/^/green: /'
    run narrow env ${ingress:+NARROW_INGRESS=1} tools/check.sh --narrow $names || red "$short" "$base" "tools/check.sh --narrow $names: $(tail -n 1 "$LOGS/narrow.log")"
    if ! git diff --quiet "$base" "$main" -- prover; then
        if ! run consumers env BASE="$base" tools/check.sh --consumers; then
            # What is owed, as tools/gate.sh reads it: a consumer named as not read as it was is paid by
            # its own lane; any other failure of the lane (a consumer not read, no pin) no proof pays.
            owed=$(sed -n 's/^check: FAIL: \([a-z0-9]*\) is not read as it was: .*/\1/p' "$LOGS/consumers.log" | tr '\n' ' ')
            other=$(grep '^check: FAIL' "$LOGS/consumers.log" | grep -v -c -e '^check: FAIL: [a-z0-9]* is not read as it was: ' -e '^check: FAIL: a consumer is not read as it was, or was not read (above)$')
            [ -n "$owed" ] && [ "$other" = 0 ] || red "$short" "$base" "tools/check.sh --consumers: $(grep '^check: FAIL' "$LOGS/consumers.log" | grep -v 'is not read as it was: ' | head -n 1)"
            for c in $owed; do
                echo "green: $c is not read as it was: its proofs at its pin are run (tools/check.sh --$c)"
                run "$c" tools/check.sh "--$c" || red "$short" "$base" "tools/check.sh --$c ($c not read as it was): $(tail -n 1 "$LOGS/$c.log")"
            done
        fi
    fi

    git push -q origin "$main:refs/heads/green" || { echo "green: the checks pass at $short, and the push of green failed (not a fast-forward, or no access): green not moved"; exit 2; }
    rm -f build/green.red
    echo "green: $main ($(( $(date +%s) - start )) s)"
done
