#!/bin/sh
# The gate: what a merge that changes prover/ is held to (CONTRIBUTING.md, *Check it*), as one command,
# of the commit checked out, on the machine where it is started (a burst server someone brought up, or
# make for a few lanes; it starts no server).
#
#     tools/gate.sh cached|uncached [LANE...]
#
#     uncached   a release's gate, and a merge's that changes the cache itself: fresh clones, PROOF_CACHE=off
#     cached     any other merge's gate: the clones of the last gate here kept with their build/, so a
#                verdict keyed as when it last passed is not made again (a cache hit is proved already)
#     (no default: the table's head says which it was)
#
# The lanes, each in a clone of its own under GATE_DIR (default build/gate), its log in GATE_DIR/logs:
#     doctor       ./se --doctor, first and alone; red, nothing else is started
#     red-GROUP    ONLY=GROUP prover/test_prooc.py, every group of RED_GROUPS below side by side: the red
#                  cases, fail fast: one group red stops every lane
#     narrow       tools/check.sh --narrow
#     gosh         tools/check.sh --gosh      (GOSH: the checkout of gosh, default ../gosh)
#     goshlib      tools/check.sh --goshlib   (GOSHLIB: the checkout of goshlib, default ../goshlib)
#     lite         tools/check.sh --lite, started once every red group is green: it takes every core
# narrow, gosh and goshlib start beside the red groups (they take a core or two each, and gosh's is the
# longest lane). No LANE: all of them. With LANE...: those alone, and the last line says the gate was cut.
#
# At the end: a table, each lane's seconds, how it ended and its log's last line; then gate: PASS, exit 0,
# or gate: FAIL, exit 1. It refuses to start (exit 2) with changes not committed, as a clone has none of them.
#
# Also read: LEAN, PYTHON (as tools/check.sh; default this checkout's .tools and .pixi, which the clones
# do not have); TEST_JOBS (each red group's cases at a time; default jobs_of below, measured on 16 cores);
# GOSH_AT_HEAD=1 (on a burst server, where GOSH is a copy holding one commit of its own and not the pin:
# the gosh lane's clone gets that commit as its tools/gosh.commit, as tools/check.sh's head says).
cd "$(dirname "$0")/.." || exit 2
ROOT=$PWD
RED_GROUPS="red keys fable3 fable4 accepted allowlist fable fable2 nodrop q103 walk keep replay"
jobs_of() { case $1 in red) echo 6 ;; fable3|fable4|q103|nodrop) echo 2 ;; *) echo 1 ;; esac; }

case "$1" in
    uncached) PROOF_CACHE=off; export PROOF_CACHE; HOW="uncached (fresh clones, PROOF_CACHE=off)" ;;
    cached) [ "${PROOF_CACHE:-on}" != off ] || { echo "gate: cannot start: cached, with PROOF_CACHE=off in the environment"; exit 2; }
            HOW="cached (the clones of the last gate here, their build/ kept)" ;;
    *) echo "gate: cannot start: say cached or uncached first (CONTRIBUTING.md, Check it: which gate may use the cache)"; exit 2 ;;
esac
CACHE=$1; shift
ALL="doctor $(for g in $RED_GROUPS; do printf 'red-%s ' "$g"; done)narrow gosh goshlib lite"
LANES=${*:-$ALL}
for l in $LANES; do
    case "$l" in
        doctor|narrow|gosh|goshlib|lite) ;;
        red-*) grep -q -F "os.environ.get(\"ONLY\") == \"${l#red-}\"" prover/test_prooc.py \
                   || { echo "gate: cannot start: $l: prover/test_prooc.py has no group ONLY=${l#red-} (it would run every case)"; exit 2; } ;;
        *) echo "gate: cannot start: $l is not doctor, red-GROUP, narrow, gosh, goshlib or lite"; exit 2 ;;
    esac
done
[ -z "$(git status --porcelain)" ] || { git status --short | head -n 5; echo "gate: cannot start: changes not committed; the gate is of a commit, each lane in a clone of it"; exit 2; }
COMMIT=$(git rev-parse HEAD)
: "${LEAN:=$ROOT/.tools/lean-4.36.0-linux/bin/lean}" "${PYTHON:=$ROOT/.pixi/envs/default/bin/python}" "${GOSH:=$ROOT/../gosh}" "${GOSHLIB:=$ROOT/../goshlib}"
export LEAN PYTHON GOSH GOSHLIB
[ -x "$LEAN" ] && [ -x "$PYTHON" ] || { echo "gate: cannot start: no Lean at $LEAN, or no Python at $PYTHON (set LEAN, PYTHON)"; exit 2; }
: "${GATE_DIR:=$ROOT/build/gate}"
# cached: every lane's Lean verdicts kept in one store, and read from it (prover/README.md, The store)
[ "$CACHE" != cached ] || { : "${PROOF_STORE:=$GATE_DIR/store}"; mkdir -p "$PROOF_STORE" || exit 2; export PROOF_STORE; }
LOGS=$GATE_DIR/logs
mkdir -p "$LOGS" || exit 2

# Each lane's clone, at the commit: fresh when uncached; cached, the one the last gate here left, its
# files as committed again and what is ignored (build/) kept.
for l in $LANES; do
    c=$GATE_DIR/$l
    rm -f "$LOGS/$l.log" "$LOGS/$l.end" "$LOGS/$l.pgid" "$LOGS/$l.stopped"
    [ ! -e "$c" ] || [ -d "$c/.git" ] || { echo "gate: cannot start: $c is there and is not a clone"; exit 2; }
    [ "$CACHE" = cached ] || rm -rf "$c"
    [ -d "$c/.git" ] || git clone -q --shared --no-checkout "$ROOT" "$c" || exit 2
    git -C "$c" checkout -q -f --detach "$COMMIT" && git -C "$c" clean -q -fd || exit 2
    # (origin/main as it is here: the narrow check asks what changed since it)
    main=$(git rev-parse -q --verify refs/remotes/origin/main) && git -C "$c" update-ref refs/remotes/origin/main "$main"
    [ "$l" != gosh ] || [ -z "$GOSH_AT_HEAD" ] || git -C "$GOSH" rev-parse HEAD > "$c/tools/gosh.commit" || exit 2
done

# start LANE COMMAND...: the command in the lane's clone, in a process group of its own (so stop reaches
# all it started), its output to the lane's log; when it ends, its exit code and seconds to LANE.end.
STARTED=""
start() {
    lane=$1; shift
    (
        cd "$GATE_DIR/$lane" && mkdir -p build/tmp || exit 2
        t0=$(date +%s)
        TMPDIR=$PWD/build/tmp setsid -w sh -c 'echo $$ > "$0"; exec "$@"' "$LOGS/$lane.pgid" "$@" > "$LOGS/$lane.log" 2>&1
        echo "$? $(( $(date +%s) - t0 ))" > "$LOGS/$lane.end"
    ) &
    STARTED="$STARTED $lane"
}
# (TERM, then KILL: Lean runs as the first process of a namespace of its own, prover/capped.sh, which TERM does not end)
stop() {
    for s in TERM KILL; do
        for l in $STARTED; do
            [ -f "$LOGS/$l.end" ] && continue
            : > "$LOGS/$l.stopped"
            [ ! -f "$LOGS/$l.pgid" ] || kill -s $s -- "-$(cat "$LOGS/$l.pgid")" 2> /dev/null     # (-s: dash's kill takes no -TERM before --)
        done
        sleep 2
    done
    wait
}
trap 'stop; echo "gate: stopped"; exit 130' INT TERM
chosen() { case " $LANES " in *" $1 "*) return 0 ;; esac; return 1; }

T0=$(date +%s)
WHEN=$(date -u +'%Y-%m-%d %H:%M')
if chosen doctor; then
    start doctor ./se --doctor
    wait
fi
if ! chosen doctor || [ "$(cut -d' ' -f1 "$LOGS/doctor.end")" = 0 ]; then
    for l in $LANES; do
        case "$l" in
            red-*) g=${l#red-}
                   start "$l" env TEST_JOBS="${TEST_JOBS:-$(jobs_of "$g")}" ONLY="$g" PATH="$(dirname "$LEAN"):$PATH" "$PYTHON" prover/test_prooc.py ;;
            narrow) start narrow tools/check.sh --narrow ;;
            gosh) start gosh tools/check.sh --gosh ;;
            goshlib) start goshlib tools/check.sh --goshlib ;;
        esac
    done
    LITE=""; RED_S=""; R0=$(date +%s)
    ! chosen lite || LITE=1
    while :; do
        left=""; red_left=""; red_bad=""
        for l in $STARTED; do
            if [ -f "$LOGS/$l.end" ]; then
                case "$l" in red-*) [ "$(cut -d' ' -f1 "$LOGS/$l.end")" = 0 ] || red_bad="$red_bad $l" ;; esac
            else
                left="$left $l"
                case "$l" in red-*) red_left=1 ;; esac
            fi
        done
        if [ -n "$red_bad" ]; then
            echo "gate: red cases fail ($red_bad ): every lane stopped"
            stop
            break
        fi
        if [ -z "$red_left" ] && [ -z "$RED_S" ]; then
            RED_S=$(( $(date +%s) - R0 ))
            [ -z "$LITE" ] || { start lite tools/check.sh --lite; continue; }
        fi
        [ -n "$left" ] || break
        sleep 2
    done
fi

# The table: a lane not started (the doctor, or a red group, failed first) is not green.
echo
echo "gate at $COMMIT, $HOW, on $(hostname) ($(nproc) cores), $WHEN UTC"
printf '%-14s %8s  %-9s %s\n' lane seconds ended "its log's last line"
bad=""
for l in $LANES; do
    last=$(tail -n 1 "$LOGS/$l.log" 2> /dev/null)
    if [ -f "$LOGS/$l.stopped" ]; then how=stopped; s=-; bad="$bad $l"
    elif [ ! -f "$LOGS/$l.end" ]; then how="not run"; s=-; bad="$bad $l"
    else
        read -r rc s < "$LOGS/$l.end"
        if [ "$rc" = 0 ]; then how=green; else how="RED ($rc)"; bad="$bad $l"; fi
    fi
    printf '%-14s %8s  %-9s %s\n' "$l" "$s" "$how" "$last"
done
case " $LANES " in *" red-"*) [ -z "$RED_S" ] || echo "the red groups, side by side: $RED_S s" ;; esac
echo "all: $(( $(date +%s) - T0 )) s; the logs: $LOGS"
cut=""
[ "$LANES" = "$ALL" ] || cut="; CUT to $(echo $LANES | wc -w) of $(echo $ALL | wc -w) lanes: not a merge's gate"
[ -z "$bad" ] || { echo "gate: FAIL:$bad ($CACHE$cut)"; exit 1; }
echo "gate: PASS ($CACHE$cut)"
