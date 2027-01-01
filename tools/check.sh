#!/bin/sh
# The check: the prover's own tests (what it reads, refuses and proves of the classes written for
# them, and the audit refusing claims made to cheat); then gosh's proofs, run by this prover, of gosh
# at the commit tools/gosh.commit names, from the checkout beside this project. Success prints "check: PASS". It refuses to start without what it
# needs (SE1/T2).
#
# The unit of work is the domain (a namespace: prover/README.md, *The unit is the domain*), and so is the
# unit of this check: say which. With no word it refuses to start, saying how to list them.
#
#     tools/check.sh DOMAIN...   those domains' whole check, and nothing else: each member read and proved
#                                (after what it uses, whose laws are all it sees), what is generated of
#                                them as committed, and the red cases that name a member. It says which
#                                domains use these and were not run: theirs is owed where a boundary or
#                                a claim changed (the neighbours' check). The domains: tools/check.sh --domains
#     tools/check.sh --domains   each domain of the prover's own and its members (prover/domains.py list)
#     tools/check.sh --whole     everything: the prover's own tests, and gosh's proofs by this prover (a
#                                pre-release's check, and a pin move's; the plain command until 2026-12-30)
#     tools/check.sh --narrow [NAME...]  what a merge is held to: every class of the prover's own read
#                                again (no Lean) and gen/ as committed; the suite's cases with no Lean;
#                                and the proofs and red cases of each NAME changed (a sample, a class of
#                                the prover's own, or a lesson's). On make, 2026-12-30: 739 s with no NAME
#                                (728 s a second run), all of it the reader: with no NAME it runs no Lean
#     tools/check.sh --lite      the prover's own tests alone
#     (--narrow, --lite and the whole check first run tools/consumer-names.sh: no consumer named under
#     prover/ outside prover/FINDINGS.md and prover/CHANGELOG.md, REQ13/CON-1)
#     tools/check.sh --gosh-lint gosh's lint by this prover: gosh read and linted, nothing proved, no Lean
#     tools/check.sh --gosh      gosh's proofs by this prover alone: with --lite, the whole check in two
#                                runs, for a machine that cannot hold both lanes at once (2026-12-13: the
#                                whole check was killed at a 4 GB cap with the two lanes side by side)
#     tools/check.sh --consumers each consumer's classes at its pin (tools/gosh.commit, tools/goshlib.commit) read, no
#                                Lean, by the prover before the change (BASE, a commit: by default where this
#                                branch left origin/main) and by this one, and what is generated and how each
#                                reading ended set side by side: what main is held to behind a merge that changes
#                                prover/, with --narrow (REQ16/CON-2; tools/green.sh, BASE the last green). The same: that consumer's proofs are as they
#                                were, and are not run. A difference: it exits 1, naming the consumer and the
#                                classes, and that consumer's proofs (--gosh, --goshlib) are owed before the commit is green
#     tools/check.sh --goshlib   goshlib's proofs by this prover: its tools/proofs.sh, at the commit
#                                tools/goshlib.commit names, in a copy of its own, with this prover in
#                                place of the one goshlib pins. goshlib is private: the checkout at
#                                $GOSHLIB (default ../goshlib) is all it needs, so it runs where that is,
#                                and not on GitHub's runners (CONTRIBUTING.md, *Check it*). Not in the
#                                whole check, which a reader without goshlib must be able to run
#
# What main is held to behind each merge, by tools/green.sh (REQ16/CON-2; before the merge until 2026-12-30,
# REQ15/CON-2): a merge that changes prover/ passes --consumers with --narrow, and
# the lane (--gosh, --goshlib) of each consumer --consumers names; a merge that does not change prover/ is held to --narrow alone
# (the owner, 2026-12-13: "yes, narrow check per merge, full at pin moves"; for merges that change prover/,
# every consumer's lane from 2026-12-16, REQ13/CON-2, and by content since 2026-12-30, the owner, 2026-12-29; until 2026-12-13 --lite and --gosh-lint). The full check (--lite, which runs the judge, and --gosh-lint, or gosh's own proofs)
# runs when gosh moves its prover pin. Why: 160 lands on main since 2026-11-18, about 5 a day since 12-01; the checks before a merge are recorded catching 3 things (627616c, 8f48cff, 9d6463d), each cheap to patch after; main reaches nothing until gosh moves its pin.
# Measured 2026-12-13: --narrow 80 s with no NAME, 162 s with quick, 270 MB (2026-12-30: 779 s with no NAME, then 739 s with
# its classes read side by side: CONTRIBUTING.md, Check it, and docs/QUEUE.md row 151); --lite: CONTRIBUTING.md, Check it;
# --gosh-lint 210 s cold, 710 MB.
#
# On the burst server (a bigger machine by the hour; `burst run --isolated`), the heavy runs go from
# copies that hold no ci/keys/: this project from a clone of it, and gosh only from a copy gosh's
# tools/burst-push made (its files at one commit of its own, ci/keys/ left out), never a checkout of gosh
# there. Inside each isolated copy of this project, and only there: GOSH names that gosh copy, and
# tools/gosh.commit is set to the copy's one commit (whose tree is the gosh commit gosh.commit names
# here), with .tools and .pixi linked from a checkout on the server that has them. So, 2026-12-16:
#     ln -sfn ~/projects/sd-names/.tools .tools; ln -sfn ~/projects/sd-names/.pixi .pixi
#     echo fba1cf37704634b32cbb2cc2be6600607b7730c2 > tools/gosh.commit    # ~/projects/gosh-823: gosh 823bf95
#     GOSH=$HOME/projects/gosh-823 tools/check.sh --gosh
#
# gosh's proofs stand in gosh, beside its classes, and gosh runs them by its tools/proofs.sh with
# its own copy of the prover (since 2026-11-21). Here the same proofs are run by this prover, so
# that a change to it is seen on gosh before gosh takes it. gosh is read, never changed (a copy of it is built here): what the
# prover writes goes to build/gosh here.
set -e
cd "$(dirname "$0")/.."
MODE=heavy
NAMES=""; DOMAINS=""; WHOLE=""
for a in "$@"; do
    case "$a" in
        --lite) MODE=lite ;;
        --gosh) MODE=gosh ;;
        --gosh-lint) MODE=gosh-lint ;;
        --goshlib) MODE=goshlib ;;
        --consumers) MODE=consumers ;;
        --narrow) MODE=narrow ;;
        --whole) MODE=heavy; WHOLE=1 ;;
        --domains) MODE=domains ;;
        -*) echo "check: cannot start: $a is not a domain (tools/check.sh --domains lists them), --whole, --narrow, --lite, --gosh, --gosh-lint, --goshlib or --consumers"; exit 2 ;;
        *) case "$MODE" in
               narrow) NAMES="$NAMES $a" ;;
               heavy|domain) [ -z "$WHOLE" ] || { echo "check: cannot start: $a: --whole takes no domain: it is every one"; exit 2; }
                             MODE=domain; DOMAINS="$DOMAINS $a" ;;
               *) echo "check: cannot start: $a: a domain is named alone (tools/check.sh DOMAIN...), a NAME after --narrow"; exit 2 ;;
           esac ;;
    esac
done
# (the plain command was the whole check, and gosh's proofs, until 2026-12-30: the default taught the widest unit)
[ "$MODE" != heavy ] || [ -n "$WHOLE" ] || { echo "check: cannot start: name a domain (tools/check.sh DOMAIN...; tools/check.sh --domains lists them), or ask for the whole by name (tools/check.sh --whole)"; exit 2; }
LEAN_VERSION=4.36.0
: "${LEAN:=$PWD/.tools/lean-$LEAN_VERSION-linux/bin/lean}" "${PYTHON:=$PWD/.pixi/envs/default/bin/python}" "${GOSH:=$PWD/../gosh}" "${GOSHLIB:=$PWD/../goshlib}"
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
# What the runs write for a while (each test case's copy, its trace) goes to a disk, not to a /tmp that
# is memory: 16 cases at once filled make's (3.8 GB) on 2026-12-19. The caller's TMPDIR, if set, is kept.
[ -n "$TMPDIR" ] || { TMPDIR=$PWD/build/tmp; mkdir -p "$TMPDIR"; export TMPDIR; }
prover_lane() {
    # 1. The prover's own tests: first the judge (what it writes of its own classes is what is committed;
    # not run here until 2026-11-29, when it was found failing on main), then the red cases.
    mkdir -p build
    sh tools/consumer-names.sh || { echo "check: FAIL: a consumer named in the prover (tools/consumer-names.sh)"; exit 1; }
    # (the whole check, a pre-release's, holds the compiled audit to the interpreted one too: judge.sh's head)
    PATH="$(dirname "$LEAN"):$PATH" sh prover/judge.sh $([ "$MODE" != heavy ] || echo --interpreted) || { echo "check: FAIL: the judge (prover/judge.sh)"; exit 1; }
    PATH="$(dirname "$LEAN"):$PATH" "$PYTHON" prover/test_prooc.py > build/prover-tests.log 2>&1 || { grep FAIL build/prover-tests.log | tail -n 20; echo "check: FAIL: the prover's own tests (log: build/prover-tests.log)"; exit 1; }
    echo "prover: its own tests pass ($(grep -c . build/prover-tests.log) lines: build/prover-tests.log)"
    LEAN=$LEAN sh prover/network-spike/check.sh || { echo "check: FAIL: the network spike (prover/network-spike)"; exit 1; }
    LEAN=$LEAN PYTHON=$PYTHON sh prover/exchange/check.sh || { echo "check: FAIL: the exchange (prover/exchange)"; exit 1; }
    LEAN=$LEAN PYTHON=$PYTHON sh prover/frames/check.sh || { echo "check: FAIL: Strong::Frames (prover/frames)"; exit 1; }
    # The tutorial's project (course/00-hello.md) proves as the tutorial says, so the tutorial stays true.
    STRONG_DOMAINS=$PWD LEAN=$LEAN PYTHON=$PYTHON sh course/hello/tools/proofs.sh > build/hello.log 2>&1 \
        || { tail -n 20 build/hello.log; echo "check: FAIL: the tutorial's project (course/hello; log: build/hello.log)"; exit 1; }
    echo "hello: the tutorial's project proves (course/hello)"
}

gosh_lane() {
    # 2. gosh's proofs, by this prover: every domain, the lint of all of gosh, and each broken. Of gosh at
    # the commit tools/gosh.commit names, in a copy of its own (build/gosh-at-COMMIT: a clone sharing the
    # objects of the checkout at $GOSH, and of its submodules), built once per commit: so gosh may be worked on
    # while this runs, and a result here names the gosh it was had of. A prover change gosh needs moves
    # both pins, this one and gosh's tools/prover.commit.
    [ -d "$GOSH/.git" ] || [ -f "$GOSH/.git" ] || { echo "check: cannot start: no checkout of gosh at $GOSH (set GOSH)"; exit 2; }     # (-f: a worktree, which is how gosh makes a copy of itself, its tools/worktree.sh)
    GOSH_COMMIT=$(cat tools/gosh.commit)
    git -C "$GOSH" cat-file -e "$GOSH_COMMIT^{commit}" 2>/dev/null || git -C "$GOSH" fetch -q origin "$GOSH_COMMIT" \
        || { echo "check: cannot start: $GOSH has no commit $GOSH_COMMIT (tools/gosh.commit), and could not fetch it"; exit 2; }
    G=$PWD/build/gosh-at-$GOSH_COMMIT
    if [ ! -f "$G/.built" ]; then
        rm -rf "$G"
        git clone -q --shared --no-checkout "$GOSH" "$G"
        git -C "$G" checkout -q --detach "$GOSH_COMMIT"
        # each submodule the commit has, cloned from the checkout's own: core, and goshlib, which gosh's build.sh needs
        for m in $(git -C "$G" ls-tree HEAD | awk '$1 == "160000" { print $4 }'); do
            git clone -q --shared --no-checkout "$GOSH/$m" "$G/$m.part" && mv "$G/$m.part/.git" "$G/$m/.git" && rmdir "$G/$m.part"
            git -C "$G/$m" checkout -q --detach "$(git -C "$G" rev-parse HEAD:$m)"
        done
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
        (cd "$G" && env -u GOSH PROVER=$GP PROOFS_OUT=$OLDPWD/build/gosh sh tools/.lint-only.sh --whole) || { rm -f "$G/tools/.lint-only.sh"; echo "check: FAIL: gosh's lint (at $GOSH_COMMIT), by this prover"; exit 1; }
        rm -f "$G/tools/.lint-only.sh"
        return 0
    fi
    (cd "$G" && env -u GOSH PROVER=$GP PROOFS_OUT=$OLDPWD/build/gosh tools/proofs.sh --whole) || { echo "check: FAIL: gosh's proofs (at $GOSH_COMMIT), by this prover"; exit 1; }
    echo "gosh: its proofs pass, by this prover (at $GOSH_COMMIT)"
}

goshlib_lane() {
    # 3. goshlib's proofs, by this prover: its tools/proofs.sh (every part it proves, and its red cases),
    # of goshlib at the commit tools/goshlib.commit names, in a copy of its own (build/goshlib-at-COMMIT:
    # a clone sharing the objects of the checkout at $GOSHLIB). goshlib's proofs.sh proves with the
    # prover it finds at build/prover-PIN in its own tree, taken from its pin only when none is there;
    # this lane puts this prover there first, as goshlib's proofs.sh would take it (without FINDINGS.md
    # and test_prooc.py), so its proofs are run by this prover and not by the one it pins. goshlib is
    # read, never changed: what changes is the copy's build/.
    [ -d "$GOSHLIB/.git" ] || [ -f "$GOSHLIB/.git" ] || { echo "check: cannot start: no checkout of goshlib at $GOSHLIB (set GOSHLIB)"; exit 2; }
    GOSHLIB_COMMIT=$(cat tools/goshlib.commit)
    git -C "$GOSHLIB" cat-file -e "$GOSHLIB_COMMIT^{commit}" 2>/dev/null || git -C "$GOSHLIB" fetch -q origin "$GOSHLIB_COMMIT" \
        || { echo "check: cannot start: $GOSHLIB has no commit $GOSHLIB_COMMIT (tools/goshlib.commit), and could not fetch it"; exit 2; }
    L=$PWD/build/goshlib-at-$GOSHLIB_COMMIT
    if [ ! -d "$L/.git" ]; then
        rm -rf "$L"
        git clone -q --shared --no-checkout "$GOSHLIB" "$L"
        git -C "$L" checkout -q --detach "$GOSHLIB_COMMIT"
    fi
    [ -f "$L/tools/proofs.sh" ] || { echo "check: cannot start: goshlib at $GOSHLIB_COMMIT has no tools/proofs.sh"; exit 2; }
    LP=$L/build/prover-$(cat "$L/tools/prover.commit")
    rm -rf "$L/build" && mkdir -p "$LP" && cp -R prover/. "$LP/" && rm -rf "$LP/build" && rm -f "$LP/FINDINGS.md" "$LP/test_prooc.py"
    (cd "$L" && STRONG_DOMAINS=$OLDPWD LEAN=$LEAN PYTHON=$PYTHON sh tools/proofs.sh) > build/goshlib-lane.log 2>&1 \
        || { tail -n 20 build/goshlib-lane.log; echo "check: FAIL: goshlib's proofs (at $GOSHLIB_COMMIT), by this prover (log: build/goshlib-lane.log)"; exit 1; }
    echo "goshlib: $(tail -n 1 build/goshlib-lane.log), by this prover (at $GOSHLIB_COMMIT; log: build/goshlib-lane.log)"
}

consumers_lane() {
    # 4. Each consumer by content (REQ16/CON-2): its classes at its pin read (READ_ONLY=claims: each class,
    # its claims file, each exchange; no Lean) by the prover at BASE and by this one, each in a copy of the
    # consumer of its own (build/consumers/SIDE/), and the two set side by side: gen/, and what the reading
    # said and how it ended. A verdict is decided by the text it is of, so the same text needs no second
    # proof. Nothing of a consumer is kept from one run to the next: neither keeps its generated text, and
    # reading it twice here needs nothing from it. An empty comparison is a failure, not a pass.
    [ -n "$BASE" ] || BASE=$(git merge-base HEAD origin/main 2>/dev/null) || { echo "check: cannot start: no commit where this branch left origin/main (git fetch; or set BASE, the prover before the change)"; exit 2; }
    BASE=$(git rev-parse --verify -q "$BASE^{commit}") || { echo "check: cannot start: BASE is not a commit here"; exit 2; }
    C=$PWD/build/consumers
    rm -rf "$C" && mkdir -p "$C/base" "$C/candidate/prover"
    git archive "$BASE" prover | tar -x -C "$C/base"
    cp -R prover/. "$C/candidate/prover/" && rm -rf "$C/candidate/prover/build"
    echo "consumers: read by the prover at $(git rev-parse --short "$BASE") (base) and by this one$(git diff --quiet "$BASE" -- prover && echo " (the same prover/: nothing can differ)")"
    consumers_rc=0
    read_gosh() {       # read_gosh SIDE: gosh's domains read by SIDE's prover, as gosh's tools/proofs.sh reads them
        G=$C/$1/gosh; GP=$C/$1/prover-for-gosh
        mkdir -p "$G" && git -C "$GOSH" archive "$GOSH_COMMIT" src test/src tools/proofs.sh tools/prover.commit | tar -x -C "$G"
        # (the trusted files as at the prover gosh names, of which it keeps exact copies: gosh_lane)
        mkdir -p "$GP" && cp -R "$C/$1/prover/." "$GP/" && rm -rf "$GP/trusted" "$GP/gen" "$GP/build"
        git archive "$(cat "$G/tools/prover.commit")" prover/trusted prover/proofs/bounded_ofProof.lean | tar -x -C "$GP" --strip-components=1
        # gosh's tools/proofs.sh up to its step 1 (compile), which puts its domains together, then the
        # reading alone; without its test that gosh is built, which the lint and the core's classes need
        { sed -n "1,/^$gosh_mark/p" "$G/tools/proofs.sh" | grep -v -F "$gosh_built"
          echo 'READ_ONLY=claims DOMAIN="$W" "$PROVER/prove.sh" $MEMBERS'; } > "$G/tools/.read-only.sh"
        (cd "$G" && env -u GOSH PROVER="$GP" PROOFS_OUT="$C/$1/gosh-out" sh tools/.read-only.sh --whole)
    }
    read_goshlib() {    # read_goshlib SIDE: goshlib's parts read by SIDE's prover, by its own tools/proofs.sh (goshlib_lane)
        L=$C/$1/goshlib
        mkdir -p "$L" && git -C "$GOSHLIB" archive "$GOSHLIB_COMMIT" | tar -x -C "$L"
        LP=$L/build/prover-$(cat "$L/tools/prover.commit")
        mkdir -p "$LP" && cp -R "$C/$1/prover/." "$LP/" && rm -rf "$LP/build" && rm -f "$LP/FINDINGS.md" "$LP/test_prooc.py"
        (cd "$L" && STRONG_DOMAINS=$OLDPWD READ_ONLY=claims sh tools/proofs.sh)
    }
    # by_content NAME GEN LANE: NAME read on both sides (read_NAME), at once; then the two set side by side.
    # GEN: where its generated text is under build/consumers/SIDE; LANE: the lane that runs its proofs.
    by_content() {
        start=$(date +%s)
        for side in base candidate; do
            # (Python's own warning of a line of a prover script names that line's number: not what a reading said)
            ( set +e; ( set -e; PYTHONWARNINGS=ignore::SyntaxWarning; export PYTHONWARNINGS; "read_$1" "$side" ) > "$C/$side/$1.out" 2>&1; echo "ended $?" >> "$C/$side/$1.out" ) &
        done
        wait
        for side in base candidate; do      # (what a reading said, less where its copy stands)
            sed "s|$C/$side/||g" "$C/$side/$1.out" > "$C/$side/$1.said"
        done
        said=$(sed -n 's/^READ //p' "$C/base/$1.said")
        if [ -z "$said" ] || [ -z "$(find "$C/base/$2" -type f 2>/dev/null | head -n 1)" ]; then
            tail -n 5 "$C/base/$1.said"
            echo "check: FAIL: $1: the prover at base read no class of it (log: build/consumers/base/$1.out): nothing was compared"; consumers_rc=1; return 0
        fi
        # (a file of gen/ is its class's by its name: the longest name read, by either prover, that it begins with)
        names=$(sed -n 's/^READ //p' "$C/base/$1.said" "$C/candidate/$1.said" | sort -u)
        differ=$(diff -rq "$C/base/$2" "$C/candidate/$2" 2>&1 | sed 's|^Only in .*: ||; s|^Files .*/\([^ ]*\) and .* differ$|\1|' | while read -r f; do
            best=""; for d in $names; do case "$f" in "$d"*) [ ${#d} -le ${#best} ] || best=$d ;; esac; done; echo "${best:-$f}"; done | sort -u | tr '\n' ' ')
        lost=""; for d in $said; do grep -q -x "READ $d" "$C/candidate/$1.said" || lost="$lost $d"; done
        if [ -z "$differ" ] && cmp -s "$C/base/$1.said" "$C/candidate/$1.said"; then
            echo "$1: generated text as it was ($(echo $said | wc -w) classes, $(( $(date +%s) - start )) s)"
            return 0
        fi
        [ -z "$differ" ] || echo "$1: generated text differs: $differ"
        [ -z "$lost" ] || echo "$1: no longer read (refused, or after one that is):$lost"
        cmp -s "$C/base/$1.said" "$C/candidate/$1.said" || { echo "$1: its reading said otherwise (< base, > this prover):"; diff "$C/base/$1.said" "$C/candidate/$1.said" | grep '^[<>]' | cut -c1-300 | head -n 12; }
        echo "check: FAIL: $1 is not read as it was: its proofs at its pin are owed before this commit is green (tools/check.sh $3; compare build/consumers/base and build/consumers/candidate)"
        consumers_rc=1
    }
    [ -d "$GOSH/.git" ] || [ -f "$GOSH/.git" ] || { echo "check: cannot start: no checkout of gosh at $GOSH (set GOSH)"; exit 2; }     # (-f: a worktree, which is how gosh makes a copy of itself, its tools/worktree.sh)
    GOSH_COMMIT=$(cat tools/gosh.commit 2>/dev/null) && [ -n "$GOSH_COMMIT" ] || { echo "check: cannot start: no pin of gosh (tools/gosh.commit)"; exit 2; }
    git -C "$GOSH" cat-file -e "$GOSH_COMMIT^{commit}" 2>/dev/null || git -C "$GOSH" fetch -q origin "$GOSH_COMMIT" \
        || { echo "check: cannot start: $GOSH has no commit $GOSH_COMMIT (tools/gosh.commit), and could not fetch it"; exit 2; }
    gosh_mark='# 1. compile.'; gosh_built='config.h" ] || missing='
    [ "$(git -C "$GOSH" show "$GOSH_COMMIT:tools/proofs.sh" | grep -c "^$gosh_mark")" = 1 ] && [ "$(git -C "$GOSH" show "$GOSH_COMMIT:tools/proofs.sh" | grep -c -F "$gosh_built")" = 1 ] \
        || { echo "check: cannot start: gosh's tools/proofs.sh at $GOSH_COMMIT has not one line '$gosh_mark' to stop at and one '$gosh_built' to leave out"; exit 2; }
    by_content gosh gosh-out/gen --gosh
    # (said each run, not silently: REQ16/CON-2, *Not held by it, and said*)
    echo "gosh: not read here: $(git -C "$GOSH" show "$GOSH_COMMIT:tools/proofs.sh" | sed -n 's/^CORE_DOMAINS="\(.*\)"$/\1/p' | grep . || echo "(its tools/proofs.sh has no line CORE_DOMAINS=)"), the core's classes, read only where gosh is built: checked when gosh moves its prover pin, and by the whole check"
    [ -d "$GOSHLIB/.git" ] || [ -f "$GOSHLIB/.git" ] || { echo "check: cannot start: no checkout of goshlib at $GOSHLIB (set GOSHLIB)"; exit 2; }
    GOSHLIB_COMMIT=$(cat tools/goshlib.commit 2>/dev/null) && [ -n "$GOSHLIB_COMMIT" ] || { echo "check: cannot start: no pin of goshlib (tools/goshlib.commit)"; exit 2; }
    git -C "$GOSHLIB" cat-file -e "$GOSHLIB_COMMIT^{commit}" 2>/dev/null || git -C "$GOSHLIB" fetch -q origin "$GOSHLIB_COMMIT" \
        || { echo "check: cannot start: $GOSHLIB has no commit $GOSHLIB_COMMIT (tools/goshlib.commit), and could not fetch it"; exit 2; }
    git -C "$GOSHLIB" show "$GOSHLIB_COMMIT:tools/proofs.sh" | grep -q 'READ_ONLY' || { echo "check: cannot start: goshlib's tools/proofs.sh at $GOSHLIB_COMMIT has no READ_ONLY: it cannot be read without proving it"; exit 2; }
    by_content goshlib goshlib/build/proofs/gen --goshlib
    # (an exchange is read without proving it only since 2026-12-30, prove.sh: a base before that wrote none)
    for x in $(cd "$C/candidate/goshlib/build/proofs/gen" 2>/dev/null && ls | sed -n 's/Exchange\.lean$//p'); do
        [ -f "$C/base/goshlib/build/proofs/gen/${x}Exchange.lean" ] || echo "goshlib: the exchange $x: read by this prover and not by the one at base, which read no exchange without proving it: compared on neither side"
    done
    return $consumers_rc
}

if [ "$MODE" = domains ]; then
    (cd prover && "$PYTHON" domains.py list)
    exit 0
fi
if [ "$MODE" = domain ]; then
    # A domain's whole check, and nothing wider (the inner ring: it can only refuse; SE1/D15): its
    # members read and proved in one run of prove.sh, each after what it uses; what that writes under
    # gen/ as committed; the red cases that name a member. Verdicts kept as --narrow keeps them (the store).
    start=$(date +%s)
    mkdir -p build
    members=$(cd prover && "$PYTHON" domains.py members $DOMAINS) || { echo "$members"; exit 2; }
    run=$(cd prover && "$PYTHON" domains.py run $DOMAINS)
    users=$(cd prover && "$PYTHON" domains.py users $DOMAINS)
    notrun="none"; [ -z "$users" ] || notrun="$users (tools/check.sh $users: owed where its boundary or a claim changed)"
    [ -n "$PROOF_STORE" ] || [ "${PROOF_CACHE:-on}" = off ] || { PROOF_STORE=$PWD/build/store; mkdir -p "$PROOF_STORE"; export PROOF_STORE; }
    (cd prover && PATH="$(dirname "$LEAN"):$PATH" SUBJECT=$PWD/sample sh prove.sh $run) > build/domain-prove.log 2>&1 \
        || { tail -n 8 build/domain-prove.log; echo "check: FAIL:$DOMAINS: not proved (log: build/domain-prove.log)"; exit 1; }
    for n in $members; do
        grep -q "^PROVED $n[:,]" build/domain-prove.log || { echo "check: FAIL:$DOMAINS: no line PROVED $n (log: build/domain-prove.log)"; exit 1; }
    done
    changed=$(git status --porcelain -- prover/gen)
    [ -z "$changed" ] || { echo "$changed" | head -n 10; echo "check: FAIL:$DOMAINS: what is generated differs from what is committed (git diff -- prover/gen)"; exit 1; }
    echo "domain:$DOMAINS: proved ($(echo $members | wc -w) members: $members; with what they use, $(echo $run | wc -w) names in the run), gen/ as committed ($(( $(date +%s) - start )) s)"
    PATH="$(dirname "$LEAN"):$PATH" "$PYTHON" prover/test_prooc.py --domain $members > build/domain-tests.log 2>&1 \
        || { grep FAIL build/domain-tests.log | tail -n 10; echo "check: FAIL:$DOMAINS: its red cases (log: build/domain-tests.log)"; exit 1; }
    echo "domain:$DOMAINS: its red cases: $(tail -n 1 build/domain-tests.log) ($(grep -c -E '^(ok|hit) ' build/domain-tests.log) cases: build/domain-tests.log)"
    echo "check: PASS (the domain$DOMAINS, $(( $(date +%s) - start )) s; NOT run: the domains that use it: $notrun; the prover's own check, which a change to the prover owes (--narrow); the whole (--whole))"
    exit 0
fi
if [ "$MODE" = narrow ]; then
    # What a merge is held to (the owner, 2026-12-13: "yes, narrow check per merge, full at pin moves"):
    # (1) every class, claims file and exchange (since 2026-12-30) of the prover's own read again, no Lean, and what is generated
    # the same as what is committed: a change to the reader, the lint, the refusals or the model reaches
    # every sample, and is seen here (it would have seen 8628268 refuse Twice, which the change never
    # touched); (2) every case of the prover's suite that needs no Lean; (3) the proofs and red cases of
    # each NAME changed (a sample or a class of the prover's own; a lesson's class, by course/prove.sh).
    [ -n "$NAMES" ] || echo "narrow: no NAME given: no proof run, only what reaches every sample"
    start=$(date +%s)
    mkdir -p build
    sh tools/consumer-names.sh || { echo "check: FAIL: a consumer named in the prover (tools/consumer-names.sh)"; exit 1; }
    # (the list the judge proves, judge.sh's CLASSES. An empty list is a failure, not a step passed: from
    # f339cb8 to 766e212 the line this was read from was gone, and "every class read" was said of none: QUEUE 138)
    classes=$(sed -n 's/^CLASSES="\(.*\)"$/\1/p' prover/judge.sh)
    [ -n "$classes" ] || { echo "check: FAIL: no class to read: prover/judge.sh has no line CLASSES=\"...\" (the narrow check reads the classes the judge proves)"; exit 1; }
    # The Lean verdicts of each NAME's red cases and proofs are kept from one run to the next on this
    # machine (prover/README.md, The store; since 2026-12-30): in build/store here where the caller names
    # no PROOF_STORE. Not with PROOF_CACHE=off (a release's check, and CI's), which reads and writes no
    # store. With no NAME nothing asks it: the narrow check then runs no Lean. Measured 2026-12-30 on make,
    # quick's ten red cases alone: 95 s with no store, 78 s the first run with one, 51 s the second.
    [ -n "$PROOF_STORE" ] || [ "${PROOF_CACHE:-on}" = off ] || { PROOF_STORE=$PWD/build/store; mkdir -p "$PROOF_STORE"; export PROOF_STORE; }
    # The classes are read side by side, each by a run of prove.sh of its own (PROVE_AFTER: the classes
    # before it, as judge.sh's prove_many.py gives them), as many at a time as the machine has cores and
    # half a GB each of free memory allow (a reading took 140 MB at most, 2026-12-30); NARROW_JOBS=N says
    # otherwise, and NARROW_JOBS=1 is one run of prove.sh, one class after another, as until 2026-12-30
    # (191 s of one core for 68 names, on make). Why side by side says the same (the principal, 2026-12-30):
    # the step passes only if every class's generated text is as committed; a class's claims read the
    # trees in gen/ of the classes before it; and if all are as committed, each class read the committed
    # trees in either order. So side by side and in turn pass and fail on the same trees: only which
    # class is named first on a failure can differ. (What one class's run reads of another's in gen/ is
    # put there by a rename, prooc.py: never read half written.)
    jobs=${NARROW_JOBS:-0}
    if [ "$jobs" = 0 ]; then
        jobs=$(getconf _NPROCESSORS_ONLN)
        free_kb=$(sed -n 's/^MemAvailable: *\([0-9]*\) kB$/\1/p' /proc/meminfo 2>/dev/null)
        [ -z "$free_kb" ] || [ "$jobs" -le $(( free_kb / 524288 )) ] || jobs=$(( free_kb / 524288 ))
        [ "$jobs" -ge 1 ] || jobs=1
    fi
    if [ "$jobs" = 1 ]; then
        (cd prover && READ_ONLY=claims SUBJECT=$PWD/sample sh prove.sh $classes) > build/narrow-read.log 2>&1 \
            || { tail -n 5 build/narrow-read.log; echo "check: FAIL: a class of the prover's own is no longer read as it was (log: build/narrow-read.log)"; exit 1; }
    else
        rm -rf build/narrow-read && mkdir -p build/narrow-read
        # (a line a class: its name, then the classes before it; each run's output and how it ended to files of its own)
        before=""; for c in $classes; do echo "$c$before"; before="$before $c"; done > build/narrow-read/list
        xargs -P "$jobs" -L 1 sh -c 'c=$1; shift; cd prover && READ_ONLY=claims SUBJECT=$PWD/sample PROVE_AFTER="$*" sh prove.sh "$c" > "../build/narrow-read/$c.log" 2>&1; echo $? > "../build/narrow-read/$c.rc"' sh < build/narrow-read/list || true     # (how each ended is in its .rc: one not there is a failure, below)
        : > build/narrow-read.log
        for c in $classes; do
            cat "build/narrow-read/$c.log" >> build/narrow-read.log
            [ "$(cat "build/narrow-read/$c.rc" 2>/dev/null)" = 0 ] \
                || { tail -n 5 "build/narrow-read/$c.log"; echo "check: FAIL: a class of the prover's own is no longer read as it was: $c, the first of judge.sh's order (log: build/narrow-read.log)"; exit 1; }
        done
    fi
    changed=$(git status --porcelain -- prover/gen)
    [ -z "$changed" ] || { echo "$changed" | head -n 10; echo "check: FAIL: what is generated differs from what is committed (git diff -- prover/gen)"; exit 1; }
    echo "narrow: every class of the prover's own read ($(echo $classes | wc -w) names of judge.sh's CLASSES, $jobs at a time), and gen/ as committed ($(( $(date +%s) - start )) s)"
    # (and when a sample changes: its files are what the ingress cases walk; two cases went red on main
    # unseen, 97294e3 and cce9152, each adding a sample)
    git diff --quiet origin/main -- prover/ingress.py prover/sample 2>/dev/null || NARROW_INGRESS=1
    export NARROW_INGRESS
    PATH="$(dirname "$LEAN"):$PATH" "$PYTHON" prover/test_prooc.py --narrow $NAMES > build/narrow-tests.log 2>&1 \
        || { grep FAIL build/narrow-tests.log | tail -n 10; echo "check: FAIL: the prover's own tests (log: build/narrow-tests.log)"; exit 1; }
    echo "narrow: the suite's cases with no Lean${NARROW_INGRESS:+ (ingress.py or a sample changed: its cases too)}, and the red cases of:${NAMES:- none} ($(( $(date +%s) - start )) s)"
    for n in $NAMES; do
        # (a lesson's class NAME.hpp, or its exchange NAME.claims.cpp of two ends, lesson 12)
        at=$(find course -name "$n.hpp" -o -name "$n.claims.cpp" | head -n 1)
        [ -n "$at" ] || continue
        sh course/prove.sh "$n" > build/narrow-course.log 2>&1 || { tail -n 5 build/narrow-course.log; echo "check: FAIL: course/prove.sh $n"; exit 1; }
        echo "narrow: course/prove.sh $n: $(grep '^PROVED' build/narrow-course.log | tail -n 1)"
        # and the lesson's red cases, where its folder has them (course/network/check.sh)
        if [ -f "$(dirname "$at")/check.sh" ]; then
            LEAN=$LEAN PYTHON=$PYTHON sh "$(dirname "$at")/check.sh" > build/narrow-course-red.log 2>&1 \
                || { tail -n 5 build/narrow-course-red.log; echo "check: FAIL: $(dirname "$at")/check.sh"; exit 1; }
            echo "narrow: $(dirname "$at")/check.sh: $(tail -n 1 build/narrow-course-red.log)"
        fi
    done
    echo "check: PASS (narrow, $(( $(date +%s) - start )) s; NOT run: the judge's proofs, the red cases of other names, gosh's lint and proofs: the full check, when gosh moves its prover pin)"
    exit 0
fi
if [ "$MODE" = lite ]; then
    prover_lane
    echo "check: PASS (lite: the prover's own tests; NOT run: gosh's proofs by this prover. The whole check is tools/check.sh --whole)"
    exit 0
fi
mkdir -p build
if [ "$MODE" = gosh ]; then
    gosh_lane
    echo "check: PASS (gosh: gosh's proofs by this prover; NOT run here: the prover's own tests, which are --lite)"
    exit 0
fi
if [ "$MODE" = goshlib ]; then
    start=$(date +%s)
    goshlib_lane
    echo "check: PASS (goshlib: goshlib's proofs by this prover, $(( $(date +%s) - start )) s; NOT run here: the prover's own tests (--lite), gosh's (--gosh))"
    exit 0
fi
if [ "$MODE" = consumers ]; then
    consumers_lane || { echo "check: FAIL: a consumer is not read as it was, or was not read (above)"; exit 1; }
    echo "check: PASS (consumers: each read as it was, so its proofs are as they were; NOT run: any proof. With --narrow, what main is held to behind a merge that changes prover/)"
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
