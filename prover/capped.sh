#!/bin/sh
# capped.sh [--writes DIR] PROGRAM ARGS...: PROGRAM (Lean, leanchecker, the compiled audit) run under a memory cap
# of its own, 2 GB and no swap (the owner, 2026-12-14: "2G a run"), so that several runs may share
# one machine and one that grows is killed rather than the machine slowed for all. Its exit code is
# PROGRAM's; killed at the cap, it is not 0.
# The cap is a systemd scope of the user's (a cgroup): `ulimit -v` cannot be used, as Lean reserves
# address space for its threads and stops at start under it (seen 2026-12-16). Where no user
# systemd answers, it refuses to start (SE1/T2), unless LEAN_CAP=none says to run uncapped.
# --writes DIR: PROGRAM may write DIR and nothing else (QUEUE item 78; prover/README.md, *What a proof
# file may say*): in a mount namespace of its own every file system is read-only but DIR, and PROGRAM
# runs with no capability left to mount again (`setpriv`; nor can a user namespace it makes inside, as
# the mounts are locked there). A scope cannot be given ReadOnlyPaths= (systemd does not start a
# scope's process, and that is set up as it starts one), so it is unshare(1). Where no user namespace
# can be made it refuses to start, unless LEAN_CAP=none, which runs PROGRAM neither capped nor sealed
# (a CI container, which gives neither a user systemd nor a user namespace).
writes=""
if [ "$1" = --writes ]; then writes=$2; shift 2; fi
[ $# -gt 0 ] || { echo "capped: cannot start: no program given" >&2; exit 2; }
if [ "$LEAN_CAP" = none ]; then exec "$@"; fi
if [ -n "$writes" ]; then
    [ -d "$writes" ] || { echo "capped: cannot start: $writes, which $1 may write, is not a directory" >&2; exit 2; }
    unshare --user --map-current-user --mount true 2> /dev/null \
        || { echo "capped: cannot start: no user namespace to keep $1 from writing outside $writes (set LEAN_CAP=none to run it uncapped and unsealed)" >&2; exit 2; }
    set -- unshare --user --map-current-user --keep-caps --mount sh -c \
        'mount -o remount,bind,ro=recursive / && mount --bind "$0" "$0" && mount -o remount,bind,rw "$0" && exec setpriv --inh-caps=-all --ambient-caps=-all --bounding-set=-all -- "$@"' \
        "$(cd "$writes" && pwd)" "$@"
fi
# systemd-run missing gives the same refusal: else the shell's own "not found", exit 127, says less.
{ [ -S "${XDG_RUNTIME_DIR:-/run/user/$(id -u)}/bus" ] && command -v systemd-run > /dev/null; } \
    || { echo "capped: cannot start: no user systemd to cap $1 at 2 GB (set LEAN_CAP=none to run it uncapped)" >&2; exit 2; }
exec systemd-run --user --scope --quiet -p MemoryMax=2G -p MemorySwapMax=0 "$@"
