#!/bin/sh
# capped.sh PROGRAM ARGS...: PROGRAM (Lean, leanchecker, the compiled audit) run under a memory cap
# of its own, 2 GB and no swap (the owner, 2026-12-14: "2G a run"), so that several runs may share
# one machine and one that grows is killed rather than the machine slowed for all. Its exit code is
# PROGRAM's; killed at the cap, it is not 0.
# The cap is a systemd scope of the user's (a cgroup): `ulimit -v` cannot be used, as Lean reserves
# address space for its threads and stops at start under it (seen 2026-12-16). Where no user
# systemd answers, it refuses to start (SE1/T2), unless LEAN_CAP=none says to run uncapped.
[ $# -gt 0 ] || { echo "capped: cannot start: no program given" >&2; exit 2; }
if [ "$LEAN_CAP" = none ]; then exec "$@"; fi
# systemd-run missing gives the same refusal: else the shell's own "not found", exit 127, says less.
{ [ -S "${XDG_RUNTIME_DIR:-/run/user/$(id -u)}/bus" ] && command -v systemd-run > /dev/null; } \
    || { echo "capped: cannot start: no user systemd to cap $1 at 2 GB (set LEAN_CAP=none to run it uncapped)" >&2; exit 2; }
exec systemd-run --user --scope --quiet -p MemoryMax=2G -p MemorySwapMax=0 "$@"
