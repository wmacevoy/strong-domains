#!/bin/sh
# capped.sh [--writes DIR] PROGRAM ARGS...: PROGRAM (Lean, leanchecker, the compiled audit) run under a memory cap
# of its own, 2 GB and no swap (the owner, 2026-12-14: "2G a run"), so that several runs may share
# one machine and one that grows is killed rather than the machine slowed for all. Its exit code is
# PROGRAM's; killed at the cap, it is not 0.
# The cap is a systemd scope of the user's (a cgroup): `ulimit -v` cannot be used, as Lean reserves
# address space for its threads and stops at start under it (seen 2026-12-16). Where no user
# systemd answers, it refuses to start (SE1/T2), unless LEAN_CAP=none says to run uncapped.
# --writes DIR: PROGRAM may write DIR and nothing else, and reach no other process (QUEUE item 78;
# prover/README.md, *What a proof file may say*). In namespaces of its own: no network (--net), no
# other process to see or trace (--pid, a /proc of its own); /run, /tmp, /var/tmp and /dev/shm, where
# the sockets of the user's other programs are (its systemd's bus, which would start a command
# outside: seen 2026-12-17), each an empty tmpfs, but for DIR, the working directory and PROGRAM's own
# directory where they lie under one; every file system read-only but DIR; and no capability left to
# mount again (`setpriv`; nor in a namespace it makes inside, where the mounts are locked). A scope
# cannot be given ReadOnlyPaths= (systemd does not start a scope's process, and that is set up as it
# starts one), so it is unshare(1). Where no namespace can be made it refuses to start, unless
# LEAN_CAP=none, which runs PROGRAM neither capped nor sealed (a CI container, which gives neither a
# user systemd nor a user namespace). Left (a K4): a socket elsewhere, under $HOME (none today).
# SEAL_HIDES="DIR ...", with --writes: each DIR is an empty directory to PROGRAM too, as /tmp is, but for
# DIR given to --writes, the working directory and PROGRAM's own where they lie under it. prove.sh under
# DOMAIN_ALONE names the whole checkout proved in, and runs PROGRAM in a directory staged with a domain's
# inputs alone: nothing else of the checkout is there to import, read or find (CLAUDE.md, *The unit is the
# domain*: a constraint, not a list read afterwards).
# (the seal, run as root of its own namespace: $0 the directory it may write, $1 the working
# directory, $2 the program's, each kept where it lies; then the program, without a capability)
SEAL='set -e; w=$0; cwd=$1; keep="$0 $1 $2"; shift 2
mount -t tmpfs -o mode=700 none /mnt; i=0
for k in $keep; do i=$((i + 1)); mkdir /mnt/$i; mount --rbind "$k" /mnt/$i; done
for h in /run /tmp /var/tmp /dev/shm; do mount -t tmpfs -o mode=755 none "$h"; done
for h in $SEAL_HIDES; do [ ! -d "$h" ] || mount -t tmpfs -o mode=755 none "$h"; done     # (not there: under one emptied above)
i=0
for k in $keep; do i=$((i + 1)); for h in /run /tmp /var/tmp /dev/shm $SEAL_HIDES; do
    case "$k/" in "$h"/*) mkdir -p "$k"; mount --move /mnt/$i "$k"; break ;; esac; done; done
umount -l /mnt
mount -o remount,bind,ro=recursive /
mount --bind "$w" "$w"; mount -o remount,bind,rw "$w"
cd "$cwd"     # (the working directory again, as it is now mounted)
exec setpriv --inh-caps=-all --ambient-caps=-all --bounding-set=-all -- "$@"'
writes=""
if [ "$1" = --writes ]; then writes=$2; shift 2; fi
[ $# -gt 0 ] || { echo "capped: cannot start: no program given" >&2; exit 2; }
if [ "$LEAN_CAP" = none ]; then exec "$@"; fi
if [ -n "$writes" ]; then
    [ -d "$writes" ] || { echo "capped: cannot start: $writes, which $1 may write, is not a directory" >&2; exit 2; }
    unshare --user --map-current-user --mount --net --pid --fork --mount-proc true 2> /dev/null \
        || { echo "capped: cannot start: no user namespace to keep $1 from writing outside $writes (set LEAN_CAP=none to run it uncapped and unsealed)" >&2; exit 2; }
    prog=$(command -v "$1") || { echo "capped: cannot start: no program $1" >&2; exit 2; }
    dir=$(cd "$(dirname "$prog")" && pwd -P); shift
    # (the program by the directory kept, its links resolved: reached through a link under /tmp or /var/tmp,
    # which the seal empties, it is not found there: seen 2026-12-18)
    set -- unshare --user --map-current-user --keep-caps --mount --net --pid --fork --mount-proc sh -c "$SEAL" \
        "$(cd "$writes" && pwd -P)" "$(pwd -P)" "$dir" "$dir/$(basename "$prog")" "$@"
fi
# systemd-run missing gives the same refusal: else the shell's own "not found", exit 127, says less.
{ [ -S "${XDG_RUNTIME_DIR:-/run/user/$(id -u)}/bus" ] && command -v systemd-run > /dev/null; } \
    || { echo "capped: cannot start: no user systemd to cap $1 at 2 GB (set LEAN_CAP=none to run it uncapped)" >&2; exit 2; }
exec systemd-run --user --scope --quiet -p MemoryMax=2G -p MemorySwapMax=0 "$@"
