#!/bin/sh
# touched: the names of the prover's own that a change touched, by domain, for the check that takes them
# (tools/check.sh --narrow NAME...; tools/green.sh and CI hand it these, so that what a change touched is
# proved behind it and not only read):
#
#     tools/touched.sh BASE [HEAD]       (HEAD: this checkout's HEAD)
#
# A path of the diff BASE..HEAD that is a name's own text (its from/, model/, claims/, proofs/ or
# declares/ file, the sample file it is read from, what is generated of it) touches that name's domain
# (prover/domains.py touched), and every member of a domain touched is printed, on one line. Nothing
# printed: no domain's own text changed. What it found is said on stderr, with whether the prover's own
# text changed (which reaches every domain: the narrow check reads them all, with or without a NAME).
# BASE that is no commit here (a first push: forty zeros; a run by hand: nothing): it says so on stderr,
# prints nothing and exits 0, and the check runs with no NAME, as it did for every change until 2026-12-30.
# PYTHON as tools/check.sh reads it. Exit 2: it could not say (no prover/domains.py, or it failed).
cd "$(dirname "$0")/.." || exit 2
: "${PYTHON:=$PWD/.pixi/envs/default/bin/python}"
base=$(git rev-parse -q --verify "${1:-}^{commit}" 2>/dev/null) || { echo "touched: no BASE that is a commit here (${1:-none given}): no NAME" >&2; exit 0; }
head=$(git rev-parse -q --verify "${2:-HEAD}^{commit}") || { echo "touched: ${2:-HEAD} is not a commit here" >&2; exit 2; }
out=$(git diff --name-only "$base" "$head" | (cd prover && "$PYTHON" domains.py touched)) || { echo "touched: prover/domains.py could not say (above)" >&2; exit 2; }
domains=$(echo "$out" | sed -n 1p)
names=""
[ -z "$domains" ] || names=$(cd prover && "$PYTHON" domains.py members $domains) || { echo "touched: prover/domains.py could not say the members of: $domains" >&2; exit 2; }
all=""; [ "$(echo "$out" | sed -n 2p)" != "*" ] || all="; the prover's own text changed too, which reaches every domain"
echo "touched: $(git rev-parse --short "$base")..$(git rev-parse --short "$head"): domains: ${domains:-none}$all" >&2
echo "$names"
