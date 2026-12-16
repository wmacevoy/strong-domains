#!/bin/sh
# drive.sh ROW...: one.sh for each, JOBS at once (14: a 2 GB cap each on 32 GB)
: "${SD:?set SD to the project's clone}"
export SD
for r in "$@"; do echo "$r"; done | xargs -P "${JOBS:-14}" -n 1 sh "$SD/prover/measure/one.sh"
echo DRIVE-DONE
