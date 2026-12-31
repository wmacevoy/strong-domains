#!/bin/sh
# prove.sh CLASS...: generate what is owed from the C++, check its proof, audit that
# proof as something untrusted, and compare the model with the C++.
# LEAN is the lean program (a release of Lean 4 unpacked anywhere; no packages are needed).
# DOMAIN is a directory with model/C.hpp and proofs/CProof.lean (and scripts/C.py, if any): this
# one, or another project's. gen/ and build/ are written there.
# A class of another program is read where it stands, with no text of it kept here: from/C is one
# line, the file's path under SUBJECT (that program's directory), and the class C of that file is
# read as it is today (or the function C, if the line's second word is "function"). Such a class may say no invariant: it cannot be changed from here.
# "class NAME" after the path: the class is called NAME where it stands (in its namespaces), and C is
# the name it is proved under here, so that two parts' classes of one name are two domains.
# READ_ONLY=1 stops after the generator has read each class and written gen/: what ingress.py and
# lint.py need, so that the program is looked over before anything is proved. READ_ONLY=claims reads
# each claims file as well, and each exchange of two ends (no Lean).
# It ends 0 with each class PROVED (or READ); 1 at the first FAIL; and with a killed program's own status,
# over 128, where Lean, the audit or leanchecker was killed (KILLED: no verdict; `killed`, below).
set -e
home=$(cd "$(dirname "$0")" && pwd)
cd "${DOMAIN:-$home}"
: "${LEAN:=lean}" "${PYTHON:=python3}" "${CXX:=c++}"
bin=$(dirname "$(command -v "$LEAN")")
PATH="$bin:$PATH"; export PATH          # the audit and leanchecker ask `lean` where its library is
capped() { sh "$home/capped.sh" "$@"; }  # each run of Lean, of leanchecker and of the audit under a 2 GB cap of its own
# killed STATUS WHAT: a program ended by a signal (status over 128; 137 is KILL, the kernel's at capped.sh's
# 2 GB) gave no verdict, and that is said, with the program's status as this script's: not a FAIL, exit 1,
# which a red case waits for (seen 2026-12-19: a Lean killed at its cap was "a proof does not hold").
killed() {
    [ "$1" -gt 128 ] || return 0
    echo "KILLED: $2: killed by signal $(( $1 - 128 )) (9 is KILL, the kernel's at the 2 GB cap of capped.sh): no verdict" >&2
    exit "$1"
}
# The cache (prover/README.md, "What a verdict is keyed by"): each check's key is of exactly what
# decides its verdict (replay.py), and a check whose key is as when it last passed here is not made
# again. LIB: the prover's Lean library, made once (below) and imported by name.
LIB=ProocCore,Prooc,Network,NetworkFacts,Frames,Cxx
top=$(pwd)      # (where the checks are made from: Lean itself runs in a stage, below)
replay() { "$PYTHON" "$home/replay.py" "$@" 2>>"$top/build/replay.log"; }
cached() { [ "${PROOF_CACHE:-on}" != off ] && [ -n "$2" ] && [ -f "build/$1" ] && [ "$(cat "build/$1")" = "$2" ]; }
# (A key of a name's Lean is taken in its stage, replay.py --staged: all that is there is of this run, the
# domain's members proved before it and the laws of what it uses, so no file of an earlier run can be
# mistaken for one of this: what replay.py --made and the stamps held before 2026-12-30, the Fable review of
# ba540b1, finding 11. A miss removes the key and what was compiled of the name, below, so a key that is
# there is of what build/ holds compiled. The library's keys are taken here: --made "", nothing of a class.)
# The store (PROOF_STORE, a directory; prover/README.md, "The store"): the verdict of each run of Lean on a
# file, of the audit and of leanchecker, kept under the key of what decides it (replay.py lean --built, of
# the modules the run reads) with what the run wrote, for every run of this script that makes the same
# key, in any copy of the domain: a hit is proved already, or refused already, and says so (KEPT). Not
# set, or PROOF_CACHE=off: every check is made, as ever. Written only by a run whose seal held (not
# LEAN_CAP=none), and never by what is under check: the seal leaves it one directory to write, and the
# store is not it.
store=""; [ -z "$PROOF_STORE" ] || [ "${PROOF_CACHE:-on}" = off ] || store=$PROOF_STORE
# THE UNIT IS THE DOMAIN (the owner, 2026-12-30: "the point of a strong domain is isolation of reasoning";
# "checks should not be allowed outside a domain as a lint; it should be a constraint."). Each name's Lean, audit
# and leanchecker run in a directory staged for its domain alone (`staged`, below): all of the domain reached so
# far in the run, the laws alone of each other domain it uses, and the prover's library. A wider import does
# not resolve there. Its keys, build/'s and the store's, are taken there, of that directory's text (replay.py --staged).
stage=""; tstage=""; hides=""; trap 'rm -rf $stage $tstage' EXIT
# domain_of NAME: the domain NAME is of, read from its namespaces as from/NAME spells it where it stands
# (`FILE class Jars::Jar`: Jars; an implementation's `imp` and what is under it is inside: `Measure::imp::greater`,
# Measure), which the reader holds to Clang's reading of the file. Nothing, of a name in no namespace: a domain of
# one, "the simplest one class or one function" (docs/STRONG_DOMAINS.md). Not all such names one domain, C++'s
# global namespace: then a claim could name anything proved before it in the run, the fault this removed
# (the principal, 2026-12-30: "G is the drift with a new name").
domain_of() {
    [ -f "from/$1" ] || return 0
    awk 'NR == 1 && ($2 == "class" || $2 == "function" || $2 == "vocabulary") && $3 ~ /::/ { q = $3; sub(/::[^:]*$/, "", q); sub(/::imp(::.*)?$/, "", q); if (q != "imp") print q }' "from/$1"
}
# cxx_of NAME: its C++ name as from/NAME spells it (`Post::Sender`), or NAME
cxx_of() {
    { [ -f "from/$1" ] && awk -v n="$1" 'NR == 1 && ($2 == "class" || $2 == "function" || $2 == "vocabulary") { print $3; f = 1 } END { if (!f) print n }' "from/$1"; } || echo "$1"
}
MODULES="Model Owed Proof ClaimsOwed ClaimsProof Laws Instance LawsOwed LawsProof Exchange"
# stage_compiled N: what build/ holds compiled of N, into the stage (of a member proved before in this run, or of
# the class itself where its key hit: made, each, of the text the stage holds of it)
stage_compiled() {
    # (a link where it can be: a domain of many members is staged once for each, and what is compiled is not small;
    # what is compiled is never written in place, sealed_lean, so a link is as a copy)
    # (unsealed, LEAN_CAP=none, a copy: there a write in the stage is possible, and must not reach build/, whose key stands)
    for m in $MODULES; do [ ! -f "build/$1$m.olean" ] || { [ "$LEAN_CAP" != none ] && ln -f "build/$1$m.olean" "$stage/build/" 2>/dev/null; } || cp "build/$1$m.olean" "$stage/build/"; done
    for m in Owed Proof; do [ ! -f "build/Reading/$1$m.olean" ] || cp "build/Reading/$1$m.olean" "$stage/build/Reading/"; done
}
# test_staged C: $tstage, the stage of C's comparison with the C++, which is a test and no proof: C's stage, and
# with it what the program gen/CDiff.lean imports, the model of each domain C uses plugged in for its laws
# (gen/UInstance.lean, gen/UModel.lean): the model is run, so it needs one. No proof runs there.
# relink FROM TO: every file under FROM, under TO too: a link to it where it can be, else a copy
relink() {
    (cd "$1" && find . -type d) | while read -r d; do mkdir -p "$2/$d"; done
    (cd "$1" && find . -type f) | while read -r f; do
        [ "$1/$f" -ef "$2/$f" ] || { rm -f "$2/$f"; { [ "$LEAN_CAP" != none ] && ln "$1/$f" "$2/$f" 2>/dev/null; } || cp "$1/$f" "$2/$f"; }
    done
}
# bring MODULE: gen/MODULE.lean into $tstage with all it imports, compiled; made there where build/ has none of it
# (a model plugged in over other domains' models, UInstance of a U that uses another: no proof's stage makes it)
bring() {
    [ -f "gen/$1.lean" ] && [ ! -f "$tstage/build/$1.olean" ] || return 0
    cp "gen/$1.lean" "$tstage/gen/"
    for i in $(sed -n 's/^import //p' "gen/$1.lean"); do bring "$i"; done
    if [ -f "build/$1.olean" ]; then cp "build/$1.olean" "$tstage/build/"; return 0; fi
    own_dir=$(mktemp -d "$tstage/build/.writes.XXXXXX")
    r=0; (cd "$tstage" && SEAL_HIDES="$hides" sh "$home/lean.sh" "$own_dir" "$LEAN" -o "$own_dir/out.olean" "gen/$1.lean" && mv "$own_dir/out.olean" "build/$1.olean") || r=$?
    rm -rf "$own_dir"; killed $r "Lean, on gen/$1.lean"
    [ $r = 0 ] || { echo "FAIL: gen/$1.lean does not compile, for the comparison of a class that uses it"; exit 1; }
}
test_staged() {
    tstage=$(mktemp -d "$top/build/.domain.XXXXXX"); relink "$stage" "$tstage"
    cp "gen/$1Diff.lean" "$tstage/gen/"; for i in $(sed -n 's/^import //p' "gen/$1Diff.lean"); do [ "$i" = "$1Model" ] || bring "$i"; done     # (its own model: made in its stage)
}
unstage() { rm -rf $stage $tstage; stage=""; tstage=""; }
# fixed_of OUT.olean: what a proof is checked against, as it stands where the proof is checked: every compiled
# file of the stage but the one the proof makes. Taken before Lean reads the proof and again after: a proof
# that changed any of it is refused. (In the stage, where Lean, the audit and the kernel read it: until
# 2026-12-30 of the checkout's build/, which they no longer read; the independent review of 2026-12-30, 2.)
fixed_of() { (cd "$stage" && find build -name '*.olean' ! -path "$1" -type f | LC_ALL=C sort | xargs sha256sum); }
# staged C: $stage, a directory of what C's Lean may see, and nothing else: the library compiled; of every
# member of C's domain (the names of its namespace, C among them, that this run has reached), its Lean text
# and what is compiled of it, model and proofs too, as one text; and of a domain C uses from outside (`uses U`),
# U's laws alone (gen/ULaws.lean), never its model or a proof. Lean runs there (sealed_lean, sealed), with the
# checkout itself hidden (capped.sh, SEAL_HIDES), so an import of anything else does not resolve: there is no
# such file. It refuses a U outside that states no laws: nothing of it may be seen.
staged() {
    sc=$1; sd=${2:-$(domain_of "$sc")}; members=""; outside=""     # (an exchange: of its ends' domain, which the caller says)
    stage=$(mktemp -d "$PWD/build/.domain.XXXXXX"); mkdir -p "$stage/build/Reading" "$stage/gen/Reading" "$stage/proofs"
    for f in $(echo "$LIB" | tr , ' '); do cp "build/$f.olean" "build/$f.lean" "$stage/build/"; done
    for n in $before "$sc"; do n=${n%%:*}
        { [ "$n" = "$sc" ] || { [ -n "$sd" ] && [ "$(domain_of "$n")" = "$sd" ]; }; } || continue
        members="$members $n"
        for m in $MODULES Reading/Owed Reading/Proof; do
            case "$m" in Reading/*) m="Reading/$n${m#Reading/}" ;; *) m="$n$m" ;; esac
            for t in "gen/$m.lean" "proofs/$m.lean"; do [ ! -f "$t" ] || cp "$t" "$stage/$t"; done
        done
        [ "$n" = "$sc" ] || stage_compiled "$n"     # (a member proved before it in this run; its own are made there, or are a hit's)
    done
    # (what it uses, from/'s; and what its claims name of another domain, as claims.py wrote: gen/CClaims.uses)
    # (REQ19/DOM-5, point 5) and of a fit it names (`uses N`, N a `fits S V`), what is owed of it (gen/NOwed.lean: S's ABI
    # as V's), never its proof; and of what it uses that is written over a vocabulary V, V's laws, which that one's are said in
    fitsin=""; sover=""
    for u in $( [ ! -f "from/$sc" ] || sed -n 's/^uses //p' "from/$sc" ); do
        [ ! -f "from/$u" ] || sover="$sover $(sed -n 's/^over [^ ]* //p' "from/$u")"
    done
    for u in $( [ ! -f "from/$sc" ] || sed -n 's/^uses //p' "from/$sc" ) $sover $( [ ! -f "claims/$sc.claims.cpp" ] || [ ! -f "gen/${sc}Claims.uses" ] || sed -n 's/Laws$//p' "gen/${sc}Claims.uses" ); do
        if [ -f "from/$u" ] && [ "$(awk 'NR == 1 { print $1 }' "from/$u")" = fits ] && [ "$u" != "$sc" ]; then
            [ -f "build/${u}Owed.olean" ] || { echo "FAIL: $sc: it uses the fit $u, which is not proved in this run"; exit 1; }
            cp "gen/${u}Owed.lean" "$stage/gen/"; cp "build/${u}Owed.olean" "$stage/build/"; fitsin="$fitsin $u"; continue
        fi
        case " $outside " in *" $u "*) continue ;; esac
        case " $members " in *" $u "*) continue ;; esac
        { [ -f "build/${u}Laws.olean" ] && grep -q '^laws$' "from/$u"; } \
            || { echo "FAIL: $sc: it uses $u, of another domain, which states no laws: nothing of $u may be seen from outside it"; exit 1; }
        cp "gen/${u}Laws.lean" "$stage/gen/"; cp "build/${u}Laws.olean" "$stage/build/"; outside="$outside $u"
    done
    hides=$(pwd -P)
}
[ -z "$store" ] || [ -d "$store" ] || { echo "FAIL: PROOF_STORE ($store) is not a directory"; exit 1; }
exec 3>&1       # (where KEPT is said, also from a check whose output goes to a file)
# kept KIND WHAT OLEAN MODULE...: the verdict kept of the check KIND on MODULE..., if any: its status in
# $kstatus and what it wrote in $said.out, $said.err and OLEAN. An entry that is not what it says: CACHE MISTAKE, and the run stops.
kept() {
    kkind=$1; kwhat=$2; kolean=$3; shift 3
    kkey=""; ks=0
    kline=$(replay kept "$kkind" --out "$said.out" --err "$said.err" ${kolean:+--olean "$kolean"} --home "$home" --lib "$LIB" --made "" ${stage:+--staged} $own --built "$@") || ks=$?
    [ $ks != 3 ] || return 3    # (no key: build/replay.log says why)
    [ $ks != 5 ] || { tail -n 1 "$top/build/replay.log" >&2; echo "FAIL: CACHE MISTAKE: the store (PROOF_STORE) holds for $kwhat ($kkind) what is not that check's verdict (above): repair the store before anything else"; exit 1; }
    [ $ks = 0 ] || { tail -n 1 "$top/build/replay.log" >&2; echo "FAIL: the store (PROOF_STORE) was not read for $kwhat ($kkind; above)"; exit 1; }
    kkey=${kline% *}; kstatus=${kline#* }
    [ "$kstatus" != - ] || return 3
    echo "KEPT $kwhat: $( [ "$kstatus" = 0 ] && echo accepted || echo refused ) already, as the store keeps it ($kkind, key $kkey)" >&3
}
# keep STATUS OLEAN MODULE...: after the check `kept` found none of was made: its verdict kept, if it is
# one (replay.py keep), the seal held, and the text is still what the key was taken of.
keep() {
    kstatus=$1; kolean=$2; shift 2
    [ -n "$kkey" ] && [ "$LEAN_CAP" != none ] || return 0
    replay keep "$kkind" "$kkey" "$kstatus" --out "$said.out" --err "$said.err" ${kolean:+--olean "$kolean"} --home "$home" --lib "$LIB" --made "" ${stage:+--staged} $own --built "$@" \
        || [ $? = 3 ] || echo "prove.sh: the store did not keep $kkind (build/replay.log): the check stands" >&2
}
# forget C [MODULE...]: build/ keeps no compiled module of C's, nor its stamp, but MODULE... (those a key
# that hit holds). A class made again is made from nothing of its own that an earlier run left: its proof
# imported its own ClaimsProof of the run before, which prove.sh makes after it (the same review, finding
# 12); and a module it no longer has (its claims file or laws line gone) is not there for a later proof.
forget() {
    fc=$1; shift
    for fm in "${fc}Model" "${fc}Owed" "${fc}Proof" "${fc}ClaimsOwed" "${fc}ClaimsProof" "${fc}Laws" "${fc}Instance" "${fc}LawsOwed" "${fc}LawsProof" "${fc}Exchange" "Reading/${fc}Owed" "Reading/${fc}Proof"; do
        case " $(echo "$*" | tr . /) " in *" $fm "*) ;; *) rm -f "build/$fm.olean" "build/$fm.olean.src" ;; esac
    done
}
mkdir -p build gen
# What is read is Clang's reading, and what is compared and run small is $CXX's: the two agree on the
# target's widths (a long, a size_t, a pointer, a char's sign), or nothing is proved (the Fable review of
# 2c30391, finding 7). A build for another target than $CXX's is the adopter's to keep (README, What is trusted).
"$PYTHON" -W ignore "$home/clang_edge.py" --target "$CXX" || { echo "FAIL: $CXX and the Clang the prover reads with differ on the target (above)"; exit 1; }
export LEAN_PATH=build
if [ -z "$READ_ONLY" ]; then
    # (each put in place by a rename, and only where it differs: runs of this script side by side, as
    # judge.sh makes them, share build/, and a file rewritten in place under a Lean that has it open is
    # a file that Lean reads half of)
    put() { cmp -s "$1" "$2" || { cp "$1" "$2.part.$$" && mv -f "$2.part.$$" "$2"; }; }
    for f in ProocCore Prooc Network NetworkFacts Frames Cxx Audit; do put "$home/$f.lean" "build/$f.lean"; done      # lean reads only what is under the directory it runs in
    # The prelude (ProocCore, the neutral core, and Prooc, C++'s primitives over it), the network (Network: a model with a Strong::Term imports it), Cxx (the C++'s meaning) and the audit
    # are made once for each text of them and each Lean, and kept
    # (PROVER_CACHE; the prover's own build/cache if not set), so that a run starts with them made:
    # Prooc compiled, and the audit compiled to a program by the same Lean (`lean -c`, `leanc`), not
    # elaborated again and interpreted at each proof. What the audit asks is its text, as before;
    # judge.sh --interpreted (the whole check) holds the program to the interpreted audit on every class it proves.
    cache=${PROVER_CACHE:-$home/build/cache}/$( (cat "$home/ProocCore.lean" "$home/Prooc.lean" "$home/Network.lean" "$home/NetworkFacts.lean" "$home/Frames.lean" "$home/Cxx.lean" "$home/Audit.lean" "$home/Parse.lean"; "$LEAN" --version) | sha256sum | cut -c1-16)
    if [ ! -x "$cache/audit" ] || [ ! -x "$cache/parse" ]; then
        mkdir -p "$(dirname "$cache")"
        made=$(mktemp -d "$cache.part.XXXXXX")
        cp "$home/ProocCore.lean" "$home/Prooc.lean" "$home/Network.lean" "$home/NetworkFacts.lean" "$home/Frames.lean" "$home/Cxx.lean" "$home/Audit.lean" "$home/Parse.lean" "$made/"
        (cd "$made" && export LEAN_PATH=. && capped "$LEAN" -o ProocCore.olean ProocCore.lean && capped "$LEAN" -o Prooc.olean Prooc.lean && capped "$LEAN" -o Network.olean Network.lean && capped "$LEAN" -o NetworkFacts.olean NetworkFacts.lean && capped "$LEAN" -o Frames.olean Frames.lean && capped "$LEAN" -o Cxx.olean Cxx.lean && capped "$LEAN" -c Audit.c Audit.lean && "$bin/leanc" Audit.c -o audit \
            && capped "$LEAN" -c Parse.c Parse.lean && "$bin/leanc" Parse.c -o parse -rdynamic) \
            || { r=$?; rm -rf "$made"; killed $r "Lean, on the prelude, the network or the audit"; echo "FAIL: the prelude, the network or the audit does not compile"; exit 1; }
        mv -T "$made" "$cache" 2>/dev/null || rm -rf "$made"      # another run made it first: the same
    fi
    put "$cache/ProocCore.olean" build/ProocCore.olean
    put "$cache/Prooc.olean" build/Prooc.olean
    put "$cache/Network.olean" build/Network.olean
    put "$cache/NetworkFacts.olean" build/NetworkFacts.olean     # (proved, not trusted: what a proof of an exchange may use)
    put "$cache/Frames.olean" build/Frames.olean                 # (the bytes around a cipher: an exchange over Strong::Frames imports it)
    put "$cache/Cxx.olean" build/Cxx.olean                       # (what the C++ means: a class's reading is checked against it, queue item 63)
    audit=$cache/audit
    PROVER_PARSE=$cache/parse; export PROVER_PARSE      # (lean.sh holds each file it is given to the allow-list by it)
fi
# A proof file is trusted for nothing, and Lean runs what it says as it checks it (QUEUE item 78;
# README, *What a proof file may say*). So it may say only what allowlist.py allows, read before Lean
# runs; and every Lean run here after the library's (on a proof, or on what may import one: a macro a
# compiled proof held would act there), the audit and leanchecker run sealed (capped.sh --writes):
# every file read-only but a directory of their own, from which the .olean alone is moved to build/.
# allowed FILE C [NAME...]: its imports only the library's, or modules of C, of NAME... and of the domains
# proved before it in this run (the Fable review of 2cf947c, finding 5: a proof imported a module whose
# olean an earlier run had made of another text; allowlist.py --of)
allowed() { f=$1; who=$2; shift 2; ofs="$who$(for n in "$@" $before; do printf ',%s' "${n%%:*}"; done)"
    LEAN_SYSROOT=$(cd "$(dirname "$(command -v "$LEAN")")/.." && pwd -P) "$PYTHON" "$home/allowlist.py" --parse "$cache/parse" --of "$ofs" "$f" || { set -- "$f" "$who"; echo "FAIL: $2: the proof says what a proof may not ($1; prover/README.md, What a proof file may say)"; exit 1; }; }
sealed_lean() {     # sealed_lean OUT.olean FILE.lean: in the stage, where there is one: the file as it is now, and what it compiles to joins the stage
    at=${stage:-$top}
    [ -z "$stage" ] || cp "$2" "$stage/$2"
    said=$(mktemp "$top/build/.said.XXXXXX")
    m=$(echo "${1#build/}" | sed 's/\.olean$//; s|/|.|g')
    cd "$at"
    if [ -n "$store" ] && kept lean "$2" "$1" "$m"; then r=$kstatus
    else
        own_dir=$(mktemp -d "$at/build/.writes.XXXXXX")
        r=0; SEAL_HIDES="$hides" sh "$home/lean.sh" "$own_dir" "$LEAN" -o "$own_dir/out.olean" "$2" > "$said.out" 2> "$said.err" || r=$?
        [ $r != 0 ] || mv "$own_dir/out.olean" "$1" || r=2
        rm -rf "$own_dir"; [ -z "$store" ] || keep $r "$1" "$m"
    fi
    cd "$top"
    [ -z "$stage" ] || [ $r != 0 ] || { cp "$stage/$1" "$1.new" && mv "$1.new" "$1"; } || r=2     # (a file of its own, never written in place: a stage may hold a link to the one before)
    cat "$said.out"; cat "$said.err" >&2; rm -f "$said" "$said.out" "$said.err"
    killed $r "Lean, on $2"; [ $r = 0 ] || return 1; return 0
}
sealed_run() {      # sealed_run FILE.lean: a Diff program, run by Lean (lean.sh), which writes nothing; in the comparison's stage, where there is one
    at=${tstage:-$top}
    own_dir=$(mktemp -d "$at/build/.writes.XXXXXX")
    r=0; (cd "$at" && SEAL_HIDES="$hides" sh "$home/lean.sh" "$own_dir" "$LEAN" --run "$@") || r=$?
    rm -rf "$own_dir"; killed $r "Lean, running $1"; return $r
}
sealed() {          # sealed PROGRAM NAME: the audit (of NAMEOwed and NAMEProof) or leanchecker (of the module NAME), which write nothing
    at=${stage:-$top}
    said=$(mktemp "$top/build/.said.XXXXXX")
    case "$(basename "$1")" in audit) of="${2}Owed ${2}Proof" ;; *) of=$2 ;; esac
    cd "$at"
    have=1; for m in $of; do [ -f "build/$(echo "$m" | tr . /).olean" ] || have=""; done       # (what it reads, compiled: else no key)
    if [ -n "$store" ] && [ -n "$have" ] && kept "$(basename "$1") $2" "$(basename "$1") $2" "" $of; then r=$kstatus
    else
        [ -n "$store" ] && [ -n "$have" ] || kkey=""
        own_dir=$(mktemp -d "$at/build/.writes.XXXXXX")
        r=0; SEAL_HIDES="$hides" capped --writes "$own_dir" "$@" > "$said.out" 2> "$said.err" || r=$?
        rm -rf "$own_dir"; [ -z "$store" ] || keep $r "" $of
    fi
    cd "$top"
    cat "$said.out"; cat "$said.err" >&2; rm -f "$said" "$said.out" "$said.err"
    killed $r "$(basename "$1"), on $2"; return $r
}
# "ends NAME: why", in a class's from/C (or declares/C, for one of model/): that method or constructor
# may end the process. A throw is declared by THROWS( E, ... ) in its declaration (REQUIREMENTS_v5);
# "throws NAME: why" here is read only under STRONG_ABI=v4. What can and is not declared is owed never to.
# The why is required: a declaration is a decision, and says what it is for.
declares() {
    [ -f "$1" ] || return 0
    bad=$(grep -E '^(ends|throws) ' "$1" | grep -v -E '^(ends|throws) [A-Za-z_][A-Za-z_0-9]*: .*[^ ]' || true)
    [ -z "$bad" ] || { echo "FAIL: $1: a declaration with no why: $bad (write it as: ends NAME: why)" >&2; exit 1; }
    sed -n 's/^\(ends\|throws\) \([A-Za-z_][A-Za-z_0-9]*\):.*$/--declares \2:\1/p' "$1"
}
# "stands WHY" (in from/C, or declares/C of a class of model/): the class is read where it stands, in
# a program whose text is not shaped here; a raw pointer in its ABI is said, not refused (reader.py, abi_entry).
# FILE, less the text of each class named after it, as subject.py marks it ("/* uses U: its text, as
# it stands */" to "/* uses U: end */").
without_text_of() {
    f=$1; shift
    awk -v seen="$*" '
        BEGIN { n = split(seen, a, " "); for (i = 1; i <= n; i++) begins["/* uses " a[i] ": its text, as it stands */"] = a[i] }
        skip == "" && ($0 in begins) { skip = begins[$0]; next }
        skip != "" { if ($0 == "/* uses " skip ": end */") skip = ""; next }
        { print }' "$f"
}
with_stands() { if [ -n "$stands" ]; then "$@" --stands "$stands"; else "$@"; fi; }
# An exchange of two ends (claims/A_B.claims.cpp, of A and B proved before it in this run; model/runs.h
# says what such a file may claim): its two ends made Network.Ends (exchange.py), what it claims of every
# run the network can make of them made what is owed (exchange_claims.py), run small, and proved and
# audited as any claims file is. With a file from/A_B saying `codec C` (C proved before it in this run),
# the two ends are wire ends too, reading datagrams through C (exchange.py), and what is owed says so.
# With from/A_B saying `frames`, the two are ends over Strong::Frames (trusted/frames.h, Frames.lean):
# their claims are of their terms over the wrapper, run small so (-DPROOC_FRAMED), and owe that every
# run of their bytes is a run of their terms. The frame codec the wrapper is built with is the
# adopter's, proved or assumed by it as any part (Frames.lean, round 7): nothing is owed of it here.
prove_exchange() {
    x=$1; ea=$2; eb=$3
    inc="-Imodel -I$home/model ${SUBJECT:+-I$SUBJECT}"
    codec=""; withcodec=""; codecolean=""
    if [ -f "from/$x" ] && grep -q '^frames' "from/$x"; then
        [ "$(cat "from/$x")" = frames ] || { echo "FAIL: $x: from/$x says other than \`frames\`"; exit 1; }
        withcodec="--frames"; codecolean="build/Frames.olean"
    elif [ -f "from/$x" ]; then
        codec=$(sed -n 's/^codec \([A-Za-z_][A-Za-z0-9_]*\)$/\1/p' "from/$x")
        [ -n "$codec" ] && [ "$(grep -c . "from/$x")" -eq 1 ] || { echo "FAIL: $x: from/$x says other than \`codec C\` or \`frames\`"; exit 1; }
        case " $before " in *" $codec:"*) ;; *) echo "FAIL: $x: its codec $codec is not proved before it in this run"; exit 1 ;; esac
        withcodec="--codec $codec"; codecolean="build/${codec}Model.olean"
    fi
    "$CXX" -std=c++20 -fsyntax-only -Wall -Wextra -Werror $inc "claims/$x.claims.cpp" || { echo "FAIL: $x: claims/$x.claims.cpp does not compile"; exit 1; }
    "$PYTHON" "$home/exchange.py" "$ea" "$eb" $withcodec -o gen >/dev/null || { echo "FAIL: $x: $ea and $eb are not the two ends of an exchange"; exit 1; }
    "$PYTHON" "$home/exchange_claims.py" "claims/$x.claims.cpp" --ends "$ea" "$eb" --named "$ea=$(cxx_of "$ea")" --named "$eb=$(cxx_of "$eb")" $files $withcodec $inc -o gen >/dev/null || { echo "FAIL: $x: claims/$x.claims.cpp is not read"; exit 1; }
    # An exchange's claims name both its ends, so the two (and a codec they read through) are members of one
    # domain, the exchange with them: it is proved in that domain's stage, of their models
    # (refused where it is read, too, so a reading alone says it).
    xd=$(domain_of "$ea")
    { [ -n "$xd" ] && [ "$(domain_of "$eb")" = "$xd" ] && { [ -z "$codec" ] || [ "$(domain_of "$codec")" = "$xd" ]; }; } \
        || { echo "FAIL: $x: $ea and $eb${codec:+, and the codec $codec,} are not of one domain (one namespace): an exchange's claims name both ends, so they are members of one domain"; exit 1; }
    # READ_ONLY=claims: read, as a class's claims file is, and no more (until 2026-12-30 no exchange was read
    # without proving it, so its text was in no reading pass: the narrow check's, or a consumer's by content)
    [ "$READ_ONLY" != claims ] || { echo "READ $x"; return 0; }
    # Its keys (replay.py): the kernel's verdict by the Lean it checks (what is generated of the exchange,
    # its proof, and all they import, the two ends' and the codec's models among them), and the run
    # small by the C++ it compiles. Each check whose key is as when it last passed is not made again.
    own="--own ${x}Exchange=gen/${x}Exchange.lean --own ${x}ClaimsOwed=gen/${x}ClaimsOwed.lean --own ${x}ClaimsProof=proofs/${x}ClaimsProof.lean"
    staged "$x" "$xd"
    xkey() { (cd "$stage" && replay lean --staged --home "$home" --lib "$LIB" $own "${x}ClaimsProof"); }
    lkey=$(xkey) || lkey=""
    runflags="-std=c++20 -O1 -g -DPROOC_RUN -DPROOC_CHECKED ${withcodec:+$( [ "$withcodec" != --frames ] || echo -DPROOC_FRAMED )} -fsanitize=address,undefined -fno-sanitize-recover=all $inc"
    rkey=$(replay cxx -- "$CXX" $runflags "claims/$x.claims.cpp") || rkey=""
    lean_hit=""; run_hit=""
    ! cached "$x.lean.key" "$lkey" || [ ! -f "build/${x}ClaimsProof.olean" ] || lean_hit=1
    ! cached "$x.run.key" "$rkey" || run_hit=1
    [ -z "$lean_hit" ] || forget "$x" "${x}Exchange" "${x}ClaimsOwed" "${x}ClaimsProof"      # (as of a class, below)
    if [ -n "$lean_hit" ] && [ -n "$run_hit" ] && [ -f "build/${x}ClaimsProof.olean" ] && [ -f "build/$x.bundle" ]; then
        echo "PROVED $x: as when it was last proved here, every check's key the same (the cache: build/$x.lean.key, build/$x.run.key)"
        unstage
        return 0
    fi
    [ -n "$lean_hit" ] || { rm -f "build/$x.lean.key"; forget "$x"; }
    [ -n "$run_hit" ] || rm -f "build/$x.run.key"
    if [ -n "$run_hit" ]; then echo "RAN $x: as when it last ran here, the C++ it compiles the same (build/$x.run.key)"
    else
    "$CXX" $runflags "claims/$x.claims.cpp" -o "build/${x}_run" || { echo "FAIL: $x: claims/$x.claims.cpp does not compile to run"; exit 1; }
    ran=$(ASAN_OPTIONS=detect_leaks=0 "build/${x}_run" 2>&1) || { echo "$ran" | tail -n 8; echo "FAIL: $x: a HOLDS of claims/$x.claims.cpp is not proved: run small, it is false, a claim held none, or the run committed a memory error"; exit 1; }
    echo "RAN $x, claims/$x.claims.cpp small (every run of up to PROOC_STEPS steps the ends' own terms make): $ran (a test: it proves nothing)"
    fi
    if [ -n "$lean_hit" ]; then echo "KERNEL $x: its Lean as when the kernel last accepted it here (build/$x.lean.key): not checked again"
    else
    sealed_lean "build/${x}Exchange.olean" "gen/${x}Exchange.lean"
    sealed_lean "build/${x}ClaimsOwed.olean" "gen/${x}ClaimsOwed.lean"
    # No proof yet: draft.py writes a first one, as of a class (`sorry` marked LEFT where it did not close).
    [ -f "proofs/${x}ClaimsProof.lean" ] || "$PYTHON" "$home/draft.py" --exchange "$x"
    fixed=$(fixed_of "build/${x}ClaimsProof.olean")
    left=$(grep -c -- '-- LEFT: the automatic proof' "proofs/${x}ClaimsProof.lean" || true)
    [ "$left" = 0 ] || { echo "FAIL: $x: $left statements LEFT by draft.py in proofs/${x}ClaimsProof.lean: prove them there"; exit 1; }
    allowed "proofs/${x}ClaimsProof.lean" "$x" "$ea" "$eb" $codec
    sealed_lean "build/${x}ClaimsProof.olean" "proofs/${x}ClaimsProof.lean" || { echo "FAIL: $x: a HOLDS of claims/$x.claims.cpp is not proved (proofs/${x}ClaimsProof.lean)"; exit 1; }
    [ "$fixed" = "$(fixed_of "build/${x}ClaimsProof.olean")" ] || { echo "FAIL: $x: the proof changed what it is checked against"; exit 1; }
    sealed "$audit" "${x}Claims" > "build/${x}Claims.audit" || { cat "build/${x}Claims.audit"; echo "FAIL: $x: the audit refused the proof (proofs/${x}ClaimsProof.lean)"; exit 1; }
    sealed "$bin/leanchecker" "${x}ClaimsProof" || { echo "FAIL: $x: Lean's kernel, asked again, does not accept the proof of its claims"; exit 1; }
    fi
    {   echo "exchange $x: $ea and $eb, as their classes were proved above"; "$LEAN" --version
        (cd "$home" && sha256sum exchange.py exchange_claims.py treefile.py cxx.py cxxtypes.py ProocCore.lean Prooc.lean Network.lean NetworkFacts.lean Audit.lean model/forall.h model/runs.h trusted/term.h Frames.lean trusted/frames.h)
        sha256sum "claims/$x.claims.cpp" "gen/${x}Exchange.lean" "gen/${x}ClaimsOwed.lean" "proofs/${x}ClaimsProof.lean"
        cat "build/${x}Claims.audit"
        echo "the kernel, asked again (leanchecker): accepted"
    } > "build/$x.bundle"
    echo "PROVED $x, as claims/$x.claims.cpp says it: $(grep -c -E 'HOLDS\(' "claims/$x.claims.cpp") HOLDS in $(grep -c -E '^CLAIM\(' "claims/$x.claims.cpp") claims, in every run the network can make of $ea and $eb"
    [ -n "$lean_hit" ] || [ -z "$lkey" ] || [ "$lkey" != "$(xkey || true)" ] || echo "$lkey" > "build/$x.lean.key"
    [ -z "$rkey" ] || echo "$rkey" > "build/$x.run.key"
    echo "ALONE $x: its Lean, audit and kernel ran where only these were: the domain $sd (${members# }), in full; and the prover's library"
    unstage
}
files=""       # --file NAME=FILE of each domain read so far in this run (claims.py)
fitted=""      # each fit (from/N: `fits S V`) proved so far in this run (REQ19/DOM-5, point 5): a later domain may name it
before=""      # each domain proved so far in this run, NAME:CXXNAME:KIND: a proof file of a later one may use it
# PROVE_AFTER="A B ...": the classes proved before these in this run, in that order, by other runs of this
# script (judge.sh's, side by side): their entries in files and before, as the loop below makes them,
# and nothing else of them is read or made here. The caller answers for each having been proved in
# this run before a class that uses it starts (prove_many.py waits for it).
for c in $PROVE_AFTER; do
    if [ -f "claims/$c.claims.cpp" ] && { [ ! -f "from/$c" ] || grep -q '^codec \|^frames$' "from/$c"; } && [ ! -f "model/$c.hpp" ]; then continue; fi
    kind=""; cname=""
    if [ -f "from/$c" ]; then
        read -r rel kind cname < "from/$c"
        # (`fits S V`: no class of the set; a user of what is over V names it. Proved by another run of this script: taken
        # only by its mark, which says of what texts, and is not there when it failed)
        if [ "$rel" = fits ]; then
            { [ -f "build/$c.fitted" ] && [ "$(fit_mark "$c" "$kind" "$cname")" = "$(cat "build/$c.fitted")" ]; } && fitted="$fitted $c"
            continue
        fi
        [ "$kind" != vocabulary ] || kind=class     # (a vocabulary: to what comes after, a class with laws)
        [ "$kind" = class ] || { [ "$kind" = function ] && [ -n "$cname" ]; } || cname="$c"
        source="$SUBJECT/$rel"
    else
        source="model/$c.hpp"
    fi
    files="$files --file $c=$source"
    before="$before $c:${cname:-$c}:${kind:-class}"
done
# over_reach NAME (REQ19/DOM-5, point 5): of NAME and all it uses, and they use, each function written over a
# vocabulary (`--no-other NS::f@FILE`) and each vocabulary (`--no-definition NS::V`): what no unit read for NAME may
# hold another function of that name, or a definition of a member, of (swept, below). And no two names of from/ are
# one such function.
over_reach() {
    o_seen=""; o_todo=$1; o_flags=""
    while [ -n "$o_todo" ]; do
        o_n=${o_todo%% *}; case "$o_todo" in *" "*) o_todo=${o_todo#* } ;; *) o_todo="" ;; esac
        case " $o_seen " in *" $o_n "*) continue ;; esac
        o_seen="$o_seen $o_n"; [ -f "from/$o_n" ] || continue
        read -r o_rel o_kind o_cn < "from/$o_n"
        if [ "$o_rel" = fits ]; then o_todo="$o_todo $o_kind $o_cn"; continue; fi
        o_todo="$o_todo $(sed -n 's/^uses //p' "from/$o_n" | tr '\n' ' ')"
        [ "$o_kind" != vocabulary ] || o_flags="$o_flags --no-definition $o_cn"
        if grep -q '^over ' "from/$o_n"; then
            [ "$(awk -v n="$o_cn" 'FNR == 1 && $2 == "function" && $3 == n' from/* | wc -l)" = 1 ] \
                || { echo "FAIL: $1: more than one name of from/ is the function $o_cn, which is written over a vocabulary: no other function of its name may be in the run's set" >&2; return 1; }
            o_flags="$o_flags --no-other $o_cn@$SUBJECT/$o_rel"
        fi
    done
    echo "$o_flags"
}
# swept NAME UNIT [--plain FLAGS...]: UNIT, a file read for NAME, holds nothing over_reach forbids (over.py --sweep, by
# Clang's own name of each declaration and of what each call is bound to).
swept() {
    s_n=$1; s_unit=$2; shift 2
    s_flags=$(over_reach "$s_n") || exit 1
    [ -n "$s_flags" ] || return 0
    "$PYTHON" "$home/over.py" --sweep "$s_unit" $s_flags -I"$SUBJECT" "$@" >/dev/null \
        || { echo "FAIL: $s_n: $s_unit holds what no file read beside a vocabulary may (over.py, above)"; exit 1; }
}
# fit_mark NAME S V: what a fit was proved of, by content: the mark build/NAME.fitted is this, written when the fit
# is proved and taken away when its proof starts, so a user in another run of this script (PROVE_AFTER) takes no
# fit that failed, or was proved of other texts.
fit_mark() {
    sha256sum "from/$1" "gen/${1}Owed.lean" "proofs/${1}Proof.lean" "build/${1}Owed.olean" "build/${1}Proof.olean" "gen/$2.abi" "gen/${2}Laws.lean" "gen/$3.abi" "gen/${3}Laws.lean" 2>&1
}

# prove_vocabulary V FILE NAME (REQ19/DOM-5, point 5; from/V: `FILE vocabulary NAME`, and `laws`): a vocabulary is a set
# of laws with no code. Its class declares its words (no body anywhere: reader.py), and its claims file says what
# is claimed of them. Its ABI and laws are written as a class's are (gen/VLaws.lean), and compiled where only they
# are; there is no model, so nothing is proved of it, compared or run: a domain written over it (`over S V`) is
# proved of its laws alone, and each class that fits (`fits S V`) proves them of itself.
prove_vocabulary() {
    v=$1; vsrc=$2; vname=$3
    [ "$(grep -c . "from/$v")" -eq 2 ] && grep -q '^laws$' "from/$v" || { echo "FAIL: $v: from/$v says other than \`FILE vocabulary NAME\` and \`laws\`: a vocabulary is its laws"; exit 1; }
    [ -f "claims/$v.claims.cpp" ] || { echo "FAIL: $v: a vocabulary with no claims file (claims/$v.claims.cpp): its laws are what it is"; exit 1; }
    swept "$v" "$vsrc"
    "$PYTHON" "$home/prooc.py" "$vsrc" --class "$vname" --as "$v" --vocabulary --laws-self --invariant-may-be-absent -o gen >/dev/null
    vflags=$(claims_flags "$v")
    "$CXX" -std=c++17 -fsyntax-only -Wall -Wextra -Werror $vflags -Imodel -I"$home/model" ${SUBJECT:+-I"$SUBJECT"} "claims/$v.claims.cpp" || { echo "FAIL: $v: claims/$v.claims.cpp does not compile"; exit 1; }
    swept "$v" "claims/$v.claims.cpp" --plain $vflags -Imodel -I"$home/model"
    # (its claims name its own words alone: no other domain is handed to the reader)
    "$PYTHON" "$home/claims.py" "claims/$v.claims.cpp" --class "$v" --named "$vname" --file "$v=$vsrc" $vflags -Imodel -I"$home/model" ${SUBJECT:+-I"$SUBJECT"} -o gen >/dev/null || { echo "FAIL: $v: claims/$v.claims.cpp is not read"; exit 1; }
    vlawn=$("$PYTHON" "$home/laws.py" --domain "$v" --claims "claims/$v.claims.cpp" -o gen) || { echo "FAIL: $v: its laws are not written"; exit 1; }
    vlawn=$(echo "$vlawn" | sed -n 's/^laws: .*: \([0-9]*\) laws and operations$/\1/p')
    [ -z "$READ_ONLY" ] || { echo "READ $v"; return 0; }
    staged "$v"
    sealed_lean "build/${v}Laws.olean" "gen/${v}Laws.lean" || { echo "FAIL: $v: gen/${v}Laws.lean does not compile"; exit 1; }
    echo "VOCABULARY $v: $vlawn laws and words over its ABI (gen/$v.abi): conditions, not facts. It has no code; nothing is proved of it, nor of any value, until a class is shown to keep its laws (a \`fits\`)"
    echo "ALONE $v: its Lean ran where only these were: the domain ${sd:-$v} (${members# }), in full${outside:+; the laws alone of$outside}; and the prover's library"
    unstage
}
# prove_fits NAME S V (REQ19/DOM-5, point 5; from/NAME: `fits S V`, `uses S`, `uses V`): that the class S keeps the laws
# of the vocabulary V. What is owed is generated (fits.py: gen/NAMEOwed.lean, S's ABI as V's and V's laws of it, over
# every state of S that keeps S's laws); its proof (proofs/NAMEProof.lean) is checked where only the laws of S and of
# V are, and audited as any other. What is proved once over V is then proved of S.
prove_fits() {
    n=$1; fs=$2; fv=$3
    [ "$(cat "from/$n")" = "$(printf 'fits %s %s\nuses %s\nuses %s' "$fs" "$fv" "$fs" "$fv")" ] \
        || { echo "FAIL: $n: from/$n says other than \`fits S V\`, \`uses S\`, \`uses V\`"; exit 1; }
    [ -n "$READ_ONLY" ] || for u in $fs $fv; do case " $before " in *" $u:"*) ;; *) echo "FAIL: $n: it uses $u, which is not proved yet in this run: name $u before it"; exit 1 ;; esac; done
    read -r fsrel _ < "from/$fs"; read -r fvrel _ < "from/$fv"
    "$PYTHON" "$home/fits.py" "$n" "$fs" "$fv" --s-file "$SUBJECT/$fsrel" --v-file "$SUBJECT/$fvrel" --s-cxx "$(cxx_of "$fs")" --v-cxx "$(cxx_of "$fv")" -I"$SUBJECT" -o gen >/dev/null || { echo "FAIL: $n: $fs does not fit $fv as it is declared (fits.py, above)"; exit 1; }
    swept "$n" "$SUBJECT/$fsrel"; swept "$n" "$SUBJECT/$fvrel"
    [ -z "$READ_ONLY" ] || { echo "READ $n"; return 0; }
    rm -f "build/$n.fitted"
    staged "$n"
    sealed_lean "build/${n}Owed.olean" "gen/${n}Owed.lean" || { echo "FAIL: $n: $fs does not fit $fv: a word of $fv is not $fs's of that name, type for type (gen/${n}Owed.lean)"; exit 1; }
    [ -f "proofs/${n}Proof.lean" ] || { echo "FAIL: $n: no proof that $fs's laws give $fv's (proofs/${n}Proof.lean)"; exit 1; }
    fixed=$(fixed_of "build/${n}Proof.olean")
    allowed "proofs/${n}Proof.lean" "$n"
    sealed_lean "build/${n}Proof.olean" "proofs/${n}Proof.lean" || { echo "FAIL: $n: $fs does not keep a law of $fv, by its own laws (proofs/${n}Proof.lean)"; exit 1; }
    [ "$fixed" = "$(fixed_of "build/${n}Proof.olean")" ] || { echo "FAIL: $n: the proof changed what it is checked against"; exit 1; }
    sealed "$audit" "$n" > "build/$n.audit" || { cat "build/$n.audit"; echo "FAIL: $n: the audit refused the proof (proofs/${n}Proof.lean)"; exit 1; }
    sealed "$bin/leanchecker" "${n}Proof" || { echo "FAIL: $n: Lean's kernel, asked again, does not accept the proof"; exit 1; }
    fitted="$fitted $n"; fit_mark "$n" "$fs" "$fv" > "build/$n.fitted"
    echo "FITS $n: $fs, a class with code, keeps the laws of the vocabulary $fv, by its own laws alone: what is proved for every S that keeps $fv's laws holds of $fs, for a user that names this fit"
    echo "ALONE $n: its Lean, audit and kernel ran where only these were: the domain ${sd:-$n} (${members# }), in full${outside:+; the laws alone of$outside}; and the prover's library"
    unstage
}
# The flags a class's claims are compiled and read with (both where they are proved and in the read
# step of the narrow check), stubbing as empty each file its header includes that is not there.
claims_flags() {
    stubs="build/claims-stubs/$1"; rm -rf "$stubs"; mkdir -p "$stubs"
    hdr=$( [ ! -f "from/$1" ] || awk 'NR == 1 { print $1 }' "from/$1" )     # (a class of model/ has no from/ file)
    if [ -n "$hdr" ] && [ -f "${SUBJECT:-.}/$hdr" ]; then
        for inc in $(sed -n 's/^#include "\(.*\)".*/\1/p' "${SUBJECT:-.}/$hdr"); do
            [ -f "${SUBJECT:-.}/$inc" ] || [ -f "$(dirname "${SUBJECT:-.}/$hdr")/$inc" ] || [ -f "model/$inc" ] || [ -f "$home/model/$inc" ] || [ -f "$home/trusted/$inc" ] \
                || { mkdir -p "$stubs/$(dirname "$inc")"; : > "$stubs/$inc"; }
        done
    fi
    echo "-Dpre(condition)= -Dpost(condition)= -I$stubs -I$home/trusted"     # (trusted/: what the proofs rest on, throws.h)
}

# The reading checked (QUEUE item 63): reading_of CLASS FILE CXXNAME writes what is owed of the class's
# reading, from Clang alone (reading.py: gen/Reading/CLASSOwed.lean, trusted), and its proof, from the
# class's tree (cxxtree.py: gen/Reading/CLASSProof.lean, untrusted), and says "checked" (to be proved)
# or "trusted: WHY" when either does not reach the class (exit 3) or stops (its last line said: it can
# make no reading checked, so it stops no proof), and writes neither then.
reading_of() {
    rm -f "gen/Reading/${1}Owed.lean" "gen/Reading/${1}Proof.lean"
    rc=0; said=$("$PYTHON" "$home/cxxtree.py" "gen/$1.tree" "$2" -o gen 2>&1) || rc=$?
    if [ "$rc" != 0 ]; then
        rm -f "gen/Reading/${1}Proof.lean"
        if [ "$rc" = 3 ]; then echo "trusted: ${said#*not reached: }"; else echo "trusted: cxxtree.py stopped: $(echo "$said" | tail -n 1)"; fi
        return 0
    fi
    rc=0; said=$("$PYTHON" "$home/reading.py" "$2" --class "$3" --as "$1" -o gen 2>&1) || rc=$?
    if [ "$rc" != 0 ]; then
        rm -f "gen/Reading/${1}Owed.lean" "gen/Reading/${1}Proof.lean"
        if [ "$rc" = 3 ]; then echo "trusted: ${said#*not stated: }"; else echo "trusted: reading.py stopped: $(echo "$said" | tail -n 1)"; fi
        return 0
    fi
    echo checked
}

for c in "$@"; do
    if [ -f "claims/$c.claims.cpp" ] && { [ ! -f "from/$c" ] || grep -q '^codec \|^frames$' "from/$c"; } && [ ! -f "model/$c.hpp" ]; then
        ends=""
        for p in $before; do for q in $before; do [ "${p%%:*}_${q%%:*}" != "$c" ] || ends="${p%%:*} ${q%%:*}"; done; done
        [ -n "$ends" ] || { echo "FAIL: $c: claims/$c.claims.cpp is of no class, nor of an exchange A_B of two classes proved before it"; exit 1; }
        { [ -n "$READ_ONLY" ] && [ "$READ_ONLY" != claims ]; } || prove_exchange "$c" $ends
        continue
    fi
    kind=""; cname=""; used=""; over=""; filed=""; cond=""; fitflags=""     # used: the compiled files of each class it uses, which its proof may import
    lawsused=""; lawflags=""        # of those, each that has laws (a line "laws" in its from/ file): seen through them alone
    if [ -f "from/$c" ]; then
        : "${SUBJECT:?prove.sh: from/$c names a file of another program: set SUBJECT to its directory}"
        read -r rel kind cname < "from/$c"  # the file; "function" if C is one, not a class; or "class NAME"; or "function NAME", its C++ name (Stats::imp::max)
        # (REQ19/DOM-5, point 5) "fits S V": that the class S keeps the laws of the vocabulary V; "FILE vocabulary NAME": a vocabulary
        if [ "$rel" = fits ]; then prove_fits "$c" "$kind" "$cname"; continue; fi
        if [ "$kind" = vocabulary ]; then
            files="$files --file $c=$SUBJECT/$rel"; prove_vocabulary "$c" "$SUBJECT/$rel" "$cname"
            before="$before $c:$cname:class"; continue
        fi
        [ "$kind" = class ] || { [ "$kind" = function ] && [ -n "$cname" ]; } || cname="$c"
        source="$SUBJECT/$rel"
        uses=""                             # further lines, "uses U": a class its methods take as a parameter, or it has as a part
        # (REQ19/DOM-5, point 5) the fits it names (`uses N`, from/N: `fits S V`), each N:S:V: by one it uses, at the class S,
        # what is written over the vocabulary V. Nothing of that reaches it but through a fit proved in this run.
        fitsof=""
        for u in $(sed -n 's/^uses //p' "from/$c"); do
            [ -f "from/$u" ] || continue
            read -r urel ukind ucname < "from/$u"
            [ "$urel" = fits ] || continue
            [ -n "$READ_ONLY" ] || case " $fitted " in *" $u "*) ;; *) echo "FAIL: $c: it uses the fit $u, which is not proved in this run, of the texts as they are (it failed, was not run, or was proved of other texts: build/$u.fitted): name $u before it"; exit 1 ;; esac
            fitsof="$fitsof $u:$ukind:$ucname"; used="$used build/${u}Owed.olean"; fitflags="$fitflags --fit $u:$ukind:$ucname"
        done
        for u in $(sed -n 's/^uses //p' "from/$c"); do
            case " $fitsof " in *" $u:"*) continue ;; esac
            # U proved in this run, before C, as an exchange's ends are: its model, laws and keys are then of
            # U's text today. A build/UProof.olean of an earlier run may be of a text since changed (the Fable
            # review of 2c30391, finding 4: C was PROVED on U's stale model, with the cache off as well).
            # Two domains that name each other (each `uses` the other): there is no order to prove them in, and
            # a call from one could come back into it while it runs. Said as that (REQ19/DOM-5, point 6), read or proved.
            ! { [ -f "from/$u" ] && grep -q -x "uses $c" "from/$u"; } \
                || { echo "FAIL: $c and $u name each other (from/$c says \`uses $u\`, from/$u says \`uses $c\`): domains name each other in one direction only (REQ19/DOM-5)"; exit 1; }
            [ -n "$READ_ONLY" ] || case " $before " in *" $u:"*) ;; *) echo "FAIL: $c: it uses $u, which is not proved yet in this run: name $u before it"; exit 1 ;; esac
            read -r urel ukind ucname < "from/$u"
            # U the domain is the class named U: one that says `class NAME` is read by its spelling U where C stands,
            # not as NAME, whose model it was proved of (the fresh review of QUEUE 97 to 102, F7)
            [ "$ukind" != class ] || [ "${ucname:-$u}" = "$u" ] || [ "${ucname##*::}" = "$u" ] || { echo "FAIL: $c: it uses $u, whose from/ file names the class $ucname: a class used is named by its own name"; exit 1; }
            # A vocabulary is used by what is written over it, and by nothing else: a plain function or a class lent
            # a value of one would be proved of a thing that is never made.
            [ "$ukind" != vocabulary ] || grep -q -x "over [^ ]* $u" "from/$c" \
                || { echo "FAIL: $c: it uses the vocabulary $u and is not written over it (\`over S $u\`, a template of the one type S): a vocabulary is a set of laws, and no value of it is ever made to lend"; exit 1; }
            # What is written over a vocabulary V (from/U: `over S V`), used: at the class of the one fit for V that C names,
            # read there as the same text, S that class (over.py), with the fit's laws for V's (model.py imports the fit).
            uover=$(sed -n 's/^over //p' "from/$u"); ufile="$SUBJECT/$urel"
            if [ -n "$uover" ]; then
                ! grep -q -x "over [^ ]* ${uover##* }" "from/$c" \
                    || { echo "FAIL: $c: it is written over the vocabulary ${uover##* } and uses $u, written over it too (not yet: its S handed on to another function; at a class that fits, C++ binds that call by the class)"; exit 1; }
                ufit=""; for f in $fitsof; do [ "${f##*:}" != "${uover##* }" ] || ufit="$ufit $f"; done; ufit=${ufit# }
                [ -n "$ufit" ] || { echo "FAIL: $c: it uses $u, written over the vocabulary ${uover##* }, and names no fit for it (\`uses N\`, from/N: \`fits S ${uover##* }\`): what is proved for every S that keeps ${uover##* }'s laws reaches a user only at a class shown to fit"; exit 1; }
                [ "$ufit" = "${ufit%% *}" ] || { echo "FAIL: $c: it names more than one fit for the vocabulary ${uover##* } ($ufit): $u is used at one class (not yet: at two)"; exit 1; }
                ufs=${ufit#*:}; ufs=${ufs%%:*}
                grep -q -x "uses $ufs" "from/$c" || { echo "FAIL: $c: it uses $u at $ufs by the fit ${ufit%%:*}, and does not say \`uses $ufs\`"; exit 1; }
                read -r ufsrel _ < "from/$ufs"
                "$PYTHON" "$home/over.py" "$ufile" --function "$ucname" --seen-from "$source" -I"$SUBJECT" >/dev/null \
                    || { echo "FAIL: $c: where it stands, $u is not the one function of its name (over.py, above)"; exit 1; }
                # (written under build/, not gen/: it names the class's file by where this checkout is)
                "$PYTHON" "$home/over.py" "$ufile" --function "$ucname" --over "${uover%% *}" --at "$(cxx_of "$ufs")" --with "$SUBJECT/$ufsrel" -I"$SUBJECT" -o "build/$c.$u.at.hpp" >/dev/null \
                    || { echo "FAIL: $c: $u is not read at the class $ufs (over.py, above)"; exit 1; }
                ufile="$PWD/build/$c.$u.at.hpp"
                uses="$uses --uses-option $u:over:$ufile.of"
            fi
            uses="$uses --uses $ufile:$u"
            [ "$ukind" != function ] || uses="$uses --uses-option $u:function:${ucname:-$u}"     # a function of the set it calls
            [ "$ukind" != vocabulary ] || uses="$uses --uses-option $u:vocabulary:1"     # a vocabulary: its words have no body (reader.py)
            # and what it is read with, as its own from/ file says: its `only`, and where its methods are defined
            uonly=$(sed -n 's/^only //p' "from/$u" | tr ' ' ',')
            [ -z "$uonly" ] || uses="$uses --uses-option $u:only:$uonly"
            udef=$(sed -n 's/^defined //p' "from/$u")
            [ -z "$udef" ] || uses="$uses --uses-option $u:defined:$SUBJECT/$udef"
            uses="$uses $(sed -n 's|^needs \([^ ]*\) \([^ ]*\)$|--uses-option '"$u"':needs:'"$SUBJECT"'/\1:\2|p' "from/$u")"     # and the names it is written with
            if [ -f "gen/${u}Laws.lean" ] && grep -q '^laws$' "from/$u"; then
                lawsused="$lawsused $u"; used="$used build/${u}Laws.olean"      # its laws, never its model (laws.py)
            else
                used="$used build/${u}Model.olean build/${u}Owed.olean build/${u}Proof.olean"
            fi
        done
        rm -f "gen/$c.read.hpp"
        # and "needs REL NAME": a name for a type or a number that it is written with, from the file REL
        needs=$(sed -n 's|^needs \([^ ]*\) \([^ ]*\)$|--needs '"$SUBJECT"'/\1:\2|p' "from/$c")
        # and "outside NAME file FILE", "outside NAME reads|writes PARAM COUNT", "outside NAME gives LO HI":
        # a function outside the program, called by its contract (COUNT, LO, HI: a literal, a parameter, or PARAM-LIT;
        # COUNT `size`: a window's length); "outside NAME of FIELD": a method of what that field holds, not a function;
        # "outside NAME throws": it may end by a throw, which the method passes on
        needs="$needs $(sed -n 's|^outside \([^ ]*\) file \([^ ]*\)$|--outside \1:file:'"$SUBJECT"'/\2|p; t; s|^outside \([^ ]*\) keeps \([^ ]*\)$|--outside \1:keeps:\2|p; t; s|^outside \([^ ]*\) of \([^ ]*\)$|--outside \1:of:\2|p; t; s|^outside \([^ ]*\) throws$|--outside \1:throws|p; t; s|^outside \([^ ]*\) \([^ ]*\) \([^ ]*\) *\([^ ]*\)$|--outside \1:\2:\3:\4|p' "from/$c")"
        # and "closed FILE BASE": a closed set it holds values of, the class BASE of FILE and every subclass of it there
        needs="$needs $(sed -n 's|^closed \([^ ]*\) \([^ ]*\)$|--closed '"$SUBJECT"'/\1:\2|p' "from/$c")"
        # and "includes FILE": a header of that program it is written with, included whole: compiled, not read
        needs="$needs $(sed -n 's|^includes \([^ ]*\)$|--includes '"$SUBJECT"'/\1|p' "from/$c")"
        # and "defined FILE": a source file where its methods are defined, outside the class
        needs="$needs $(sed -n 's|^defined \([^ ]*\)$|--defined '"$SUBJECT"'/\1|p' "from/$c")"
        # and "only M1 M2 ...": of a class that says no invariant, these methods and no others
        needs="$needs $(sed -n 's|^only \(.*\)$|--only \1|p' "from/$c" | tr ' ' ',' | sed 's/^--only,/--only /')"
        # and "buffer FILE TYPE DATA LEN": a type of that program's, in FILE, that is bytes it owns, made from their number
        needs="$needs $(sed -n 's|^buffer \([^ ]*\) \([^ ]*\) \([^ ]*\) \([^ ]*\)$|--buffer '"$SUBJECT"'/\1:\2:\3:\4|p' "from/$c")"
        decl=$(declares "from/$c")
        stands=$(sed -n 's/^stands //p' "from/$c")
        # and "over S V" (REQ19/DOM-5, point 5): a function template of the one type parameter S, written over any S
        # that keeps the laws of the vocabulary V (which it says it uses). It is proved once, of V's laws alone, so it
        # is read once, where S is V (over.py writes that text: the template's head taken out, each S the name of V's
        # class). Its claims name the function where the program has it.
        over=$(sed -n 's/^over //p' "from/$c"); filed=$source
        if [ -n "$over" ]; then
            ovs=${over%% *}; ovv=${over##* }
            { [ "$kind" = function ] && [ "$over" = "$ovs $ovv" ] && grep -q -x "uses $ovv" "from/$c" && [ -f "from/$ovv" ] && [ "$(awk 'NR == 1 { print $2 }' "from/$ovv")" = vocabulary ]; } \
                || { echo "FAIL: $c: \`over $over\` is not \`over S V\`, of a function that says \`uses V\`, V a vocabulary"; exit 1; }
            "$PYTHON" "$home/over.py" "$source" --function "$cname" --over "$ovs" --at "$(cxx_of "$ovv")" -I"$SUBJECT" -o "gen/$c.over.hpp" >/dev/null \
                || { echo "FAIL: $c: it is not read at the vocabulary $ovv (over.py, above)"; exit 1; }
            source="$PWD/gen/$c.over.hpp"
        fi
        swept "$c" "$filed"
        lawflags=$(for u in $lawsused; do printf ' --laws %s' "$u"; done; ! grep -q '^laws$' "from/$c" || printf ' --laws-self')
        with_stands "$PYTHON" "$home/prooc.py" "$source" "--${kind:-class}" "$cname" --as "$c" $uses $needs $decl $lawflags $fitflags --invariant-may-be-absent -o gen >/dev/null
        # (its claims file, after its own text is read: what it includes is seen by a call it makes of the template)
        [ ! -f "claims/$c.claims.cpp" ] || swept "$c" "claims/$c.claims.cpp" --plain $(claims_flags "$c") -Imodel -I"$home/model"
    else
        source="model/$c.hpp"
        decl=$(declares "declares/$c")
        stands=$( [ -f "declares/$c" ] && sed -n 's/^stands //p' "declares/$c" || true)
        with_stands "$PYTHON" "$home/prooc.py" "$source" $decl -o gen >/dev/null
    fi
    files="$files --file $c=${filed:-$source}"; filed=""     # where each domain was read from: a claims file binds its name to the one definition there (claims.py)
    # (the text the class was read from, as the tree's declarations are offsets in it)
    readfrom=$source; [ ! -f "from/$c" ] || readfrom="gen/$c.subject.hpp"; [ ! -f "gen/$c.read.hpp" ] || readfrom="gen/$c.read.hpp"
    reading=$(reading_of "$c" "$readfrom" "$(echo "${cname:-$c}" | sed 's/.*:://')")
    # What it uses of another domain states laws, or nothing of that one may be seen: said here, where it is
    # read (so a reading alone refuses it too: tools/check.sh --narrow, --consumers), and held where its Lean runs
    # (staged), which has that one's laws alone.
    cdom=$(domain_of "$c")
    for u in $( [ ! -f "from/$c" ] || sed -n 's/^uses //p' "from/$c" ); do
        case " $fitsof " in *" $u:"*) continue ;; esac      # (a fit: what is owed of it is seen, and it is proved in this run)
        { [ -n "$cdom" ] && [ "$(domain_of "$u")" = "$cdom" ]; } || ! [ -f "from/$u" ] || grep -q '^laws$' "from/$u" \
            || { echo "FAIL: $c: it uses $u, of another domain, which states no laws: nothing of $u may be seen from outside it"; exit 1; }
    done
    if [ -n "$READ_ONLY" ]; then
        # READ_ONLY=claims: its claims file read too (claims.py, no Lean), for the narrow check (tools/check.sh --narrow)
        if [ "$READ_ONLY" = claims ] && [ -f "claims/$c.claims.cpp" ]; then
            withs=""; cdom=$(domain_of "$c"); for w in $before; do withs="$withs --with $w"; { [ -n "$cdom" ] && [ "$(domain_of "${w%%:*}")" = "$cdom" ]; } || withs="$withs --outside ${w%%:*}"; done     # (what is of another domain: owed over its laws, claims.py)
            [ "$kind" != function ] || withs="$withs --with $c:${cname:-$c}:function"
            cflags=$(claims_flags "$c")      # (read as where it is proved: a missing include stubbed, its laws named)
            "$PYTHON" "$home/claims.py" "claims/$c.claims.cpp" --class "$c" --named "${cname:-$c}" $withs $files $cflags -Imodel -I"$home/model" ${SUBJECT:+-I"$SUBJECT"} -o gen >/dev/null || { echo "FAIL: $c: claims/$c.claims.cpp is not read"; exit 1; }
        fi
        echo "READ $c"; before="$before $c:${cname:-$c}:${kind:-class}"; continue
    fi
    # Generated before any key, as each key is of the text its check reads: what the claims owe
    # (claims.py), what the laws owe (laws.py), and the comparison's script.
    if [ -f "claims/$c.claims.cpp" ]; then
        # The claims see the class through its header, read as the generator reads it: C++26's
        # pre( condition ) and post( condition ) as nothing (subject.py, PRE_FLAGS: the generator finds
        # each by its words), and a file it includes that is not there as empty, since the generator
        # reads the class's own text alone. (Spelled `condition`, as the headers that define it
        # themselves do, so that theirs is the same macro and not a second.)
        cflags=$(claims_flags "$c")
        "$CXX" -std=c++17 -fsyntax-only -Wall -Wextra -Werror $cflags -Imodel -I"$home/model" ${SUBJECT:+-I"$SUBJECT"} "claims/$c.claims.cpp" || { echo "FAIL: $c: claims/$c.claims.cpp does not compile"; exit 1; }
        withs=""; cdom=$(domain_of "$c"); for w in $before; do withs="$withs --with $w"; { [ -n "$cdom" ] && [ "$(domain_of "${w%%:*}")" = "$cdom" ]; } || withs="$withs --outside ${w%%:*}"; done     # (what is of another domain: owed over its laws, claims.py)
        [ "$kind" != function ] || withs="$withs --with $c:${cname:-$c}:function"    # a function's own file calls it
        "$PYTHON" "$home/claims.py" "claims/$c.claims.cpp" --class "$c" --named "${cname:-$c}" $withs $files $cflags -Imodel -I"$home/model" ${SUBJECT:+-I"$SUBJECT"} -o gen >/dev/null || { echo "FAIL: $c: claims/$c.claims.cpp is not read"; exit 1; }
        # the models of the domains beside it that the file uses, which the proof may not change either
        beside=$(sed 's|.*|build/&.olean|' "gen/${c}Claims.uses")
    fi
    laws=""; [ ! -f "from/$c" ] || ! grep -q '^laws$' "from/$c" || laws=1
    if [ -n "$laws" ]; then
        # its laws (laws.py): what a user sees of it. The model is shown to keep them, from its own proofs
        claimed=""; [ ! -f "claims/$c.claims.cpp" ] || claimed="--claims claims/$c.claims.cpp"     # (whether it has claims: the source says)
        lawn=$("$PYTHON" "$home/laws.py" --domain "$c" $claimed -o gen) || { echo "FAIL: $c: its laws are not written"; exit 1; }
        lawn=$(echo "$lawn" | sed -n 's/^laws: .*: \([0-9]*\) laws and operations$/\1/p')
    fi
    # "compared no REASON": a class that cannot be made here as the C++ makes it (its constructor is
    # not read): the model is not set beside the C++, and what is proved says so, and why.
    uncompared=$( [ -f "from/$c" ] && sed -n 's/^compared no //p' "from/$c" || true)
    # (a function over a vocabulary is read at the vocabulary, which has no code: there is no C++ to set its model beside)
    [ -z "$over" ] || uncompared=${uncompared:-"it is read at the vocabulary $ovv, which has no code to run"}
    # (a vocabulary's laws are a condition, not a fact: each verdict of what is written over one says so)
    # (and what uses one at a class, by its fit: the one over the vocabulary has no model to plug in beside the C++)
    [ -z "$fitflags" ] || uncompared=${uncompared:-"it uses, at a class by its fit, what is written over a vocabulary, which has no model to set beside the C++ (not yet)"}
    [ -z "$over" ] || cond=", for every S that keeps $ovv's laws (no S is shown here to keep them)"
    if [ -z "$uncompared" ]; then
        cp "gen/$c.script" "build/$c.script"       # seeded calls; and a class's own, if it has them
        if [ -f "scripts/$c.py" ]; then "$PYTHON" "scripts/$c.py" >> "build/$c.script"; fi
    fi
    # The cache (the owner, 2026-11-29: "development that checks n domains for the n+1 domain is
    # O(n^2) and it shows"; 2026-12-17: "if an old proof works, then it does work"). Each check is
    # keyed by exactly what decides its verdict (replay.py; prover/README.md, "What a verdict is keyed
    # by"), and one whose key is as when it last passed here is not made again:
    # - the kernel's (and the audit's, and leanchecker's), by the Lean it checks: the class's generated
    #   Lean and its proofs, and every Lean file they import, followed to the end, the prover's library
    #   and the classes it uses among them; Lean's version; the audit's rules;
    # - the comparison, by the Lean program it runs (its Diff and all it imports), the C++ it compiles
    #   (every file the compiler says it includes), the compiler and its flags, and the script;
    # - the claims run small, by the C++ it compiles, the compiler and its flags.
    # So a change to the prover that leaves what it generates byte for byte as it was proves nothing
    # again. PROOF_CACHE=off makes every check again (a release does).
    own="--own ${c}Model=gen/${c}Model.lean --own ${c}Owed=gen/${c}Owed.lean --own ${c}Proof=proofs/${c}Proof.lean"
    mods="${c}Model ${c}Owed ${c}Proof"
    if [ "$reading" = checked ]; then own="$own --own Reading.${c}Owed=gen/Reading/${c}Owed.lean --own Reading.${c}Proof=gen/Reading/${c}Proof.lean"; mods="$mods Reading.${c}Owed Reading.${c}Proof"; fi
    [ ! -f "claims/$c.claims.cpp" ] || { own="$own --own ${c}ClaimsOwed=gen/${c}ClaimsOwed.lean --own ${c}ClaimsProof=proofs/${c}ClaimsProof.lean"; mods="$mods ${c}ClaimsOwed ${c}ClaimsProof"; }
    # (its model plugged in, CInstance, is of its laws' proof only where it uses no other domain: else it is over their
    # models, what the comparison of a user runs and no proof imports: laws.py)
    lawmods="Laws Instance LawsOwed"; [ -z "$laws" ] || grep -q "^import ${c}Instance$" "gen/${c}LawsOwed.lean" || lawmods="Laws LawsOwed"
    [ -z "$laws" ] || for f in $lawmods LawsProof; do own="$own --own ${c}$f=gen/${c}$f.lean"; mods="$mods ${c}$f"; done
    # (the keys are taken in C's stage, of its text alone, where there is one: replay.py --staged)
    staged "$c"
    lean_key() { (cd "$stage" && replay lean --staged --home "$home" --lib "$LIB" $own $mods); }
    lkey=$(lean_key) || lkey=""
    lean_hit=""; ! cached "$c.lean.key" "$lkey" || [ ! -f "build/${c}Proof.olean" ] || lean_hit=1
    compare_hit=1; ckey=""
    if [ -z "$uncompared" ]; then
        compare_hit=""
        compareflags="-std=c++20 -O1 -g -Wall -Wextra -Werror -DPROOC_CHECKED -fsanitize=address,undefined -fno-sanitize-recover=all -Imodel -Igen -I$home/model"
        test_staged "$c"
        dkey=$(cd "$tstage" && replay lean --staged --home "$home" --lib "$LIB" $own --own "${c}Diff=gen/${c}Diff.lean" --program "${c}Diff") \
            && xkey=$(replay cxx --input "build/$c.script" -- "$CXX" $compareflags "gen/${c}_diff.cpp") && ckey="$dkey $xkey"
        ! cached "$c.compare.key" "$ckey" || [ ! -f "build/$c.cpp.out" ] || compare_hit=1
    fi
    run_hit=1; rkey=""
    if [ -f "claims/$c.claims.cpp" ] && [ -z "$over" ]; then
        run_hit=""
        runflags="-std=c++17 -O1 -g -DPROOC_RUN -DPROOC_CHECKED -fsanitize=address,undefined -fno-sanitize-recover=all $cflags -Imodel -I$home/model ${SUBJECT:+-I$SUBJECT}"
        rkey=$(replay cxx -- "$CXX" $runflags "claims/$c.claims.cpp") || rkey=""
        ! cached "$c.run.key" "$rkey" || run_hit=1
    fi
    [ -z "$lean_hit" ] || forget "$c" $mods      # (what the key holds stays; a module of C's it does not hold goes)
    [ -z "$lean_hit" ] || stage_compiled "$c"
    if [ -n "$lean_hit" ] && [ -n "$compare_hit" ] && [ -n "$run_hit" ] && [ -f "build/$c.bundle" ]; then
        echo "PROVED $c$cond: as when it was last proved here, every check's key the same (the cache: build/$c.lean.key)"
        [ ! -f "build/$c.reading" ] || cat "build/$c.reading"
        before="$before $c:${cname:-$c}:${kind:-class}"
        unstage
        continue
    fi
    # (until each is made again: a failure now leaves no key, and no stamp, that could match)
    [ -n "$lean_hit" ] || { rm -f "build/$c.lean.key"; forget "$c"; }
    [ -n "$compare_hit" ] || rm -f "build/$c.compare.key"
    [ -n "$run_hit" ] || rm -f "build/$c.run.key"
    if [ -n "$lean_hit" ]; then echo "KERNEL $c: its Lean as when the kernel last accepted it here (build/$c.lean.key): not checked again"
    else
    sealed_lean "build/${c}Model.olean" "gen/${c}Model.lean"
    sealed_lean "build/${c}Owed.olean" "gen/${c}Owed.lean"
    # What is owed is now fixed. The proof is compiled after it, and may not change it: Lean runs
    # what a proof file says while it checks it, so the compiled files are compared before and after.
    # No proof yet: draft.py writes a first one, each statement tried by one automatic proof, and
    # `sorry` marked LEFT where it did not close (a person or an agent proves those).
    [ -f "proofs/${c}Proof.lean" ] || "$PYTHON" "$home/draft.py" "$c"
    fixed=$(fixed_of "build/${c}Proof.olean")
    # (LEFT is said before the list, which refuses `sorry`: a draft's LEFT is told as such)
    left=$(grep -c -- '-- LEFT: the automatic proof' "proofs/${c}Proof.lean" || true)
    [ "$left" = 0 ] || { echo "FAIL: $c: $left statements LEFT by draft.py in proofs/${c}Proof.lean: prove them there"; exit 1; }
    allowed "proofs/${c}Proof.lean" "$c"
    sealed_lean "build/${c}Proof.olean" "proofs/${c}Proof.lean" || { echo "FAIL: $c: a proof does not hold (proofs/${c}Proof.lean)"; exit 1; }
    [ "$fixed" = "$(fixed_of "build/${c}Proof.olean")" ] || { echo "FAIL: $c: the proof changed what it is checked against"; exit 1; }
    sealed "$audit" "$c" > "build/$c.audit" || { cat "build/$c.audit"; echo "FAIL: $c: the audit refused the proof (proofs/${c}Proof.lean)"; exit 1; }
    sealed "$bin/leanchecker" "${c}Proof" || { echo "FAIL: $c: Lean's kernel, asked again, does not accept the proof"; exit 1; }
    fi
    if [ -z "$uncompared" ] && [ -n "$compare_hit" ]; then
        echo "COMPARED $c: as when it was last compared here, the Lean it runs and the C++ it compiles the same (build/$c.compare.key)"
    elif [ -z "$uncompared" ]; then
    [ -z "$tstage" ] || relink "$stage/build" "$tstage/build"      # (what was made of C since its comparison's stage was)
    sealed_run "gen/${c}Diff.lean" < "build/$c.script" > "build/$c.model.out"
    # Under the sanitizers (UBSan, ASan), as the claims are run small: where the model says `none` (a
    # signed overflow, a shift too wide, a read past an array) the C++ is undefined, and is seen so
    # here, stopping with the sanitizer's report, rather than printing whatever it happened to do.
    "$CXX" $compareflags -o "build/${c}_diff" "gen/${c}_diff.cpp"
    ASAN_OPTIONS=detect_leaks=0 "build/${c}_diff" < "build/$c.script" > "build/$c.cpp.out" 2> "build/$c.cpp.err" \
        || { tail -n 8 "build/$c.cpp.err"; echo "FAIL: $c: the C++ stopped on the comparison's script, under the sanitizers: undefined, or a memory error"; exit 1; }
    cmp "build/$c.model.out" "build/$c.cpp.out" || { echo "FAIL: $c: the model and the C++ differ"; exit 1; }
    if grep -q "MEMORY ERROR\|should not have\|inv=0" "build/$c.model.out"; then echo "FAIL: $c: the model stopped, or the invariant did not hold: $(grep -m1 'MEMORY ERROR\|should not have\|inv=0' "build/$c.model.out")"; exit 1; fi
    fi
    {   # the product: what was proven, of exactly which text, by what, resting on what
        echo "class $c"; "$LEAN" --version
        (cd "$home" && sha256sum prooc.py cxx.py reader.py treefile.py model.py cxxtypes.py owed.py compare.py subject.py clang_edge.py ProocCore.lean Prooc.lean Network.lean Audit.lean model/Bytes.hpp)
        if [ -f "from/$c" ]; then
            if [ -n "$SUBJECT_COMMIT" ]; then at="$SUBJECT_COMMIT"      # SUBJECT is that commit's files, put there by the caller
            else at="$(git -C "$SUBJECT" rev-parse HEAD 2>/dev/null || echo 'no commit known')$(git -C "$SUBJECT" diff --quiet -- "$rel" 2>/dev/null || echo ', and changed since')"; fi
            echo "read from $rel, as it stands at $at"
            sha256sum "gen/$c.subject.hpp"
            if [ -f "gen/$c.read.hpp" ]; then echo "read with each pre(...) written again at the head of its method's body:"; sha256sum "gen/$c.read.hpp"; fi
        fi
        sha256sum "$source" "gen/${c}Model.lean" "gen/${c}Owed.lean" "proofs/${c}Proof.lean"
        cat "build/$c.audit"
        echo "the kernel, asked again (leanchecker): accepted"
    } > "build/$c.bundle"
    facts=$("$PYTHON" "$home/stage.py" facts "gen/$c.tree") || { echo "FAIL: $c: its tree (gen/$c.tree) is not read"; exit 1; }
    owed=$(echo "$facts" | sed -n 's/^owed //p')
    if echo "$facts" | grep -qx "invariant none"; then inv="; the class says no invariant"; else inv=", the invariant among them"; fi
    [ -z "$cond" ] || echo "on a condition${cond#,}" >> "build/$c.bundle"
    [ -z "$stands" ] || { inv="$inv; read where it stands, its ABI as written: $stands"; echo "read where it stands, its ABI as written: $stands" >> "build/$c.bundle"; }
    if [ -n "$uncompared" ]; then echo "PROVED $c$cond: $owed statements$inv; NOT COMPARED with the C++: $uncompared"; echo "not compared with the C++: $uncompared" >> "build/$c.bundle"
    else echo "PROVED $c: $owed statements; model and C++ agree on $(wc -l < "build/$c.cpp.out") lines$inv"; fi
    "$PYTHON" "$home/review.py" "$c" ${cond:+"${cond#, }"} || echo "REVIEW $c: not made (review.py failed): read the invariant by hand"
    # Its reading (QUEUE item 63): checked, by the kernel, that the tree the model was written from prints
    # as the class's tokens and means by Cxx.lean what the model does; or trusted, and why.
    if [ "$reading" = checked ]; then
        mkdir -p build/Reading
        if [ -z "$lean_hit" ]; then
            sealed_lean "build/Reading/${c}Owed.olean" "gen/Reading/${c}Owed.lean" || { echo "FAIL: $c: what is owed of its reading does not compile (gen/Reading/${c}Owed.lean)"; exit 1; }
            fixed=$(fixed_of "build/Reading/${c}Proof.olean")
            sealed_lean "build/Reading/${c}Proof.olean" "gen/Reading/${c}Proof.lean" \
                || { echo "FAIL: $c: its reading is refused by the kernel (gen/Reading/${c}Proof.lean): the tree the model was written from is not the C++'s words, or does not mean by Cxx.lean what the model does"; exit 1; }
            [ "$fixed" = "$(fixed_of "build/Reading/${c}Proof.olean")" ] || { echo "FAIL: $c: the reading's proof changed what it is checked against"; exit 1; }
            sealed "$audit" "Reading.$c" > "build/Reading.$c.audit" || { cat "build/Reading.$c.audit"; echo "FAIL: $c: the audit refused its reading's proof"; exit 1; }
            sealed "$bin/leanchecker" "Reading.${c}Proof" || { echo "FAIL: $c: Lean's kernel, asked again, does not accept its reading's proof"; exit 1; }
        fi
        { echo "and its reading, checked by the kernel against Cxx.lean (QUEUE item 63)"; (cd "$home" && sha256sum Cxx.lean reading.py)
          sha256sum "gen/Reading/${c}Owed.lean" "gen/Reading/${c}Proof.lean"; cat "build/Reading.$c.audit"; } >> "build/$c.bundle"
        echo "READING $c: reading checked: its tree prints as its tokens and means by Cxx.lean what its model does (family 1)" > "build/$c.reading"
    else
        echo "reading trusted: ${reading#trusted: }" >> "build/$c.bundle"
        echo "READING $c: reading trusted: ${reading#trusted: }" > "build/$c.reading"
    fi
    cat "build/$c.reading"
    # What is claimed of the class as a test that cannot be run (claims/C.claims.cpp; model/forall.h says how
    # it is read): compiled as the C++ it is, made what is owed by claims.py, and proved and audited as above.
    if [ -f "claims/$c.claims.cpp" ]; then
        # Run small (model/forall.h, PROOC_RUN), once claims.py has read it (what it does not know is
        # refused first, not run): the same file as a test that runs, at its loops' edges and a seeded
        # sample, with the byte view checked and under the sanitizers. A claim that is false fails here
        # in a second, before Lean; and what claims.py made of the file is set against a run of it.
        if [ -n "$over" ]; then echo "NOT RUN $c: its claims are of the vocabulary $ovv, which has no code to run"
        elif [ -n "$run_hit" ]; then echo "RAN $c: as when it last ran here, the C++ it compiles the same (build/$c.run.key)"
        else
        "$CXX" $runflags "claims/$c.claims.cpp" -o "build/${c}_run" || { echo "FAIL: $c: claims/$c.claims.cpp does not compile to run"; exit 1; }
        ran=$(ASAN_OPTIONS=detect_leaks=0 "build/${c}_run" 2>&1) || { echo "$ran" | tail -n 8; echo "FAIL: $c: a HOLDS of claims/$c.claims.cpp is not proved: run at small bounds, it is false, a claim held none, or the run committed a memory error"; exit 1; }
        echo "RAN $c, claims/$c.claims.cpp at small bounds: $ran (a test: it proves nothing)"
        fi
        if [ -z "$lean_hit" ]; then
            sealed_lean "build/${c}ClaimsOwed.olean" "gen/${c}ClaimsOwed.lean"
            fixed=$(fixed_of "build/${c}ClaimsProof.olean")
            left=$(grep -c -- '-- LEFT: the automatic proof' "proofs/${c}ClaimsProof.lean" || true)
            [ "$left" = 0 ] || { echo "FAIL: $c: $left statements LEFT by draft.py in proofs/${c}ClaimsProof.lean: prove them there"; exit 1; }
            allowed "proofs/${c}ClaimsProof.lean" "$c"
            sealed_lean "build/${c}ClaimsProof.olean" "proofs/${c}ClaimsProof.lean" || { echo "FAIL: $c: a HOLDS of claims/$c.claims.cpp is not proved (proofs/${c}ClaimsProof.lean)"; exit 1; }
            [ "$fixed" = "$(fixed_of "build/${c}ClaimsProof.olean")" ] || { echo "FAIL: $c: the proof changed what it is checked against"; exit 1; }
            sealed "$audit" "${c}Claims" > "build/${c}Claims.audit" || { cat "build/${c}Claims.audit"; echo "FAIL: $c: the audit refused the proof (proofs/${c}ClaimsProof.lean)"; exit 1; }
            sealed "$bin/leanchecker" "${c}ClaimsProof" || { echo "FAIL: $c: Lean's kernel, asked again, does not accept the proof of its claims"; exit 1; }
        fi
        {   echo "and of the same class: what claims/$c.claims.cpp claims"
            sha256sum "claims/$c.claims.cpp" "gen/${c}ClaimsOwed.lean" "proofs/${c}ClaimsProof.lean"; (cd "$home" && sha256sum claims.py claims_reader.py model/forall.h)
            cat "build/${c}Claims.audit"
        } >> "build/$c.bundle"
        echo "PROVED $c$cond, as claims/$c.claims.cpp says it: $(grep -c -E '(HOLDS|PROVE)\(' "claims/$c.claims.cpp") HOLDS in $(grep -c -E '^(CLAIM|CLAIM_OF_EVERY|PROOF)\(' "claims/$c.claims.cpp") claims, every round of every loop"
    fi
    if [ -n "$laws" ]; then
        if [ -z "$lean_hit" ]; then
            for f in $lawmods; do sealed_lean "build/${c}$f.olean" "gen/${c}$f.lean" || { echo "FAIL: $c: gen/${c}$f.lean does not compile"; exit 1; }; done
            sealed_lean "build/${c}LawsProof.olean" "gen/${c}LawsProof.lean" || { echo "FAIL: $c: its model does not keep its laws (gen/${c}LawsProof.lean)"; exit 1; }
            sealed "$audit" "${c}Laws" > "build/${c}Laws.audit" || { cat "build/${c}Laws.audit"; echo "FAIL: $c: the audit refused its laws' proof"; exit 1; }
            sealed "$bin/leanchecker" "${c}LawsProof" || { echo "FAIL: $c: Lean's kernel, asked again, does not accept its laws' proof"; exit 1; }
        fi
        { echo "and its laws, which a user sees and nothing else of it"; sha256sum "gen/$c.abi" "gen/${c}Laws.lean" "gen/${c}LawsProof.lean"; cat "build/${c}Laws.audit"; } >> "build/$c.bundle"
        echo "LAWS $c$cond: $lawn laws and operations over its ABI (gen/$c.abi), kept by its model"
    fi
    # Each check made has passed: its key, and the stamps of the Lean it made (replay.py), which the key
    # of a later check that imports any of it reads.
    # (And only if the text is still what the key was taken of: a file edited while Lean ran makes none.)
    [ -n "$lean_hit" ] || [ -z "$lkey" ] || [ "$lkey" != "$(lean_key || true)" ] || echo "$lkey" > "build/$c.lean.key"
    [ -z "$ckey" ] || echo "$ckey" > "build/$c.compare.key"
    [ -z "$rkey" ] || echo "$rkey" > "build/$c.run.key"
    echo "ALONE $c: its Lean, audit and kernel ran where only these were: the domain ${sd:-$c} (${members# }), in full${outside:+; the laws alone of$outside}${fitsin:+; what is owed of the fit$fitsin}; and the prover's library"
    unstage
    before="$before $c:${cname:-$c}:${kind:-class}"
done
