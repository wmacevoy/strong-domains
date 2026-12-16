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
# each claims file as well (no Lean).
set -e
home=$(cd "$(dirname "$0")" && pwd)
cd "${DOMAIN:-$home}"
: "${LEAN:=lean}" "${PYTHON:=python3}" "${CXX:=c++}"
bin=$(dirname "$(command -v "$LEAN")")
PATH="$bin:$PATH"; export PATH          # the audit and leanchecker ask `lean` where its library is
capped() { sh "$home/capped.sh" "$@"; }  # each run of Lean, of leanchecker and of the audit under a 2 GB cap of its own
mkdir -p build gen
export LEAN_PATH=build
if [ -z "$READ_ONLY" ]; then
    cp "$home/ProocCore.lean" "$home/Prooc.lean" "$home/Network.lean" "$home/NetworkFacts.lean" "$home/Frames.lean" "$home/Cxx.lean" "$home/Audit.lean" build/      # lean reads only what is under the directory it runs in
    # The prelude (ProocCore, the neutral core, and Prooc, C++'s primitives over it), the network (Network: a model with a Strong::Term imports it), Cxx (the C++'s meaning) and the audit
    # are made once for each text of them and each Lean, and kept
    # (PROVER_CACHE; the prover's own build/cache if not set), so that a run starts with them made:
    # Prooc compiled, and the audit compiled to a program by the same Lean (`lean -c`, `leanc`), not
    # elaborated again and interpreted at each proof. What the audit asks is its text, as before;
    # judge.sh holds the program to the interpreted audit on every class it proves.
    cache=${PROVER_CACHE:-$home/build/cache}/$( (cat "$home/ProocCore.lean" "$home/Prooc.lean" "$home/Network.lean" "$home/NetworkFacts.lean" "$home/Frames.lean" "$home/Cxx.lean" "$home/Audit.lean"; "$LEAN" --version) | sha256sum | cut -c1-16)
    if [ ! -x "$cache/audit" ]; then
        mkdir -p "$(dirname "$cache")"
        made=$(mktemp -d "$cache.part.XXXXXX")
        cp "$home/ProocCore.lean" "$home/Prooc.lean" "$home/Network.lean" "$home/NetworkFacts.lean" "$home/Frames.lean" "$home/Cxx.lean" "$home/Audit.lean" "$made/"
        (cd "$made" && export LEAN_PATH=. && capped "$LEAN" -o ProocCore.olean ProocCore.lean && capped "$LEAN" -o Prooc.olean Prooc.lean && capped "$LEAN" -o Network.olean Network.lean && capped "$LEAN" -o NetworkFacts.olean NetworkFacts.lean && capped "$LEAN" -o Frames.olean Frames.lean && capped "$LEAN" -o Cxx.olean Cxx.lean && capped "$LEAN" -c Audit.c Audit.lean && "$bin/leanc" Audit.c -o audit) \
            || { rm -rf "$made"; echo "FAIL: the prelude, the network or the audit does not compile"; exit 1; }
        mv -T "$made" "$cache" 2>/dev/null || rm -rf "$made"      # another run made it first: the same
    fi
    cp "$cache/ProocCore.olean" build/ProocCore.olean
    cp "$cache/Prooc.olean" build/Prooc.olean
    cp "$cache/Network.olean" build/Network.olean
    cp "$cache/NetworkFacts.olean" build/NetworkFacts.olean     # (proved, not trusted: what a proof of an exchange may use)
    cp "$cache/Frames.olean" build/Frames.olean                 # (the bytes around a cipher: an exchange over Strong::Frames imports it)
    cp "$cache/Cxx.olean" build/Cxx.olean                       # (what the C++ means: a class's reading is checked against it, queue item 63)
    audit=$cache/audit
fi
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
    "$PYTHON" "$home/exchange_claims.py" "claims/$x.claims.cpp" --ends "$ea" "$eb" $files $withcodec $inc -o gen >/dev/null || { echo "FAIL: $x: claims/$x.claims.cpp is not read"; exit 1; }
    key=$( { "$LEAN" --version
             (cd "$home" && cat prove.sh exchange.py exchange_claims.py treefile.py cxx.py cxxtypes.py ProocCore.lean Prooc.lean Network.lean NetworkFacts.lean Audit.lean model/forall.h model/runs.h trusted/term.h Frames.lean trusted/frames.h)
             for f in "gen/${x}Exchange.lean" "gen/${x}ClaimsOwed.lean" "proofs/${x}ClaimsProof.lean" "claims/$x.claims.cpp"; do echo "== $f"; cat "$f" 2>/dev/null; done
             for u in "$ea" "$eb" $codec; do echo "== uses $u"; cat "build/$u.key" 2>/dev/null || echo "(no key)"; done
           } | sha256sum | cut -d' ' -f1 )
    if [ "${PROOF_CACHE:-on}" != off ] && [ -f "build/$x.key" ] && [ "$(cat "build/$x.key")" = "$key" ] \
       && [ -f "build/${x}ClaimsProof.olean" ] && [ -f "build/$x.bundle" ]; then
        echo "PROVED $x: as when it was last proved here, every input the same (the cache: build/$x.key)"
        return 0
    fi
    rm -f "build/$x.key"
    "$CXX" -std=c++20 -O1 -g -DPROOC_RUN -DPROOC_CHECKED ${withcodec:+$( [ "$withcodec" = --frames ] && echo -DPROOC_FRAMED )} -fsanitize=address,undefined -fno-sanitize-recover=all $inc "claims/$x.claims.cpp" -o "build/${x}_run" || { echo "FAIL: $x: claims/$x.claims.cpp does not compile to run"; exit 1; }
    ran=$(ASAN_OPTIONS=detect_leaks=0 "build/${x}_run" 2>&1) || { echo "$ran" | tail -n 8; echo "FAIL: $x: a HOLDS of claims/$x.claims.cpp is not proved: run small, it is false, a claim held none, or the run committed a memory error"; exit 1; }
    echo "RAN $x, claims/$x.claims.cpp small (every run of up to PROOC_STEPS steps the ends' own terms make): $ran (a test: it proves nothing)"
    capped "$LEAN" -o "build/${x}Exchange.olean" "gen/${x}Exchange.lean"
    capped "$LEAN" -o "build/${x}ClaimsOwed.olean" "gen/${x}ClaimsOwed.lean"
    # No proof yet: draft.py writes a first one, as of a class (`sorry` marked LEFT where it did not close).
    [ -f "proofs/${x}ClaimsProof.lean" ] || "$PYTHON" "$home/draft.py" --exchange "$x"
    fixed=$(sha256sum build/ProocCore.olean build/Prooc.olean build/Network.olean build/NetworkFacts.olean "build/${ea}Model.olean" "build/${eb}Model.olean" $codecolean "build/${x}Exchange.olean" "build/${x}ClaimsOwed.olean")
    capped "$LEAN" -o "build/${x}ClaimsProof.olean" "proofs/${x}ClaimsProof.lean" || { echo "FAIL: $x: a HOLDS of claims/$x.claims.cpp is not proved (proofs/${x}ClaimsProof.lean)"; exit 1; }
    [ "$fixed" = "$(sha256sum build/ProocCore.olean build/Prooc.olean build/Network.olean build/NetworkFacts.olean "build/${ea}Model.olean" "build/${eb}Model.olean" $codecolean "build/${x}Exchange.olean" "build/${x}ClaimsOwed.olean")" ] || { echo "FAIL: $x: the proof changed what it is checked against"; exit 1; }
    left=$(grep -c -- '-- LEFT: the automatic proof' "proofs/${x}ClaimsProof.lean" || true)
    [ "$left" = 0 ] || { echo "FAIL: $x: $left statements LEFT by draft.py in proofs/${x}ClaimsProof.lean: prove them there"; exit 1; }
    capped "$audit" "${x}Claims" > "build/${x}Claims.audit" || { cat "build/${x}Claims.audit"; echo "FAIL: $x: the audit refused the proof (proofs/${x}ClaimsProof.lean)"; exit 1; }
    capped "$bin/leanchecker" "${x}ClaimsProof" || { echo "FAIL: $x: Lean's kernel, asked again, does not accept the proof of its claims"; exit 1; }
    {   echo "exchange $x: $ea and $eb, as their classes were proved above"; "$LEAN" --version
        (cd "$home" && sha256sum exchange.py exchange_claims.py treefile.py cxx.py cxxtypes.py ProocCore.lean Prooc.lean Network.lean NetworkFacts.lean Audit.lean model/forall.h model/runs.h trusted/term.h Frames.lean trusted/frames.h)
        sha256sum "claims/$x.claims.cpp" "gen/${x}Exchange.lean" "gen/${x}ClaimsOwed.lean" "proofs/${x}ClaimsProof.lean"
        cat "build/${x}Claims.audit"
        echo "the kernel, asked again (leanchecker): accepted"
    } > "build/$x.bundle"
    echo "PROVED $x, as claims/$x.claims.cpp says it: $(grep -c -E 'HOLDS\(' "claims/$x.claims.cpp") HOLDS in $(grep -c -E '^CLAIM\(' "claims/$x.claims.cpp") claims, in every run the network can make of $ea and $eb"
    echo "$key" > "build/$x.key"
}
files=""       # --file NAME=FILE of each domain read so far in this run (claims.py)
before=""      # each domain proved so far in this run, NAME:CXXNAME:KIND: a proof file of a later one may use it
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
        [ -n "$READ_ONLY" ] || prove_exchange "$c" $ends
        continue
    fi
    kind=""; cname=""; used=""     # used: the compiled files of each class it uses, which its proof may import
    lawsused=""; lawflags=""        # of those, each that has laws (a line "laws" in its from/ file): seen through them alone
    if [ -f "from/$c" ]; then
        : "${SUBJECT:?prove.sh: from/$c names a file of another program: set SUBJECT to its directory}"
        read -r rel kind cname < "from/$c"  # the file; "function" if C is one, not a class; or "class NAME"; or "function NAME", its C++ name (Stats::imp::max)
        [ "$kind" = class ] || { [ "$kind" = function ] && [ -n "$cname" ]; } || cname="$c"
        source="$SUBJECT/$rel"
        uses=""                             # further lines, "uses U": a class its methods take as a parameter, or it has as a part
        for u in $(sed -n 's/^uses //p' "from/$c"); do
            [ -n "$READ_ONLY" ] || [ -f "build/${u}Proof.olean" ] || { echo "FAIL: $c: it uses $u, which is not proved yet: name $u before it"; exit 1; }
            read -r urel ukind ucname < "from/$u"
            uses="$uses --uses $SUBJECT/$urel:$u"
            [ "$ukind" != function ] || uses="$uses --uses-option $u:function:${ucname:-$u}"     # a function of the set it calls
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
        lawflags=$(for u in $lawsused; do printf ' --laws %s' "$u"; done; ! grep -q '^laws$' "from/$c" || printf ' --laws-self')
        with_stands "$PYTHON" "$home/prooc.py" "$source" "--${kind:-class}" "$cname" --as "$c" $uses $needs $decl $lawflags --invariant-may-be-absent -o gen >/dev/null
    else
        source="model/$c.hpp"
        decl=$(declares "declares/$c")
        stands=$( [ -f "declares/$c" ] && sed -n 's/^stands //p' "declares/$c" || true)
        with_stands "$PYTHON" "$home/prooc.py" "$source" $decl -o gen >/dev/null
    fi
    files="$files --file $c=$source"     # where each domain was read from: a claims file binds its name to the one definition there (claims.py)
    # (the text the class was read from, as the tree's declarations are offsets in it)
    readfrom=$source; [ ! -f "from/$c" ] || readfrom="gen/$c.subject.hpp"; [ ! -f "gen/$c.read.hpp" ] || readfrom="gen/$c.read.hpp"
    reading=$(reading_of "$c" "$readfrom" "$(echo "${cname:-$c}" | sed 's/.*:://')")
    if [ -n "$READ_ONLY" ]; then
        # READ_ONLY=claims: its claims file read too (claims.py, no Lean), for the narrow check (tools/check.sh --narrow)
        if [ "$READ_ONLY" = claims ] && [ -f "claims/$c.claims.cpp" ]; then
            withs=""; for w in $before; do withs="$withs --with $w"; done
            [ "$kind" != function ] || withs="$withs --with $c:${cname:-$c}:function"
            cflags=$(claims_flags "$c")      # (read as where it is proved: a missing include stubbed, its laws named)
            "$PYTHON" "$home/claims.py" "claims/$c.claims.cpp" --class "$c" --named "${cname:-$c}" $withs $files $cflags -Imodel -I"$home/model" ${SUBJECT:+-I"$SUBJECT"} -o gen >/dev/null || { echo "FAIL: $c: claims/$c.claims.cpp is not read"; exit 1; }
        fi
        echo "READ $c"; before="$before $c:${cname:-$c}:${kind:-class}"; continue
    fi
    # The cache (the owner, 2026-11-29: "development that checks n domains for the n+1 domain is
    # O(n^2) and it shows"): a class whose every input is as it was when it was last proved here is
    # not proved again. Its key is what the proof rests on: the Lean that checks it, the prover's own
    # files, what was generated of the class from its text just now (its model, what it owes, the
    # comparison, the text read), its proof, claims file, script and from/declares lines, and the
    # key of each class it uses (or, with a proof file, of every class before it). Anything else
    # changed is another key, and the class is proved as ever. Lean's kernel judged it, that time.
    # PROOF_CACHE=off proves every class again (a release does).
    deps=$( [ -f "from/$c" ] && sed -n 's/^uses //p' "from/$c" || true)
    [ ! -f "claims/$c.claims.cpp" ] || deps="$deps $(for b in $before; do echo "${b%%:*}"; done)"
    key=$( { "$LEAN" --version
             (cd "$home" && cat prove.sh prooc.py cxx.py reader.py treefile.py model.py cxxtypes.py owed.py compare.py subject.py clang_edge.py claims.py claims_reader.py laws.py Cxx.lean reading.py cxxtree.py ProocCore.lean Prooc.lean Network.lean Audit.lean model/Bytes.hpp model/forall.h)
             # (the text of a class it sees by its laws is left out of its subject: that class's own proof
             # and comparison stand for it, and its contract is below; subject.py marks where it is)
             laws_seen=""; for u in $deps; do [ ! -f "from/$u" ] || ! grep -q '^laws$' "from/$u" || laws_seen="$laws_seen $u"; done
             for f in "gen/$c.subject.hpp" "gen/$c.read.hpp"; do
                 [ ! -f "$f" ] || { echo "== $f, but what it sees by laws"; without_text_of "$f" $laws_seen; }
             done
             for f in "gen/${c}Model.lean" "gen/${c}Owed.lean" "gen/Reading/${c}Owed.lean" "gen/Reading/${c}Proof.lean" "gen/${c}Diff.lean" "gen/${c}_diff.cpp" "gen/$c.script" \
                      "proofs/${c}Proof.lean" "proofs/${c}ClaimsProof.lean" "claims/$c.claims.cpp" "scripts/$c.py" "from/$c" "declares/$c"; do
                 [ ! -f "$f" ] || { echo "== $f"; cat "$f"; }
             done
             for u in $deps; do
                 if [ -f "from/$u" ] && grep -q '^laws$' "from/$u" && [ -f "gen/${u}Laws.lean" ]; then
                     echo "== uses $u, by its laws"; cat "gen/$u.abi" "gen/${u}Laws.lean"      # queue item 49: never its code
                 else echo "== uses $u"; cat "build/$u.key" 2>/dev/null || echo "(no key)"; fi
             done
           } | sha256sum | cut -d' ' -f1 )
    if [ "${PROOF_CACHE:-on}" != off ] && [ -f "build/$c.key" ] && [ "$(cat "build/$c.key")" = "$key" ] \
       && [ -f "build/${c}Proof.olean" ] && [ -f "build/$c.bundle" ]; then
        echo "PROVED $c: as when it was last proved here, every input the same (the cache: build/$c.key)"
        [ ! -f "build/$c.reading" ] || cat "build/$c.reading"
        before="$before $c:${cname:-$c}:${kind:-class}"
        continue
    fi
    rm -f "build/$c.key"   # (until proved again: a failure now leaves no key that could match)
    capped "$LEAN" -o "build/${c}Model.olean" "gen/${c}Model.lean"
    capped "$LEAN" -o "build/${c}Owed.olean" "gen/${c}Owed.lean"
    # What is owed is now fixed. The proof is compiled after it, and may not change it: Lean runs
    # what a proof file says while it checks it, so the compiled files are compared before and after.
    # No proof yet: draft.py writes a first one, each statement tried by one automatic proof, and
    # `sorry` marked LEFT where it did not close (a person or an agent proves those).
    [ -f "proofs/${c}Proof.lean" ] || "$PYTHON" "$home/draft.py" "$c"
    fixed=$(sha256sum build/ProocCore.olean build/Prooc.olean build/Network.olean "build/${c}Model.olean" "build/${c}Owed.olean" $used)
    capped "$LEAN" -o "build/${c}Proof.olean" "proofs/${c}Proof.lean" || { echo "FAIL: $c: a proof does not hold (proofs/${c}Proof.lean)"; exit 1; }
    [ "$fixed" = "$(sha256sum build/ProocCore.olean build/Prooc.olean build/Network.olean "build/${c}Model.olean" "build/${c}Owed.olean" $used)" ] || { echo "FAIL: $c: the proof changed what it is checked against"; exit 1; }
    left=$(grep -c -- '-- LEFT: the automatic proof' "proofs/${c}Proof.lean" || true)
    [ "$left" = 0 ] || { echo "FAIL: $c: $left statements LEFT by draft.py in proofs/${c}Proof.lean: prove them there"; exit 1; }
    capped "$audit" "$c" > "build/$c.audit" || { cat "build/$c.audit"; echo "FAIL: $c: the audit refused the proof (proofs/${c}Proof.lean)"; exit 1; }
    capped "$bin/leanchecker" "${c}Proof" || { echo "FAIL: $c: Lean's kernel, asked again, does not accept the proof"; exit 1; }
    # "compared no REASON": a class that cannot be made here as the C++ makes it (its constructor is
    # not read): the model is not set beside the C++, and what is proved says so, and why.
    uncompared=$( [ -f "from/$c" ] && sed -n 's/^compared no //p' "from/$c" || true)
    if [ -z "$uncompared" ]; then
    cp "gen/$c.script" "build/$c.script"       # seeded calls; and a class's own, if it has them
    if [ -f "scripts/$c.py" ]; then "$PYTHON" "scripts/$c.py" >> "build/$c.script"; fi
    capped "$LEAN" --run "gen/${c}Diff.lean" < "build/$c.script" > "build/$c.model.out"
    # Under the sanitizers (UBSan, ASan), as the claims are run small: where the model says `none` (a
    # signed overflow, a shift too wide, a read past an array) the C++ is undefined, and is seen so
    # here, stopping with the sanitizer's report, rather than printing whatever it happened to do.
    "$CXX" -std=c++20 -O1 -g -Wall -Wextra -Werror -DPROOC_CHECKED -fsanitize=address,undefined -fno-sanitize-recover=all -Imodel -Igen -I"$home/model" -o "build/${c}_diff" "gen/${c}_diff.cpp"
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
    [ -z "$stands" ] || { inv="$inv; read where it stands, its ABI as written: $stands"; echo "read where it stands, its ABI as written: $stands" >> "build/$c.bundle"; }
    if [ -n "$uncompared" ]; then echo "PROVED $c: $owed statements$inv; NOT COMPARED with the C++: $uncompared"; echo "not compared with the C++: $uncompared" >> "build/$c.bundle"
    else echo "PROVED $c: $owed statements; model and C++ agree on $(wc -l < "build/$c.cpp.out") lines$inv"; fi
    "$PYTHON" "$home/review.py" "$c" || echo "REVIEW $c: not made (review.py failed): read the invariant by hand"
    # Its reading (QUEUE item 63): checked, by the kernel, that the tree the model was written from prints
    # as the class's tokens and means by Cxx.lean what the model does; or trusted, and why.
    if [ "$reading" = checked ]; then
        mkdir -p build/Reading
        capped "$LEAN" -o "build/Reading/${c}Owed.olean" "gen/Reading/${c}Owed.lean" || { echo "FAIL: $c: what is owed of its reading does not compile (gen/Reading/${c}Owed.lean)"; exit 1; }
        fixed=$(sha256sum build/Cxx.olean "build/${c}Model.olean" "build/Reading/${c}Owed.olean")
        capped "$LEAN" -o "build/Reading/${c}Proof.olean" "gen/Reading/${c}Proof.lean" \
            || { echo "FAIL: $c: its reading is refused by the kernel (gen/Reading/${c}Proof.lean): the tree the model was written from is not the C++'s words, or does not mean by Cxx.lean what the model does"; exit 1; }
        [ "$fixed" = "$(sha256sum build/Cxx.olean "build/${c}Model.olean" "build/Reading/${c}Owed.olean")" ] || { echo "FAIL: $c: the reading's proof changed what it is checked against"; exit 1; }
        capped "$audit" "Reading.$c" > "build/Reading.$c.audit" || { cat "build/Reading.$c.audit"; echo "FAIL: $c: the audit refused its reading's proof"; exit 1; }
        capped "$bin/leanchecker" "Reading.${c}Proof" || { echo "FAIL: $c: Lean's kernel, asked again, does not accept its reading's proof"; exit 1; }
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
        # The claims see the class through its header, read as the generator reads it: C++26's
        # pre( condition ) and post( condition ) as nothing (subject.py, PRE_FLAGS: the generator finds
        # each by its words), and a file it includes that is not there as empty, since the generator
        # reads the class's own text alone. (Spelled `condition`, as the headers that define it
        # themselves do, so that theirs is the same macro and not a second.)
        cflags=$(claims_flags "$c")
        "$CXX" -std=c++17 -fsyntax-only -Wall -Wextra -Werror $cflags -Imodel -I"$home/model" ${SUBJECT:+-I"$SUBJECT"} "claims/$c.claims.cpp" || { echo "FAIL: $c: claims/$c.claims.cpp does not compile"; exit 1; }
        withs=""; for w in $before; do withs="$withs --with $w"; done
        [ "$kind" != function ] || withs="$withs --with $c:${cname:-$c}:function"    # a function's own file calls it
        "$PYTHON" "$home/claims.py" "claims/$c.claims.cpp" --class "$c" --named "${cname:-$c}" $withs $files $cflags -Imodel -I"$home/model" ${SUBJECT:+-I"$SUBJECT"} -o gen >/dev/null || { echo "FAIL: $c: claims/$c.claims.cpp is not read"; exit 1; }
        # the models of the domains beside it that the file uses, which the proof may not change either
        beside=$(sed 's|.*|build/&.olean|' "gen/${c}Claims.uses")
        # Run small (model/forall.h, PROOC_RUN), once claims.py has read it (what it does not know is
        # refused first, not run): the same file as a test that runs, at its loops' edges and a seeded
        # sample, with the byte view checked and under the sanitizers. A claim that is false fails here
        # in a second, before Lean; and what claims.py made of the file is set against a run of it.
        "$CXX" -std=c++17 -O1 -g -DPROOC_RUN -DPROOC_CHECKED -fsanitize=address,undefined -fno-sanitize-recover=all $cflags -Imodel -I"$home/model" ${SUBJECT:+-I"$SUBJECT"} "claims/$c.claims.cpp" -o "build/${c}_run" || { echo "FAIL: $c: claims/$c.claims.cpp does not compile to run"; exit 1; }
        ran=$(ASAN_OPTIONS=detect_leaks=0 "build/${c}_run" 2>&1) || { echo "$ran" | tail -n 8; echo "FAIL: $c: a HOLDS of claims/$c.claims.cpp is not proved: run at small bounds, it is false, a claim held none, or the run committed a memory error"; exit 1; }
        echo "RAN $c, claims/$c.claims.cpp at small bounds: $ran (a test: it proves nothing)"
        capped "$LEAN" -o "build/${c}ClaimsOwed.olean" "gen/${c}ClaimsOwed.lean"
        fixed=$(sha256sum build/ProocCore.olean build/Prooc.olean build/Network.olean "build/${c}Model.olean" $beside "build/${c}ClaimsOwed.olean")
        capped "$LEAN" -o "build/${c}ClaimsProof.olean" "proofs/${c}ClaimsProof.lean" || { echo "FAIL: $c: a HOLDS of claims/$c.claims.cpp is not proved (proofs/${c}ClaimsProof.lean)"; exit 1; }
        [ "$fixed" = "$(sha256sum build/ProocCore.olean build/Prooc.olean build/Network.olean "build/${c}Model.olean" $beside "build/${c}ClaimsOwed.olean")" ] || { echo "FAIL: $c: the proof changed what it is checked against"; exit 1; }
        capped "$audit" "${c}Claims" > "build/${c}Claims.audit" || { cat "build/${c}Claims.audit"; echo "FAIL: $c: the audit refused the proof (proofs/${c}ClaimsProof.lean)"; exit 1; }
        capped "$bin/leanchecker" "${c}ClaimsProof" || { echo "FAIL: $c: Lean's kernel, asked again, does not accept the proof of its claims"; exit 1; }
        {   echo "and of the same class: what claims/$c.claims.cpp claims"
            sha256sum "claims/$c.claims.cpp" "gen/${c}ClaimsOwed.lean" "proofs/${c}ClaimsProof.lean"; (cd "$home" && sha256sum claims.py claims_reader.py model/forall.h)
            cat "build/${c}Claims.audit"
        } >> "build/$c.bundle"
        echo "PROVED $c, as claims/$c.claims.cpp says it: $(grep -c -E '(HOLDS|PROVE)\(' "claims/$c.claims.cpp") HOLDS in $(grep -c -E '^(CLAIM|PROOF)\(' "claims/$c.claims.cpp") claims, every round of every loop"
    fi
    if [ -f "from/$c" ] && grep -q '^laws$' "from/$c"; then
        # its laws (laws.py): what a user sees of it. The model is shown to keep them, from its own proofs
        claimed=""; [ ! -f "claims/$c.claims.cpp" ] || claimed="--claims claims/$c.claims.cpp"     # (whether it has claims: the source says)
        lawn=$("$PYTHON" "$home/laws.py" --domain "$c" $claimed -o gen) || { echo "FAIL: $c: its laws are not written"; exit 1; }
        lawn=$(echo "$lawn" | sed -n 's/^laws: .*: \([0-9]*\) laws and operations$/\1/p')
        for f in Laws Instance LawsOwed; do capped "$LEAN" -o "build/${c}$f.olean" "gen/${c}$f.lean" || { echo "FAIL: $c: gen/${c}$f.lean does not compile"; exit 1; }; done
        capped "$LEAN" -o "build/${c}LawsProof.olean" "gen/${c}LawsProof.lean" || { echo "FAIL: $c: its model does not keep its laws (gen/${c}LawsProof.lean)"; exit 1; }
        capped "$audit" "${c}Laws" > "build/${c}Laws.audit" || { cat "build/${c}Laws.audit"; echo "FAIL: $c: the audit refused its laws' proof"; exit 1; }
        capped "$bin/leanchecker" "${c}LawsProof" || { echo "FAIL: $c: Lean's kernel, asked again, does not accept its laws' proof"; exit 1; }
        { echo "and its laws, which a user sees and nothing else of it"; sha256sum "gen/$c.abi" "gen/${c}Laws.lean" "gen/${c}LawsProof.lean"; cat "build/${c}Laws.audit"; } >> "build/$c.bundle"
        echo "LAWS $c: $lawn laws and operations over its ABI (gen/$c.abi), kept by its model"
    fi
    echo "$key" > "build/$c.key"
    before="$before $c:${cname:-$c}:${kind:-class}"
done
