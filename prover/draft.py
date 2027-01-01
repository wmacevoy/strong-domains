#!/usr/bin/env python3
"""draft.py C [-o FILE]: a first proof file for a class, written by trying one automatic proof of
each statement it owes, and leaving `sorry` where that does not close it.

Run where prove.sh runs (the domain's directory), after prove.sh has compiled what is owed
(build/COwed.olean). It writes FILE (proofs/CProof.lean if it is not given, and only if there is
none there yet), then says which statements are left. A statement left is `sorry`, which the audit
refuses: so a draft is never taken for a proof, and what is left is for a person or an agent.

For each statement left it writes a folder, build/left/C/NAME/: the draft, a check that compiles
it and says what NAME's proof rests on, and a brief: what an agent needs to prove NAME and nothing
else, so that one agent may be given each, all at once. `draft.py --gather C` then puts each proof
an agent wrote back into proofs/CProof.lean, if its check passes, and says which are still left.

`draft.py --exchange A_B` does the same for an exchange of two ends: what claims/A_B.claims.cpp owes
(build/A_BClaimsOwed.olean) drafted into proofs/A_BClaimsProof.lean, the briefs in
build/left/A_BClaims/, and `--gather A_BClaims` to put back what agents proved.

Nothing here is trusted, as nothing in a proof file is: what the automatic proof finds is checked
by Lean's kernel and audited as any proof is. It is only a way to spend less attention on the
statements whose proof is to unfold the method, split on each `if`, and do the arithmetic.
"""
import argparse
import os
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import time

# The primitives a model is written with, and the facts of BitVec the arithmetic needs: unfolded
# or used by the automatic proof, beside the class's own definitions.
PRIMITIVES = ["Prooc.get", "Prooc.set", "Prooc.shl", "Prooc.shr", "Prooc.div", "Prooc.mod",
              "Prooc.sadd", "Prooc.ssub", "Prooc.copyIn", "Prooc.copyOwn", "Prooc.bytesOf", "Prooc.fill", "Prooc.Bytes.read", "Prooc.Bytes.sub", "Prooc.Bytes.write", "Prooc.Bytes.put", "Prooc.Bytes.swap", "Prooc.Bytes.ofArray", "Prooc.span", "Prooc.outside", "Prooc.pick", "Prooc.dropFrom",
              "Prooc.Bytes.size_toNat", "Prooc.Bytes.size_eq", "BitVec.lt_def", "BitVec.le_def"]
# What the bytes a copy leaves are: unfolded only where a statement is of more than memory (a _safe
# statement is of the bounds alone, and an array of 2048 bytes written out is too much for the kernel).
# A _never_ statement, that the process does not end or a method throw, is tried as one of memory:
# what ends a method is most often a length, not a byte.
CONTENTS = ["Prooc.copied", "Prooc.filled", "Prooc.copiedOwn"]
# Of a class that counts (std::count): its counts are numbers of what they are compared with
# (Prooc.counted_mod, with BitVec.toNat_eq), and what is known of a count is for grind to use.
COUNTING = ["BitVec.toNat_eq", "Prooc.counted_mod", "Prooc.count_some",
            "Prooc.counted_replicate", "Prooc.counted_filled", "Prooc.counted_set_in", "Prooc.counted_set_out"]
COUNTED = ["Prooc.counted_le", "Prooc.counted_le_size", "→ Prooc.counted_le_of_zero", "Prooc.counted_replicate",
           "Prooc.counted_set_in", "Prooc.counted_set_out"]
TACTIC = "intros; simp_all [%s] <;> (try split) <;> (try split at *) <;> grind"


def tactic(unfold, intros=True):
    """The automatic proof, unfolding what is given; and, of a class that counts, given what is
    known of counts."""
    t = TACTIC % ", ".join(unfold)
    if COUNTING[1] in unfold:
        t += " [%s]" % ", ".join(COUNTED)
    return t if intros else t.replace("intros; ", "")


# The second automatic proof, tried on what the first leaves: of a reader that tests a size and then
# reads below it. The first unfolds each read into an array's lookup, which it cannot tie to the
# test; this splits on each test in turn and, below it, rewrites each read as the byte
# (Prooc.Bytes.read_of_lt, its bound by omega from the test; a read is never unfolded), three rounds
# deep, then the first's end: simp_all, and grind told that size() is the number of bytes.
ROUND = "(try simp (disch := omega) [%s, Prooc.Bytes.read_of_lt] at *) <;> (try split) <;> (try split at *)"
SIZED = "intros; %s <;> %s <;> %s <;> (try simp_all [%%s]) <;> grind [Prooc.Bytes.size_toNat]" % ((ROUND,) * 3)


def sized(unfold):
    """The second automatic proof, unfolding what is given but a read: that is rewritten only below
    a test, as the byte."""
    return SIZED % ((", ".join(u for u in unfold if u != "Prooc.Bytes.read"),) * 4)


def unfolding(name, unfold):
    """What a statement's automatic proof unfolds: the bytes too, unless it is of memory alone."""
    return unfold if name.endswith("_safe") or "_never_" in name else unfold + CONTENTS
LEFT = "  sorry  -- LEFT: the automatic proof did not close it (draft.py); a person or an agent proves it"


def statements(c):
    """(name, statement) of each field of C.Owed, as gen/COwed.lean says them."""
    text = open("gen/%sOwed.lean" % c).read()
    head = re.search(r"^structure %s\.Owed(\.Given [^\n]*)? : Prop where$" % re.escape(c), text, re.M)
    body = text[head.start():]
    return re.findall(r"^  (\w+) : (.+)$", body, re.M)


def laws_used(c):
    """The domains C sees through their laws alone (laws.py): what is owed is of every state of each
    that keeps its laws, so each statement is proved of any such, with its laws known."""
    text = open("gen/%sOwed.lean" % c).read()
    head = re.search(r"^structure %s\.Owed\.Given ([^\n]*) : Prop where$" % re.escape(c), text, re.M)
    return re.findall(r"\((\w+)_S : [^)]+\)", head.group(1)) if head else []


def laws_kind(c, u):
    """What U_S is, as what C owes says: `Type`, or of a class template `Type → Type`."""
    text = open("gen/%sOwed.lean" % c).read()
    return re.search(r"\(%s_S : ([^)]+)\)" % re.escape(u), text).group(1)


def laws_over(c, u):
    """What U's ABI and laws are applied to, as what C owes says: its state, and a state of each domain
    U's ABI is lent values of (`U_S D_S`; cxxtypes.over_states)."""
    text = open("gen/%sOwed.lean" % c).read()
    return re.search(r"\[%s\.ABI ([^\]]+)\]" % re.escape(u), text).group(1)


def definitions(c, seen=None):
    """Every definition of the model of C, and of the models it imports (the classes it uses), by
    its full name: what a proof unfolds."""
    seen = set() if seen is None else seen
    if c in seen or not os.path.exists("gen/%sModel.lean" % c):
        return []
    seen.add(c)
    text = open("gen/%sModel.lean" % c).read()
    # each by the namespace it stands in: the class's own, or (a closed set's, since 2026-12-14) a
    # subclass's; one written with its whole name at the top, by that name
    out, space = [], None
    for line in text.split("\n"):
        m = re.match(r"^(namespace|end|def) (\S+)", line)
        if m and m.group(1) == "namespace":
            space = m.group(2)
        elif m and m.group(1) == "end":
            space = None
        elif m:
            out.append("%s.%s" % (space, m.group(2)) if space else m.group(2))
    for u in re.findall(r"^import (\S+)Model$", text, re.M):
        out += definitions(u, seen)
    return out


def binders(text):
    """(name, type) of each `(name : type)` in a definition's head."""
    out, depth, cur = [], 0, ""
    for ch in text:
        if ch == "(":
            depth += 1
            if depth == 1:
                cur = ""
                continue
        elif ch == ")":
            depth -= 1
            if depth == 0:
                n, _, t = cur.partition(" : ")
                out.append((n.strip(), t.strip()))
                continue
        if depth >= 1:
            cur += ch
    return out


def counting_loops(c):
    """The loops of the model of C that count: a round's first test is `i < b`, the variable is
    only made one more, at the end of the round, b does not change in the loop, and no round
    returns. Of each: the names its lemma is written with. What a loop rests on is then derived:
    the measure b less i, and the class's invariant if the loop changes the object."""
    if not os.path.exists("gen/%sModel.lean" % c):
        return []       # (what is claimed of a set, CClaims: it has no model of its own)
    text = open("gen/%sModel.lean" % c).read()
    found = []
    for m in re.finditer(r"^def (\S+)\.round(\d+) \(fuel : Nat\)(.*?) : Option \(Prooc\.Step \((.*?)\) \(.*\)\) := do\n(.*?)\n\n",
                         text, re.M | re.S):
        method, k, head, state, body = m.group(1), m.group(2), m.group(3), m.group(4), m.group(5)
        lines = body.split("\n")
        tests = [x for x in lines if x.startswith("  if ¬")]
        if not tests:
            continue
        t = re.match(r"  if ¬ \((\S+) < (.+)\) then$", tests[0])
        done = re.search(r"return \.done \((.*)\)$", body, re.M)
        if not t or not done or ".ret" in body:
            continue
        var, bound = t.group(1), t.group(2)
        carried = [x.strip() for x in done.group(1).split(",")]
        width = re.search(r"\(%s : BitVec (\d+)\)" % re.escape(var), head)
        steps = [x for x in lines if re.match(r"\s*%s := " % re.escape(var), x)]
        if (var not in carried or not width or steps != ["  %s := (%s + 1#%s)" % (var, var, width.group(1))]
                or any(re.search(r"\b%s\b" % re.escape(n), bound) for n in carried) or "me." in bound and "me" in carried):
            continue
        bs = binders(head)
        whole = re.search(r"^def %s (.*?) := do\n(.*?)\n\n" % re.escape(method), text, re.M | re.S)
        init = dict(re.findall(r"^  let mut (\S+) : [^:]+ := (.+)$", whole.group(2), re.M)) if whole else {}
        def proj(i, n=len(carried)):
            return "s" + ".2" * i + (".1" if i < n - 1 else "") if n > 1 else "s"
        at = {name: proj(i) for i, name in enumerate(carried)}
        args = " ".join(at.get(n, n) for n, _ in bs)
        fixed = [(n, t) for n, t in bs if n not in at]
        me = at.get("me", "me")
        start = "(%s)" % ", ".join(init.get(n, n) for n in carried)
        found.append(dict(method=method, k=k, var=var, bound=bound, state=state, carried=carried, start=start,
                          args=args, fixed=fixed, me=me, at=at,
                          views=[at.get(n, n) for n, t in bs if t == "Prooc.Bytes"]))     # (a window lent for writing: carried)
    return found


def loop_lemma(c, L, unfold):
    """The lemma that a counting loop is done, and its proof: from Prooc.done_within, with what is
    derived from the loop's header, and one round proved by the automatic proof."""
    fx = "".join(" (%s : %s)" % (n, t) for n, t in L["fixed"])
    name = "%s_loop%s_done" % (L["method"].replace(".", "_"), L["k"])
    inv = "%s.Inv %s" % (c, L["me"])
    measure = "(%s).toNat - (%s).toNat" % (L["bound"], L["at"][L["var"]])
    loop = "(fun left (s : %s) => %s.%s.loop%s fuel left %s)" % (L["state"], c, L["method"], L["k"], L["args"])
    facts = "".join("    have := Prooc.Bytes.size_toNat %s; have := (%s).small\n" % (v, v) for v in L["views"])
    return name, "\n".join([
        "/-- The loop of `%s` counts: it is done within its bound less its variable, and one more, of" % L["method"],
        "rounds (derived by draft.py from its header, by `Prooc.done_within`). -/",
        "theorem %s (fuel : Nat)%s : ∀ (left : Nat) (s : %s), %s → %s < left →" % (name, fx, L["state"], inv, measure),
        "    Prooc.DoneWith (%s left s) (fun s => %s) := by" % (loop, inv),
        "  apply Prooc.done_within (fun (s : %s) => %s.%s.round%s fuel %s)" % (L["state"], c, L["method"], L["k"], L["args"]),
        "  · intro left s; simp only [%s.%s.loop%s]; cases %s.%s.round%s fuel %s with" % (c, L["method"], L["k"], c, L["method"], L["k"], L["args"]),
        "    | none => rfl",
        "    | some r => cases r <;> rfl",
        "  · intro s hp",
        facts + "    by_cases h : %s < %s" % (L["at"][L["var"]], L["bound"]),
        "    · left; " + tactic(unfold + CONTENTS, intros=False),
        "    · right; " + tactic(unfold + CONTENTS, intros=False), ""])


def write(c, owed, unfold, left, path, second=frozenset(), loops=True):
    # Of what is claimed (CClaims): what is proved of each domain it is of may be used, as a lemma
    # (`U.Proof.m_ends`, a post), so that what a domain's proof shows is not shown again here.
    proved = [] if os.path.exists("gen/%sModel.lean" % c) else [
        u for u in re.findall(r"^import (\S+)Model$", open("gen/%sOwed.lean" % c).read(), re.M) if os.path.exists("build/%sProof.olean" % u)]
    L = ["import %sOwed" % c] + ["import %sProof" % u for u in proved] + ["",
         "/-! The proofs about %s: a DRAFT by draft.py. Nothing here is trusted, and nothing here says" % c,
         "what is owed: that is `%s.Owed`, generated from the class. Each statement was tried by the" % c,
         "automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/", "",
         "set_option maxHeartbeats 400000", "",
         "namespace %s" % c, "namespace Proof", ""]
    us = laws_used(c)
    if us:      # of every state of each domain it uses that keeps that domain's laws, and those known
        L += ["section"] + ["variable {%s_S : %s} [%s.ABI %s] [laws_%s : %s.Laws %s]" % (u, laws_kind(c, u), u, laws_over(c, u), u, u, laws_over(c, u)) for u in us] + \
             ["include %s" % " ".join("laws_%s" % u for u in us), ""]
    lemmas = {}
    for lp in counting_loops(c) if loops else []:
        name, text = loop_lemma(c, lp, unfold)
        lemmas[lp["method"]] = (name, lp)
        L.append(text)
    for name, st in owed:
        L.append("theorem %s : %s := by" % (name, st))
        m = name[:-len("_ends")] if name.endswith("_ends") else None
        if name in left:
            L.append(LEFT)
        elif m in lemmas:          # a method with a counting loop: enough rounds, and the loop's lemma
            lemma, lp = lemmas[m]
            enough = "(%s).toNat + 1" % lp["bound"]
            names = [n for n, _ in binders(st.split(",")[0])]
            L += ["  intro %s hi" % " ".join(names),
                  "  refine ⟨%s, ?_⟩" % enough,
                  "  obtain ⟨s, hs, hq⟩ := %s (%s)%s (%s) %s hi (by omega)"
                  % (lemma, enough, "".join(" " + n for n, _ in lp["fixed"]), enough, lp["start"]),
                  "  simp only at hs",
                  "  " + tactic(unfolding(name, unfold), intros=False)]
        elif name in second:
            L.append("  " + sized(unfolding(name, unfold)))
        else:
            L.append("  " + tactic(unfolding(name, unfold)))
        L.append("")
    if us:
        L += ["end", "", "/-- Everything owed, of every implementation of what it uses that keeps its laws. -/",
              "theorem owed : %s.Owed :=" % c, "  fun %s _ _ => { %s }" % (" _ _ ".join("%s_S" % u for u in us),
                                       ", ".join("%s := %s %s" % (n, n, " ".join("(%s_S := %s_S)" % (u, u) for u in us)) for n, _ in owed)),
              "", "end Proof", "end %s" % c, ""]
    else:
        L += ["/-- Everything owed. -/", "theorem owed : %s.Owed :=" % c,
              "  { %s }" % ", ".join(n for n, _ in owed), "", "end Proof", "end %s" % c, ""]
    open(path, "w").write("\n".join(L))


SECONDS = int(os.environ.get("DRAFT_SECONDS", "30"))


def alone(lean, c, owed, unfold, path, workers=4, tried=None, second=frozenset(), loops=True, writer=None):
    """The statements the automatic proof does not close, each tried in its own run of Lean, with
    every other statement left as sorry, and given SECONDS of wall clock: one statement whose search
    does not end (maxHeartbeats does not bound all of it) is then LEFT, and does not stall the rest."""
    from concurrent.futures import ThreadPoolExecutor
    names = [n for n, _ in owed]
    def one(name):
        p = "%s.%s.try.lean" % (path[:-len(".lean")], name)
        if writer:
            writer(set(names) - {name}, p)
        else:
            write(c, owed, unfold, set(names) - {name}, p, second, loops)
        try:
            bad, r = failing(lean, p, owed, timeout=SECONDS)
            if killed(r):       # (as past SECONDS: LEFT is no verdict of the statement, and the others are still tried)
                print("draft: %s: its try was killed (exit %d; 137 is the kernel's at the 2 GB cap): LEFT, with no verdict of the automatic proof" % (name, r.returncode))
            return name if name in bad or r.returncode not in (0, 1) else None
        except subprocess.TimeoutExpired:
            return name
        finally:
            os.remove(p)
    with ThreadPoolExecutor(int(os.environ.get("DRAFT_WORKERS", workers))) as pool:
        return {n for n in pool.map(one, names if tried is None else [n for n in names if n in tried]) if n}


LEAN_SH = os.path.join(os.path.dirname(os.path.abspath(__file__)), "lean.sh")     # every run of Lean on a file: the allow-list, then sealed


# Each run of Lean is a process group of its own, ended whole when it passes its time or this program
# is stopped (QUEUE 117). Why: Lean is the first process of a namespace of its own (capped.sh), the
# child of the process started here, and the end of that one (all a timeout did) left Lean running,
# for minutes after this program and its caller had ended (seen 2026-12-19: ten, 750 MB each).
GROUPS = set()      # the groups running now, each by its first process
STOPPED = []        # the signal that stopped this program, once one has


class Stopped(Exception):
    pass


def end_group(pgid):
    """TERM, then KILL, to every process of the group: the first of a namespace takes only KILL from outside it."""
    for sig in (signal.SIGTERM, signal.SIGKILL):
        try:
            os.killpg(pgid, sig)
        except ProcessLookupError:
            return
        time.sleep(0.2)


def stop(signum, frame):
    """TERM or INT (main sets it): no run starts after, each one running is ended, and this program ends as by the signal."""
    STOPPED.append(signum)
    for pgid in list(GROUPS):
        end_group(pgid)
    sys.exit(128 + signum)


def run_lean(lean, path, timeout=None):
    """One run of Lean on the file at path, from the domain's build/, under a 2 GB cap of its own,
    held to the allow-list and writing nothing (lean.sh): several run at once (`alone`). Past timeout
    (subprocess.TimeoutExpired), or this program stopped (Stopped), nothing of the run is left running."""
    with tempfile.TemporaryDirectory(dir="build" if os.path.isdir("build") else ".") as own:      # sealed, as prove.sh's: it imports proofs
        if STOPPED:
            raise Stopped()
        argv = ["sh", LEAN_SH, own, lean, "--draft", path]
        p = subprocess.Popen(argv, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, env=dict(os.environ, LEAN_PATH="build"), start_new_session=True)
        GROUPS.add(p.pid)
        try:
            if STOPPED:     # (stopped between the test above and the group's being listed: stop did not see it)
                raise Stopped()
            out, err = p.communicate(timeout=timeout)
            if STOPPED:     # (ended by stop, not by itself: what it said is of no run)
                raise Stopped()
        except BaseException:
            end_group(p.pid)
            p.wait()
            raise
        finally:
            GROUPS.discard(p.pid)
        return subprocess.CompletedProcess(argv, p.returncode, out, err)


def killed(r):
    """The run ended by a signal (lean.sh's status over 128: 137 is KILL, the kernel's at the 2 GB cap): no verdict."""
    return r.returncode < 0 or r.returncode > 128


def no_verdict(r, path):
    """A whole draft's run that was killed is not a draft that is wrong: said, and this program ends with the run's status."""
    if killed(r):
        print("draft: KILLED: Lean, on %s: killed (exit %d; 137 is the kernel's at the 2 GB cap): no verdict" % (path, r.returncode))
        sys.exit(r.returncode if r.returncode > 0 else 128 - r.returncode)


def failing(lean, path, owed, timeout=None):
    """The statements whose proof Lean does not accept in the file at path."""
    r = run_lean(lean, path, timeout=timeout)
    lines = open(path).read().split("\n")
    starts = [(i + 1, n) for i, x in enumerate(lines) for n, _ in owed if x.startswith("theorem %s :" % n)]
    bad = set()
    for m in re.finditer(r":(\d+):\d+: error", r.stdout + r.stderr):
        at = int(m.group(1))
        before = [n for line, n in starts if line <= at]
        if before:
            bad.add(before[-1])
    return bad, r


FORBIDDEN = ("sorry", "admit", "native_decide", "bv_decide", "axiom ", "set_option", "import ", "decide := true")

BRIEF = """Prove one Lean 4 theorem. Edit only the file {file}, and only the proof of `{name}`
there: replace its line `sorry  -- LEFT: ...` with a proof. Change nothing else.

The statement: {statement}

Check (run it, by this path, after every edit): sh {check}
It prints Lean's errors, and last what `{name}` rests on. Done when no line says `error` and the
last lists only some of propext, Classical.choice, Quot.sound.

Not allowed in the proof: {forbidden}.

What the names mean: the model of {klass} is {model} (each method of the C++ as a function, `none`
where the C++ would commit a memory error); its primitives are {prooc}. Read them; edit neither.
Useful: unfold, by_cases, simp, split, omega, bv_omega, grind; BitVec.lt_def, BitVec.le_def,
BitVec.toNat_sub_of_le, BitVec.toNat_setWidth, Prooc.Bytes.size_toNat; and of a count (Prooc.counted),
Prooc.counted_split, counted_set_in, counted_set_out, counted_le, counted_mod.

How such proofs usually go (docs/FINDINGS.md, 2026-12-02: with these, a small model closed in 3
runs of the check what took it 21 without):
1. Take the value apart first: `obtain ⟨f1, f2, ...⟩ := me` names its fields, so simp sees them.
2. The invariant is nested `∧`: `simp only [{klass}.Inv] at h ⊢` opens it; a conjunct is `h.1.2`.
3. Unfold a method into its cases: `simp only [{klass}.m] at h`, then `split at h` for each `if`;
   `Prooc.get_of_lt`, `Prooc.set_of_lt` and `Vector.getElem_set` read and write an array at a known
   place.
4. Compare and bound a `BitVec`: `bv_omega` (it proves `i.toNat < 8` from `i < c` and `c ≤ 8#32`).
5. A bounded value, case by case: `have : c = 0#32 ∨ c = 1#32 ∨ ... := by bv_omega`, then
   `rcases this with rfl | rfl | ...`, so each case has a literal that simp computes with.
6. To case on a `BitVec` as a number: `simp only [BitVec.lt_def, BitVec.le_def] at *`, then
   `generalize i.toNat = I at *`.
7. A method with a loop takes `fuel`: for "it ends", give the most rounds the loop can run.
   A method that calls itself (its model has `m.step` and `m`, a knot): prove it ends by
   `Prooc.rec_within`, with `f` the method and `step` its step on one tuple of the state and the
   arguments (`hs` is `fun _ _ => rfl`), and a measure that each call of itself makes smaller (for
   quicksort, hi less lo). What is left is one call (`hstep`): unfold the step, not the knot, and use
   what `hstep` gives of each call of itself (`g`).
   A post (`NAME_post_W`, that what it gives back of a window is a permutation of what it was
   lent): each swap is one (`Prooc.Bytes.swap_perm`), and they compose (`Prooc.Bytes.Perm.refl`,
   `Prooc.Bytes.Perm.trans`); a loop carries "a permutation of what was lent" as what each round
   keeps, and a method that calls itself is proved by induction on `fuel`, its step unfolded.
8. After the cases, `simp_all` then `bv_omega` (or `omega`), chained with `<;>`, closes most.
9. A value of a closed set (an `inductive`, one constructor of each subclass's state; a field such as
   `me.mode`, or what a method of one gives): `cases` it (`rcases me with ⟨mode, ...⟩` then
   `cases mode`), one case per subclass, and unfold that subclass's methods and the set's (`Mode.rule`).
   Text is a `List`: `List.mem_append`, `List.mem_singleton`, `List.mem_of_mem_drop`,
   `List.length_append`, `List.length_drop`; its size is `BitVec.ofNat 64 l.length`, which
   `BitVec.toNat_ofNat` and the invariant's bound make a small number for omega.

Read {file} before you edit it: what is around the proof (the section's variables, the lemmas
above) is part of what you may use. There is no Mathlib: `norm_num`, `linarith` and `positivity`
are not available; use omega, bv_omega, simp and grind.

Run the check in the foreground, never in the background: each is one run of Lean. Give up after {tries} runs of the check. Report the proof you wrote and the check's last line, or
the last error.
"""

CHECK = """#!/bin/sh
# Compiles the draft here, from the domain's build/, and says what {name} rests on.
here=$(cd "$(dirname "$0")" && pwd)
# Only each error, with its lines, then what it rests on, on one line (Lean wraps a long list of
# axioms): Lean's warnings on the rest of the file can be long enough that what reads this sees them
# and not the errors.
# under a memory cap of its own (the owner, 2026-12-14: 2G a run), so that several checks may run at once;
# held to the allow-list and sealed, writing nothing (lean.sh: the Fable review of 2cf947c, finding 14)
own=$(mktemp -d "{build}/.writes.XXXXXX")
cd "{build}" && LEAN_PATH=. PROVER_PARSE="{parse}" PYTHON="{python}" sh "{leansh}" "$own" "{lean}" --draft --axioms {klass}.Proof.{name} "$here/{klass}Proof.lean" > "$here/.check.out" 2>&1
rm -rf "$own"
grep -A8 "error" "$here/.check.out" | head -80
tail -n 4 "$here/.check.out" | tr '\\n' ' ' | sed 's/.*\\('"'"'{klass}.Proof.{name}'"'"' d\\)/\\1/'; echo
"""


def theorem_text(text, name):
    """The proof of theorem `name` in a proof file: the lines after its statement, to the next
    theorem or to `owed`."""
    lines = text.split("\n")
    i = next(k for k, x in enumerate(lines) if x.startswith("theorem %s :" % name))
    j = next(k for k in range(i + 1, len(lines)) if lines[k].startswith(("theorem ", "/-- Everything owed", "end")))
    return i, j, lines


def model_of(c):
    """The model a brief names; of what is claimed (CClaims), the models it is of, and what is proved
    of them, which its proof imports and may use."""
    us = laws_used(c)
    laws = ("; and what it may know of each domain it uses, its laws alone: %s (each field of `U.Laws` is a "
            "fact, used as `U.Laws.FIELD`, with its arguments; nothing of U's model is there to unfold)"
            % ", ".join(os.path.abspath("gen/%sLaws.lean" % u) for u in us)) if us else ""
    if os.path.exists("gen/%sModel.lean" % c):
        return os.path.abspath("gen/%sModel.lean" % c) + laws
    us = re.findall(r"^import (\S+)Model$", open("gen/%sOwed.lean" % c).read(), re.M)
    said = ", ".join(os.path.abspath("gen/%sModel.lean" % u) for u in us)
    proved = [os.path.abspath("proofs/%sProof.lean" % u) for u in us if os.path.exists("build/%sProof.olean" % u)]
    said = ", ".join(x for x in [said] + [os.path.abspath("gen/%sModel.lean" % c[:-len("Claims")])] if x and os.path.exists(x.split(", ")[-1])) if not said else said
    return said + laws + ("; and what is proved of them, imported, whose theorems you may use as lemmas: " + ", ".join(proved) if proved else "")


def briefs(c, owed, left, lean, tries=12):
    home = os.path.dirname(os.path.abspath(__file__))
    for name, st in owed:
        if name not in left:
            continue
        d = os.path.abspath(os.path.join("build", "left", c, name))
        os.makedirs(d, exist_ok=True)
        shutil.copy("proofs/%sProof.lean" % c, os.path.join(d, "%sProof.lean" % c))
        open(os.path.join(d, "check.sh"), "w").write(CHECK.format(name=name, klass=c, build=os.path.abspath("build"), leansh=LEAN_SH,
                                                                  parse=os.environ.get("PROVER_PARSE", ""), python=sys.executable,
                                                                  lean=os.path.abspath(lean) if os.sep in lean else lean))
        open(os.path.join(d, "BRIEF.md"), "w").write(BRIEF.format(
            file=os.path.join(d, "%sProof.lean" % c), name=name, statement=st, check=os.path.join(d, "check.sh"),
            forbidden=", ".join(FORBIDDEN), klass=c, model=model_of(c),
            prooc=os.path.join(home, "Prooc.lean") + " and " + os.path.join(home, "ProocCore.lean"), tries=tries))


def gather(c, lean):
    """Each proof an agent wrote in build/left/C/NAME, put back into proofs/CProof.lean if its
    check passes there and it uses nothing forbidden."""
    path, root = "proofs/%sProof.lean" % c, os.path.join("build", "left", c)
    text = open(path).read()
    taken, refused = [], []
    for name in sorted(os.listdir(root)) if os.path.isdir(root) else []:
        d = os.path.join(root, name)
        i, j, there = theorem_text(open(os.path.join(d, "%sProof.lean" % c)).read(), name)
        proof = there[i + 1:j]
        said = subprocess.run(["sh", os.path.join(d, "check.sh")], capture_output=True, text=True).stdout
        rests = said.strip().split("\n")[-1] if said.strip() else ""
        clean = not any(w in "\n".join(proof) for w in FORBIDDEN)
        if ": error" in said or "sorryAx" in rests or "depends on axioms" not in rests and "does not depend" not in rests or not clean:
            refused.append(name)
            continue
        a, b, lines = theorem_text(text, name)
        text = "\n".join(lines[:a + 1] + proof + lines[b:])
        taken.append(name)
    open(path, "w").write(text)
    print("draft: %s: gathered %s%s" % (c, ", ".join(taken) or "nothing",
                                        "; still LEFT: " + ", ".join(refused) if refused else ""))


# An exchange (claims/A_B.claims.cpp, its two ends A and B; prove.sh's prove_exchange): what it owes,
# gen/A_BClaimsOwed.lean, drafted as a class's is, into proofs/A_BClaimsProof.lean. Each field of
# `A_BClaims.Owed` is a statement; `Network.Codec.Is` of a wire end is four (its own fields), each
# tried alone. What an honest run accepts is tried by its first two steps (NetworkFacts.lean,
# `accepts_a_to_b`): one end acts, the other is handed what it sent. A claim that the network knows
# no secret, or that the key seals nothing twice, is drafted from one statement, `sent` (what every
# run sends: `Network.Sent`, each term covered and no nonce twice), LEFT once for one agent; the
# network's side, what it can make of what was sent, is `Network.known_covered`, proved once in
# NetworkFacts.lean and never again in a proof.
OPS = ["Network.Ops.pub", "Network.Ops.key", "Network.Ops.pair", "Network.Ops.first", "Network.Ops.second",
       "Network.Ops.is_pub", "Network.Ops.number", "Network.Ops.«seal»", "Network.Ops.opens", "Network.Ops.opened",
       "Network.Ops.opened_in", "Network.given", "Network.Codec.term", "Network.Codec.handed", "Network.Holds",
       "Network.After"]
# The automatic proof of an exchange's statement: first with each Option do-block split before simp
# sees it (a `simp_all` over a whole do-block was seen to go past 2 GB), then the class's.
SPLIT = ("intros; simp only [%s, bind, Option.bind, pure, Option.map] at *; repeat (first | split at * | split); "
         "all_goals (try simp_all [%s]); all_goals grind")
ACCEPT = ("first | (refine Network.%saccepts_a_to_b (i := 0) (x := 0) rfl rfl rfl List.mem_cons_self rfl ?_; intro h; simp [%s] at h)"
          " | (refine Network.%saccepts_b_to_a (i := 0) (x := 0) rfl rfl rfl List.mem_cons_self rfl ?_; intro h; simp [%s] at h)")
SECRET = ("intro w h; have hu := fun t => Network.Sent.unknown sent h (t := t); have ga := Network.Reach.given_a h; "
          "have gb := Network.Reach.given_b h; have hc := (sent w h).1; have ho := (sent w h).2; "
          "simp only [Network.Ops.key] at *; grind")
# Network.Codec.Is, field by field (Network.lean): (name, statement of codec C, end e, wire end E).
IS_FIELDS = [
    ("start", "{E}.start = {e}.start"),
    ("receive", "∀ s x d s' out, {E}.receive s x d = some (s', out) → {C}.decode d.1 ≠ none → "
                "{e}.receive s x ({C}.term d) = some (s', out.map {C}.term)"),
    ("garbage", "∀ s x d s' out, {E}.receive s x d = some (s', out) → {C}.decode d.1 = none → s' = s ∧ out = []"),
    ("act", "∀ s i s' out, {E}.act s i = some (s', out) → {e}.act s i = some (s', out.map {C}.term)"),
]


# An end as what is owed names it: `A_B.a`, or handed the states it is given, `(A_B.a (U_S := U_S))`.
END = r"(\S+|\(\S+(?: \(\w+ := [^()]*(?:\([^()]*\))?[^()]*\))+\))"


def exchange_fields(x):
    """(field, statement) of each field of X_Claims.Owed, as gen/XClaimsOwed.lean says them."""
    lines = open("gen/%sClaimsOwed.lean" % x).read().split("\n")
    # (`.Given (U_S : Type) ...`, where an end sees U through its laws: owed of every state that keeps them, REQ19/DOM-5)
    i = next(k for k, l in enumerate(lines) if re.match(r"^structure %sClaims\.Owed(\.Given [^\n]*)? : Prop where$" % re.escape(x), l)) + 1
    out, doc = [], False
    for l in lines[i:]:
        if doc:
            doc = "-/" not in l
        elif l.startswith("  /--"):
            doc = "-/" not in l
        elif re.match(r"^  «[^»]+» :", l):
            f, _, st = l[2:].partition(" :")
            out.append([f, st.strip()])
        elif l.startswith("    ") and out:
            out[-1][1] += "\n" + l
        elif l.strip():
            break
    return [(f, st) for f, st in out]


def exchange_plan(x):
    """The theorems of the draft, (name, statement, tactic), in order, and how each field of what is
    owed is made of them; and the names of the theorems drafted as LEFT from the start."""
    fields = exchange_fields(x)
    text = open("gen/%sExchange.lean" % x).read()
    models = re.findall(r"^import (\S+)Model$", text, re.M)
    defs = ["%s.%s" % (x, d) for d in re.findall(r"^def (\w+)", text, re.M)]
    unfold = list(dict.fromkeys([d for m in models for d in definitions(m)] + defs + OPS + PRIMITIVES))
    names = ", ".join(unfold)
    plain = "first | (%s) | (%s)" % (SPLIT % (names, names), tactic(unfold))
    secret = any("Network.Knows" in st or "Network.SealedOnce" in st for _, st in fields)
    thms, build, start_left = [], [], set()
    if secret:
        m = re.search(r"Network\.Accepts %s %s" % (END, END), "\n".join(st for _, st in fields))
        thms.append(("sent", "Network.Sent %s %s 0" % (m.group(1), m.group(2)), None))
        start_left.add("sent")
    short = ", ".join(OPS + defs + PRIMITIVES + ["Prooc.Bytes.byte"])     # (a state, after a step: its head's bytes read)
    for f, st in fields:
        is_ = re.match(r"^Network\.Codec\.Is (\S+) %s %s$" % (END, END), st)
        if re.match(r"^Network\.Accepts %s %s$" % (END, END), st):
            thms.append(("accepts", st, ACCEPT % ("", short, "", short)))
            build.append((f, "accepts"))
        elif re.match(r"^Network\.Codec\.Accepts \S+ %s %s$" % (END, END), st):
            thms.append(("datagrams_accept", st, ACCEPT % ("Codec.", short, "Codec.", short)))
            build.append((f, "datagrams_accept"))
        elif "Network.Frames.Reach" in st:
            # of ends over Strong::Frames: proved once, of every such pair (Frames.lean)
            thms.append(("frames_reach", st, "exact fun _ hl _ h => Network.Frames.framed_reach hl h"))
            build.append((f, "frames_reach"))
        elif is_:
            C, e, E = is_.groups()
            parts = []
            for k, form in IS_FIELDS:
                n = "%s_%s" % (E.split(" ")[0].split(".")[-1], k)
                thms.append((n, form.format(C=C, e=e, E=E), "rfl" if k == "start" else plain))
                parts.append(n)
            build.append((f, "⟨%s⟩" % ", ".join(parts)))
        else:
            n = f.strip("«»")
            t = "first | (%s) | (%s)" % (SECRET, plain) if secret and ("Network.Knows" in st or "Network.SealedOnce" in st) else plain
            thms.append((n, st, t))
            build.append((f, n))
    return thms, build, start_left


def write_exchange(x, thms, build, left, path):
    c = "%sClaims" % x
    L = ["import %sOwed" % c, "import NetworkFacts", "",
         "/-! The proof of what claims/%s.claims.cpp claims of the exchange: a DRAFT by draft.py. Nothing" % x,
         "here is trusted, and nothing here says what is owed: that is `%s.Owed`. Each statement was tried" % c,
         "by the automatic proofs; a statement they did not close is `sorry`, marked LEFT, which the audit refuses. -/", "",
         "set_option maxHeartbeats 400000", "set_option linter.unusedSimpArgs false", "set_option linter.unusedVariables false", "",
         "namespace %s" % c, "namespace Proof", ""]
    # of every state of each domain the ends use that keeps that domain's laws, and those known (as of a class); each
    # end with a state of its own, `Keg_A`, `Keg_B` (exchange_claims.of_end): as what is owed says them
    head = re.search(r"^structure %s\.Owed\.Given ([^\n]*) : Prop where$" % re.escape(c), open("gen/%sOwed.lean" % c).read(), re.M)
    us = re.findall(r"\((\w+) : ([^)]+)\) \[(\w+)\.ABI ([^\]]+)\] \[\w+\.Laws [^\]]+\]", head.group(1)) if head else []
    if us:
        L += ["section"] + ["variable {%s : %s} [%s.ABI %s] [laws_%s : %s.Laws %s]" % (s, kind, u, over, s, u, over) for s, kind, u, over in us] + \
             ["include %s" % " ".join("laws_%s" % s for s, _, _, _ in us), ""]
    args = "".join(" (%s := %s)" % (s, s) for s, _, _, _ in us)
    for name, st, t in thms:
        if name == "sent":
            L.append("/-- What every run sends: each term covered (no secret but under the key), and no nonce twice under\n"
                     "the key. Once this is proved, every claim that the network knows no secret follows by\n"
                     "`Network.Sent.unknown` (NetworkFacts.lean); a proof of it reasons about what the ends send, by\n"
                     "induction over `Network.Reach`, and never about `Network.Knows`. -/")
        L.append("theorem %s : %s := by" % (name, st))
        L.append(LEFT if name in left else "  " + t)
        L.append("")
    if us:
        owed = ", ".join("%s := %s" % (f, re.sub(r"(\w+)", lambda m: m.group(1) + args, v) if v.startswith("⟨") else v + args) for f, v in build)
        L += ["end", "", "/-- Everything owed, of every implementation of what the ends use that keeps its laws. -/",
              "theorem owed : %s.Owed :=" % c, "  fun %s => { %s }" % (" ".join("%s _ _" % s for s, _, _, _ in us), owed)]
    else:
        L += ["/-- Everything owed. -/", "theorem owed : %s.Owed where" % c] + ["  %s := %s" % b for b in build]
    L += ["", "end Proof", "end %s" % c, ""]
    open(path, "w").write("\n".join(L))


XBRIEF = BRIEF.replace("""What the names mean: the model of {klass} is {model} (each method of the C++ as a function, `none`
where the C++ would commit a memory error); its primitives are {prooc}. Read them; edit neither.""",
"""What the names mean: this is a statement of an exchange of two ends. The ends, and the codec of
their datagrams, are {model} (each method of the C++ as a function, `none` where the C++ would
commit a memory error); the network is {network}, and what is proved of it once, which you may use,
is {facts} (`Network.known_covered`: what the network can know, given what was sent;
`Network.Sent`). Their primitives are {prooc}. Read them; edit none.
A theorem above yours in the file (`sent`, among them) may be used even if it is LEFT: it is
another agent's.""")


def exchange_briefs(x, thms, left, lean):
    c = "%sClaims" % x
    home = os.path.dirname(os.path.abspath(__file__))
    text = open("gen/%sExchange.lean" % x).read()
    files = [os.path.abspath("gen/%sExchange.lean" % x)] + [os.path.abspath("gen/%sModel.lean" % m) for m in re.findall(r"^import (\S+)Model$", text, re.M)]
    for name, st, _ in thms:
        if name not in left:
            continue
        d = os.path.abspath(os.path.join("build", "left", c, name))
        os.makedirs(d, exist_ok=True)
        shutil.copy("proofs/%sProof.lean" % c, os.path.join(d, "%sProof.lean" % c))
        open(os.path.join(d, "check.sh"), "w").write(CHECK.format(name=name, klass=c, build=os.path.abspath("build"), leansh=LEAN_SH,
                                                                  parse=os.environ.get("PROVER_PARSE", ""), python=sys.executable,
                                                                  lean=os.path.abspath(lean) if os.sep in lean else lean))
        open(os.path.join(d, "BRIEF.md"), "w").write(XBRIEF.format(
            file=os.path.join(d, "%sProof.lean" % c), name=name, statement=st, check=os.path.join(d, "check.sh"),
            forbidden=", ".join(FORBIDDEN), klass=c, model=", ".join(files), network=os.path.join(home, "Network.lean"),
            facts=os.path.join(home, "NetworkFacts.lean"),
            prooc=os.path.join(home, "Prooc.lean") + " and " + os.path.join(home, "ProocCore.lean"), tries=12))


def draft_exchange(x, lean, out=None):
    c = "%sClaims" % x
    path = out or "proofs/%sProof.lean" % c
    if out is None and os.path.exists(path):
        sys.exit("draft: %s is there already: a draft is written only where there is no proof (or name one with -o)" % path)
    if not os.path.exists("build/%sOwed.olean" % c):
        sys.exit("draft: build/%sOwed.olean is not there: prove.sh compiles what is owed first" % c)
    thms, build, start_left = exchange_plan(x)
    owed = [(n, st) for n, st, _ in thms]
    writer = lambda left, p: write_exchange(x, thms, build, left, p)
    tried = [n for n, _ in owed if n not in start_left]
    left = start_left | alone(lean, c, owed, [], path, tried=tried, writer=writer)
    writer(left, path)
    still, r = failing(lean, path, owed)
    no_verdict(r, path)
    if still or r.returncode not in (0, 1):
        print(r.stdout + r.stderr)
        sys.exit("draft: %s does not compile with what is left as sorry: the draft is wrong, not the exchange" % path)
    if out is None:
        exchange_briefs(x, thms, left, lean)
    print("draft: %s: %d of %d statements proved by the automatic proof%s" % (
        c, len(owed) - len(left), len(owed), "; LEFT: " + ", ".join(n for n, _ in owed if n in left) +
        (" (a brief for each: build/left/%s/)" % c if out is None else "") if left else ""))


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("klass")
    ap.add_argument("-o", dest="out")
    ap.add_argument("--gather", action="store_true", help="put back the proofs agents wrote in build/left/C")
    ap.add_argument("--exchange", action="store_true", help="KLASS is an exchange A_B: draft what its claims owe")
    a = ap.parse_args()
    c, lean = a.klass, os.environ.get("LEAN", "lean")
    signal.signal(signal.SIGTERM, stop)
    signal.signal(signal.SIGINT, stop)
    if a.gather:
        return gather(c, lean)
    if a.exchange:
        return draft_exchange(c, lean, a.out)
    path = a.out or "proofs/%sProof.lean" % c
    if a.out is None and os.path.exists(path):
        sys.exit("draft: %s is there already: a draft is written only where there is no proof (or name one with -o)" % path)
    if not os.path.exists("build/%sOwed.olean" % c):
        sys.exit("draft: build/%sOwed.olean is not there: prove.sh compiles what is owed first" % c)
    owed = statements(c)
    # (of what is claimed, CClaims, which has no model: the models its statements are of)
    models = [] if os.path.exists("gen/%sModel.lean" % c) else re.findall(r"^import (\S+)Model$", open("gen/%sOwed.lean" % c).read(), re.M)
    unfold = list(dict.fromkeys(definitions(c) + [d for u in models for d in definitions(u)] + PRIMITIVES))
    models_read = {"gen/%sModel.lean" % d.split(".")[0] for d in unfold if not d.startswith(("Prooc.", "BitVec."))}
    if any(os.path.exists(f) and "Prooc.count" in open(f).read() for f in models_read):     # (a closed set's subclass has no file of its own)
        unfold += COUNTING
    # A loop's lemma is proved by the automatic proof too, and is not one of what is owed: where that
    # proof does not close it, no lemma is written, and what is owed is tried without it (an error
    # before the first statement owed would otherwise be in the draft, and found only by prove.sh).
    write(c, owed, unfold, {n for n, _ in owed}, path)
    lines = open(path).read().split("\n")
    first = next(i + 1 for i, x in enumerate(lines) if any(x.startswith("theorem %s :" % n) for n, _ in owed))
    r = run_lean(lean, path)
    no_verdict(r, path)
    loops = not any(int(m.group(1)) < first for m in re.finditer(r":(\d+):\d+: error", r.stdout + r.stderr))
    if not loops:
        print("draft: %s: a loop's lemma is not closed by the automatic proof: none is written" % c)
    left = alone(lean, c, owed, unfold, path, loops=loops)
    second = left - alone(lean, c, owed, unfold, path, tried=left, second=left, loops=loops) if left else set()
    left -= second
    write(c, owed, unfold, left, path, second, loops)
    still, r = failing(lean, path, owed)
    no_verdict(r, path)
    if still or r.returncode not in (0, 1):
        print(r.stdout + r.stderr)
        sys.exit("draft: %s does not compile with what is left as sorry: the draft is wrong, not the class" % path)
    if a.out is None:
        briefs(c, owed, left, lean)
    print("draft: %s: %d of %d statements proved by the automatic proof%s" % (
        c, len(owed) - len(left), len(owed), "; LEFT: " + ", ".join(n for n, _ in owed if n in left) +
        (" (a brief for each: build/left/%s/)" % c if a.out is None else "") if left else ""))


if __name__ == "__main__":
    main()
