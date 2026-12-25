#!/bin/bash
# usage: proofs/generated/tools/linkgen/where-stops.sh LOG TABLE 'NAME-PART' [ROUNDS]     (from formalization/; TABLE is a directory of proofs/generated/Link, e.g. XSock)
# WHERE THE RUN OF A SCRIPT STOPS, AND WHY.  Writes proofs/generated/Link/TABLE/Dbg.lean by proofs/generated/tools/linkgen/trace-file.py (every
# other proof `sorry`; the loop of the theorem whose name holds NAME-PART, e.g. 'sure-at».link', run by `link_why` of
# proofs/Link/Support/SecondFactWhy.lean for ROUNDS rounds, default all, 0 = the state before the loop), builds it as the lake target
# proofs.generated.Link.TABLE.Dbg (proofs/generated/tools/linkgen/build.sh: local, or REMOTE=1), prints the report and DELETES Dbg.lean.
# THE REPORT (the lines `LINKWHY ..` of LOG):
#   THE LOOP   how many rounds, what ended it, the goals left after it; per alternative `ALT k` how often it fired
#              and failed and the heartbeats of each.  An alternative that dies of a RESOURCE LIMIT (heartbeats,
#              recursion) is named with its round: `first` does not catch that error, the script proper ends
#              there.  An alternative that fires and LOGS an error is named too.
#   THE STEPS AFTER THE LOOP   (the tail of the script) are run on each goal the loop left: how many they close.
#              Only the goals LEFT after both are stops.  `NOTHING IS LEFT`: the script closes the theorem.
#   GOAL i     for the first LINKWHY goals left (environment, default 5; the goal where the loop died comes first):
#              where its run stands, and per alternative its error on THIS goal: a name out of scope, a pattern not
#              found, a side condition left.  Under an alternative, as a tree:
#                `a first was asked GOAL: every alternative fails` with one line per alternative of a `first`
#                   INSIDE it (the discharger of an `link_rw` / `link_rec`; `prove_fits_door`, `prove_fits_gen`, `prove_fits` are opened);
#                `a side condition by .. was asked GOAL: ERROR` for a `by` inside a term (`rw [X.call lib (by ..)]`);
#                `link_rec, induction hypothesis i of n: ..` where each hypothesis stopped: the rewrite with the
#                   FIRST DIFFERENCE between the hypothesis and the goal's run, a premise, a value nothing fixes,
#                   a binder that occurs nowhere.
#              `NOTE: the hypotheses of this goal CONTRADICT each other`: an impossible branch nothing closes.
#              `FIRES here`: the round limit ended the loop.
#   KERNEL ERROR   after the report: the kernel refused the theorem at its end (a comparison that `prove_fits` left to
#              it): with `fits_lit (Eq.refl X)`, the template has the variable X where the bell knows a constant.
# The goals themselves are in LOG (the lines up to the first `LINKWHY`): read them with grep / cut -c1-300 (one goal
# can be 200 lines).  WHYW=n: the width of the printed lines (default 400); WHYLINES=n: how many (default 150; all
# of them are in LOG).  LINKWHY=0: no report, the trace of before (`ALT k` per firing, `ROUND` per round).
# THIS IS A TRACE, NOT A VERDICT: an arm is CLOSED only when a build of its
# table (proofs/generated/tools/linkgen/build.sh) ends with `exit 0`, `sorry 0` and no error line.  A step that fires can still log
# `error: .. unsolved goals` (a `by` inside one of its terms left its goal) and go on: the trace then shows no goal
# and the theorem is not proved.  The last lines count the error lines of the traced file (`error: ..` at the start
# of a line: before this run only `: error` was counted, which those lines do not have) and print the first of them.
# The error by which `link_why` itself ends a proof that stops (`link_why: the proof stops here, n goal(s) are left open`) is
# not among them: the goals are counted in `goals left`.
# NO STALE TABLE: where-stops.sh stops when the table has no SecondFact.lean (trial-table.sh removes the old one before it generates, so a
# trial-table.sh that failed, e.g. on a syntax error of a spec file, leaves nothing to trace), and says when a spec file, a
# molds file or a link script is newer than the table.
set -u
H=$(dirname "$(readlink -f "$0")")
[ $# -ge 3 ] || { echo "usage: where-stops.sh LOG TABLE NAME-PART [ROUNDS]"; exit 2; }
LOG=$1; T=$2; shift 2
[ -f "proofs/generated/Link/$T/SecondFact.lean" ] || { echo "where-stops.sh: NO TABLE proofs/generated/Link/$T/SecondFact.lean (run from formalization/; did trial-table.sh fail? it removes the old table first): nothing is traced"; exit 3; }
new=$(find "$H" -maxdepth 1 \( -name 'spec*.txt' -o -name 'molds*.txt' -o -name 'secondfact.py' -o -name 'firstfact.py' \) -newer "proofs/generated/Link/$T/SecondFact.lean" -printf '%f ' 2>/dev/null)
[ -z "$new" ] || echo "NOTE: newer than the table $T (generate it again if the change is yours): $new" | cut -c1-300
python3 "$H/trace-file.py" "$T" "$@" > "/tmp/where-dbg.$$" 2>&1; e=$?
cut -c1-160 "/tmp/where-dbg.$$"; rm -f "/tmp/where-dbg.$$"
[ $e -eq 0 ] || { echo "where-stops.sh: trace-file.py failed (exit $e): nothing is traced"; exit 3; }
"$H/build.sh" "$LOG" "proofs.generated.Link.$T.Dbg" > /dev/null
rm -f "proofs/generated/Link/$T/Dbg.lean"
if grep -q 'LINKWHY ' "$LOG"; then
  grep 'LINKWHY ' "$LOG" | sed 's/^.*LINKWHY //' | cut -c1-"${WHYW:-400}" | head -"${WHYLINES:-150}"
  n=$(grep -c 'LINKWHY ' "$LOG"); [ "$n" -le "${WHYLINES:-150}" ] || echo "($n report lines in $LOG; WHYLINES=n prints more)"
else
  echo "fired: $(grep -o "ALT [0-9]*\|ROUND" "$LOG" | sort | uniq -c | tr '\n' ' ')"
fi
ng=$(grep -c '^⊢\|^ *⊢' "$LOG"); ne=$(grep -E "^error: .*/Dbg\.lean|: error: " "$LOG" | grep -vc "link_why: the proof stops here"); nu=$(grep -cE "^error: .*/Dbg\.lean.*unsolved goals" "$LOG")
echo "goals left: $ng    error lines of the traced file: $ne (of them \`unsolved goals\`: $nu)"
if [ "$ne" -gt 0 ]; then
  grep -nE "^error: .*/Dbg\.lean|: error: " "$LOG" | grep -v "link_why: the proof stops here" | head -6 | cut -c1-220 | sed 's/^/  /'
  [ "$ng" -gt 0 ] || echo "NO GOAL IS PRINTED BUT THE TRACE HAS ERROR LINES: the theorem is NOT proved (a \`by\` inside a step left its goal and the step went on, or the kernel refused the theorem)."
fi
echo "A TRACE, NOT A VERDICT: closed = proofs/generated/tools/linkgen/build.sh of the table says exit 0, sorry 0, no error line."
# AN ERROR THAT IS NO GOAL: the kernel refuses the theorem at its end although the script
# closed every goal.  `prove_fits` (the context of the arm's own run, of `link_rec`, of a callee in the door) leaves
# its comparisons to the kernel; `fits_lit (Eq.refl X)` with `X` a variable of the subject template means: the bell
# KNOWS A CONSTANT at that place of the subject and the template has a variable there.  It sat unread in every
# log of the trap of `+inlined` (the sample of a gate built in the arm is the bunt of its mold).
if grep -q '(kernel) application type mismatch' "$LOG"; then
  echo "KERNEL ERROR (the theorem is refused at its end even when no goal is left):"
  grep -A5 '(kernel) application type mismatch' "$LOG" | head -6 | cut -c1-"${WHYW:-400}" | sed 's/^/  /'
  if grep -A1 '(kernel) application type mismatch' "$LOG" | grep -q 'fits_lit (Eq.refl'; then
    echo "  CAUSE: the subject template has a VARIABLE where the bell knows a CONSTANT (the name inside \`Eq.refl\`; the"
    echo "  constant is \`store.env N\` of the last line).  Cure: write the constant: a variable of the trap fixed by"
    echo "  \`fix={'name': 'value'}\` (one per atom: the template reads no literal), e.g. the sample of a gate built in"
    echo "  the arm is the bunt of its mold."
  fi
fi
