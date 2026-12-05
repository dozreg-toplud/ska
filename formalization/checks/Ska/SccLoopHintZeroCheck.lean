import checks.Ska.SccLoopHintCallCheck
import checks.Ska.SccLoopHintZeroData

/-! # The ZERO cells of the soft `+run`'s audit, in the REGISTERED corpus (track X12, TEST ONLY)

`tools/hoon/softaudit.py` (track X12 aim 2) adds two prints to the committed runs of the registered
sets (the goal, the case of the nomm and whether `soft.gen` is empty at the ENTRY of every `+run`;
`sof` at every direct call), checks that the hint dump of each run is byte-equal to the committed
one, and counts the records where each form of `+run` is compiled under each goal at a NON-EMPTY soft
map.  Twenty combinations were compiled by the committed sets ONLY at an empty soft map (table in
`tools/hoon/softaudit.txt`).  The set `zero` of `tools/hoon/regcorpus.py` (`ZERO_CASES`, 18 cases in
or beside the soft loop of u7) compiles every one of them after a soft entry; run `sccreal.py OUT
--hint --one --reg zero`, dump `tools/hoon/regzerohintdump.txt`, data `SccLoopHintZeroData.lean`
(MANIFEST `hintzerodata`).

The OCCURRENCE of each combination is pinned by `softaudit.py`'s tally on the committed run of the
set (its records per cell are listed in `softaudit.txt` and below), not by a Lean walk: the dump holds
neither the goal at a node nor the soft map before it, and a Lean re-derivation of `+run`'s flow of
goals would be a new model.  Here: the guards of `SccLoopHintRegCheck.lean` (`oneConjG`, `finOkG`) at
EVERY record, by the same functions (imported, not copied), and the soft entries of the records the
tally names.

| form under goal, at a non-empty soft map | records (index: case) |
|---|---|
| `%1` `%done` / `%pick` | 32 b1 / 14 a13, 29 a16 |
| `%3` `%pick` | 22 a15 |
| `%4` `%done` | 36 b2, 48 b5 |
| `%6` `%done` / `%pick` | 0 32 36 40 44 48 52 57 61 / 14 29 |
| `%7` `%done` / `%pick` | 0 6 7 11 52 61 67 68 / 18 a14, 29, 70 b17b |
| `%mean` `%done` | 11 a12, 57 b7 |
| `%11` atom kept / cell dynamic / other cell, `%done` | 40 b3 / 44 b4 / 48 b5 |
| `%11` other cell, `%next` with a fork | 29 a16 |
| direct `%2` tail: soft member / soft / hard member / hard | 0 a10 / 6 7 a11 / 61 b9 / 67 68 b12 |
| direct `%2` `%pick`: hard / hard member | 29 a16 / 70 b17b |
| direct `%2` soft member, `%next` with a fork | 74 b18 |
-/

namespace Formalization.SkaModel.SccLoop.HintZeroCheck

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.SccLoop.RealData
open Formalization.SkaModel.SccLoop.RealCheck Formalization.SkaModel.SccLoop.SoftCheck
open Formalization.SkaModel.SccLoop.HintRegData (RegRec)
open Formalization.SkaModel.SccLoop.HintRegCheck (tabOf sndOf ringsOf envR finOkG oneConjG ringFlagOk)

def tabZ : List (Noun × Nomm × Bool) := tabOf HintZeroData.codes
def sndZ : Nomm → NeedOrd → Bool := sndOf tabZ
def regsZ : List RegRec := HintZeroData.regs
def envZ (g : RegRec) : DoneRec → Dec → CallEnv := envR tabZ (some (ringsOf g))

/-- the records the tally of `softaudit.py` names for the twenty cells (above) -/
def cellRecs : List Nat := [0, 6, 7, 11, 14, 18, 22, 29, 32, 36, 40, 44, 48, 52, 57, 61, 67, 68, 70, 74]

/-- the cases' own records (not the sweep's) with a soft entry: `(index, case)` -/
def softOwn : List (Nat × String) :=
  (regsZ.zipIdx.filter fun (g, _) => !g.d.soft.isEmpty && !(g.d.cs.startsWith "k")).map
    fun (g, i) => (i, g.d.cs)

/-! 204 `%done` compiles (the 18 cases and the sweep `k0`..), 98 with a soft entry. -/

#guard regsZ.length = 204
#guard tabZ.length = HintZeroData.codes.length
#guard regsZ.all ringFlagOk
#guard (regsZ.filter fun g => !(softBells g.d).isEmpty).length = 98
#guard regsZ.all fun g => oneConjG (envZ g) sndZ g.d == [true, true, true, true, true, true, true, true]
#guard regsZ.all fun g => finOkG (envZ g) sndZ g.d == 0
#guard cellRecs.all fun i => (softOwn.map Prod.fst).contains i
#guard softOwn = [(0, "a10"), (2, "a10"), (4, "a11"), (6, "a11"), (7, "a11"), (9, "a12"), (11, "a12"),
  (14, "a13"), (16, "a13"), (18, "a14"), (20, "a14"), (22, "a15"), (24, "a15"), (29, "a16"), (30, "a16"),
  (32, "b1"), (34, "b1"), (36, "b2"), (38, "b2"), (40, "b3"), (42, "b3"), (44, "b4"), (46, "b4"),
  (48, "b5"), (50, "b5"), (52, "b6"), (54, "b6"), (57, "b7"), (59, "b7"), (61, "b9"), (63, "b9"),
  (65, "b12"), (67, "b12"), (68, "b12"), (70, "b17b"), (72, "b17b"), (74, "b18"), (76, "b18")]

end Formalization.SkaModel.SccLoop.HintZeroCheck
