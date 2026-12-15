import checks.Ska.SccLoopHintSoftCheck
import checks.Ska.SccLoopHintMutSoftCheck
import checks.Ska.SccLoopHintFinishData

/-! # The finish with THREE allocating soft entries, and an allocating `%mean` (track X12, TEST ONLY)

`+soft-done` (line 5327) walks the soft map in the treap's order, and the order shows in the blocks
only where two or more entries ALLOCATE in `+soft-emit` (track X10, `allocN` of
`SccLoopHintSoftCheck.lean`: the model's `+soft-emit` in the treap's order).  Over the committed
registered sets (track X12 aim 4, scratch `fin/Fin.lean`) no record had three allocating entries, and
no `%mean` entry allocated.  The set `finish` of `tools/hoon/regcorpus.py` (`FINISH_CASES`): `g1`
three soft tail calls of the loop in three branches; `g2` the set `order`'s `y4` with a third call
(two `%call` entries and a tail entry); `g5`, `g6` a `%mean` whose trap takes apart a part nothing else
reads (`-.k`) beside a soft `%call`.  Run `sccreal.py OUT --hint --one --reg finish`, dump
`tools/hoon/regfinishhintdump.txt`, data `SccLoopHintFinishData.lean` (MANIFEST `hintfinishdata`).
The guards `oneConjG`, `finOkG` (the treap instance) at every record, and the records with two or
more allocating entries PINNED with their kinds. -/

namespace Formalization.SkaModel.SccLoop.HintFinishCheck

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.SccLoop.RealData
open Formalization.SkaModel.SccLoop.RealCheck Formalization.SkaModel.SccLoop.SoftCheck
open Formalization.SkaModel.SccLoop.HintRegData (RegRec)
open Formalization.SkaModel.SccLoop.HintRegCheck (tabOf sndOf ringsOf envR finOkG oneConjG ringFlagOk)

def tabF : List (Noun × Nomm × Bool) := tabOf HintFinishData.codes
def sndF : Nomm → NeedOrd → Bool := sndOf tabF
def regsF : List RegRec := HintFinishData.regs
def envF (g : RegRec) : DoneRec → Dec → CallEnv := envR tabF (some (ringsOf g))

/-- the records with two or more allocating entries: `(index, case, entries, allocating, kinds)`
(`%tail` 1818845556, `%call` 1819042147, `%mean` 1851876717) -/
def multiAlloc : List (Nat × String × Nat × Nat × List Noun) :=
  regsF.zipIdx.filterMap fun (g, i) => match decode g.d with
    | Option.none => Option.none
    | some d =>
      let a := HintSoftCheck.allocN (envF g g.d d) sndF d
      if a ≥ 2 then some (i, g.d.cs, g.d.soft.length, a, HintMutSoftCheck.softKinds g.d) else Option.none

/-! 48 `%done` compiles (the 4 cases and the sweep `k0`..), 20 with a soft entry. -/

#guard (regsF.length, (regsF.filter fun g => !(softBells g.d).isEmpty).length) = (48, 20)
#guard tabF.length = HintFinishData.codes.length
#guard regsF.all ringFlagOk
#guard regsF.all fun g => oneConjG (envF g) sndF g.d == [true, true, true, true, true, true, true, true]
#guard regsF.all fun g => finOkG (envF g) sndF g.d == 0
/-! Three allocating tail entries (`g1`), two `%call` and a tail entry (`g2`), an allocating `%mean` beside
an allocating `%call` (`g5`, `g6`), and their sweep copies -/
/- (Relink of 2026-12-15, compiler of `005da1b5`: the pin below is a statistic, not a comparison.  The kinds are
listed in the order of the dump's soft map, which follows the labels; with the soft labels of `506be30e` the
`%call` entry of `g6` (and of its sweep copies `k8`, `k10`) has the smaller label, so it comes first there.) -/
#guard multiAlloc =
  [(0, "g1", 3, 3, [Noun.atom 1818845556, Noun.atom 1818845556, Noun.atom 1818845556]), (4, "g2", 3, 3, [Noun.atom 1818845556, Noun.atom 1819042147, Noun.atom 1819042147]), (9, "g5", 2, 2, [Noun.atom 1851876717, Noun.atom 1819042147]), (14, "g6", 2, 2, [Noun.atom 1819042147, Noun.atom 1851876717]),
   (19, "k1", 3, 3, [Noun.atom 1818845556, Noun.atom 1818845556, Noun.atom 1818845556]), (24, "k2", 2, 2, [Noun.atom 1851876717, Noun.atom 1819042147]), (25, "k3", 3, 3, [Noun.atom 1818845556, Noun.atom 1818845556, Noun.atom 1818845556]), (27, "k5", 3, 3, [Noun.atom 1818845556, Noun.atom 1819042147, Noun.atom 1819042147]),
   (28, "k6", 3, 3, [Noun.atom 1818845556, Noun.atom 1819042147, Noun.atom 1819042147]), (34, "k8", 2, 2, [Noun.atom 1819042147, Noun.atom 1851876717]), (38, "k10", 2, 2, [Noun.atom 1819042147, Noun.atom 1851876717]), (44, "k12", 2, 2, [Noun.atom 1851876717, Noun.atom 1819042147])]

end Formalization.SkaModel.SccLoop.HintFinishCheck
