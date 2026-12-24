import lemmas.Link.Mold.FromSure

/-!
# `+laze-from-sure` (helper k6): what its gate needs besides the generated run

`+laze-from-sure` (Hoon `desk/lib/nock-compilation.hoon`, `++  laze-from-sure`) is `+from-sure` for shapes; its
model is `fromSureS` (`lemmas/Run/Model/Ska/RunShape.lean`).  The gate runs `~(run in lok.sur)` over the gate
`|=(x=@ (peg axe x))`, whose formula is the one of `+from-sure` (`fsPegBat`, the bell `s6/comp/$/from-sure/$/^0/$`):
its link `fs_peg_gate` and `runIn_l2` of track LIB are used by the generated script (`alts` of the entry).  Here:
* `fromSureS_axe`, `fromSureS_nz`: where the model returns, `axe ≠ 0` and no look is `0` (`+peg` asserts it);
* `lfs_empty`, `fs_setOne`: the test `=(~ lok.sur)` and the singleton `[axe ~ ~]` on the noun of the look set.
-/

namespace Formalization
namespace Link

open Nock Pill Hoon SkaModel SkaModel.Comp Compiler

theorem fromSureS_axe {axe : Nat} {s r : SureO LS} (he : fromSureS axe s = some r) : axe ≠ 0 := by
  intro h0
  unfold fromSureS at he
  rw [if_pos h0] at he; cases he

/-- Where the model's `+laze-from-sure` returns, no look is `0`. -/
theorem fromSureS_nz {axe : Nat} {s r : SureO LS} (he : fromSureS axe s = some r) :
    ∀ y ∈ HoonSet.toList s.lok, y ≠ 0 := by
  intro y hy hy0
  subst hy0
  unfold fromSureS at he
  by_cases ha : axe = 0
  · rw [if_pos ha] at he; cases he
  · rw [if_neg ha, if_pos hy] at he; cases he

/-- The test `=(~ lok.sur)` on the noun of a look set. -/
theorem lfs_empty (s : LS) : (A 0 = HoonSet.toNoun s) = (HoonSet.isEmpty s = true) := by
  apply propext
  rw [ls_isEmpty_noun, eq_comm]

/-- **`~(run in lok.sur) |=(x=@ (peg axe x))`** of the gate, at the battery `bp` of that gate (the row of the
table, `fsPegBat`): the model's `setRun (pegF axe)`, where no look is `0`. -/
theorem lfs_run {bp : Noun} (hbp : bp = fsPegBat) (lib : Lib) {ctx : Noun} (hc : slot? 1048575 ctx = some layer2)
    (axe : Nat) (s : LS) (h0 : axe ≠ 0) (hnz : ∀ y ∈ HoonSet.toList s, y ≠ 0) (B L : Noun) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C in.run.battery (C (C bp (C (A 0) (C B (C (C (A axe) L) ctx)))) (C in.battery (C (HoonSet.toNoun s) layer2))))
      in.run.battery = some (Tone.zero (HoonSet.toNoun (setRun (pegF axe) s))) := by
  subst hbp
  exact runIn_l2 lib (pegF axe) rfl
    (fun y hy gul tr => minkR_of_nock lib gul tr (fs_peg_gate hc B L axe y (Nat.pos_of_ne_zero h0) (Nat.pos_of_ne_zero (hnz y hy)))) gul tr

end Link
end Formalization

#print axioms Formalization.Link.fromSureS_nz
#print axioms Formalization.Link.lfs_empty
#print axioms Formalization.Link.lfs_run
