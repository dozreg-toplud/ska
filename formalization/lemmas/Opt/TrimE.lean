import lemmas.Glue.SoftHintBr
import lemmas.Ska.OptBrUDriver
import lemmas.Ska.OptTrimCheck

/-!
# (BR): the trim step under the weak bracket is a theorem (track OPT, run three)

Track SH1's named premise `Glue.TrimKeepsBrE` (`lemmas/Glue/SoftHintBr.lean`): `+trim-trace-hints` keeps the code
on a straight whose trace hints are bracketed up to the keys the pass KEEPS there (`keptW`: unsafe after the walk,
or opened by no op).  It is `trim_keepsE` (`lemmas/Ska/OptTrimSim.lean`: the simulation on the stack read by
`eraseOp E`, with the walk's `trimWalk_safeE`, `lemmas/Ska/OptTrimWalk.lean`) at `E := keptW`.

* **`trimKeepsBrE : Glue.TrimKeepsBrE`**.
* **`trim_keeps_brW`**: under `Glue.BrW c.blocks` (at every `topo` with `TopoOK`, a stack per block up to the keys
  the pass keeps there), the trim step `Keeps`.  No premise.

THE INVARIANT CARRIED THROUGH `+optimize` is not `Glue.BrW` (its set of keys is computed by the walk of the pass)
but `BrU` of `lemmas/Ska/OptTrimCnt.lean` (the bracket up to keys that are not count-safe; `trim_keeps_brU`,
over the walk fact `trimWalk_cnt`).  `lemmas/Ska/OptBrUDriver.lean`: the five passes other than `+alias` keep
`BrU` (theorems), and `optimize_keeps_brU`: `+optimize` keeps the code on blocks with `DInvR bl BrU`, from the
statement `AliasBrU` (`+alias` keeps `BrU`), which is FALSE (run four: `AliasBrUFalse.not_aliasBrU`,
`lemmas/Ska/OptAliasBrUFalse.lean`), so that road is closed: no invariant of the blocks stated on keys and counts
gives the bracket up to the kept keys behind `+alias`.

* **`trim_keeps_check`** (run four): the bracket DECIDED where the pass runs.  If `brCheck` (`lemmas/Ska/
  OptTrimCheck.lean`) passes at the keys the pass keeps, the trim step `Keeps`, on every block with a good `topo`.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Opt

open Nock

variable {Map : Type → Type} [HoonMap Map] [MapKeys Map]

/-- **The preservation of `+trim-trace-hints` under the weak bracket**, the frames of the keys the pass keeps
read as frames without key. -/
theorem trimKeepsBrE : Glue.TrimKeepsBrE (Map := Map) := by
  intro c topo bl' K ht TB h
  refine trim_keepsE c ht (fun _ _ _ ho hb hj => revCfg_mem ho hb hj) TB (fun uf hu k hk => ?_) h
  have hk' : Glue.keptW c.blocks topo (revCfg c.blocks topo) k = true := hk
  unfold Glue.keptW at hk'
  rw [hu] at hk'
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hk'
  exact hk'

/-- **The trim step keeps the code under `Glue.BrW`.** -/
theorem trim_keeps_brW {c : Straight Map} {topo : List Nat} {bl' : Map Blob} (hb : Glue.BrW c.blocks)
    (ht : TopoOK c.blocks topo) (h : trimTraceHints c.blocks topo (revCfg c.blocks topo) = some bl') :
    Keeps c (withBlocks c bl') :=
  Glue.trim_keeps_brW trimKeepsBrE hb ht h

/-- **The trim step keeps the code where the check of the bracket passes** (`brCheck` at the keys the pass keeps,
`lemmas/Ska/OptTrimCheck.lean`).  No invariant of the blocks is asked: `TopoOK` and the check. -/
theorem trim_keeps_check {c : Straight Map} {topo : List Nat} {bl' : Map Blob} (ht : TopoOK c.blocks topo)
    (hc : brCheck (Glue.keptW c.blocks topo (revCfg c.blocks topo)) c.blocks topo = true)
    (h : trimTraceHints c.blocks topo (revCfg c.blocks topo) = some bl') : Keeps c (withBlocks c bl') :=
  let ⟨K, hK⟩ := brCheck_sound ht hc
  trimKeepsBrE c topo bl' K ht hK h

end Opt
end SkaModel
end Formalization

#check @Formalization.SkaModel.Opt.trim_keeps_ofE
#check @Formalization.SkaModel.Opt.trim_keepsE
#check @Formalization.SkaModel.Opt.trimWalk_safeE
#check @Formalization.SkaModel.Opt.trimKeepsBrE
#print axioms Formalization.SkaModel.Opt.trim_keeps_ofE
#print axioms Formalization.SkaModel.Opt.trimWalk_safeE
#print axioms Formalization.SkaModel.Opt.trimKeepsBrE
#print axioms Formalization.SkaModel.Opt.trim_keeps_brW
#check @Formalization.SkaModel.Opt.trim_keeps_check
#print axioms Formalization.SkaModel.Opt.trim_keeps_check
