import lemmas.RunS.RunOnceB
import lemmas.RunS.RunViewOfOnce

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # `RawOnceB` is track V's `RawOnce` (track RN1, run forty-seven, 2026-12-23)

`RawOnceB s` (`RunOnceB.lean`, below the laws) is the text of the walk's kit for the single assignment of the raw
blocks; track V's `RawOnce s = OnceAll (HoonMap.get s.g.blocks)` (`RunViewOf.lean`) is above the laws.  The two
are one statement: `rawOnceB_iff`, by V's `onceAll_of_blocks`, `OnceAll.blk` and `OnceAll.apart`
(`RunViewOfOnce.lean`) and nothing else.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec

/-- **`RawOnceB` and track V's `RawOnce` are one statement.** -/
theorem rawOnceB_iff (s : GenSf TM) : RawOnceB s ↔ RawOnce s :=
  ⟨fun h => onceAll_of_blocks (fun o b hb => h.blk o b hb)
      (fun o o' b b' ho hb hb' r hr hr' => ho (h.apart r o o' b b' hb hb' hr hr')),
    fun h => ⟨fun _ _ hb => OnceAll.blk h hb, fun r o o' b b' hb hb' hr hr' =>
      Classical.byContradiction fun ho => OnceAll.apart h ho hb hb' r hr hr'⟩⟩

#print axioms rawOnceB_iff

end Formalization.SkaModel.Total
