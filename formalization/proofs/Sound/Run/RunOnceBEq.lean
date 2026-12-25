import proofs.Sound.Run.RunOnceB
import proofs.Sound.Run.RunViewOfOnce

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # `RawOnceB` is `RawOnce`

`RawOnceB s` (`RunOnceB.lean`, below the laws) is the text that the walk's lemmas use for the single assignment of the raw
blocks; `RawOnce s = OnceAll (HoonMap.get s.g.blocks)` (`RunViewOf.lean`) is above the laws.  The two are one
statement: `rawOnceB_iff`, by V's `onceAll_of_blocks`, `OnceAll.blk` and `OnceAll.apart` (`RunViewOfOnce.lean`) and
nothing else.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec

/-- **`RawOnceB` and `RawOnce` are one statement.** -/
theorem rawOnceB_iff (s : GenSf TM) : RawOnceB s ↔ RawOnce s :=
  ⟨fun h => onceAll_of_blocks (fun o b hb => h.blk o b hb)
      (fun o o' b b' ho hb hb' r hr hr' => ho (h.apart r o o' b b' hb hb' hr hr')),
    fun h => ⟨fun _ _ hb => OnceAll.blk h hb, fun r o o' b b' hb hb' hr hr' =>
      Classical.byContradiction fun ho => OnceAll.apart h ho hb hb' r hr hr'⟩⟩

end Formalization.SkaModel.Total
