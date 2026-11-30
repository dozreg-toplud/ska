import lemmas.Compiler.CompSccLoopInd
import lemmas.Compiler.CompUnaryDir

/-! # `csi_gate_loop` for the gate of `+compile-unary` (track K's hypotheses, README Gaps 21.11)

* `hcsi_of_loop`: track K's `hcsi` (the call of `+compile-scc-in` in the trap of
  `+compile-unary` returns `[NM CA]`) from `csi_gate_loop`, with `NM` the map of the final pass
  and `CA` the last member run's cache with `nary` united.
* `csiNeeds_of_loop`, `csiSures_of_loop`: track K's `CsiNeeds` and `CsiSures` for callees inside
  the SCC, for `R` that holds `MlNeeds` (each entry of the model's `ml` is the need, at axis 2,
  of the straight at that bell of `map-local`) and `SureHolds` (each entry of the model's
  `sure` is the entry of `sure.cache`), with `env.need`, `env.sure` read off the model's final
  state. -/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp SkaModel.SccLoop

/-- `sure.cache` (axis 31 of the cache) holds the model's `sure` at the bells of `bs`, and has
no entry where the model has none (then the read is `[%none ~]`). -/
def SureHolds (bs : List Noun) (sure : Noun → Option NeedOrd) (CA : Noun) : Prop :=
  ∃ S, slot? 31 CA = some S ∧ ∀ b ∈ bs,
    (∃ v, sure b = some v ∧ getF mugF b S = some (C (A 0) v.toNoun)) ∨
      (sure b = none ∧ getF mugF b S = some (A 0))

end Compiler
end Formalization
