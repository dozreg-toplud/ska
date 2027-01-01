import proofs.Total.OptCarry.OptLinkTotalReads

/-!
# The passes of `+optimize` keep "a register that is read is defined"

`readsKeep_of`: `ReadsKeep` for the passes of the Hoon at the block invariant, from the per-pass facts of
`OptLinkTotalReads.lean` (`hops_reads`, `rub_reads`, `mid_reads`, `trim_reads`, `dead_reads`) and, for `+alias`,
`aliasReadsN` (`OptLinkTotalAvail.lean`).
-/

namespace Formalization
namespace SkaModel
namespace TotOpt
open Formalization.Compiler

open Nock SkaModel Opt Comp Raw Pill Hoon

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

section
variable {Map : Type → Type} [HoonMap Map] [MapKeys Map]

/-- **`ReadsKeep` for the passes of the Hoon** at `DInvR` with any clause `Br`
on the trace hints, given that `+alias` keeps `ReadsIn` there (`hA`, which
`aliasReadsN` proves for every `Br`). -/
theorem readsKeep_of {pick : List Nat → Nat} {Br : Map Blob → Prop}
    (hA : ∀ N (bl : Map Blob) topo rev f bl', DInvR bl Br → TopoInvR bl topo rev → ReadsIn N bl →
      aliasM pick N bl rev topo = some (f, bl') → ReadsIn N bl') (sfuel N : Nat) :
    ReadsKeep (Map := Map) ⟨aliasM pick, trimTraceHints, Opt.switchChains sfuel⟩ N (fun bl => DInvR bl Br) (ReadsIn N) where
  hops := fun _ _ _ _ _ _ hJ hT hR h => hops_reads hT.1.1.1 hT.1.1.2.1 hJ.2.1 h hR
  rub := fun _ _ _ _ hR h => rub_reads h hR
  middle := fun _ _ _ _ _ hR h => mid_reads h hR
  alias := fun bl topo rev f bl' hJ hT hR h => hA N bl topo rev f bl' hJ hT hR h
  trim := fun _ _ rev _ _ _ hR h => trim_reads (rev := rev) h hR
  dead := fun _ _ _ _ hJ hT hR h => dead_reads hT.1.1 h hJ.2.1 hR

end

section
variable {S : Type} [HoonSet S]

end

end TotOpt
end SkaModel
end Formalization
