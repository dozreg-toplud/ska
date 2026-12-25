import proofs.Sound.Optimizer.SoftHintBr
import proofs.Sound.Optimizer.OptTrimSim
import proofs.Sound.Optimizer.OptTrimBr
import proofs.Sound.Optimizer.OptAliasStatic
import proofs.Sound.Optimizer.OptAliasSSAOnce
import proofs.Sound.Optimizer.OptAliasPlain
import proofs.Sound.Optimizer.OptAliasPlainDriver
import proofs.Sound.Optimizer.OptTrimCheck
import proofs.Sound.Optimizer.OptInOK

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# `+optimize` keeps the code where the check of the bracket passes

No invariant of the blocks stated on keys and counts gives, behind `+alias`, the bracket that the trim step needs.  This file takes the bracket out of the invariant of the driver:

* **`driverHypK_of`**: every field of `DriverHyp` at the invariant of TOTALITY (`TotInv`, the block invariant with no
  clause on the trace hints, which `proofs/Total` proves of every cache entry) with the contract `KeepsB`, for a
  `Passes` whose trim pass is ANY function with `TrimField`: the five passes other than the trim pass keep the code
  under `TotInv` alone (their lemmas never read the bracket).
* **`trim_keeps_checkR`**: `+trim-trace-hints` keeps the code where `brCheck` passes on its input, at the keys it keeps.
* **`TrimField`**: what the driver asks of the trim pass.  **`optimize_keeps_trimField`**: with it, `+optimize`
  `Keeps` a straight that has `TotInv`.  The pass that the model names (`trimGuard`) has it: `GuardDriver.lean`.

WHERE THE CHECK SITS (by reading `optimizeOnce`, `proofs/Sound/Optimizer/OptDriver.lean`, and `+optimize-once`): one call of the trim
pass per round, on the blocks that `+alias` returns, at the `topo` of the round's cleanup loop filtered to the
blocks that are left and its `+rev-cfg`.  In the first round these are the blocks behind the cleanup loop and
`+alias`; in a later round also behind the trim pass, `+remove-dead-code` and the three cleanup passes of the
round before.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Opt

open Nock Formalization.SkaModel.Raw.RawStGenCheck

section Gen
variable {Map : Type → Type} [HoonMap Map] [MapKeys Map]

/-- **`+trim-trace-hints` keeps the code where the check of the bracket passes**, at a `rev` of the driver (`TopoInv`),
the form the driver field reads. -/
theorem trim_keeps_checkR {c : Straight Map} {topo : List Nat} {rev : Map (List Nat)} {bl' : Map Blob}
    (hi : TopoInv c.blocks topo rev) (hc : brCheck (Glue.keptW c.blocks topo rev) c.blocks topo = true)
    (h : trimTraceHints c.blocks topo rev = some bl') : Keeps c (withBlocks c bl') := by
  obtain ⟨K, hK⟩ := brCheck_sound hi.1 hc
  refine trim_keepsE c hi.1 hi.2 hK (fun uf hu k hk => ?_) h
  have hk' : Glue.keptW c.blocks topo rev k = true := hk
  unfold Glue.keptW at hk'
  rw [hu] at hk'
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hk'
  exact hk'

/-- What the driver asks of a trim pass, at the invariant of totality. -/
def TrimField (trim : Map Blob → List Nat → Map (List Nat) → Option (Map Blob)) : Prop :=
  ∀ bl topo rev bl', TotInv bl → TopoInvR bl topo rev → trim bl topo rev = some bl' →
    KeepsB bl bl' ∧ TotInv bl' ∧ TopoInvR bl' topo rev

/-- **Every field of `DriverHyp` at `TotInv` with the contract `KeepsB`**, the trim pass any function with
`TrimField`: the five other passes keep the code under the invariant of totality alone. -/
theorem driverHypK_of {fuel sfuel : Nat} {P : Passes Map} {pick : List Nat → Nat}
    (hpick : ∀ l : List Nat, l ≠ [] → pick l ∈ l) (ha : P.alias = aliasM pick)
    (hsw : P.switch = switchChains sfuel) (hT : TrimField P.trim) : DriverHyp fuel P TotInv TopoInvR :=
  have D : DriverHyp fuel (⟨P.alias, trimTraceHints, P.switch⟩ : Passes Map) TotInv TopoInvR (fun _ _ => True) :=
    driverTot_of hpick ha rfl
  { topo := D.topo
    hops := fun bl topo rev ch bl' hb hi h => by
      obtain ⟨-, d, t⟩ := D.hops bl topo rev ch bl' hb hi h
      exact ⟨(hops_fieldD hb.1.1 hi.1 h).1, d, t⟩
    rub := fun bl topo rev ch bl' hb h => by
      obtain ⟨-, d, t⟩ := D.rub bl topo rev ch bl' hb h
      exact ⟨(rub_fieldD (topo := topo) (rev := rev) hb.1.1 h).1, d, t⟩
    middle := fun bl topo rev ch bl' hb h => by
      obtain ⟨-, d, t⟩ := D.middle bl topo rev ch bl' hb h
      exact ⟨(middle_fieldD (topo := topo) (rev := rev) hb.1.1 h).1, d, t⟩
    alias := fun n bl topo rev f bl' hb hi h => by
      obtain ⟨-, d, t⟩ := D.alias n bl topo rev f bl' hb hi h
      rw [ha] at h
      exact ⟨alias_keepsB hpick (dInvR_dInvS hb) hi h, d, t⟩
    trim := fun bl topo rev bl' hb hi h => hT bl topo rev bl' hb hi h
    dead := fun bl topo rev bl' hb hi h => by
      obtain ⟨-, d, t⟩ := D.dead bl topo rev bl' hb hi h
      exact ⟨fun c hc => by subst hc; exact dead_keeps c hi.1.1 h, d, t⟩
    switch := fun bl bl' hb h => by rw [hsw] at h; exact switch_field (switchKeepsM sfuel) bl bl' hb.1.1 h }

/-- **`+optimize` keeps the code on blocks with `TotInv`**, the trim pass any function with `TrimField`. -/
theorem optimize_keeps_trimField {fuel sfuel : Nat} {P : Passes Map} {pick : List Nat → Nat}
    (hpick : ∀ l : List Nat, l ≠ [] → pick l ∈ l) (ha : P.alias = aliasM pick)
    (hsw : P.switch = switchChains sfuel) (hT : TrimField P.trim) {s s' : Straight Map}
    (hb : TotInv s.blocks) (h : optimizeF fuel P s = some s') : Keeps s s' :=
  optimize_keeps (driverHypK_of hpick ha hsw hT) hb h

end Gen

end Opt
end SkaModel
end Formalization
