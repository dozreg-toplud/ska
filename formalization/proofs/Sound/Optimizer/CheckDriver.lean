import proofs.Sound.Optimizer.OptTrimSim
import proofs.Sound.Optimizer.OptTrimBr
import proofs.Sound.Optimizer.OptAliasStatic
import proofs.Sound.Optimizer.OptAliasSSAOnce
import proofs.Sound.Optimizer.OptAliasPlain
import proofs.Sound.Optimizer.OptAliasPlainDriver
import proofs.Sound.Optimizer.OptInOK
import proofs.Sound.Optimizer.OptRetsPasses
import proofs.Sound.Optimizer.OptSwitchWalkAll

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# `+optimize` keeps the code, the trim pass a field

The trim pass needs no invariant of the blocks (`trim_keeps`).  The driver is stated for any trim pass with
`TrimField`:

* **`driverHypK_of`**: every field of `DriverHyp` at the invariant of TOTALITY (`TotInv`, the block invariant with no
  clause on the trace hints, which `proofs/Total` proves of every cache entry) and the clause of products in parts
  (`RetsWf R s`, `proofs/Model/Ska/RtlBehind.lean`), with the contract `KeepsB`, for a
  `Passes` whose trim pass is ANY function with `TrimField`: the five passes other than the trim pass keep the code
  under these two alone (their lemmas never read the bracket), and every pass keeps `RetsWf R s`
  (`OptRetsPasses.lean`, `OptSwitchRets.lean`).  The clause is needed: a pass that drops an op or joins two bodies
  is wrong on code where a `%rtl` stands apart from its call.
* **`optimize_retsWf_trimField`**: `+optimize` keeps `RetsWf R s`.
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

/-- What the driver asks of a trim pass, at the invariant of totality and the clause of products in parts. -/
def TrimField (trim : Map Blob → List Nat → Map (List Nat) → Option (Map Blob)) : Prop :=
  ∀ (R : Shapes) (s : Rets) bl topo rev bl', TotInv bl → RetsWf R s bl → TopoInvR bl topo rev →
    trim bl topo rev = some bl' → KeepsB bl bl' ∧ TotInv bl' ∧ RetsWf R s bl' ∧ TopoInvR bl' topo rev

/-- **Every field of `DriverHyp` at `TotInv` and `RetsWf R s` with the contract `KeepsB`**, the trim pass any
function with `TrimField`: the five other passes keep the code under the invariant of totality and the clause of
products in parts, and every pass keeps the clause. -/
theorem driverHypK_of {fuel sfuel : Nat} {P : Passes Map} {pick : List Nat → Nat}
    (hpick : ∀ l : List Nat, l ≠ [] → pick l ∈ l) (ha : P.alias = aliasM pick)
    (hsw : P.switch = switchChains sfuel) (hT : TrimField P.trim) (R : Shapes) (s : Rets) :
    DriverHyp fuel P (fun bl => TotInv bl ∧ RetsWf R s bl) TopoInvR :=
  have D : DriverHyp fuel (⟨P.alias, trimTraceHints, P.switch⟩ : Passes Map) TotInv TopoInvR (fun _ _ => True) :=
    driverTot_of hpick ha rfl
  { topo := fun bl topo hb h => D.topo bl topo hb.1 h
    hops := fun bl topo rev ch bl' hb hi h => by
      obtain ⟨-, d, t⟩ := D.hops bl topo rev ch bl' hb.1 hi h
      exact ⟨(hops_fieldD hb.1.1.1 hi.1 h).1 (RetsWf.rtlHead hb.2),
        ⟨d, hops_retsWf hi.1.1.1 hi.1.1.2.1 h hb.2⟩, t⟩
    rub := fun bl topo rev ch bl' hb h => by
      obtain ⟨-, d, t⟩ := D.rub bl topo rev ch bl' hb.1 h
      exact ⟨(rub_fieldD (topo := topo) (rev := rev) hb.1.1.1 h).1, ⟨d, rub_retsWf h hb.2⟩, t⟩
    middle := fun bl topo rev ch bl' hb h => by
      obtain ⟨-, d, t⟩ := D.middle bl topo rev ch bl' hb.1 h
      exact ⟨(middle_fieldD (topo := topo) (rev := rev) hb.1.1.1 h).1, ⟨d, mid_retsWf h hb.2⟩, t⟩
    alias := fun n bl topo rev f bl' hb hi h => by
      obtain ⟨-, d, t⟩ := D.alias n bl topo rev f bl' hb.1 hi h
      rw [ha] at h
      exact ⟨alias_keepsB hpick (dInvR_dInvS hb.1) hi (RetsWf.rtlAdj hb.2) h, ⟨d, alias_retsWf h hb.2⟩, t⟩
    trim := fun bl topo rev bl' hb hi h => by
      obtain ⟨k, d, w, t⟩ := hT R s bl topo rev bl' hb.1 hb.2 hi h
      exact ⟨k, ⟨d, w⟩, t⟩
    dead := fun bl topo rev bl' hb hi h => by
      obtain ⟨-, d, t⟩ := D.dead bl topo rev bl' hb.1 hi h
      exact ⟨fun c hc => by subst hc; exact dead_keeps c hi.1.1 (RetsWf.rtlAdj hb.2) h,
        ⟨d, dead_retsWf h hb.2⟩, t⟩
    switch := fun bl bl' hb h => by
      rw [hsw] at h; exact switch_field (switchKeepsM sfuel) bl bl' R s hb.1.1.1 hb.2 h }

/-- **`+optimize` keeps the code on blocks with `TotInv` that are well-formed as to products in parts**, the
trim pass any function with `TrimField`. -/
theorem optimize_keeps_trimField {fuel sfuel : Nat} {P : Passes Map} {pick : List Nat → Nat}
    (hpick : ∀ l : List Nat, l ≠ [] → pick l ∈ l) (ha : P.alias = aliasM pick)
    (hsw : P.switch = switchChains sfuel) (hT : TrimField P.trim) {s s' : Straight Map}
    (hb : TotInv s.blocks) {R : Shapes} {r : Rets} (hw : RetsWf R r s.blocks)
    (h : optimizeF fuel P s = some s') : Keeps s s' :=
  optimize_keeps (driverHypK_of hpick ha hsw hT R r) ⟨hb, hw⟩ h

/-- **`+optimize` keeps the clause of products in parts**: the code it returns is well-formed against the same
table of shapes and for the same shape of the function. -/
theorem optimize_retsWf_trimField {fuel sfuel : Nat} {P : Passes Map} {pick : List Nat → Nat}
    (hpick : ∀ l : List Nat, l ≠ [] → pick l ∈ l) (ha : P.alias = aliasM pick)
    (hsw : P.switch = switchChains sfuel) (hT : TrimField P.trim) {s s' : Straight Map}
    (hb : TotInv s.blocks) {R : Shapes} {r : Rets} (hw : RetsWf R r s.blocks)
    (h : optimizeF fuel P s = some s') : RetsWf R r s'.blocks := by
  simp only [optimizeF, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨s1, h1, bl, hsw', rfl⟩ := h
  obtain ⟨-, j1⟩ := optLoop_keeps (driverHypK_of hpick ha hsw hT R r) fuel s s1 ⟨hb, hw⟩ h1
  rw [hsw] at hsw'
  exact switchChains_retsWf hsw' j1.2

end Gen

end Opt
end SkaModel
end Formalization
