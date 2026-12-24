import lemmas.Opt.TrimE
import lemmas.Opt.OptInOK

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# `+optimize` keeps the code where the check of the bracket passes (track OPT, run four, 2026-12-23)

No invariant of the blocks stated on keys and counts gives, behind `+alias`, the bracket that the trim step needs
(`lemmas/Ska/OptAliasBrUFalse.lean`).  This file takes the bracket out of the invariant of the driver:

* **`driverHypK_of`**: every field of `DriverHyp` at the invariant of TOTALITY (`TotInv`, the block invariant with
  no clause on the trace hints, which track TOT proves of every cache entry) with the contract `KeepsB`, for a
  `Passes` whose trim pass is ANY function with `TrimField`: the five passes other than the trim pass keep the code
  under `TotInv` alone (their lemmas never read the bracket).
* **`trim_keeps_checkR`**, `trimChk`, **`trimField_chk`**: the trim pass of today's model, made to FAIL where
  `brCheck` at the keys it keeps does not pass, has `TrimField`.  `trimChk` models no Hoon: it is the way to say
  "the check passes at every call of the trim pass" as one equation.
* **`optimize_keeps_chk`**: on blocks with `TotInv`, where `+optimize` with `trimChk` returns, it keeps the code.
* **`ChkArm s`** (STATED, the target of a proof with no change of the compiler): wherever the arm of the poke
  model returns on `s`, it returns the same with `trimChk`, that is, at the input of EVERY call of
  `+trim-trace-hints` inside `+optimize` of `s` the check passes.  **`optOK_keeps_chk`**: `Total.OptOK s` and
  `ChkArm s` give `Keeps`.

WHERE THE CHECK SITS (by reading `optOnce`, `lemmas/Ska/OptDriver.lean`, and `+optimize-once`): one call of the trim
pass per round, on the blocks that `+alias` returns, at the `topo` of the round's cleanup loop filtered to the
blocks that are left and its `+rev-cfg`.  In the first round these are the blocks behind the cleanup loop and
`+alias`; in a later round also behind the trim pass, `+remove-dead-code` and the three cleanup passes of the
round before.  So `ChkArm s` is a statement about what all six passes do to `s`, round after round.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Opt

open Nock Formalization.SkaModel.Raw.RawStGenCheck

section Gen
variable {Map : Type → Type} [HoonMap Map] [MapKeys Map]

/-- `trim_keeps_check` at a `rev` of the driver (`TopoInv`), the form the driver field reads. -/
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

/-- Today's trim pass, FAILING where the check of the bracket at the keys it keeps does not pass.  No model of
Hoon: with it "the check passes at every call" is "the driver returns". -/
def trimChk (bl : Map Blob) (topo : List Nat) (rev : Map (List Nat)) : Option (Map Blob) :=
  if brCheck (Glue.keptW bl topo rev) bl topo = true then trimTraceHints bl topo rev else none

/-- **`trimChk` has `TrimField`**: `Keeps` by the check, the invariants as of the trim pass. -/
theorem trimField_chk : TrimField (Map := Map) trimChk := by
  intro bl topo rev bl' hb hi h
  unfold trimChk at h
  split at h
  · rename_i hc
    have D := (driverTot_of (Map := Map) (fuel := 0)
      (P := ⟨aliasM (fun l => l.headD 0), trimTraceHints, fun _ => none⟩) headD_mem rfl rfl).trim
      bl topo rev bl' hb hi h
    exact ⟨fun c hcb => by subst hcb; exact trim_keeps_checkR hi.1 hc h, D.2⟩
  · cases h

/-- The passes with the trim pass checked. -/
def Passes.chk (P : Passes Map) : Passes Map := ⟨P.alias, trimChk, P.switch⟩

/-- **Where `+optimize` with the checked trim pass returns, it keeps the code**, on blocks with `TotInv`. -/
theorem optimize_keeps_chk {fuel sfuel : Nat} {P : Passes Map} {pick : List Nat → Nat}
    (hpick : ∀ l : List Nat, l ≠ [] → pick l ∈ l) (ha : P.alias = aliasM pick)
    (hsw : P.switch = switchChains sfuel) {s s' : Straight Map}
    (hb : TotInv s.blocks) (h : optimizeF fuel P.chk s = some s') : Keeps s s' :=
  optimize_keeps_trimField (P := P.chk) hpick ha hsw trimField_chk hb h

end Gen

/-- **The check passes at every call of the trim pass inside `+optimize` of `s`** (STATED; what a proof with no
change of the compiler owes of every cache entry): wherever the arm of the poke model returns on `s`, the driver
with the checked trim pass returns the same. -/
def ChkArm (s : Straight TM) : Prop :=
  ∀ F sf s', optimizeF F (Total.passesH sf) s = some s' → optimizeF F (Total.passesH sf).chk s = some s'

/-- **The arm of the poke model keeps the code** on a straight with `OptOK` (track TOT's invariant) and `ChkArm`. -/
theorem optOK_keeps_chk {s s' : Straight TM} (h : Total.OptOK s) (hc : ChkArm s)
    (ho : Total.optArm Total.passesH s = some s') : Keeps s s' := by
  obtain ⟨ρ, L, hI, hJ, hR⟩ := h
  obtain ⟨F, sf, h⟩ := optArm_some ho
  exact optimize_keeps_chk (P := Total.passesH sf) (sfuel := sf) Total.pickH_mem (by rw [passesH_eq]) (by rw [passesH_eq])
    ⟨⟨hJ.1.1, trivial⟩, defFirst_same hJ.2.1, hJ.2.2.1, hJ.2.2.2⟩ (hc F sf s' h)

end Opt
end SkaModel
end Formalization

#check @Formalization.SkaModel.Opt.driverHypK_of
#check @Formalization.SkaModel.Opt.optimize_keeps_trimField
#check @Formalization.SkaModel.Opt.trimField_chk
#check @Formalization.SkaModel.Opt.optimize_keeps_chk
#check @Formalization.SkaModel.Opt.optOK_keeps_chk
#print axioms Formalization.SkaModel.Opt.driverHypK_of
#print axioms Formalization.SkaModel.Opt.trimField_chk
#print axioms Formalization.SkaModel.Opt.optimize_keeps_chk
#print axioms Formalization.SkaModel.Opt.optOK_keeps_chk
