import proofs.Sound.Optimizer.GapStatic
import proofs.Sound.Optimizer.CheckDriver

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# `+optimize` with the trim pass keeps the code, no premise on the trace hints

The trim pass `trimGuard` (`proofs/Sound/Optimizer/OptTrim.lean`: `+trim-trace-hints`, which gives up where the
frames of its input do not pair) keeps the code with no premise on the blocks.  So:

* **`trimGuard_keeps`**: the pass keeps the code on every blocks with a good `topo`, NO invariant of the blocks
  (`trim_keeps`).
* **`trimField_guard`**: it has the field the driver asks of a trim pass (`TrimField`).
* **`optOK_keeps_guard`**: for passes `Ps` whose `+alias` is `aliasM pick` at a `pick` that picks a member, whose trim
  pass is `trimGuard`, whose `+switch-chains` is the model's: where the arm of the poke model returns on a straight
  with `Total.OptOK` (the input invariant of `+optimize`, `proofs/Total`), it keeps the code.
* **`keepsCache_guard : KeepsCacheG Ps pk`**: the statement of `KeepsCache` at such passes, A THEOREM.  **`keepsCache_of_passes`**: `KeepsCache pk` itself from the one equation `(Total.passesH sf).trim =
  trimGuard`, which is `rfl` (`passesH` names the checked pass).
* **`keepsCache : KeepsCache pk`**: (BR) IS A THEOREM, for every `pk`.
  `proofs/Sound/Optimizer/GapOpt.lean` reads it.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Opt

open Nock Formalization.SkaModel.Raw.RawStGenCheck

section Gen
variable {Map : Type → Type} [HoonMap Map] [MapKeys Map]

/-- **The trim pass keeps the code**, on every blocks with a good `topo` and `rev`: no invariant of the blocks. -/
theorem trimGuard_keeps {c : Straight Map} {topo : List Nat} {rev : Map (List Nat)} {bl' : Map Blob}
    (hi : TopoInv c.blocks topo rev) (hadj : ∀ o b, HoonMap.get c.blocks o = some b → rtlAdj b.body = true)
    (h : trimGuard c.blocks topo rev = some bl') : Keeps c (withBlocks c bl') :=
  trim_keeps c hi.1 hadj h

/-- **`trimGuard` has `TrimField`**: `Keeps` with no invariant, the invariants of totality as of
`trimTraceHints`. -/
theorem trimField_guard : TrimField (Map := Map) trimGuard := by
  intro R s bl topo rev bl' hb hw hi h
  refine ⟨fun c hcb => by subst hcb; exact trimGuard_keeps hi.1 (RetsWf.rtlAdj hw) h, ?_⟩
  have ht : trimTraceHints bl topo rev = some bl' := h
  obtain ⟨d, t⟩ := ((driverTot_of (Map := Map) (fuel := 0)
    (P := ⟨aliasM (fun l => l.headD 0), trimTraceHints, fun _ => none⟩) headD_mem rfl rfl).trim
    bl topo rev bl' hb hi ht).2
  exact ⟨d, trim_retsWf ht hw, t⟩

/-- **`+optimize` with the checked trim pass keeps the code** on blocks with `TotInv` that are well-formed as to
products in parts. -/
theorem optimize_keeps_guard {fuel sfuel : Nat} {P : Passes Map} {pick : List Nat → Nat}
    (hpick : ∀ l : List Nat, l ≠ [] → pick l ∈ l) (ha : P.alias = aliasM pick) (ht : P.trim = trimGuard)
    (hsw : P.switch = switchChains sfuel) {s s' : Straight Map}
    (hb : TotInv s.blocks) {R : Shapes} {r : Rets} (hw : RetsWf R r s.blocks)
    (h : optimizeF fuel P s = some s') : Keeps s s' :=
  optimize_keeps_trimField hpick ha hsw (ht ▸ trimField_guard) hb hw h

/-- **`+optimize` with the checked trim pass keeps the clause of products in parts.** -/
theorem optimize_retsWf_guard {fuel sfuel : Nat} {P : Passes Map} {pick : List Nat → Nat}
    (hpick : ∀ l : List Nat, l ≠ [] → pick l ∈ l) (ha : P.alias = aliasM pick) (ht : P.trim = trimGuard)
    (hsw : P.switch = switchChains sfuel) {s s' : Straight Map}
    (hb : TotInv s.blocks) {R : Shapes} {r : Rets} (hw : RetsWf R r s.blocks)
    (h : optimizeF fuel P s = some s') : RetsWf R r s'.blocks :=
  optimize_retsWf_trimField hpick ha hsw (ht ▸ trimField_guard) hb hw h

end Gen

/-- What `optOK_keeps_guard` asks of the passes of the arm: `+alias` at a pick that picks a member, the checked
trim pass, the model's `+switch-chains`. -/
def GuardPasses (Ps : Nat → Passes TM) : Prop :=
  ∀ sf, ∃ pick : List Nat → Nat, (∀ l : List Nat, l ≠ [] → pick l ∈ l) ∧ (Ps sf).alias = aliasM pick ∧
    (Ps sf).trim = trimGuard ∧ (Ps sf).switch = switchChains sf

/-- **The arm of the poke model with the checked trim pass keeps the code** on a straight with `OptOK` (its
last clause: the code is well-formed as to products in parts, `RetsAnn`). -/
theorem optOK_keeps_guard {Ps : Nat → Passes TM} (hP : GuardPasses Ps) {s s' : Straight TM}
    (h : Total.OptOK s) (ho : Total.optArm Ps s = some s') : Keeps s s' := by
  obtain ⟨⟨ρ, L, hI, hJ, hR⟩, R, r, hw⟩ := h
  obtain ⟨F, sf, h⟩ := optArm_some ho
  obtain ⟨pick, hpick, ha, ht, hsw⟩ := hP sf
  exact optimize_keeps_guard hpick ha ht hsw
    ⟨⟨hJ.1.1, trivial⟩, defFirst_same hJ.2.1, hJ.2.2.1, hJ.2.2.2⟩ hw h

/-- **The arm of the poke model keeps the clause of products in parts.** -/
theorem optOK_retsAnn_guard {Ps : Nat → Passes TM} (hP : GuardPasses Ps) {s s' : Straight TM}
    (h : Total.OptOK s) (ho : Total.optArm Ps s = some s') : RetsAnn s' := by
  obtain ⟨⟨ρ, L, hI, hJ, hR⟩, R, r, hw⟩ := h
  obtain ⟨F, sf, h⟩ := optArm_some ho
  obtain ⟨pick, hpick, ha, ht, hsw⟩ := hP sf
  exact ⟨R, r, optimize_retsWf_guard hpick ha ht hsw
    ⟨⟨hJ.1.1, trivial⟩, defFirst_same hJ.2.1, hJ.2.2.1, hJ.2.2.2⟩ hw h⟩

namespace QRetO

open Formalization.SkaModel.Total
open Formalization.SkaModel.PokeM Formalization.SkaModel.Ana Formalization.SkaModel.Bake
open Formalization.SkaModel.QRet Formalization.SkaModel.PokeF
open Formalization.SkaModel.Raw Formalization.SkaModel.RunSpec Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon Formalization.Compiler Formalization.SkaModel.Comp
open Formalization.SkaModel.Total.OptP Formalization.Pill

variable {M : Type → Type → Type} [Treap M] {H : Type}

/-- The statement of `KeepsCache` at the passes `Ps` of the arm (`KeepsCache pk` is `KeepsCacheG passesH pk`). -/
def KeepsCacheG (Ps : Nat → Passes TM) (pk : StX M H → Ovum → Option (Prod TM × StX M H)) : Prop :=
  ∀ st, InvGL (M := M) (H := H) libT pk st ∧ StaticX st → ∀ b c c',
    Treap.get st.cache.mono b = some c ∨ Treap.get st.cache.nary b = some c →
    optArm Ps c = some c' → Keeps c c'

/-- **(BR) at passes with the checked trim pass: a theorem, no premise on the trace hints.** -/
theorem keepsCache_guard {Ps : Nat → Passes TM} (hP : GuardPasses Ps)
    {pk : StX M H → Ovum → Option (Prod TM × StX M H)} : KeepsCacheG (M := M) (H := H) Ps pk := by
  intro st hI b c c' hm ho
  have hO : Total.OptOK c := by
    rcases hm with hm | hm
    · exact hI.2.q.n.inv.inv.mono b c hm
    · exact hI.2.q.n.nary b c hm
  exact optOK_keeps_guard hP hO ho

/-- `KeepsCache pk` from the one equation that `passesH` names the checked pass (`rfl`). -/
theorem keepsCache_of_passes (hT : ∀ sf, (Total.passesH sf).trim = trimGuard)
    {pk : StX M H → Ovum → Option (Prod TM × StX M H)} : KeepsCache (M := M) (H := H) pk :=
  keepsCache_guard (Ps := Total.passesH) fun sf =>
    ⟨_, Total.pickH_mem, by rw [passesH_eq], hT sf, by rw [passesH_eq]⟩

/-- **(BR) IS A THEOREM**: what the arm of the poke model returns on an entry of the two caches `Keeps` the entry,
at every state with `InvGL` and `StaticX`, for every `pk`.  No premise: the trim pass of `passesH` is the checked
pass of the Hoon (the eighth Hoon round), which keeps the code on every blocks with a good `topo`
(`trimGuard_keeps`); the other passes keep it under the totality invariant `Total.OptOK` of the cache. -/
theorem keepsCache {pk : StX M H → Ovum → Option (Prod TM × StX M H)} : KeepsCache (M := M) (H := H) pk :=
  keepsCache_of_passes fun _ => rfl

end QRetO
end Opt
end SkaModel
end Formalization
