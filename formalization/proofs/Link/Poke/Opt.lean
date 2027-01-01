import proofs.Sound.Optimizer.OptAliasLti
import proofs.Link.State.PokeCrash
import proofs.Link.Optimizer.DoxNe

/-!
# The straight that the compile step of a poke hands to `+optimize`

The link of `+optimize` (`optimizeLink`, `proofs/Link/Poke/OptNock.lean`) is stated on `Total.optimizeH` at every fuel pair and
asks `LinkOK` of the blocks of the straight ("no block ends in `%lti` or in a `%dox` of no registers").  The poke model calls
`Total.optArm Total.passesH` on the straight that `+compiled-mono` / `+compiled-nary` returned.  This file proves
both sides of that difference at the call site, from the invariant of the state:

* `noLti_of_ok`: `Opt.NoLti` is a clause of `Total.OptOK`, the input invariant of `+optimize`;
  `linkOK_of_ok`: so is "no `%dox` of no registers" (`Total.OptOK.noDoxNil`).
* `stepOptOK`: **the straight that `+compiled-mono` / `+compiled-nary` returns in the compile step of a poke has
  `OptOK`**, from the state invariant `InvXN` (the clause `nary` is read only at mono `|`), under the soft return,
  (OPT-INV) and `MemberOpt`.  It is the middle of `Total.stepAnswersN` (`proofs/Total/DireRet.lean`) said of the
  value that the step returned; "the bell has code" is read off the step returning, as in `Total.stepKeepsD`.
* `optOK_stepP`: the same at the data of the pill, under the walk's two statements `WalkGivesOptimizerInputMono`, `WalkGivesOptimizerInput`;
  **`optOK_step`**: with NO premise (the two are theorems: `Total.walkGivesOptimizerInputMono`, `Total.walkGivesOptimizerInput`).
* `optArm_optimizeH`: where `optArm passesH` returns, `Total.optimizeH` returns the same straight at some fuel
  pair (the definition of `optArm`, opened).

So "the emission makes no `%lti`" needs no repair of `proofs/Model/Ska/CompModel.lean`: the clause is carried by `OptOK`
(`Opt.DInvR`, third conjunct), proved of the code of the emission through (OPT-INV)
(`Total.optInvX_of_walkPre`) and `MemberOpt` (`Total.memberOpt_of`).
-/

namespace Formalization
namespace Link
namespace Fast

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.TotOpt
open Formalization.SkaModel.Total
open Formalization.Tarjan Formalization.Hoon

/-- **No block of a straight with the input invariant of `+optimize` ends in `%lti`.** -/
theorem noLti_of_ok {s : Straight TM} (h : OptOK s) : SkaModel.Opt.NoLti s.blocks := by
  obtain ⟨⟨_, _, _, hJ, _⟩, -⟩ := h
  exact fun o b hb => hJ.2.2.1 o b hb

/-- **The blocks of a straight with the input invariant of `+optimize` are as the links of the optimizer's arms ask.** -/
theorem linkOK_of_ok {s : Straight TM} (h : OptOK s) : LinkOK s.blocks := ⟨noLti_of_ok h, h.noDoxNil⟩

section
variable {M : Type → Type → Type} [Treap M] {H R : Type}

/-- **The straight of the compile step has the input invariant of `+optimize`**: behind `+scc-of`, what
`+compiled-mono` (at `m = &`) or `+compiled-nary` (at `m = |`) returns. -/
theorem stepOptOK {A : Arms M TM (JX M R) H (CRX M)} (hA : StepArms A) {lib : Lib}
    (hsoft : SoftRetX M R lib sccFuelX) (ho : OptInvX M R lib) (hN : MemberOpt)
    {st : CSt M TM (JX M R) H (CRX M)} (hI : InvXN (M := M) (H := H) lib st) {b : Bell}
    {q : M Bell Unit × M Bell (M Bell Unit)}
    (hq : sccArmF (sccFuelX b st.long st.cache.sccs) b st.long st.cache.sccs = some q) (m : Bool)
    {p0 : Straight TM × PokeM.Cache M TM (CRX M)}
    (hp0 : (if m then compiledMono A ({ st with cache := { st.cache with sccs := q.2 } } :
        CSt M TM (JX M R) H (CRX M)) b q.1
      else compiledNary A ({ st with cache := { st.cache with sccs := q.2 } } : CSt M TM (JX M R) H (CRX M)) b q.1)
        = some p0) : OptOK p0.1 := by
  have hJ := hI.inv.inv.inv
  have hB := hJ.scan.invB
  -- the set that `+scc-of` hands back is the class of the bell, code or no code
  have hscc : ∀ x, Treap.has q.1 x = true ↔ CReach st.long.code b x ∧ CReach st.long.code x b := by
    cases hg : Treap.get st.cache.sccs b with
    | some s0 =>
      have e : q = (s0, st.cache.sccs) := by
        unfold sccArmF at hq
        simp only [hg, Option.some.injEq] at hq
        exact hq.symm
      subst e
      exact hJ.sccs.cls b s0 hg
    | none => exact (sccArmF_miss hJ.sccs.closed hJ.callsIn hg hq).1
  have hT0 : SccT st.long.code (sccX sccFuelX st.long st.cache.sccs q.1) :=
    sccX_sccT sccFuelX_ok hJ.sccs hJ.callsIn hscc
  have hinl1 : InlInv st.long st.jets ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M)).rest.inl :=
    hJ.inl
  cases m with
  | true =>
    simp only [ite_true] at hp0
    unfold compiledMono at hp0
    split at hp0
    · rename_i s0 hs0
      cases hp0
      exact hI.inv.inv.mono b s0 hs0
    · obtain ⟨u, hu, hp0⟩ := Option.map_eq_some_iff.mp hp0
      cases hp0
      rw [hA.unary] at hu
      have hbc : ∃ e, Treap.get st.long.code b = some e :=
        (unaryArmX_keys (c := ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M))) hinl1 hT0 hu).1
      obtain ⟨hS', hcls, -, -⟩ := sccArmF_keeps hJ.sccs hJ.callsIn hbc hq
      obtain ⟨e0, he0⟩ := hbc
      have hnb : realOf st.long.code b = some e0.nomm := by
        unfold realOf
        rw [he0]
        rfl
      obtain ⟨-, w, -, -, hw, -, rfl⟩ := unaryArmX_some.mp hu
      have hok : OptOK w.1 :=
        ho st.long st.jets ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M)) q.1 b e0.nomm hB hJ.cover
          hJ.callsIn hnb hS' hcls hJ.inl hJ.nary hJ.cok hJ.rets w hw
      exact hok
  | false =>
    simp only [Bool.false_eq_true, ite_false] at hp0
    unfold compiledNary at hp0
    split at hp0
    · rename_i s0 hs0
      cases hp0
      exact hI.nary b s0 hs0
    · rename_i hmiss
      obtain ⟨u, hu, hp0⟩ := Option.bind_eq_some_iff.mp hp0
      obtain ⟨s0, hs0, hp0⟩ := Option.map_eq_some_iff.mp hp0
      cases hp0
      rw [hA.scc] at hu
      obtain ⟨k1, k2⟩ :=
        sccArmX_keys (c := ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M))) hinl1 hT0 hu
      have hbc : ∃ e, Treap.get st.long.code b = some e := by
        rcases k1 b s0 (k2 b s0 hs0) with ⟨s1, hs1⟩ | hc
        · cases hs1.symm.trans hmiss
        · exact hc
      obtain ⟨hS', hcls, -, -⟩ := sccArmF_keeps hJ.sccs hJ.callsIn hbc hq
      obtain ⟨e0, he0⟩ := hbc
      have hnb : realOf st.long.code b = some e0.nomm := by
        unfold realOf
        rw [he0]
        rfl
      exact naryQ_sccArm (memberQ_opt hN) hsoft
        (c := ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M))) hB hJ.cover hJ.callsIn hnb hS'
        hcls hJ.inl hJ.nary hJ.cok hJ.rets hI.nary hu b s0 (k2 b s0 hs0)

end

/-- **`optArm passesH` is `Total.optimizeH` where it returns**: at some fuel `fuel` of the driver and some fuel
`sfuel` of `+switch-chains`. -/
theorem optArm_optimizeH {s s' : Straight TM} (h : optArm passesH s = some s') :
    ∃ fuel sfuel : Nat, optimizeH fuel sfuel s = some s' := by
  unfold optArm at h
  split at h
  · rename_i hex
    exact ⟨hex.choose.2, hex.choose.1, h⟩
  · cases h

open Formalization.SkaModel.Top Formalization.SkaModel.Glue Formalization.SkaModel.Frame Formalization.SkaModel.QRet in
/-- **The straight of the compile step has `OptOK`, at the data of the pill**, under the walk's two premises. -/
theorem optOK_stepP (hW : WalkGivesOptimizerInputMono) (hWN : WalkGivesOptimizerInput) {st : SX}
    (hI : InvXN (M := FinMap) (H := Unit) libP st) {b : Bell}
    {q : FinMap Bell Unit × FinMap Bell (FinMap Bell Unit)}
    (hq : sccArmF (sccFuelX b st.long st.cache.sccs) b st.long st.cache.sccs = some q) (m : Bool)
    {p0 : Straight TM × PokeM.Cache FinMap TM (CRX FinMap)}
    (hp0 : (if m then compiledMono (armsI pillArms (modelEnv pillSoftSpot) pillFold pillFrozen)
        ({ st with cache := { st.cache with sccs := q.2 } } : SX) b q.1
      else compiledNary (armsI pillArms (modelEnv pillSoftSpot) pillFold pillFrozen)
        ({ st with cache := { st.cache with sccs := q.2 } } : SX) b q.1) = some p0) : OptOK p0.1 := by
  have hW' := walkPre_of_rest hW
  have hWN' := walkPreN_of_rest hWN
  have hsoft : SoftRetX FinMap Total.Regs libP sccFuelX := softRetX_all hWN' sccFuelX libP
  exact stepOptOK (stepArms_I pillArms (modelEnv pillSoftSpot) pillFold pillFrozen) hsoft (optInvX_of_walkPre hW' hsoft)
    (memberOpt_of hWN' (finishOpt_of_softPre RunSpec.softPre)) hI hq m hp0

open Formalization.SkaModel.Top Formalization.SkaModel.Glue Formalization.SkaModel.Frame Formalization.SkaModel.QRet in
/-- **The straight of the compile step has `OptOK`, at the data of the pill, with NO premise**: the walk's two
are theorems (`Total.walkGivesOptimizerInputMono`, `Total.walkGivesOptimizerInput`). -/
theorem optOK_step {st : SX} (hI : InvXN (M := FinMap) (H := Unit) libP st) {b : Bell}
    {q : FinMap Bell Unit × FinMap Bell (FinMap Bell Unit)}
    (hq : sccArmF (sccFuelX b st.long st.cache.sccs) b st.long st.cache.sccs = some q) (m : Bool)
    {p0 : Straight TM × PokeM.Cache FinMap TM (CRX FinMap)}
    (hp0 : (if m then compiledMono (armsI pillArms (modelEnv pillSoftSpot) pillFold pillFrozen)
        ({ st with cache := { st.cache with sccs := q.2 } } : SX) b q.1
      else compiledNary (armsI pillArms (modelEnv pillSoftSpot) pillFold pillFrozen)
        ({ st with cache := { st.cache with sccs := q.2 } } : SX) b q.1) = some p0) : OptOK p0.1 :=
  optOK_stepP walkGivesOptimizerInputMono walkGivesOptimizerInput hI hq m hp0

end Fast
end Link
end Formalization
