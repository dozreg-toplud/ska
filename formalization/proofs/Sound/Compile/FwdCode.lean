import proofs.Sound.Compile.FwdContract
import proofs.Sound.Backward.BwdToneCode
import proofs.Sound.Compile.FinNeedDetMJ

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The forward halves of (NARY-CODE) and (MONO-CODE) at the pokes

`NaryCodeFwdL` / `MonoCodeFwdL` (`BwdToneCode.lean`) are the forward halves of the code premises `NaryCodeL` /
`MonoCodeL` (binders `hNF`, `hMF` of the theorems of `proofs/Sound/Optimizer/GapOpt.lean`).  Here they are theorems
at the pokes of the instance:

* **`monoBornL_contractFwdT`**, **`naryBornL_contractFwdT`**: `ContractFwdAt libT (needOf ..) P k x b.fol args s`
  (slack 0 by subject, slack 1 by arguments) of an entry from its birth at a state with the joint invariant and a
  joint ghost table, at the table of shapes `P` of the birth (`hPa`: it has every bell with code and a need).  The counterparts of `monoBornL_contractBwdT` (`BwdToneTop.lean`) and `naryBornL_contractBwdT`
  (`BwdToneNary.lean`). From `QRet.bellMJ` (the law of `+mink` at the same fuel on two subjects that agree at the need
  of a bell) and `QRet.needDetMJ` (the fall of an entry by arguments), both with no premise.
* **`monoCodeFwdL`**, **`naryCodeFwdL`**: the two halves, at every bell: a bell whose formula is under `%bare` at
  its root too (the clause `nok` of `OracleFwdAt` has the bare disjunct for it); at a table of shapes that has
  every bell of the code table (`TabCover`), as the backward halves.

The binders are those of the backward halves (`naryCodeBwdL`, `monoCodeBwdL`) less
`NeedDetMJ`, which is a theorem.

This file imports `proofs/Sound/Compile/FinNeedDetMJ.lean`, which imports `BwdToneCode.lean`: it is imported by neither
`BwdArgs.lean` nor `BwdToneCode.lean`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace QRet

open Nock Formalization.Pill Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.RunSpec.Drv
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.Total Formalization.SkaModel.PokeF Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon

variable {M : Type → Type → Type} [Treap M] {H : Type}

/-- **THE FORWARD HALF OF THE CONTRACT of an entry by subject at the pokes of the instance**: `ContractFwdAt` at
slack 0 (every scry gate), of an entry born at a state with the joint invariant and a joint ghost table, at the
table of shapes `P` of the birth (`hPa`: it has every bell with code and a need). -/
theorem monoBornL_contractFwdT (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) {env : Env Total.Regs}
    {fold frozen : Bool} (hsoft : ∀ lib' : Lib, SoftRetX M Total.Regs lib' sccFuelX) (hW : WalkPre)
    (hWN : WalkPreN) (hF : FinishOpt) {st : StX M H} {Q : Bell → Option (Straight TM)} (hI : InvJ st)
    (hQ : GhostJ (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st Q)
    {P : RetsOf} (hPa : ∀ b nm nd, realOf st.long.code b = some nm → gneed Q b = some nd → ∃ x, P b = some x)
    {b : Bell} {nm : Nomm} {s : Straight TM} (hcb : realOf st.long.code b = some nm)
    (hB : ∀ gul, MonoBornL st Q P b s gul) {x : Noun} (hx : SkaModel.Fits b.less x) :
    ContractFwdAt libT (SkaModel.needOf (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st) P 0 x b.fol [x]
      s :=
  contractFwd_of_at fun gul => by
    obtain ⟨nm', hnm', h⟩ := hB gul
    rw [hcb] at hnm'
    cases hnm'
    exact contractFwdT_monoB (need := gneed Q) (code := realOf st.long.code)
      (fun lib' => (hI.invK lib').codeOKS.toCodeOK)
      (fun lib' => @RunSpec.Drv.CodeOKS.folOK lib' ⟨⟩ gul _ (hI.invK lib').codeOKS)
      (bellMJ hI hQ) (hI.needDet hQ.tab (A 0)) (hI.needDetT hQ.tab (A 0))
      (fun b nd h => (hQ libS (A 0)).ask b nd h) (needOf_codeJ A0 hsoft hW hWN hF hI) hPa hcb h hx

/-- **THE FORWARD HALF OF THE CONTRACT of an entry by arguments at the pokes of the instance**: `ContractFwdAt`
at slack 1 (every scry gate), of an entry from its birth at a state with the joint invariant and a joint ghost
table, at the table of shapes `P` of the birth (`hPa`).  `nmc` is the nomm of the code table. -/
theorem naryBornL_contractFwdT (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) {env : Env Total.Regs}
    {fold frozen : Bool} (hsoft : ∀ lib' : Lib, SoftRetX M Total.Regs lib' sccFuelX) (hW : WalkPre)
    (hWN : WalkPreN) (hF' : FinishOpt) {st : StX M H} {Q : Bell → Option (Straight TM)} (hI : InvJ st)
    (hQ : GhostJ (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st Q)
    {P : RetsOf} (hPa : ∀ b nm nd, realOf st.long.code b = some nm → gneed Q b = some nd → ∃ x, P b = some x)
    {b : Bell} {nmc : Nomm} {s : Straight TM} (hcb : realOf st.long.code b = some nmc)
    (hB : ∀ gul, NaryBornL st Q P b s gul)
    {x : Noun} {vals : List Noun} (hx : SkaModel.Fits b.less x) (hs : split s.need x = some vals) :
    ContractFwdAt libT (SkaModel.needOf (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st) P 1 x b.fol vals
      s :=
  contractFwd_of_at fun gul => by
    obtain ⟨nm, hin, hN, hf⟩ := naryBornL_inputs hI (hB gul)
    exact contractFwdT_nary (need := gneed Q) (code := realOf st.long.code)
      (hI.invK libS).codeOKS.toCodeOK (bellMJ hI hQ) (hI.needDet hQ.tab (A 0)) (hI.needDetT hQ.tab (A 0))
      (fun b nd h => (hQ libS (A 0)).ask b nd h) (needOf_codeJ A0 hsoft hW hWN hF' hI) hPa hcb hin hN
      (needDetMJ _ st Q hI hQ b) hx (hf x hx gul).here hs

/-! ## The forward halves -/

/-- **THE FORWARD HALF OF (NARY-CODE) at the pokes of the instance**, at a table of shapes that has every bell of
the code table (`TabCover`). -/
theorem naryCodeFwdL (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) {env : Env Total.Regs}
    {fold frozen : Bool} (hsoft : ∀ lib' : Lib, SoftRetX M Total.Regs lib' sccFuelX) (hW : WalkPre)
    (hWN : WalkPreN) (hF : FinishOpt) {tab : StX M H → RetsOf} (hCov : TabCover tab) :
    NaryCodeFwdL (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)) tab := by
  intro st Q hI hQ b s _ hB x hx args ha
  obtain ⟨sccs, scc, hT, nm, hi, -⟩ := hB (A 0)
  have hinl : InlInv st.long st.jets st.cache.rest.inl := (hI libS (A 0)).n.inv.inv.inv.inl
  obtain ⟨e, he⟩ := tabX_inl_code hinl hT (k := b) (by rw [hi]; rfl)
  have hcb : realOf st.long.code b = some e.nomm := by
    show (Treap.get st.long.code b).map (·.nomm) = _
    rw [he]
    rfl
  exact naryBornL_contractFwdT A0 hsoft hW hWN hF hI hQ (fun a nm _ h _ => hCov st hI a nm h) hcb hB hx ha

/-- **THE FORWARD HALF OF (MONO-CODE) at the pokes of the instance**, at a table of shapes that has every bell of
the code table (`TabCover`). -/
theorem monoCodeFwdL (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) {env : Env Total.Regs}
    {fold frozen : Bool} (hsoft : ∀ lib' : Lib, SoftRetX M Total.Regs lib' sccFuelX) (hW : WalkPre)
    (hWN : WalkPreN) (hF : FinishOpt) {tab : StX M H → RetsOf} (hCov : TabCover tab) :
    MonoCodeFwdL (M := M) (H := H) libT (pokeSF (armsI A0 env fold frozen) (optArm passesH)) tab := by
  intro st Q hI hQ b s _ hB x hx
  obtain ⟨nm, hcb, -⟩ := hB (A 0)
  exact monoBornL_contractFwdT A0 hsoft hW hWN hF hI hQ (fun a nm _ h _ => hCov st hI a nm h) hcb hB hx

end QRet
end SkaModel
end Formalization
