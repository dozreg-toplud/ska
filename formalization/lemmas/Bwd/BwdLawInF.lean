import lemmas.Bwd.BwdTraceFall
import lemmas.Bwd.BwdGhostL
import lemmas.Bwd.BwdInlFits
import lemmas.Fin.FinInlineW

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # (LAW-IN) in its ruled form, and `htr` of the backward clause from it (track BWD, run five)

The law over answers at a straight by arguments is, by the ruling of 2026-12-23, a disjunction decided by the
subject alone: the straight FALLS to its bell by subject (`IsFall`, `lemmas/Fin/Fin.lean`), or the law holds.

* `LawInF`: (LAW-IN) by arguments (`LawIn`, `BwdTraceIn.lean`) in that form; `LawIn.toF`.
* `traceInL_of_lawF`: (CALL-TRACE) at every scry gate from `LawInF` at every library (the reader of route (B),
  `traceIn_coreF` of `BwdTraceFall.lean`).  It takes (FIN) against an oracle that is right at every fuel
  (`FinAtW`), so a birth at the INLINED nomm is covered.
* `NaryLawIn`, `MonoLawIn`: THE TWO NAMED INPUTS left of `htr`: in every environment with the facts of the birth
  (`NaryOKBL` / `MonoOKBL`), the law over answers at every library.  They are the conclusions of the port of FIN's
  forward chain to answers (`BwdFinA.lean`) read at the traces that stand, which waits for the class of blurring
  functions (RN1's spread).
* `traceInL_of_naryLaw`, `traceInMonoL_of_monoLaw`: `htr` from them.
* `QRet.monoBornL_contractBwdF`, `QRet.naryOKBL_contractBwdF`: the backward clauses at the pokes of the instance
  (`BwdGhostL.lean`) with `htr` replaced by the named inputs.
* **`QRet.naryBornL_contractBwdF`**: the backward clause of an entry by arguments FROM ITS BIRTH (`NaryBornL` at
  every gate), composed per gate: `hin`, `NaryOKBL` and `hf` are `naryBornL_inputs` (`BwdInlFits.lean`).  Named
  inputs left: `hL` alone.
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {gul : Noun}

/-- **(LAW-IN) by arguments in the ruled form**: for a subject that fits and its split, the straight falls to its
bell by subject, or the law over answers of `LawIn` holds at it. -/
def LawInF (env : CallEnv) (N : Needs) (code : Bell → Option Nomm) (b : Bell) (nm : Nomm) (str : Straight TM)
    (gul : Noun := A 0) : Prop :=
  ∀ (subj : Noun) (vals : List Noun), SkaModel.Fits b.less subj → split str.need subj = some vals →
    IsFall env.need b str subj vals ∨
    ∀ {σ : Type} (N' : Needs) (O : Oracle σ) (st : σ) (trace : Trace)
      (ask : Trace → Noun → Bell → Option Tone) (mk0 : Noun → Noun → Option Tone),
      N ≤ N' → Stands libT N' trace → AskOK (gul := gul) env code ask mk0 →
      OracleOAt (gul := gul) (Stands libT N') O code env.need ask mk0 → Fits (gul := gul) code nm subj →
      (nommO libT gul ask (mkOf mk0) trace subj nm).isSome = true →
      blur ((execEntry libT O st str vals trace gul).map (·.1)) =
        blur (nommO libT gul ask (mkOf mk0) trace subj nm)

/-- The old form gives the ruled form. -/
theorem LawIn.toF {env : CallEnv} {N : Needs} {code : Bell → Option Nomm} {b : Bell} {nm : Nomm}
    {str : Straight TM} (h : LawIn env N code b nm str gul) : LawInF env N code b nm str gul :=
  fun subj vals hb hs => Or.inr fun N' O st trace ask mk0 hN hst hA hO hF hr =>
    h N' O st trace subj vals ask mk0 hN hst hA hO hF hb hs hr

section
variable {code : Bell → Option Nomm} {need : Bell → Option NeedOrd}

/-- **(CALL-TRACE) from (LAW-IN) in the ruled form at every library, by arguments, at every scry gate.**  `nmc`
is the nomm of the code table, `nm` the nomm of the birth. -/
theorem traceInL_of_lawF {env : CallEnv} (hle : ∀ a nd, env.need a = some nd → need a = some nd) {N : Needs}
    {b : Bell} {nm nmc : Nomm} {str : Straight TM}
    (hc : CodeOK libT code) (hcb : code b = some nmc) (hin : Annot libT code (SkaModel.Fits b.less) b.fol nm)
    (hL : ∀ lib' : Lib, @LawInF lib' ⟨⟩ env N code b nm str gul)
    (hF : FinAtW (gul := gul) need code b nm str)
    (hdet : NeedDet (gul := gul) code need) (hdetT : NeedDetT (gul := gul) code need)
    (hpT : Drv.PureOKT (gul := gul) env code) (hrT : Drv.SureReadT (gul := gul) env code) :
    TraceInL (gul := gul) N need code b nm str := by
  intro σ N' e q t subj vals a hN _ hst hf hb hs hrun
  refine traceIn_coreF env hle hc hcb hin hb hst hdet hdetT hpT hrT (fun k => ?_)
    (fun fuel hfu => hF _ q t subj vals fuel
      (fun n => ((escH_exact hdet hdetT e).fwd (n + 1)).weaken (Nat.le_succ _) (Nat.le_refl _))
      hf.here hb hfu hs) hrun
  rcases hL (totL k libS) subj vals hb hs with hfa | hlaw
  · obtain ⟨hnb, hall⟩ := hfa
    obtain ⟨y, hy, he⟩ := hall ((escH (gul := gul) code need e).escAt (Stands libT N') e) q t gul
    exact Or.inl ⟨hnb, y, hy, he⟩
  · refine Or.inr fun O ask mk0 hA hO hs' => ?_
    have eG : Stands libS N' = Stands (totL k libS) N' := funext fun t => propext (stands_lib libS _)
    rw [eG] at hO
    exact hlaw N' O q t ask mk0 hN ((stands_lib libS _).1 hst) hA hO (hf _) hs'

end

/-! ## `htr` per environment of the birth -/

/-- **(LAW-IN) of an entry by arguments, per environment of its birth** (the NAMED INPUT that the port of FIN's
forward chain to answers discharges): in every environment with the facts of `NaryOKBL`, the law in its ruled
form at every library. -/
def NaryLawIn (N : Needs) (need : Bell → Option NeedOrd) (code : Bell → Option Nomm) (b : Bell) (nm : Nomm)
    (str : Straight TM) (gul : Noun := A 0) : Prop :=
  ∀ (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sf : Bool) (keep : Bool) (was prev : Option NeedOrd)
    (topB : NeedOrd) (out : MemOut TM),
    (∀ a nd, env.need a = some nd → need a = some nd) → (∀ lib' : Lib, @EnvOK lib' ⟨⟩ env snd code gul) →
    (∀ lib' : Lib, @SureRead lib' ⟨⟩ env code gul) →
    Cls (gul := gul) env snd code false sf none nm →
    memberDone env snd b nm keep was prev topB = some out → out.str = str →
    (∀ (pes : Option NeedOrd) (S : MemberSteps env snd b nm pes str),
      capeNorm S.cape = true ∧ (pes.isSome = true → env.need b = some str.need)) →
    ∀ lib' : Lib, @LawInF lib' ⟨⟩ env N code b nm str gul

/-- **(LAW-IN) of an entry by subject, per environment of its birth.** -/
def MonoLawIn (N : Needs) (need : Bell → Option NeedOrd) (code : Bell → Option Nomm) (nm : Nomm)
    (str : Straight TM) (gul : Noun := A 0) : Prop :=
  ∀ (env : CallEnv) (snd : Nomm → NeedOrd → Bool),
    (∀ a nd, env.need a = some nd → need a = some nd) → (∀ lib' : Lib, @EnvOK lib' ⟨⟩ env snd code gul) →
    unaryDone env snd nm = some str →
    ∀ lib' : Lib, @LawInMono lib' ⟨⟩ env N code nm str gul

/-- **`htr` by arguments from the law per environment.** -/
theorem traceInL_of_naryLaw {N : Needs} {need : Bell → Option NeedOrd} {code : Bell → Option Nomm} {b : Bell}
    {nm nmc : Nomm} {str : Straight TM} (hc : CodeOK libT code) (hcb : code b = some nmc)
    (hin : Annot libT code (SkaModel.Fits b.less) b.fol nm)
    (hdet : NeedDet (gul := gul) code need) (hdetT : NeedDetT (gul := gul) code need)
    (h : NaryOKBL (gul := gul) need code b nm str) (hL : NaryLawIn (gul := gul) N need code b nm str) :
    TraceInL (gul := gul) N need code b nm str := by
  have hF : FinAtW (gul := gul) need code b nm str :=
    finAtW_of_naryI (gul := gul) hc hcb hin h.toNaryOKB.toNaryOK
  obtain ⟨env, snd, sf, keep, was, prev, topB, out, hle, hen, hsr, hcl, hm, hstr, hOw, hpT, hrT, -⟩ := h
  intro σ
  exact traceInL_of_lawF hle hc hcb hin (hL env snd sf keep was prev topB out hle hen hsr hcl hm hstr hOw) hF
    hdet hdetT hpT hrT

/-- **`htr` by subject from the law per environment.** -/
theorem traceInMonoL_of_monoLaw {N : Needs} {need : Bell → Option NeedOrd} {code : Bell → Option Nomm}
    {nm : Nomm} {str : Straight TM} (hc : CodeOK libT code)
    (hdet : NeedDet (gul := gul) code need) (hdetT : NeedDetT (gul := gul) code need)
    (h : MonoOKBL (gul := gul) need code nm str) (hL : MonoLawIn (gul := gul) N need code nm str) :
    TraceInMonoL (gul := gul) N need code nm str := by
  have hF : FinMonoAt (gul := gul) need code nm str := finMonoAt_of_mono hc h.toMonoOKB.toMonoOK
  obtain ⟨env, snd, hle, hen, hu, hpT, hrT, -⟩ := h
  intro σ
  exact traceInMonoL_of_law hle (hL env snd hle hen hu) hF hdet hdetT hpT hrT

end Formalization.SkaModel.RunSpec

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

/-- **The backward clause of an entry by subject at the pokes of the instance, `htr` from the law per
environment.**  Named input left: `hL`. -/
theorem monoBornL_contractBwdF (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) {env : Env Total.Regs}
    {fold frozen : Bool} (hsoft : ∀ lib' : Lib, SoftRetX M Total.Regs lib' sccFuelX) (hW : WalkPre)
    (hWN : WalkPreN) (hF : FinishOpt) {st : StX M H} {Q : Bell → Option (Straight TM)} (hI : InvJ st)
    (hQ : GhostJ (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st Q)
    {b : Bell} {nm : Nomm} {s : Straight TM} (hcb : realOf st.long.code b = some nm)
    (hB : ∀ gul, MonoBornL st Q b s gul)
    (hL : ∀ gul : Noun, MonoLawIn (gul := gul)
      (SkaModel.needOf (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st) (gneed Q) (realOf st.long.code) nm s)
    {x : Noun} (hx : SkaModel.Fits b.less x) :
    ContractBwdG libT (SkaModel.needOf (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st) x b.fol [x] s :=
  monoBornL_contractBwdX A0 hsoft hW hWN hF hI hQ hcb hB
    (fun gul => by
      obtain ⟨nm', hnm', h⟩ := hB gul
      rw [hcb] at hnm'
      cases hnm'
      exact traceInMonoL_of_monoLaw (hI.invK libS).codeOKS.toCodeOK (hI.needDet hQ.tab gul)
        (hI.needDetT hQ.tab gul) h (hL gul)) hx

/-- **The same of an entry by arguments born at the inlined nomm.**  Named inputs left: `hL`, and `hf`. -/
theorem naryOKBL_contractBwdF (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) {env : Env Total.Regs}
    {fold frozen : Bool} (hsoft : ∀ lib' : Lib, SoftRetX M Total.Regs lib' sccFuelX) (hW : WalkPre)
    (hWN : WalkPreN) (hF' : FinishOpt) {st : StX M H} {Q : Bell → Option (Straight TM)} (hI : InvJ st)
    (hQ : GhostJ (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st Q)
    {b : Bell} {nm nmc : Nomm} {s : Straight TM} (hcb : realOf st.long.code b = some nmc)
    (hin : Annot libT (realOf st.long.code) (SkaModel.Fits b.less) b.fol nm)
    (h : ∀ gul : Noun, NaryOKBL (gul := gul) (gneed Q) (realOf st.long.code) b nm s)
    (hL : ∀ gul : Noun, NaryLawIn (gul := gul)
      (SkaModel.needOf (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st) (gneed Q) (realOf st.long.code) b nm s)
    {x : Noun} {vals : List Noun} (hx : SkaModel.Fits b.less x)
    (hf : ∀ gul : Noun, FitsL (gul := gul) (realOf st.long.code) nm x) (hs : split s.need x = some vals) :
    ContractBwdG libT (SkaModel.needOf (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st) x b.fol vals s :=
  naryOKBL_contractBwdX A0 hsoft hW hWN hF' hI hQ hcb hin h
    (fun gul => traceInL_of_naryLaw (hI.invK libS).codeOKS.toCodeOK hcb hin (hI.needDet hQ.tab gul)
      (hI.needDetT hQ.tab gul) (h gul) (hL gul)) hx hf hs

/-- **The backward clause of an entry by arguments from its birth, at the pokes of the instance**: composed per
gate (`NaryBornL` chooses the nomm of the birth per gate), `hin`, `NaryOKBL` and `hf` from `naryBornL_inputs`,
`htr` from the law per environment.  `nmc` is the nomm of the code table.  Named input left: `hL`. -/
theorem naryBornL_contractBwdF (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) {env : Env Total.Regs}
    {fold frozen : Bool} (hsoft : ∀ lib' : Lib, SoftRetX M Total.Regs lib' sccFuelX) (hW : WalkPre)
    (hWN : WalkPreN) (hF' : FinishOpt) {st : StX M H} {Q : Bell → Option (Straight TM)} (hI : InvJ st)
    (hQ : GhostJ (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st Q)
    {b : Bell} {nmc : Nomm} {s : Straight TM} (hcb : realOf st.long.code b = some nmc)
    (hB : ∀ gul, NaryBornL st Q b s gul)
    (hL : ∀ (gul : Noun) (nm : Nomm), NaryLawIn (gul := gul)
      (SkaModel.needOf (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st) (gneed Q) (realOf st.long.code) b nm s)
    {x : Noun} {vals : List Noun} (hx : SkaModel.Fits b.less x) (hs : split s.need x = some vals) :
    ContractBwdG libT (SkaModel.needOf (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st) x b.fol vals s := by
  intro gul
  obtain ⟨nm, hin, hN, hf⟩ := naryBornL_inputs hI (hB gul)
  exact contractBwdAt_naryI (need := gneed Q) (code := realOf st.long.code)
    (fun lib' => (hI.invK lib').codeOKS.toCodeOK) (hI.needDet hQ.tab gul) (hI.needDetT hQ.tab gul)
    (fun b nd h => (hQ libS (A 0)).ask b nd h) (needOf_codeJ A0 hsoft hW hWN hF' hI) hcb hin hN
    (traceInL_of_naryLaw (hI.invK libS).codeOKS.toCodeOK hcb hin (hI.needDet hQ.tab gul)
      (hI.needDetT hQ.tab gul) hN (hL gul nm))
    hx (hf x hx gul) hs

end QRet
end SkaModel
end Formalization

#print axioms Formalization.SkaModel.RunSpec.traceInL_of_lawF
#print axioms Formalization.SkaModel.RunSpec.traceInL_of_naryLaw
#print axioms Formalization.SkaModel.RunSpec.traceInMonoL_of_monoLaw
#print axioms Formalization.SkaModel.QRet.monoBornL_contractBwdF
#print axioms Formalization.SkaModel.QRet.naryOKBL_contractBwdF
#print axioms Formalization.SkaModel.QRet.naryBornL_contractBwdF
