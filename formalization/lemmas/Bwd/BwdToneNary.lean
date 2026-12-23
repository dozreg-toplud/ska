import lemmas.Bwd.BwdToneTop

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The backward clause WITH `ToneRel` at the pokes, by arguments (track BWD, run seven)

The twin of `BwdToneContract.lean` section 5, `BwdToneFin.lean` section 5 and `BwdToneTop.lean` for an entry by
arguments:

* `FinAtS`: the forward law by arguments at the hybrid instance, under the oracle of the converse (a statement).
* `contractBwdT_nary`: the clause at a gate from the inputs of `contractBwdAt_nary` and `FinAtS`.
* **`finAtS_of_naryL`**: `FinAtS` of an entry that is the model's compile (`NaryOKBL`), at any annotation `nm` of
  the formula of the bell (the inlined nomm).  The law over answers `finAtA_of_member` (free of a hypothesis on
  the instance since the class line is in FIN's chain) decides by the subject: where the straight FALLS to its
  bell by subject, the oracle of the converse answers by the reference at the nomm of the code table on the
  rebuilt subject, and `NeedDetS` (its clause is exactly this) with the exact `nomm_agree` at the two nomms gives
  the likeness; else the law, as by subject.
* `contractBwdT_naryI`, **`naryBornL_contractBwdT`**: `ContractBwd libT (needOf ..) x b.fol vals s` of an entry by
  arguments from its birth.  NAMED INPUTS: `NeedDetS` at every gate (owner FIN) and `HotJT`.
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {gul : Noun}

/-- **The forward law by arguments at the hybrid instance, under the oracle of the converse**: where the
reference returns, the run of the code under `escH`, entered at a trace that stands at a table `N0` above `N`, is
alike to it as an outcome of the instance `blurStandH libT N0`. -/
def FinAtS (N : Needs) (need : Bell → Option NeedOrd) (code : Bell → Option Nomm) (b : Bell) (nm : Nomm)
    (str : Straight TM) (gul : Noun := A 0) : Prop :=
  ∀ {σ : Type} (N0 : Needs) (e : Tone) (q : σ) (trace : Trace) (subj : Noun) (vals : List Noun) (fuel : Nat),
    N ≤ N0 → (∀ p, e ≠ Tone.zero p) → Stands libT N0 trace → Fits (gul := gul) code nm subj →
    SkaModel.Fits b.less subj → split str.need subj = some vals →
    (nommF libT gul code fuel trace subj nm).isSome = true →
    blurO (standHO libT N0) ((execEntry libT (escH (gul := gul) code need e) q str vals trace gul).map (·.1)) =
      blurO (standHO libT N0) (nommF libT gul code fuel trace subj nm)

section
variable {code : Bell → Option Nomm} {need : Bell → Option NeedOrd}

/-- **The backward clause of the contract, with `ToneRel`, of the code by arguments of a bell**, compiled of the
nomm `nm`, which stands for the formula `f` on the subjects of `P`.  The inputs of `contractBwdAt_nary`, and
`hFS`. -/
theorem contractBwdT_nary {N : Needs} (hc : CodeOK libT code) (hdet : NeedDet (gul := gul) code need)
    (hdetT : NeedDetT (gul := gul) code need)
    (hNa : ∀ b nd, need b = some nd → N b false = some nd)
    (hNm : ∀ b nm, code b = some nm → ∃ nd, N b true = some nd)
    {b : Bell} {nm : Nomm} {str : Straight TM} {P : Noun → Prop} {f : Noun} (hA : Annot libT code P f nm)
    (hX : FinBwdXL (gul := gul) need code b nm str) (hF : FinAtW (gul := gul) need code b nm str)
    (htr : TraceInL (gul := gul) N need code b nm str)
    (hFS : FinAtS (gul := gul) N need code b nm str)
    {s : Noun} {vals : List Noun} (hP : P s) (hf : FitsL (gul := gul) code nm s) (hb : SkaModel.Fits b.less s)
    (hs : split str.need s = some vals) :
    ContractBwdTAt gul libT N s f vals str := by
  intro τ Inv ν O ti tm hle hS hB st ton st' hI htm hrun
  have hN : N ≤ ν st := hle st hI
  have hN' : Needs.le N (ν st) := hN
  have sim : ∀ e : Tone, OracleSimES (StandsFor libT (ν st) ν) (Stands libT (ν st))
      (fun (x : τ) (_ : Unit) => Inv x ∧ ν st ≤ ν x) True e gul O (escH (gul := gul) (σ := Unit) code need e) :=
    fun e => contract_simES (gul := gul) hc (fun b nd h => hN' b false nd (hNa b nd h))
      (fun b nm h => let ⟨nd, hnd⟩ := hNm b nm h; ⟨nd, hN' b true nd hnd⟩) (fun _ hx => hx.2)
      (hS.from (ν st)) (hB.weaken fun _ hx => hx.1) e
  have he0 : ∀ p, Tone.one (A 0) ≠ Tone.zero p := fun p h => by cases h
  have he1 : ∀ p, Tone.one (A 1) ≠ Tone.zero p := fun p h => by cases h
  obtain ⟨x0, q0, hB0, c0⟩ := execEntry_simES (P := fun _ => True) (toneSimS_standsFor libT (ν st) ν)
    (fun _ _ _ => trivial) (fun _ _ _ => trivial) he0 (sim _).escAt libT str vals ti
    (q := ()) ⟨hI, Needs.le_refl _⟩ trivial hrun
  obtain ⟨x1, q1, hB1, c1⟩ := execEntry_simES (P := fun _ => True) (toneSimS_standsFor libT (ν st) ν)
    (fun _ _ _ => trivial) (fun _ _ _ => trivial) he1 (sim _).escAt libT str vals ti
    (q := ()) ⟨hI, Needs.le_refl _⟩ trivial hrun
  obtain ⟨a0, hA0, hbl0⟩ := htr (ν st) _ () ti s vals (x0, q0) hN he0 ⟨tm, htm⟩ hf hb hs hB0
  obtain ⟨a1, hA1, hbl1⟩ := htr (ν st) _ () ti s vals (x1, q1) hN he1 ⟨tm, htm⟩ hf hb hs hB1
  have X0 := escH_exact (gul := gul) (σ := Unit) hdet hdetT (Tone.one (A 0))
  have X1 := escH_exact (gul := gul) (σ := Unit) hdet hdetT (Tone.one (A 1))
  obtain ⟨fuel, hfu⟩ := hX _ () ti s vals X0 hf hb hs (by rw [hA0]; rfl)
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hfu
  have F0 := hF _ () ti s vals fuel (fun n => (X0.fwd (n + 1)).weaken (Nat.le_succ _) (Nat.le_refl _)) hf.here hb
    hfu hs
  have F1 := hF _ () ti s vals fuel (fun n => (X1.fwd (n + 1)).weaken (Nat.le_succ _) (Nat.le_refl _)) hf.here hb
    hfu hs
  rw [hA0, hr] at F0
  rw [hA1, hr] at F1
  have G0 : blur (some x0) = blur (some r) := hbl0.trans F0
  have G1 : blur (some x1) = blur (some r) := hbl1.trans F1
  have fin : ∀ (v : Noun) (x : Tone) (q' : Unit) (a' : Tone × Unit),
      execEntry libT ((escH (gul := gul) code need (Tone.one v)).escAt (Stands libT (ν st)) (Tone.one v)) () str vals
        ti gul = some (x, q') →
      execEntry libT (escH (gul := gul) code need (Tone.one v)) () str vals ti gul = some a' →
      blur (some x) = blur (some a'.1) →
      StandsFor libT (ν st) ν st' ton x → ν st ≤ ν st' →
      ∃ r, Mink libT gul tm s f r ∧ ToneRel libT (ν st') ton r := by
    intro v x q' a' hBe hAe hbl hT hst'
    have exa : x = a'.1 := by
      rcases escAt_run (fun p h => by cases h) libT str vals ti hAe hBe with h | h
      · exact h
      · have h2 : x = Tone.one v := h
        rw [h2] at hbl ⊢
        exact (blur_one_inv hbl).symm
    have FS := hFS (ν st) (Tone.one v) () ti s vals fuel hN (fun p h => by cases h) ⟨tm, htm⟩ hf.here hb hs hfu
    rw [hAe, hr] at FS
    have hM : Mink libT gul ti s f r := (nomm_agree libT gul code hc hA hP ti r).2 ⟨fuel, hr⟩
    obtain ⟨rr, hrr, rfl⟩ := mink_app.1 hM
    have h3 : ToneRel libT (ν st) a'.1 (rr.app tm) := toneRel_of_alike FS (toneRel_app hrr htm)
    rw [← exa] at h3
    exact ⟨rr.app tm, mink_app.2 ⟨rr, hrr, rfl⟩, hT.2 hst' _ h3⟩
  rcases c0 with ⟨t0, i0⟩ | ⟨-, rfl⟩
  · exact fin _ x0 q0 a0 hB0 hA0 hbl0 t0 i0.2
  · rcases c1 with ⟨t1, i1⟩ | ⟨-, rfl⟩
    · exact fin _ x1 q1 a1 hB1 hA1 hbl1 t1 i1.2
    · exact absurd (G0.trans G1.symm) blur_one_ne

/-- **`FinAtS` of an entry by arguments that is the model's compile** (`NaryOKBL`), at an annotation `nm` of the
formula of the bell at its sock (`hin`; the nomm of the code table is `nmc`).  Inputs beside it: `NeedDetS`
(NAMED), `NeedDetT`, (NEED-DET) in its two directions at the gate `A 0`, and `HotJT` (NAMED). -/
theorem finAtS_of_naryL {N : Needs} (hc : CodeOK libT code) {b : Bell} {nm nmc : Nomm} {str : Straight TM}
    (hcb : code b = some nmc) (hin : Annot libT code (SkaModel.Fits b.less) b.fol nm)
    (h : NaryOKBL (gul := gul) need code b nm str)
    (hS : NeedDetS (gul := gul) code need) (hT : NeedDetT (gul := gul) code need)
    (hdet0 : NeedDet (gul := A 0) code need) (hdetT0 : NeedDetT (gul := A 0) code need)
    (hH : HotJT N need code) :
    FinAtS (gul := gul) N need code b nm str := by
  obtain ⟨env, snd, sf, keep, was, prev, topB, out, hle, hen, hsr, hcl, hm, hstr, hOw, -, -, hK⟩ := h
  subst hstr
  intro σ N0 e q trace subj vals fuel hN _ hst hF hb hs hfu
  haveI I := blurStandH libT N0
  have h0 : @FinAtA libS _ _ (standH libT N0) (standHO libT N0) (Stands libT N0) (blurStandH libT N0)
      (CallAns.ref code gul) env code b nm out.str gul :=
    finAtA_of_member (ans := CallAns.ref code gul) env snd code b nm hc (hen libS) (hsr libS) hcl hm hOw
  rcases h0 subj vals hb hs with hfall | hlaw
  · -- the straight falls to its bell by subject: the oracle of the converse answers by the reference
    obtain ⟨hnb, hf2⟩ := hfall
    obtain ⟨y, hreb, hrun⟩ := hf2 (escH (gul := gul) (σ := σ) code need e) q trace gul
    have hL : LegitCall code need b true [y] :=
      ⟨by rw [hcb]; rfl, by rw [if_pos rfl]; exact ⟨y, rfl, Reb.fits hb hreb⟩⟩
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hfu
    have hM : Mink libT gul trace subj b.fol r := (nomm_agree libT gul code hc hin hb trace r).2 ⟨fuel, hr⟩
    obtain ⟨m, hm'⟩ := (nomm_agree libT gul code hc (hc b nmc hcb) hb trace r).1 hM
    obtain ⟨m', r', hr', hsame⟩ := hS b nmc out.str.need subj y trace m r hcb (hle b _ hnb) hb hreb hm'
    have e3 : fallL (gul := gul) code need b true [y] trace = some r' := refS_eq (gul := gul) hcb hr'
    rw [hrun, escH_call_legit hL, e3, hr]
    exact alike_of_toneSame hsame
  · have h1 := hlaw (escH (gul := gul) (σ := σ) code need e) q trace fuel hst
      (escH_atA hle hS hT (meanFrames_standH hK.here (hH env hle libT N0 hN)
        (standT_coldE hle hc hdet0 hdetT0)) fuel 0) hF (by rw [nommA_ref]; exact hfu)
    rw [nommA_ref, blur_eq_blurO] at h1
    exact h1

/-- **The backward clause of the contract, with `ToneRel`, of an entry by arguments compiled from an INLINED
nomm, at one gate**: the twin of `contractBwdAt_naryI`. -/
theorem contractBwdT_naryI {N : Needs} (hc : ∀ lib' : Lib, CodeOK lib' code)
    (hdet : NeedDet (gul := gul) code need) (hdetT : NeedDetT (gul := gul) code need)
    (hdet0 : NeedDet (gul := A 0) code need) (hdetT0 : NeedDetT (gul := A 0) code need)
    (hS : NeedDetS (gul := gul) code need)
    (hNa : ∀ b nd, need b = some nd → N b false = some nd)
    (hNm : ∀ b nm, code b = some nm → ∃ nd, N b true = some nd)
    {b : Bell} {nm nmc : Nomm} {str : Straight TM} (hcb : code b = some nmc)
    (hin : Annot libT code (SkaModel.Fits b.less) b.fol nm)
    (h : NaryOKBL (gul := gul) need code b nm str)
    (htr : TraceInL (gul := gul) N need code b nm str) (hH : HotJT N need code)
    {s : Noun} {vals : List Noun} (hb : SkaModel.Fits b.less s) (hf : FitsL (gul := gul) code nm s)
    (hs : split str.need s = some vals) :
    ContractBwdTAt gul libT N s b.fol vals str :=
  contractBwdT_nary (hc libS) hdet hdetT hNa hNm hin
    (FinBwdL.toX (finBwdL_of_naryB hc hcb hin hdet hdetT h))
    (finAtW_of_naryI (gul := gul) (hc libS) hcb hin h.toNaryOKB.toNaryOK) htr
    (finAtS_of_naryL (hc libS) hcb hin h hS hdetT hdet0 hdetT0 hH) hb hf hb hs

end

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

/-- **THE BACKWARD HALF OF THE CONTRACT of an entry by arguments at the pokes of the instance**: `ContractBwd`
itself (`ToneRel` at the end, every scry gate), of an entry from its birth at a state with the joint invariant and
a joint ghost table.  `nmc` is the nomm of the code table.  Named inputs: `NeedDetS` at every gate (owner FIN)
and `HotJT`. -/
theorem naryBornL_contractBwdT (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) {env : Env Total.Regs}
    {fold frozen : Bool} (hsoft : ∀ lib' : Lib, SoftRetX M Total.Regs lib' sccFuelX) (hW : WalkPre)
    (hWN : WalkPreN) (hF' : FinishOpt) {st : StX M H} {Q : Bell → Option (Straight TM)} (hI : InvJ st)
    (hQ : GhostJ (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st Q)
    {b : Bell} {nmc : Nomm} {s : Straight TM} (hcb : realOf st.long.code b = some nmc)
    (hB : ∀ gul, NaryBornL st Q b s gul)
    (hS : ∀ gul : Noun, NeedDetS (gul := gul) (realOf st.long.code) (gneed Q))
    (hH : RunSpec.HotJT (SkaModel.needOf (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st) (gneed Q)
      (realOf st.long.code))
    {x : Noun} {vals : List Noun} (hx : SkaModel.Fits b.less x) (hs : split s.need x = some vals) :
    ContractBwd libT (SkaModel.needOf (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st) x b.fol vals s :=
  contractBwd_of_at fun gul => by
    obtain ⟨nm, hin, hN, hf⟩ := naryBornL_inputs hI (hB gul)
    exact contractBwdT_naryI (need := gneed Q) (code := realOf st.long.code)
      (fun lib' => (hI.invK lib').codeOKS.toCodeOK) (hI.needDet hQ.tab gul) (hI.needDetT hQ.tab gul)
      (hI.needDet hQ.tab (A 0)) (hI.needDetT hQ.tab (A 0)) (hS gul)
      (fun b nd h => (hQ libS (A 0)).ask b nd h) (needOf_codeJ A0 hsoft hW hWN hF' hI) hcb hin hN
      (traceInL_of_naryLaw (hI.invK libS).codeOKS.toCodeOK hcb hin (hI.needDet hQ.tab gul)
        (hI.needDetT hQ.tab gul) hN
        (naryLawIn (fun lib' => (hI.invK lib').codeOKS.toCodeOK) (HotJT.toJ hH)))
      hH hx (hf x hx gul) hs

end QRet
end SkaModel
end Formalization

#print axioms Formalization.SkaModel.RunSpec.contractBwdT_nary
#print axioms Formalization.SkaModel.RunSpec.finAtS_of_naryL
#print axioms Formalization.SkaModel.RunSpec.contractBwdT_naryI
#print axioms Formalization.SkaModel.QRet.naryBornL_contractBwdT
