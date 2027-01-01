import proofs.Sound.Backward.BwdLawInB
import proofs.Sound.Backward.BwdToneFin

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The backward clause WITH `ToneRel` at the pokes, by subject

Here an entry of the table of codes by subject
gets the backward half of the contract itself:

* `contractBwdT_monoB`: the clause at a gate of an entry by subject that is the model's compile (`MonoOKBL`):
  `contractBwdT_mono` with `FinMonoAtS` from `finMonoAtS_of_unary`, the node facts from (K) (the conjunct
  `KonstL`), (M) with the cell formula (`standT_hotE`) and (C) (`standT_coldE`).
* **`monoBornL_contractBwdT`**: `ContractBwd libT (needOf ..) x b.fol [x] s` of an entry by subject born at a
  state with the joint invariant and a joint ghost table.  One hypothesis: `NeedDetS` at every gate, which
  `needDetS_of_needDetMJ` (`BwdToneCode.lean`) supplies from the theorem `needDetMJ`.
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {gul : Noun}

section
variable {code : Bell → Option Nomm} {need : Bell → Option NeedOrd}

/-- **The backward clause of the contract, with `ToneRel`, of an entry by subject that is the model's compile,
at the scry gate `gul`** (`MonoOKBL`).  It takes (NEED-DET) in its two
directions at the gate `A 0` (`+mack` is stated there) and `NeedDetS`. -/
theorem contractBwdT_monoB {N : Needs} {P : RetsOf} (hc : ∀ lib' : Lib, CodeOK lib' code)
    (hfol : ∀ lib' : Lib, @FolOK lib' ⟨⟩ code gul) (hdet : NeedDet (gul := gul) code need)
    (hdetT : NeedDetT (gul := gul) code need)
    (hdet0 : NeedDet (gul := A 0) code need) (hdetT0 : NeedDetT (gul := A 0) code need)
    (hS : NeedDetS (gul := gul) code need)
    (hNa : ∀ b nd, need b = some nd → N b false = some nd)
    (hNm : ∀ b nm, code b = some nm → ∃ nd, N b true = some nd)
    (hPa : ∀ b nm nd, code b = some nm → need b = some nd → ∃ x, P b = some x)
    {b : Bell} {nm : Nomm} {str : Straight TM} (hcb : code b = some nm)
    (h : MonoOKBL (gul := gul) need P code nm str)
    (htr : TraceInMonoL (gul := gul) N P need code nm str)
    {s : Noun} (hb : SkaModel.Fits b.less s) :
    ContractBwdTAt gul libT N P s b.fol [s] str := by
  have hFS : FinMonoAtS (gul := gul) N P need code nm str := by
    obtain ⟨env, snd, hle, hen, hu, -, -, hK, hrl⟩ := h
    exact finMonoAtS_of_unary (hc libS) (hen libS) hu hle hrl hS hdetT
      (fun N0 hN => meanFrames_standH hK.here hle (fun a nd h => (show Needs.le N N0 from hN) a false nd (hNa a nd (hle a nd h)))
        (hen libS).bell (hc libS) hdet0 hdetT0)
  exact contractBwdT_mono (hc libS) hdet hdetT hNa hNm hPa (hc libS b nm hcb)
    (FinMonoBwdL.toX (finMonoBwdL_of_monoB hc hdet hdetT h))
    (finMonoAt_of_mono (hc libS) h.toMonoOKB.toMonoOK) htr hFS hb
    (fun lib' => @fits_of_table lib' ⟨⟩ gul code (hc lib') (hfol lib') b nm s hcb hb)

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

/-- **THE BACKWARD HALF OF THE CONTRACT of an entry by subject at the pokes of the instance**: `ContractBwd` itself
(`ToneRel` at the end, every scry gate), of an entry born at a state with the joint invariant and a joint ghost table,
at the table of shapes `P` of the birth (`hPa`: it has every bell with code and a need).  Named input: `NeedDetS` at
every gate. -/
theorem monoBornL_contractBwdT (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) {env : Env Total.Regs}
    {fold frozen : Bool} (hsoft : ∀ lib' : Lib, SoftRetX M Total.Regs lib' sccFuelX) (hW : WalkPre)
    (hWN : WalkPreN) (hF : FinishOpt) {st : StX M H} {Q : Bell → Option (Straight TM)} (hI : InvJ st)
    (hQ : GhostJ (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st Q)
    {P : RetsOf} (hPa : ∀ b nm nd, realOf st.long.code b = some nm → gneed Q b = some nd → ∃ x, P b = some x)
    {b : Bell} {nm : Nomm} {s : Straight TM} (hcb : realOf st.long.code b = some nm)
    (hB : ∀ gul, MonoBornL st Q P b s gul)
    (hS : ∀ gul : Noun, NeedDetS (gul := gul) (realOf st.long.code) (gneed Q))
    {x : Noun} (hx : SkaModel.Fits b.less x) :
    ContractBwd libT (SkaModel.needOf (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st) P x b.fol [x] s :=
  contractBwd_of_at fun gul => by
    obtain ⟨nm', hnm', h⟩ := hB gul
    rw [hcb] at hnm'
    cases hnm'
    exact contractBwdT_monoB (need := gneed Q) (code := realOf st.long.code)
      (fun lib' => (hI.invK lib').codeOKS.toCodeOK)
      (fun lib' => @RunSpec.Drv.CodeOKS.folOK lib' ⟨⟩ gul _ (hI.invK lib').codeOKS)
      (hI.needDet hQ.tab gul) (hI.needDetT hQ.tab gul) (hI.needDet hQ.tab (A 0)) (hI.needDetT hQ.tab (A 0))
      (hS gul) (fun b nd h => (hQ libS (A 0)).ask b nd h) (needOf_codeJ A0 hsoft hW hWN hF hI) hPa hcb h
      (traceInMonoL_of_monoLaw (hI.invK libS).codeOKS.toCodeOK (hI.needDet hQ.tab gul) (hI.needDetT hQ.tab gul) h
        (monoLawIn (fun lib' => (hI.invK lib').codeOKS.toCodeOK) (fun b nd h => (hQ libS (A 0)).ask b nd h)))
      hx

end QRet
end SkaModel
end Formalization
