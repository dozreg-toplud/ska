import lemmas.Bwd.BwdLawInB
import lemmas.Bwd.BwdToneFin

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The backward clause WITH `ToneRel` at the pokes, by subject (track BWD, run seven)

`monoBornL_contractBwdH` (`BwdLawInB.lean`) ends in the coarse likeness (`ContractBwdG`).  Here the same entry
gets the backward half of the contract itself:

* `standE_of_standT`, `HotT.toE`, `HotJT`, `HotJT.toJ`: the field `hot` at the finer `standT` gives it at `standE`,
  so ONE named statement about `hot` is left (`HotJT`; it goes by `standT_hotE` once the field `hot` of
  `MeanFrames` has the premise of a cell formula).
* `contractBwdT_monoB`: the clause at a gate of an entry by subject that is the model's compile (`MonoOKBL`):
  `contractBwdT_mono` with `FinMonoAtS` from `finMonoAtS_of_unary`, the node facts from (K) (the conjunct
  `KonstL`), `HotJT` and (C) (`standT_coldE`).
* **`monoBornL_contractBwdT`**: `ContractBwd libT (needOf ..) x b.fol [x] s` of an entry by subject born at a
  state with the joint invariant and a joint ghost table.  NAMED INPUTS: `NeedDetS` at every gate (owner FIN;
  FIN's `needDetS_of_needDetM` gives it from `NeedDetM`) and `HotJT`.
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {gul : Noun}

/-- Alike under `standT`, alike under `standE`. -/
theorem standE_of_standT {lib : Lib} {N : Needs} {f g : Frame} (h : standT lib N f = standT lib N g) :
    standE lib N f = standE lib N g :=
  congrArg (fun p : (Frame → Prop) × Frame => ((∃ m, p.1 m), p.2)) h

/-- The field `hot` at `standT` gives the field at `standE`. -/
theorem HotT.toE {lib : Lib} {N : Needs} {env : CallEnv} {code : Bell → Option Nomm} (h : HotT lib N env code) :
    HotE lib N env code :=
  fun b nd trap vals h1 h2 h3 h4 h5 => standE_of_standT (h b nd trap vals h1 h2 h3 h4 h5)

/-- **THE NAMED HYPOTHESIS ABOUT `hot`**: the field `hot` of `MeanFrames` at `standT`, at every environment below
the table of needs, every library, every table of needs above `N`.  The `standT` twin of `HotJ`
(`BwdLawInB.lean`), which it gives (`HotJT.toJ`). -/
def HotJT (N : Needs) (need : Bell → Option NeedOrd) (code : Bell → Option Nomm) : Prop :=
  ∀ (env : CallEnv), (∀ a nd, env.need a = some nd → need a = some nd) →
    ∀ (lib' : Lib) (N' : Needs), N ≤ N' → HotT lib' N' env code

section
variable {code : Bell → Option Nomm} {need : Bell → Option NeedOrd}

/-- **The backward clause of the contract, with `ToneRel`, of an entry by subject that is the model's compile,
at the scry gate `gul`** (`MonoOKBL`).  Beside the inputs of `contractBwdAt_monoB`: (NEED-DET) in its two
directions at the gate `A 0` (`+mack` is stated there), `NeedDetS` and `HotJT`. -/
theorem contractBwdT_monoB {N : Needs} (hc : ∀ lib' : Lib, CodeOK lib' code)
    (hfol : ∀ lib' : Lib, @FolOK lib' ⟨⟩ code gul) (hdet : NeedDet (gul := gul) code need)
    (hdetT : NeedDetT (gul := gul) code need)
    (hdet0 : NeedDet (gul := A 0) code need) (hdetT0 : NeedDetT (gul := A 0) code need)
    (hS : NeedDetS (gul := gul) code need)
    (hNa : ∀ b nd, need b = some nd → N b false = some nd)
    (hNm : ∀ b nm, code b = some nm → ∃ nd, N b true = some nd)
    {b : Bell} {nm : Nomm} {str : Straight TM} (hcb : code b = some nm)
    (h : MonoOKBL (gul := gul) need code nm str)
    (htr : TraceInMonoL (gul := gul) N need code nm str) (hH : HotJT N need code)
    {s : Noun} (hb : SkaModel.Fits b.less s) :
    ContractBwdTAt gul libT N s b.fol [s] str := by
  have hFS : FinMonoAtS (gul := gul) N need code nm str := by
    obtain ⟨env, snd, hle, hen, hu, -, -, hK⟩ := h
    exact finMonoAtS_of_unary (hc libS) (hen libS) hu hle hS hdetT
      (fun N0 hN => meanFrames_standH hK.here (hH env hle libT N0 hN) (standT_coldE hle (hc libS) hdet0 hdetT0))
  exact contractBwdT_mono (hc libS) hdet hdetT hNa hNm (hc libS b nm hcb)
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

/-- `HotJT` gives `HotJ`. -/
theorem HotJT.toJ {N : Needs} {need : Bell → Option NeedOrd} {code : Bell → Option Nomm}
    (h : RunSpec.HotJT N need code) : HotJ N need code :=
  fun env hle lib' N' hN => (h env hle lib' N' hN).toE

/-- **THE BACKWARD HALF OF THE CONTRACT of an entry by subject at the pokes of the instance**: `ContractBwd`
itself (`ToneRel` at the end, every scry gate), of an entry born at a state with the joint invariant and a joint
ghost table.  Named inputs: `NeedDetS` at every gate (owner FIN) and `HotJT`. -/
theorem monoBornL_contractBwdT (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) {env : Env Total.Regs}
    {fold frozen : Bool} (hsoft : ∀ lib' : Lib, SoftRetX M Total.Regs lib' sccFuelX) (hW : WalkPre)
    (hWN : WalkPreN) (hF : FinishOpt) {st : StX M H} {Q : Bell → Option (Straight TM)} (hI : InvJ st)
    (hQ : GhostJ (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st Q)
    {b : Bell} {nm : Nomm} {s : Straight TM} (hcb : realOf st.long.code b = some nm)
    (hB : ∀ gul, MonoBornL st Q b s gul)
    (hS : ∀ gul : Noun, NeedDetS (gul := gul) (realOf st.long.code) (gneed Q))
    (hH : RunSpec.HotJT (SkaModel.needOf (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st) (gneed Q)
      (realOf st.long.code))
    {x : Noun} (hx : SkaModel.Fits b.less x) :
    ContractBwd libT (SkaModel.needOf (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st) x b.fol [x] s :=
  contractBwd_of_at fun gul => by
    obtain ⟨nm', hnm', h⟩ := hB gul
    rw [hcb] at hnm'
    cases hnm'
    exact contractBwdT_monoB (need := gneed Q) (code := realOf st.long.code)
      (fun lib' => (hI.invK lib').codeOKS.toCodeOK)
      (fun lib' => @RunSpec.Drv.CodeOKS.folOK lib' ⟨⟩ gul _ (hI.invK lib').codeOKS)
      (hI.needDet hQ.tab gul) (hI.needDetT hQ.tab gul) (hI.needDet hQ.tab (A 0)) (hI.needDetT hQ.tab (A 0))
      (hS gul) (fun b nd h => (hQ libS (A 0)).ask b nd h) (needOf_codeJ A0 hsoft hW hWN hF hI) hcb h
      (traceInMonoL_of_monoLaw (hI.invK libS).codeOKS.toCodeOK (hI.needDet hQ.tab gul) (hI.needDetT hQ.tab gul) h
        (monoLawIn (fun lib' => (hI.invK lib').codeOKS.toCodeOK) (HotJT.toJ hH)))
      hH hx

end QRet
end SkaModel
end Formalization

#print axioms Formalization.SkaModel.RunSpec.contractBwdT_monoB
#print axioms Formalization.SkaModel.QRet.monoBornL_contractBwdT
