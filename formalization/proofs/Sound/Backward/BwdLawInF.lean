import proofs.Sound.Backward.BwdTraceFall
import proofs.Sound.Backward.BwdGhostL
import proofs.Sound.Backward.BwdInlFits
import proofs.Sound.Compile.FinInlineW

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # (LAW-IN) as a disjunction, and `htr` of the backward clause from it

The law over answers at a straight by arguments is a disjunction decided by the subject alone: the straight FALLS to
its bell by subject (`IsFall`, `proofs/Sound/Compile/Fin.lean`), or the law holds.

* `LawInF`: (LAW-IN) by arguments in that form.
* `traceInL_of_lawF`: (CALL-TRACE) at every scry gate from `LawInF` at every library (the reader of route (B),
  `traceIn_coreF` of `BwdTraceFall.lean`).  It takes (FIN) against an oracle that is right at every fuel
  (`FinAtW`), so a birth at the INLINED nomm is covered.
* `NaryLawIn`, `MonoLawIn`: in every environment with the facts of the birth
  (`NaryOKBL` / `MonoOKBL`), the law over answers at every library.  They are the theorems `naryLawIn`, `monoLawIn`
  of `BwdLawInB.lean`.
* `traceInL_of_naryLaw`, `traceInMonoL_of_monoLaw`: `htr` from them.
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {gul : Noun}

/-- **(LAW-IN) by arguments as a disjunction**: for a subject that fits and its split, the straight falls to its bell
by subject (through the shape `env.mine` of the function, `IsFall`), or the law over answers holds at it, at every
run whose reference returns a product with the pairs of that shape (the code returns its product in parts). -/
def LawInF (env : CallEnv) (N : Needs) (code : Bell → Option Nomm) (b : Bell) (nm : Nomm) (str : Straight TM)
    (gul : Noun := A 0) : Prop :=
  ∀ (subj : Noun) (vals : List Noun), SkaModel.Fits b.less subj → split str.need subj = some vals →
    IsFall env.mine env.need b str subj vals ∨
    ∀ {σ : Type} (N' : Needs) (O : Oracle σ) (st : σ) (trace : Trace)
      (ask : Trace → Noun → Bell → Option Tone) (mk0 : Noun → Noun → Option Tone),
      N ≤ N' → Stands libT N' trace → AskOK (gul := gul) env code ask mk0 →
      OracleOAt (gul := gul) (Stands libT N') O code env.need env.rets ask mk0 → Fits (gul := gul) code nm subj →
      (nommO libT gul ask (mkOf mk0) trace subj nm).isSome = true →
      (∀ v, nommO libT gul ask (mkOf mk0) trace subj nm = some (Tone.zero v) →
        (env.mine.parts v).isSome = true) →
      blur ((execEntry libT O st str vals trace gul).map (·.1)) =
        blur (nommO libT gul ask (mkOf mk0) trace subj nm)

section
variable {code : Bell → Option Nomm} {need : Bell → Option NeedOrd} {P : RetsOf}

/-- **(CALL-TRACE) from (LAW-IN) as a disjunction at every library, by arguments, at every scry gate.**  `nmc` is the
nomm of the code table, `nm` the nomm of the birth. -/
theorem traceInL_of_lawF {env : CallEnv} (hle : ∀ a nd, env.need a = some nd → need a = some nd)
    (hrl : ∀ a r, env.rets a = some r → P a = some r) {N : Needs}
    {b : Bell} {nm nmc : Nomm} {str : Straight TM}
    (hc : CodeOK libT code) (hcb : code b = some nmc) (hin : Annot libT code (SkaModel.Fits b.less) b.fol nm)
    (hL : ∀ lib' : Lib, @LawInF lib' ⟨⟩ env N code b nm str gul)
    (hF : FinAtW (gul := gul) need P code b nm str)
    (hdet : NeedDet (gul := gul) code need) (hdetT : NeedDetT (gul := gul) code need)
    (hpT : Drv.PureOKT (gul := gul) env code) (hrT : Drv.SureReadT (gul := gul) env code)
    (hRS : RetsSound libS b env.mine) :
    TraceInL (gul := gul) N P need code b nm str := by
  intro σ N' e q t subj vals a hN _ hst hf hb hs hrun
  refine traceIn_coreF env hle hrl hc hcb hin hb hst hdet hdetT hpT hrT hRS (fun k => ?_)
    (fun fuel hfu => hF _ q t subj vals fuel
      (fun n => ((escH_exact hdet hdetT P e).fwd (n + 1)).weaken (Nat.le_succ _) (Nat.le_refl _))
      ((escH_rets code need P e).at gul) hf.here hb hfu hs) hrun
  rcases hL (totL k libS) subj vals hb hs with hfa | hlaw
  · obtain ⟨hnb, hall⟩ := hfa
    obtain ⟨y, hy, he⟩ := hall ((escH (gul := gul) code need P e).escAt (Stands libT N') e) q t gul
    exact Or.inl ⟨hnb, y, hy, he⟩
  · refine Or.inr fun O ask mk0 hA hO hs' hmn => ?_
    have eG : Stands libS N' = Stands (totL k libS) N' := funext fun t => propext (stands_lib libS _)
    rw [eG] at hO
    exact hlaw N' O q t ask mk0 hN ((stands_lib libS _).1 hst) hA hO (hf _) hs' hmn

end

/-! ## `htr` per environment of the birth -/

/-- **(LAW-IN) of an entry by arguments, per environment of its birth** (the theorem `naryLawIn` of `BwdLawInB.lean`):
in every environment with the facts of `NaryOKBL`, the law as a disjunction at every library. -/
def NaryLawIn (N : Needs) (need : Bell → Option NeedOrd) (code : Bell → Option Nomm) (b : Bell) (nm : Nomm)
    (str : Straight TM) (gul : Noun := A 0) : Prop :=
  ∀ {hel fre : Cape} (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sf : Bool) (keep : Bool) (was prev : Option NeedOrd)
    (topB : NeedOrd) (out : MemOut TM),
    (∀ a nd, env.need a = some nd → need a = some nd) → (∀ lib' : Lib, @EnvOK lib' ⟨⟩ env snd code gul) →
    (∀ lib' : Lib, @SureRead lib' ⟨⟩ env code gul) →
    Cls (gul := gul) env snd code false sf nm →
    memberDone env snd b nm hel fre keep was prev topB = some out → out.str = str →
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
theorem traceInL_of_naryLaw {N : Needs} {P : RetsOf} {need : Bell → Option NeedOrd} {code : Bell → Option Nomm}
    {b : Bell} {nm nmc : Nomm} {str : Straight TM} (hc : CodeOK libT code) (hcb : code b = some nmc)
    (hin : Annot libT code (SkaModel.Fits b.less) b.fol nm)
    (hdet : NeedDet (gul := gul) code need) (hdetT : NeedDetT (gul := gul) code need)
    (h : NaryOKBL (gul := gul) need P code b nm str) (hL : NaryLawIn (gul := gul) N need code b nm str) :
    TraceInL (gul := gul) N P need code b nm str := by
  have hF : FinAtW (gul := gul) need P code b nm str :=
    finAtW_of_naryI (gul := gul) hc hcb hin (h.toNaryOKB hc).toNaryOK
  obtain ⟨env, snd, sf, keep, was, prev, topB, hel, fre, out, hle, hen, hsr, hcl, hm, hstr, hOw, hpT, hrT, -, hrl,
    hRS⟩ := h
  intro σ
  exact traceInL_of_lawF hle hrl hc hcb hin (hL env snd sf keep was prev topB out hle hen hsr hcl hm hstr hOw) hF
    hdet hdetT hpT hrT (hRS libS)

/-- **`htr` by subject from the law per environment.** -/
theorem traceInMonoL_of_monoLaw {N : Needs} {P : RetsOf} {need : Bell → Option NeedOrd} {code : Bell → Option Nomm}
    {nm : Nomm} {str : Straight TM} (hc : CodeOK libT code)
    (hdet : NeedDet (gul := gul) code need) (hdetT : NeedDetT (gul := gul) code need)
    (h : MonoOKBL (gul := gul) need P code nm str) (hL : MonoLawIn (gul := gul) N need code nm str) :
    TraceInMonoL (gul := gul) N P need code nm str := by
  have hF : FinMonoAt (gul := gul) need P code nm str := finMonoAt_of_mono hc h.toMonoOKB.toMonoOK
  obtain ⟨env, snd, hle, hen, hu, hpT, hrT, -, hrl⟩ := h
  intro σ
  exact traceInMonoL_of_law hle hrl (hL env snd hle hen hu) hF hdet hdetT hpT hrT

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

end QRet
end SkaModel
end Formalization
