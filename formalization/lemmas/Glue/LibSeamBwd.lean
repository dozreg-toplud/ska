import lemmas.Glue.LibPill
import lemmas.Bwd.BwdSeam

/-! # (LIB): the converse at the pill's library (track BWD, run three, 2026-12-23)

The laws stand at the library of the section (`LibAt`, `libT`, `lemmas/Run/Model/Ska/CompDirect.lean`).  Here the
theorem of the converse of a function by arguments (`finBwd_of_cls_cn`, `lemmas/Bwd/BwdProgTop.lean`) is taken at
`libP`, the library built from the pill (`lemmas/Glue/LibPill.lean`), and concluded with the library visible:
`execEntry libP`, `nommF libP` (`finBwd_at`, `lemmas/Bwd/BwdSeam.lean`).  It is the check that the seam closes:
the hypotheses are the theorem's own, read at `libP` through the instance binder `[LibAt libP]`, which a caller
discharges by `⟨⟩`.  There is no global instance.
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.Glue
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

/-- **(BWD) of a function by arguments at the pill's library**, the library visible in the conclusion. -/
theorem finBwd_of_cls_cn_atP [LibAt libP] (env : CallEnv) (snd : Nomm → NeedOrd → Bool)
    (code : Bell → Option Nomm) (b : Bell) (nm : Nomm) {str : Straight TM}
    (S : MemberSteps env snd b nm Option.none str)
    (hc : CodeOK libP code) (hen : EnvOK env snd code) (hsr : SureRead env code) {sf : Bool}
    (hcl : Cls env snd code false sf Option.none nm)
    (hpT : Drv.PureOKT env code) (hrT : ∀ b, Drv.SureReadAtT code b (env.sure b))
    (hcn : capeNorm S.cape = true)
    (h1 : NeedDet code env.need) (h2 : NeedDetT code env.need) :
    ∀ {σ : Type} (O : Oracle σ) (st : σ) (trace : Trace) (subj : Noun) (vals : List Noun),
      OracleBwd O code env.need → TraceBlind O → Fits code nm subj →
      SkaModel.Fits b.less subj → split str.need subj = some vals →
      (execEntry libP O st str vals trace (A 0)).isSome = true →
      ∃ fuel, (nommF libP (A 0) code fuel trace subj nm).isSome = true :=
  (finBwd_at libP env.need code b nm str).1
    (finBwd_of_cls_cn env snd code b nm S hc hen hsr hcl hpT hrT hcn h1 h2)

end Formalization.SkaModel.RunSpec

#print axioms Formalization.SkaModel.RunSpec.finBwd_of_cls_cn_atP
