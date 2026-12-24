import lemmas.Bwd.BwdBridge
import lemmas.Bwd.BwdProg
import lemmas.Bwd.BwdNeed
import lemmas.Bwd.BwdEnvTab
import lemmas.Bwd.BwdContract
import lemmas.Fin.FinAdapt
import lemmas.Fin.FinEnvTop

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # (BWD), part twenty-two: the converse of a function from the ONE-DIRECTIONAL laws of the pieces, and at the table (track BWD, run three, 2026-12-22)

Route (B) reads the converse off a forward law at two totalizations of the answers (`ret_of_tot`, `BwdAbs.lean`):
it takes of the run only that it grows with its oracle and that the forward law over answers describes it.  Run
two applied it to the closed code behind `+run` and carried the rest of the compile across by the
two-directional (COERCE) (`CoerceLaw`) and (SOFT-EMIT) at the root (`SoftEmitAt`), neither of which is a theorem.
Here it is applied to the code of the FUNCTION (the block code behind the load of the baked registers): the
forward law over answers of that run is track FIN's own composition (`fin_tail1`, `FinOpen.lean`) with the open
law of the walk over answers in the place of the open law over `nommF`.  So the converse takes of the pieces what
(FIN) takes, in the direction (FIN) has them: the one-directional (COERCE) (`CoerceLaw1`), (BAKE), (STRAIGHT),
(SOFT), all theorems of track FIN from `Cls` and (CAPE-NORM).  No backward simulation, no `SoftEmitAt`.

* `runS_done_enterO`: the open law at the root over answers, from `RunEqO`.
* `bwd_tail1`, `finBwdX_of_open`, `finBwdX_of_open_pes`: (BWD) for the exact oracles from `RunEqO`, the three
  total facts, `CoerceLaw1`, `BakeLaw`, `StraightLaw` (and `SoftLaw` at a pessimized shape).
* `MemberSteps.pieces_of_cls`: the leaves behind `+run` and `CoerceLaw1` from `Cls` and (CAPE-NORM), by FIN's
  chain (`sim_T_of`, `s1Pre_of`, `walk_s3`, `doneAt_of_preR`, `coerceLaw1_of_sim`), as `fin_of_cls` composes it.
* `finBwd_of_cls_cn`, `finBwd_of_cls_pes_cn`: (BWD) of a function by arguments from `Cls`, (CAPE-NORM), the
  total facts of the environment and (NEED-DET) in its two directions.  Nothing is left of the code.
* `MonoOKB`, `NaryOKB`: an entry is the model's compile (FIN's `MonoOK`, `NaryOK`, word for word), in an
  environment that has (PURE-T) and (SURE-READ-T).
* `finMonoBwd_of_env`, `finBwd_of_env`: (BWD) from the compile in such an environment, at its needs.
* `finMonoBwd_of_monoB`, `finBwd_of_naryB`: (BWD) of such an entry at the needs of the table.
* `prog_bwd_top_args`, `prog_bwd_top_subj`, `prog_bwd_mono_only`: (BWD-PROG) at a bell with (FIN) and (BWD) of
  every entry discharged.
* `progB_of_top`: `ProgB` of FIN's induction at the indirect call (`FinContract.lean`) from such a table.
* `monoOKB_of_unary`, `naryOKB_of_ev`: the two at the compiles of the driver.
-/

set_option linter.unusedVariables false

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {gul : Noun}

/-! ## 1. The converse of the function from the forward laws of the pieces -/

/-- **The open law at the root, over answers**: the shape of FIN's adapter `runS_done_enter` (`FinOpen.lean`),
from the abstract law of the walk.  No law 5.7: the code is the open code. -/
theorem runS_done_enterO {env : CallEnv} {code : Bell → Option Nomm} {nm : Nomm} {s1 : GenSf TM}
    {nex : NextL LS} (h : RunEqO (gul := gul) env code Option.none nm CGoalL.done (GenSf.ofGen gen0) s1 nex)
    (O : Oracle σ) (st : σ) (trace : Trace) (subj : Noun) (ask : Trace → Noun → Bell → Option Tone)
    (mk0 : Noun → Noun → Option Tone) (f : Form)
    (hA : AskOK (gul := gul) env code ask mk0) (hO : OracleO (gul := gul) O code env.need ask mk0) (hF : Fits (gul := gul) code nm subj)
    (hs : (nommO libT gul ask (mkOf mk0) trace subj nm).isSome = true) :
    RunSpec.blur (RunS (gul := gul) (World.enter O st trace) s1 nex.th (about subj nex.th.there nex.laz f)) =
      RunSpec.blur (nommO libT gul ask (mkOf mk0) trace subj nm) := by
  obtain ⟨f', he⟩ := h (World.enter O st trace) subj [] ask mk0 f
    ⟨fun k x hk => (by
        rw [show HoonMap.get (World.enter O st trace).store k = none from HoonMap.get_empty k] at hk
        cases hk),
      fun q hq => (by cases hq), by wold_good⟩
    (fun _ hl => by cases hl) List.Pairwise.nil (fun _ _ hr => by cases hr) hA hO (FitsS.ofNone hF)
    (fun _ hx => by cases hx) hs
  have he' : RunSpec.blur (RunS (gul := gul) (World.enter O st trace) s1 nex.th
        (about subj nex.th.there nex.laz f ++ riders nex.th.there [])) =
      RunSpec.blur (match nommO libT gul ask (mkOf mk0) trace subj nm with
        | some (Tone.zero v) => KS (gul := gul) (World.enter O st trace) (GenSf.ofGen gen0) CGoalL.done v f' []
        | r => r) := he
  have e1 : about subj nex.th.there nex.laz f ++ riders nex.th.there [] = about subj nex.th.there nex.laz f := by
    simp [riders]
  rw [e1] at he'
  rw [he']
  cases hn : nommO libT gul ask (mkOf mk0) trace subj nm with
  | none => rfl
  | some r => cases r <;> rfl

/-- **From the block code after the load of the baked registers back to Nock, by route (B)**: the run of that
code grows with its oracle, and at every oracle that is right for the answers it is what the reference over the
answers gives ((BAKE), the one-directional (COERCE), the open law over answers: FIN's `fin_tail1` over
answers).  So where it returns under an exact oracle the reference returns (`ret_of_tot`). -/
theorem bwd_tail1 (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (b : Bell) (nm : Nomm)
    {pes : Option NeedOrd} {str : Straight TM} (S : MemberSteps env snd b nm pes str)
    (hL : RunEqO (gul := (A 0)) env code Option.none nm CGoalL.done (GenSf.ofGen gen0) S.s1 S.nex)
    (hpT : Drv.PureOKT (gul := (A 0)) env code)
    (hsT : ∀ b ned, env.need b = some ned → needSoft ned (env.sure b) b.less = some false →
      Drv.SureAtT (gul := (A 0)) code b ned)
    (hrT : ∀ b, Drv.SureReadAtT (gul := (A 0)) code b (env.sure b))
    (hCo : CoerceLaw1 (gul := (A 0)) b.less S.s1 S.nex S.nedF S.s3)
    (hBa : BakeLaw b.less S.nedF S.bak S.nex.th.there S.g3 S.g4)
    (O : Oracle σ) (st : σ) (trace : Trace) (subj : Noun) (mB : Regs)
    (hO : OracleX (gul := (A 0)) O code env.need) (hF : Fits (gul := (A 0)) code nm subj) (hB : SkaModel.Fits b.less subj)
    (hmB : fillNeed whole S.bak.1 subj HoonMap.empty = some mB)
    (hrun : (runFrom O (unpM S.g4) [] (A 0) st mB trace (jmp0 S.nex.th.there)).isSome = true) :
    ∃ fuel, (nommF libT (A 0) code fuel trace subj nm).isSome = true := by
  refine ret_of_tot env code nm trace subj
    (fun O' => (runFrom O' (unpM S.g4) [] (A 0) st mB trace (jmp0 S.nex.th.there)).map (·.1)) hO
    (fun O' a hle ha => ?_) (fun O' ask mk0 hA hOO hs => ?_) hpT hsT hrT (by rw [Option.isSome_map]; exact hrun)
  · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 ha
    exact Option.map_eq_some_iff.2 ⟨y, runFrom_mono hle _ _ _ _ _ _ _ y hy, rfl⟩
  · obtain ⟨mF, hmF, hbk⟩ := hBa O' st trace (A 0) subj mB hB hmB
    obtain ⟨f, hf⟩ := hCo (by rw [S.done]; rfl) O' st trace subj mF hOO.trace hB hmF
    have hopen := runS_done_enterO (gul := A 0) hL O' st trace subj ask mk0 f hA hOO hF hs
    show RunSpec.blur ((runFrom O' (unpM S.g4) [] (A 0) st mB trace (jmp0 S.nex.th.there)).map (·.1)) = _
    rw [hbk, ← run_closed O' st mF trace S.s3 S.g3 (jmp0 S.nex.th.there) S.done]
    cases hr : RunS (gul := (A 0)) (World.enter O' st trace) S.s1 S.nex.th (about subj S.nex.th.there S.nex.laz f) with
    | none =>
      have := blur_isSome hopen
      rw [hr, hs] at this
      cases this
    | some r =>
      obtain ⟨r', hr', hb⟩ := hf r hr
      rw [hr', ← hb, ← hr]
      exact hopen

/-- **(BWD) for the exact oracles at a shape that is not pessimized**, from the abstract law of the walk, the
three total facts and the laws of the pieces in the direction (FIN) has them. -/
theorem finBwdX_of_open (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (b : Bell)
    (nm : Nomm) {str : Straight TM} (S : MemberSteps env snd b nm Option.none str)
    (hL : RunEqO (gul := (A 0)) env code Option.none nm CGoalL.done (GenSf.ofGen gen0) S.s1 S.nex)
    (hpT : Drv.PureOKT (gul := (A 0)) env code)
    (hsT : ∀ b ned, env.need b = some ned → needSoft ned (env.sure b) b.less = some false →
      Drv.SureAtT (gul := (A 0)) code b ned)
    (hrT : ∀ b, Drv.SureReadAtT (gul := (A 0)) code b (env.sure b))
    (hCo : CoerceLaw1 (gul := (A 0)) b.less S.s1 S.nex S.nedF S.s3)
    (hBa : BakeLaw b.less S.nedF S.bak S.nex.th.there S.g3 S.g4)
    (hSt : StraightLaw S.g4 S.bak.1 S.nex.th.there str) :
    FinBwdX (gul := (A 0)) env.need code b nm str := by
  intro σ O st trace subj vals hO hF hB hsp hrun
  obtain ⟨hneed, hrunS⟩ := hSt
  rw [hneed] at hsp
  obtain ⟨mB, hmB⟩ := fill_of_split whole S.bak.1 subj vals HoonMap.empty hsp
  rw [hrunS O st trace (A 0) subj vals mB hsp hmB] at hrun
  exact bwd_tail1 env snd code b nm S hL hpT hsT hrT hCo hBa O st trace subj mB hO hF hB hmB hrun

/-- **(BWD) for the exact oracles at a pessimized shape**, from the same and (SOFT).  When the subject lacks a
part of the entry need the code is the fall, and the backward oracle says that the reference returns (clause
`soft`), as in `finBwdX_of_steps_pes`. -/
theorem finBwdX_of_open_pes (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (b : Bell)
    (nm : Nomm) {np : NeedOrd} {str : Straight TM} (S : MemberSteps env snd b nm (some np) str)
    (hL : RunEqO (gul := (A 0)) env code Option.none nm CGoalL.done (GenSf.ofGen gen0) S.s1 S.nex)
    (hpT : Drv.PureOKT (gul := (A 0)) env code)
    (hsT : ∀ b ned, env.need b = some ned → needSoft ned (env.sure b) b.less = some false →
      Drv.SureAtT (gul := (A 0)) code b ned)
    (hrT : ∀ b, Drv.SureReadAtT (gul := (A 0)) code b (env.sure b))
    (hCo : CoerceLaw1 (gul := (A 0)) b.less S.s1 S.nex S.nedF S.s3)
    (hBa : BakeLaw b.less S.nedF S.bak S.nex.th.there S.g3 S.g4)
    (hSo : ∀ nd first g', coerceSoftM b (env.ring b) np S.bak.1 S.nex.th.there S.g4 = some ((nd, first), g') →
      toStraightF g'.cond g'.blocks nd first = some str →
      SoftLaw b S.g4 S.bak.1 S.nex.th.there g' nd first ∧ StraightLaw g' nd first str)
    (hcb : code b = some nm) (hnb : env.need b = some str.need) :
    FinBwdX (gul := (A 0)) env.need code b nm str := by
  intro σ O st trace subj vals hO hF hB hsp hrun
  have hfin := S.fin
  simp only [Option.map_some, finPes] at hfin
  cases hcs : coerceSoftM b (env.ring b) np S.bak.1 S.nex.th.there S.g4 with
  | none => rw [hcs] at hfin; cases hfin
  | some x =>
    obtain ⟨⟨nd, first⟩, g'⟩ := x
    rw [hcs] at hfin
    simp only [Option.bind_some] at hfin
    obtain ⟨hSoft, hneed, hrunS⟩ := hSo nd first g' hcs hfin
    have hsp' := hsp
    rw [hneed] at hsp'
    obtain ⟨m', hm'⟩ := fill_of_split whole nd subj vals HoonMap.empty hsp'
    rw [hrunS O st trace (A 0) subj vals m' hsp' hm'] at hrun
    have hS := hSoft O st trace (A 0) subj m' hB hm'
    cases hfb : fillNeed whole S.bak.1 subj HoonMap.empty with
    | some mB =>
      rw [hfb] at hS
      rw [hS] at hrun
      exact bwd_tail1 env snd code b nm S hL hpT hsT hrT hCo hBa O st trace subj mB hO hF hB hfb hrun
    | none =>
      rw [hfb] at hS
      obtain ⟨x, hx, hrun'⟩ := hS
      rw [hrun'] at hrun
      cases ha : O.call st b true [x] trace (A 0) with
      | none => rw [ha] at hrun; cases hrun
      | some a =>
        obtain ⟨m, r, hr, -⟩ := hO.bwd.soft st b nm str.need subj x trace a hcb hnb hB (hneed ▸ hx) ha
        exact ⟨m, by rw [hr]; rfl⟩

/-- **The leaves of the compile behind `+run` and the one-directional (COERCE)**, from `Cls` and (CAPE-NORM) of
the cape of the bell: FIN's chain of `fin_of_cls`, stopped where the laws of the pieces take it. -/
theorem MemberSteps.pieces_of_cls {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {code : Bell → Option Nomm}
    {b : Bell} {nm : Nomm} (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf none nm) {pes : Option NeedOrd} {str : Straight TM}
    (S : MemberSteps env snd b nm pes str) (hcn : capeNorm S.cape = true) :
    S.runLeaves ∧ CoerceLaw1 (gul := gul) b.less S.s1 S.nex S.nedF S.s3 := by
  have h := S.sim_T_of hc hen hsr hcl hcn
  have h1 := s1Pre_of (S.preStS_of hc hen hsr hcl) (S.reqCov_of hc hen hsr hcl) (S.reqN_of hc hen hsr hcl)
    (S.reqFree_of hc hen hsr hcl) (S.free_of hc hen hsr hcl) (S.epi_of hc hen hsr hcl)
    (S.before_of hc hen hsr hcl) (S.preR_of hc hen hsr hcl)
  have hf := collapseShapeS_fresh S.col
  have hw := walkIn_of_s1 (nedF := S.nedF) h1 hf.1 hf.2.1 hf.2.2
  obtain ⟨P', h'⟩ := walk_s3 S hw.1 h.2 hw.2.1 hw.2.2
  have hD := doneAt_of_preR h'.1 h'.2.1 h'.2.2.1 h'.2.2.2
  exact ⟨⟨S.runLeaves_of hc hen hsr hcl, S.d6_of_doneAt hD⟩, coerceLaw1_of_sim h.1 h'.1.ok hD⟩

/-- **(BWD) of a function by arguments at a shape that is not pessimized, from `Cls` and (CAPE-NORM)**: the laws
of the pieces are FIN's theorems, the law of the walk is the port's.  What is left: the total facts of the
environment and (NEED-DET) in its two directions. -/
theorem finBwd_of_cls_cn (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (b : Bell)
    (nm : Nomm) {str : Straight TM} (S : MemberSteps env snd b nm Option.none str)
    (hc : CodeOK libT code) (hen : EnvOK (gul := (A 0)) env snd code) (hsr : SureRead (gul := (A 0)) env code) {sf : Bool}
    (hcl : Cls (gul := (A 0)) env snd code false sf Option.none nm)
    (hpT : Drv.PureOKT (gul := (A 0)) env code) (hrT : ∀ b, Drv.SureReadAtT (gul := (A 0)) code b (env.sure b))
    (hcn : capeNorm S.cape = true)
    (h1 : NeedDet (gul := (A 0)) code env.need) (h2 : NeedDetT (gul := (A 0)) code env.need) :
    FinBwd (gul := (A 0)) env.need code b nm str :=
  have P := S.pieces_of_cls hc hen hsr hcl hcn
  have D := S.doneLeaves_of hc hen hsr hcl P.1
  finBwd_of_exactN h1 h2
    (finBwdX_of_open env snd code b nm S (runEqO_of_runEqA (runEqA_root env snd code nm hc hen hsr hcl S.run))
      hpT (fun b _ _ hn => Drv.sureAtT_of_sureReadAtT (hrT b) hn) hrT P.2 (bake_law S D) (straight_law S D))

/-- **The same at a pessimized shape**: (SOFT) with (STRAIGHT) on the product of `+coerce-soft` is FIN's
`soft_law`. -/
theorem finBwd_of_cls_pes_cn (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (b : Bell)
    (nm : Nomm) {np : NeedOrd} {str : Straight TM} (S : MemberSteps env snd b nm (some np) str)
    (hc : CodeOK libT code) (hen : EnvOK (gul := (A 0)) env snd code) (hsr : SureRead (gul := (A 0)) env code) {sf : Bool}
    (hcl : Cls (gul := (A 0)) env snd code false sf Option.none nm)
    (hpT : Drv.PureOKT (gul := (A 0)) env code) (hrT : ∀ b, Drv.SureReadAtT (gul := (A 0)) code b (env.sure b))
    (hcn : capeNorm S.cape = true)
    (hcb : code b = some nm) (hnb : env.need b = some str.need)
    (h1 : NeedDet (gul := (A 0)) code env.need) (h2 : NeedDetT (gul := (A 0)) code env.need) :
    FinBwd (gul := (A 0)) env.need code b nm str :=
  have P := S.pieces_of_cls hc hen hsr hcl hcn
  have D := S.doneLeaves_of hc hen hsr hcl P.1
  finBwd_of_exactN h1 h2
    (finBwdX_of_open_pes env snd code b nm S
      (runEqO_of_runEqA (runEqA_root env snd code nm hc hen hsr hcl S.run))
      hpT (fun b _ _ hn => Drv.sureAtT_of_sureReadAtT (hrT b) hn) hrT P.2 (bake_law S D)
      (fun nd first g' hcs hts => by
        obtain ⟨hok4, _⟩ := S.ok4 D
        obtain ⟨_, ⟨b4, hb4, _⟩, h0, htgt0, hback, hnd, hlt, hnp⟩ := S.at4 D
        have ho : S.nex.th.there < S.g4.bo := (hok4.lab _ b4 hb4).1
        have ho0 : 0 < S.nex.th.there := by
          cases e : S.nex.th.there with
          | zero => rw [e] at hb4; rw [h0] at hb4; cases hb4
          | succ k => exact Nat.succ_pos k
        obtain ⟨hS, a1, a2, a3, a4⟩ :=
          soft_law hok4 (bakeGo_noLax _ _ _ _ S.bake) hnd hlt hnp ho ho0 htgt0 hback hcs
        exact ⟨hS, straight_law_of hts a1 a2 a3 a4⟩)
      hcb hnb)

/-! ## 2. An entry that is the model's compile -/

/-- **An entry by subject is the model's compile, with what the converse takes**: FIN's `MonoOK`
(`FinProgTop.lean`), word for word, and (PURE-T), (SURE-READ-T) of the environment. -/
def MonoOKB (need : Bell → Option NeedOrd) (code : Bell → Option Nomm) (nm : Nomm) (str : Straight TM) (gul : Noun := A 0) : Prop :=
  ∃ (env : CallEnv) (snd : Nomm → NeedOrd → Bool),
    (∀ a nd, env.need a = some nd → need a = some nd) ∧ EnvOK (gul := gul) env snd code ∧ unaryDone env snd nm = some str ∧
    Drv.PureOKT (gul := gul) env code ∧ Drv.SureReadT (gul := gul) env code

/-- **An entry by arguments is the model's compile, with what the converse takes**: FIN's `NaryOK`, word for
word, and (PURE-T), (SURE-READ-T) of the environment.  Nothing more is asked of the code behind `+run`. -/
def NaryOKB (need : Bell → Option NeedOrd) (code : Bell → Option Nomm) (b : Bell) (nm : Nomm) (str : Straight TM) (gul : Noun := A 0) :
    Prop :=
  ∃ (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sf : Bool) (keep : Bool) (was prev : Option NeedOrd)
    (topB : NeedOrd) (out : MemOut TM),
    (∀ a nd, env.need a = some nd → need a = some nd) ∧ EnvOK (gul := gul) env snd code ∧ SureRead (gul := gul) env code ∧
    Cls (gul := gul) env snd code false sf none nm ∧
    memberDone env snd b nm keep was prev topB = some out ∧ out.str = str ∧
    (∀ (pes : Option NeedOrd) (S : MemberSteps env snd b nm pes str),
      capeNorm S.cape = true ∧
      (pes.isSome = true → env.need b = some str.need)) ∧
    Drv.PureOKT (gul := gul) env code ∧ Drv.SureReadT (gul := gul) env code

theorem MonoOKB.toMonoOK {need : Bell → Option NeedOrd} {code : Bell → Option Nomm} {nm : Nomm}
    {str : Straight TM} (h : MonoOKB (gul := gul) need code nm str) : MonoOK (gul := gul) need code nm str := by
  obtain ⟨env, snd, hle, hen, hu, -, -⟩ := h
  exact ⟨env, snd, hle, hen, hu⟩

theorem NaryOKB.toNaryOK {need : Bell → Option NeedOrd} {code : Bell → Option Nomm} {b : Bell} {nm : Nomm}
    {str : Straight TM} (h : NaryOKB (gul := gul) need code b nm str) : NaryOK (gul := gul) need code b nm str := by
  obtain ⟨env, snd, sf, keep, was, prev, topB, out, hle, hen, hsr, hcl, hm, hstr, hOw, -, -⟩ := h
  exact ⟨env, snd, sf, keep, was, prev, topB, out, hle, hen, hsr, hcl, hm, hstr, hOw⟩

/-- **(BWD) at `mono` `&` from `unaryDone` in an environment with the total facts**, at the needs of the
environment: `finMonoBwd_of_all` with (SURE-T) read off (SURE-READ-T). -/
theorem finMonoBwd_of_env (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (nm : Nomm)
    {str : Straight TM} (hc : CodeOK libT code) (hen : EnvOK (gul := (A 0)) env snd code) (hu : unaryDone env snd nm = some str)
    (hpT : Drv.PureOKT (gul := (A 0)) env code) (hrT : Drv.SureReadT (gul := (A 0)) env code)
    (h1 : NeedDet (gul := (A 0)) code env.need) (h2 : NeedDetT (gul := (A 0)) code env.need) : FinMonoBwd (gul := (A 0)) env.need code nm str :=
  finMonoBwd_of_all env snd code nm hc hen hu hpT (fun b _ _ hn => Drv.sureAtT_of_sureReadAtT (hrT b) hn) hrT h1 h2

/-- **(BWD) of a function by arguments from `memberDone` in an environment with the total facts**, at the needs
of the environment: `finBwd_of_cls_cn` where the shape is not pessimized, `finBwd_of_cls_pes_cn` where it is. -/
theorem finBwd_of_env (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (b : Bell)
    (nm : Nomm) (hc : CodeOK libT code) (hcb : code b = some nm) (hen : EnvOK (gul := (A 0)) env snd code)
    (hsr : SureRead (gul := (A 0)) env code) {sf : Bool} (hcl : Cls (gul := (A 0)) env snd code false sf none nm)
    {keep : Bool} {was prev : Option NeedOrd} {topB : NeedOrd} {out : MemOut TM}
    (hm : memberDone env snd b nm keep was prev topB = some out)
    (hOw : ∀ (pes : Option NeedOrd) (S : MemberSteps env snd b nm pes out.str),
      capeNorm S.cape = true ∧ (pes.isSome = true → env.need b = some out.str.need))
    (hpT : Drv.PureOKT (gul := (A 0)) env code) (hrT : Drv.SureReadT (gul := (A 0)) env code)
    (h1 : NeedDet (gul := (A 0)) code env.need) (h2 : NeedDetT (gul := (A 0)) code env.need) : FinBwd (gul := (A 0)) env.need code b nm out.str := by
  obtain ⟨pes, ⟨S⟩⟩ := memberDone_steps hm
  obtain ⟨hcn, hnb⟩ := hOw pes S
  cases pes with
  | none => exact finBwd_of_cls_cn env snd code b nm S hc hen hsr hcl hpT hrT hcn h1 h2
  | some np => exact finBwd_of_cls_pes_cn env snd code b nm S hc hen hsr hcl hpT hrT hcn hcb (hnb rfl) h1 h2

/-- **(BWD) at `mono` `&` of an entry that is the model's compile**, at the needs of the table. -/
theorem finMonoBwd_of_monoB {need : Bell → Option NeedOrd} {code : Bell → Option Nomm} {nm : Nomm}
    {str : Straight TM} (hc : CodeOK libT code) (h1 : NeedDet (gul := (A 0)) code need) (h2 : NeedDetT (gul := (A 0)) code need)
    (h : MonoOKB (gul := (A 0)) need code nm str) : FinMonoBwd (gul := (A 0)) need code nm str := by
  obtain ⟨env, snd, hle, hen, hu, hpT, hrT⟩ := h
  have H : FinMonoBwd (gul := (A 0)) env.need code nm str :=
    finMonoBwd_of_env env snd code nm hc hen hu hpT hrT (h1.need_le hle) (h2.need_le hle)
  intro σ
  exact H.need_le hle

/-- **(BWD) of an entry by arguments that is the model's compile**, at the needs of the table. -/
theorem finBwd_of_naryB {need : Bell → Option NeedOrd} {code : Bell → Option Nomm} {b : Bell} {nm : Nomm}
    {str : Straight TM} (hc : CodeOK libT code) (hcb : code b = some nm) (h1 : NeedDet (gul := (A 0)) code need)
    (h2 : NeedDetT (gul := (A 0)) code need) (h : NaryOKB (gul := (A 0)) need code b nm str) : FinBwd (gul := (A 0)) need code b nm str := by
  obtain ⟨env, snd, sf, keep, was, prev, topB, out, hle, hen, hsr, hcl, hm, hstr, hOw, hpT, hrT⟩ := h
  subst hstr
  have H : FinBwd (gul := (A 0)) env.need code b nm out.str :=
    finBwd_of_env env snd code b nm hc hcb hen hsr hcl hm hOw hpT hrT (h1.need_le hle) (h2.need_le hle)
  intro σ
  exact H.need_le hle

/-! ## 3. The table -/

section Top

variable {code : Bell → Option Nomm} {P : Prog} {nk : Noun → Noun → Noun → Option Tone}

/-- **(BWD-PROG) at a bell, by arguments, with (FIN) and (BWD) of every entry discharged**: for a table whose
every entry is the model's compile (`NaryOKB`, `MonoOKB`), what the straight by arguments of a bell returns,
entered on the split of a subject that fits the bell with the compiled code of the callees to any depth, `+mink`
returns on the subject and the formula of the bell, the same up to the content of mean frames. -/
theorem prog_bwd_top_args (hc : CodeOK libT code) (hfol : FolOK (gul := (A 0)) code) (hdet : NeedDet (gul := (A 0)) code P.need)
    (hdetT : NeedDetT (gul := (A 0)) code P.need) (hcl : P.Closed)
    (hNa : ∀ b nm str, code b = some nm → P.nary b = some str → NaryOKB (gul := (A 0)) P.need code b nm str)
    (hMo : ∀ b nm str, code b = some nm → P.mono b = some str → MonoOKB (gul := (A 0)) P.need code nm str)
    (hnk : ∀ u f r m, minkF libT (A 0) m [] u f = some r → nk u f (A 0) = some r)
    (hnkB : ∀ u f r, nk u f (A 0) = some r → ∃ m, minkF libT (A 0) m [] u f = some r)
    {b : Bell} {nm : Nomm} {str : Straight TM} {x : Noun} {vals : List Noun} {t : Trace} {a : Tone × Unit}
    {d : Nat} (hb : code b = some nm) (hs : P.nary b = some str) (hx : SkaModel.Fits b.less x)
    (hv : split str.need x = some vals)
    (h : execEntry libT (progO P nk d) () str vals t (A 0) = some a) :
    ∃ r, Mink libT (A 0) t x b.fol r ∧ blur (some a.1) = blur (some r) :=
  prog_bwd_args_mink (gul := A 0) hc hfol hdet hcl
    (finAt_table hc fun b nm str hb hs => (hNa b nm str hb hs).toNaryOK)
    (finMonoAt_table hc fun b nm str hb hs => (hMo b nm str hb hs).toMonoOK) hnk
    (fun b nm str hb hs => finBwd_of_naryB hc hb hdet hdetT (hNa b nm str hb hs))
    (fun b nm str hb hs => finMonoBwd_of_monoB hc hdet hdetT (hMo b nm str hb hs)) hdetT hnkB hb hs hx hv h

/-- **(BWD-PROG) at a bell, by subject, with (FIN) and (BWD) of every entry discharged.** -/
theorem prog_bwd_top_subj (hc : CodeOK libT code) (hfol : FolOK (gul := (A 0)) code) (hdet : NeedDet (gul := (A 0)) code P.need)
    (hdetT : NeedDetT (gul := (A 0)) code P.need) (hcl : P.Closed)
    (hNa : ∀ b nm str, code b = some nm → P.nary b = some str → NaryOKB (gul := (A 0)) P.need code b nm str)
    (hMo : ∀ b nm str, code b = some nm → P.mono b = some str → MonoOKB (gul := (A 0)) P.need code nm str)
    (hnk : ∀ u f r m, minkF libT (A 0) m [] u f = some r → nk u f (A 0) = some r)
    (hnkB : ∀ u f r, nk u f (A 0) = some r → ∃ m, minkF libT (A 0) m [] u f = some r)
    {b : Bell} {nm : Nomm} {str : Straight TM} {x : Noun} {t : Trace} {a : Tone × Unit}
    {d : Nat} (hb : code b = some nm) (hs : P.mono b = some str) (hx : SkaModel.Fits b.less x)
    (h : execEntry libT (progO P nk d) () str [x] t (A 0) = some a) :
    ∃ r, Mink libT (A 0) t x b.fol r ∧ blur (some a.1) = blur (some r) :=
  prog_bwd_subj_mink (gul := A 0) hc hfol hdet hcl
    (finAt_table hc fun b nm str hb hs => (hNa b nm str hb hs).toNaryOK)
    (finMonoAt_table hc fun b nm str hb hs => (hMo b nm str hb hs).toMonoOK) hnk
    (fun b nm str hb hs => finBwd_of_naryB hc hb hdet hdetT (hNa b nm str hb hs))
    (fun b nm str hb hs => finMonoBwd_of_monoB hc hdet hdetT (hMo b nm str hb hs)) hdetT hnkB hb hs hx h

/-- **(BWD-PROG) for a table that has code by subject only.**  Where no bell has a straight by arguments no bell has a need, so (NEED-DET) in its two directions and
`NaryOKB` hold of nothing.  The premises: `CodeOK`, (FOL), `P.Closed`, `MonoOKB` of the entries, and that `nk` is
`+mink`. -/
theorem prog_bwd_mono_only (hc : CodeOK libT code) (hfol : FolOK (gul := (A 0)) code) (hcl : P.Closed)
    (hno : ∀ b, P.nary b = Option.none)
    (hMo : ∀ b nm str, code b = some nm → P.mono b = some str → MonoOKB (gul := (A 0)) P.need code nm str)
    (hnk : ∀ u f r m, minkF libT (A 0) m [] u f = some r → nk u f (A 0) = some r)
    (hnkB : ∀ u f r, nk u f (A 0) = some r → ∃ m, minkF libT (A 0) m [] u f = some r)
    {b : Bell} {nm : Nomm} {str : Straight TM} {x : Noun} {t : Trace} {a : Tone × Unit}
    {d : Nat} (hb : code b = some nm) (hs : P.mono b = some str) (hx : SkaModel.Fits b.less x)
    (h : execEntry libT (progO P nk d) () str [x] t (A 0) = some a) :
    ∃ r, Mink libT (A 0) t x b.fol r ∧ blur (some a.1) = blur (some r) :=
  prog_bwd_top_subj hc hfol
    (fun b' _ nd _ _ _ _ _ _ hn => by simp [Prog.need, hno b'] at hn)
    (fun b' _ nd _ _ _ _ _ hn => by simp [Prog.need, hno b'] at hn) hcl
    (fun b' _ str' _ hs' => by rw [hno b'] at hs'; cases hs') hMo hnk hnkB hb hs hx h

end Top

/-! ## 3b. The converse of (PROG) at the code of a `%full` poke -/

section Poke

variable {poke : σ → Ovum → Option (SkaModel.Prod TM × σ)} {Inv : σ → Prop} {PG : σ → Prog}

/-- **`ProgB` (the backward half of FIN's induction at the indirect call) from the table alone**: where the code
of a `%full` poke is an entry by subject (`FullMono`) and every entry of the table behind the poke is the model's
compile with what the converse takes (`NaryOKB`, `MonoOKB`), with (NEED-DET) in its two directions. -/
theorem progB_of_top {CD : σ → Bell → Option Nomm} (hmono : FullMono (poke := poke) (Inv := Inv) (PG := PG) CD)
    (htab : ∀ (st : σ) (u f : Noun) (b : Bell) (c : Straight TM) (new : Noun) (st1 : σ), Inv st →
      poke st (Ovum.full u f) = some (SkaModel.Prod.ir b c new, st1) →
      CodeOK libT (CD st1) ∧ FolOK (gul := (A 0)) (CD st1) ∧ NeedDet (gul := (A 0)) (CD st1) (PG st1).need ∧ NeedDetT (gul := (A 0)) (CD st1) (PG st1).need ∧
        (PG st1).Closed ∧
        (∀ b nm str, CD st1 b = some nm → (PG st1).nary b = some str → NaryOKB (gul := (A 0)) (PG st1).need (CD st1) b nm str) ∧
        (∀ b nm str, CD st1 b = some nm → (PG st1).mono b = some str → MonoOKB (gul := (A 0)) (PG st1).need (CD st1) nm str)) :
    ProgB (gul := (A 0)) poke Inv PG :=
  progB_of_mono (gul := A 0) hmono
    (fun st u f b c new st1 hI hp =>
      have h := htab st u f b c new st1 hI hp
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, fun b nm str hb hs => (h.2.2.2.2.2.1 b nm str hb hs).toNaryOK,
        fun b nm str hb hs => (h.2.2.2.2.2.2 b nm str hb hs).toMonoOK⟩)
    (fun st u f b c new st1 hI hp =>
      have h := htab st u f b c new st1 hI hp
      ⟨fun b nm str hb hs => finBwd_of_naryB h.1 hb h.2.2.1 h.2.2.2.1 (h.2.2.2.2.2.1 b nm str hb hs),
        fun b nm str hb hs => finMonoBwd_of_monoB h.1 h.2.2.1 h.2.2.2.1 (h.2.2.2.2.2.2 b nm str hb hs),
        h.2.2.2.1⟩)

end Poke

/-! ## 4. At the compiles of the driver -/

namespace Drv

/-- **`MonoOKB` of the code by subject that the driver builds**, from `Env2` at the compiles of its log
(`envT_of_unary_tabX` at the driver's tables) and (NEED-TAB). -/
theorem monoOKB_of_unary {T : Tab} {fuel : Nat} {scc order : List Bell} {func : Bell} {c c' : Cache}
    {log log' : List Ev} {s : Straight TM} (h : compileUnary T fuel scc order func c log = some (s, c', log'))
    {need : Bell → Option NeedOrd}
    (hen : ∀ e ∈ log', Env2 (gul := gul) T e)
    (hle : ∀ e ∈ log', e.kind = Kind.unary → ∀ a nd, (e.env T).need a = some nd → need a = some nd) :
    ∃ nm, T.code func = some nm ∧ MonoOKB (gul := gul) need T.code nm s := by
  obtain ⟨e, nm, he, hk, -, hc, hu⟩ := compileUnary_ev h
  exact ⟨nm, hc, e.env T, sndOf T.code, hle e he hk, (hen e he).1.1, hu, (hen e he).2.1, (hen e he).2.2⟩

/-- **`NaryOKB` of an entry that is `memberDone` in the environment of a compile of the driver.** -/
theorem naryOKB_of_ev {T : Tab} (e : Ev) {need : Bell → Option NeedOrd} {b : Bell} {nm : Nomm} {out : MemOut TM}
    {sf : Bool} {was prev : Option NeedOrd} {topB : NeedOrd}
    (hm : memberDone (e.env T) (sndOf T.code) b nm e.keep was prev topB = some out)
    (hle : ∀ a nd, (e.env T).need a = some nd → need a = some nd)
    (hen : Env2 (gul := gul) T e)
    (hcl : Cls (gul := gul) (e.env T) (sndOf T.code) T.code false sf none nm)
    (hrest : ∀ (pes : Option NeedOrd) (S : MemberSteps (e.env T) (sndOf T.code) b nm pes out.str),
      capeNorm S.cape = true ∧
      (pes.isSome = true → (e.env T).need b = some out.str.need)) :
    NaryOKB (gul := gul) need T.code b nm out.str :=
  ⟨e.env T, sndOf T.code, sf, e.keep, was, prev, topB, out, hle, hen.1.1, hen.1.2, hcl, hm, rfl, hrest, hen.2.1,
    hen.2.2⟩

end Drv

end Formalization.SkaModel.RunSpec

section Axioms
open Formalization.SkaModel.RunSpec
#print axioms runS_done_enterO
#print axioms bwd_tail1
#print axioms finBwdX_of_open
#print axioms finBwdX_of_open_pes
#print axioms MemberSteps.pieces_of_cls
#print axioms finBwd_of_cls_cn
#print axioms finBwd_of_cls_pes_cn
#print axioms finMonoBwd_of_env
#print axioms finBwd_of_env
#print axioms finMonoBwd_of_monoB
#print axioms finBwd_of_naryB
#print axioms prog_bwd_top_args
#print axioms prog_bwd_top_subj
#print axioms prog_bwd_mono_only
#print axioms progB_of_top
#print axioms Drv.monoOKB_of_unary
#print axioms Drv.naryOKB_of_ev
end Axioms
