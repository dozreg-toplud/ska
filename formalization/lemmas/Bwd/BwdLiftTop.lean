import lemmas.Bwd.BwdLiftFin
import lemmas.Bwd.BwdProgTop
import lemmas.Ska.AnnotSame

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # (BWD), the lift of route (B), part three: an entry that is the model's compile, at every scry gate
(track BWD, run four)

The path that the table takes (`BwdProgTop.lean`) does not go through `finBwd_of_cls` but through the laws of the
pieces in the direction (FIN) has them (`bwd_tail1`: the run of the FINAL block code as the run of route (B),
with (BAKE), the one-directional (COERCE) and the open law over answers).  Here are its `L` forms, beside the
forms at the gate `A 0`, which stay.  As in `BwdLiftFin.lean`, what the forward law is derived from is taken at
every library: `CodeOK`, `EnvOK`, `SureRead`, and with them (BAKE) and (COERCE) at every library, which are FIN's
theorems from those.  (SOFT), (STRAIGHT), the total facts and (NEED-DET) are taken at the section's library.

* `bwd_tail1L`, `finBwdXL_of_open`, `finBwdXL_of_open_pes`: the steps of `BwdProgTop.lean`, section 1.
* `finBwdL_of_cls_cn`, `finBwdL_of_cls_pes_cn`: (BWD) of a function by arguments from `Cls` and (CAPE-NORM).
* `MonoOKBL`, `NaryOKBL`: an entry is the model's compile in ONE environment that is right at every library
  (`MonoOKB`, `NaryOKB` with `EnvOK`, `SureRead` at every library; the environment is chosen before the library).
* `finMonoBwdL_of_env`, `finBwdL_of_env`, `finMonoBwdL_of_monoB`, `finBwdL_of_naryB`: (BWD) of such an entry at
  every scry gate, at the needs of the environment and of the table.
* `FinBwdL.need_le`, `FinMonoBwdL.need_le`.
-/

set_option linter.unusedVariables false

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {gul : Noun}

/-! ## 1. The converse of the function from the forward laws of the pieces, every gate -/

/-- `bwd_tail1` at every scry gate: the run of the final block code grows with the library and the oracle, and
at every library and every oracle that is right for the answers it is what the reference over the answers gives
there ((BAKE), the one-directional (COERCE) and the open law over answers, all three at that library). -/
theorem bwd_tail1L (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (b : Bell) (nm : Nomm)
    {pes : Option NeedOrd} {str : Straight TM} (S : MemberSteps env snd b nm pes str)
    (hL : ∀ lib' : Lib, @RunEqO lib' ⟨⟩ env code Option.none nm CGoalL.done (GenSf.ofGen gen0) S.s1 S.nex gul)
    (hpT : Drv.PureOKT (gul := gul) env code)
    (hsT : ∀ b ned, env.need b = some ned → needSoft ned (env.sure b) b.less = some false →
      Drv.SureAtT (gul := gul) code b ned)
    (hrT : ∀ b, Drv.SureReadAtT (gul := gul) code b (env.sure b))
    (hCo : ∀ lib' : Lib, @CoerceLaw1 lib' ⟨⟩ _ blurFrame blurFrame (fun _ => True) blurCoarse b.less S.s1 S.nex S.nedF S.s3 gul)
    (hBa : ∀ lib' : Lib, @BakeLaw lib' ⟨⟩ b.less S.nedF S.bak S.nex.th.there S.g3 S.g4)
    (O : Oracle σ) (st : σ) (trace : Trace) (subj : Noun) (mB : Regs)
    (hO : OracleX (gul := gul) O code env.need) (hF : FitsL (gul := gul) code nm subj)
    (hB : SkaModel.Fits b.less subj)
    (hmB : fillNeed whole S.bak.1 subj HoonMap.empty = some mB)
    (hrun : (runFrom O (unpM S.g4) [] gul st mB trace (jmp0 S.nex.th.there)).isSome = true) :
    ∃ fuel, (nommF libT gul code fuel trace subj nm).isSome = true := by
  refine ret_of_totL env code nm trace subj
    (fun lib' O' => (@runFrom lib' ⟨⟩ σ O' (unpM S.g4) [] gul st mB trace (jmp0 S.nex.th.there)).map (·.1)) hO
    (fun lib' O' a hl hle ha => ?_) (fun lib' O' ask mk0 hA hOO hs => ?_) hpT hsT hrT
    (by rw [Option.isSome_map]; exact hrun)
  · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 ha
    exact Option.map_eq_some_iff.2
      ⟨y, runFrom_lib hl _ _ _ _ _ _ _ _ y (runFrom_mono hle _ _ _ _ _ _ _ y hy), rfl⟩
  · obtain ⟨mF, hmF, hbk⟩ := hBa lib' O' st trace gul subj mB hB hmB
    obtain ⟨f, hf⟩ := hCo lib' (by rw [S.done]; rfl) O' st trace subj mF hOO.trace hB hmF
    have hopen := @runS_done_enterO lib' ⟨⟩ σ gul env code nm S.s1 S.nex (hL lib') O' st trace subj ask mk0 f hA
      hOO (hF lib') hs
    show RunSpec.blur ((@runFrom lib' ⟨⟩ σ O' (unpM S.g4) [] gul st mB trace (jmp0 S.nex.th.there)).map (·.1)) = _
    rw [hbk, ← @run_closed lib' ⟨⟩ σ gul O' st mF trace S.s3 S.g3 (jmp0 S.nex.th.there) S.done]
    cases hr : @RunS lib' ⟨⟩ σ (World.enter O' st trace) S.s1 S.nex.th
        (about subj S.nex.th.there S.nex.laz f) gul with
    | none =>
      have := blur_isSome hopen
      rw [hr, hs] at this
      cases this
    | some r =>
      obtain ⟨r', hr', hb⟩ := hf r hr
      rw [hr', ← hb, ← hr]
      exact hopen

/-- `finBwdX_of_open` at every scry gate. -/
theorem finBwdXL_of_open (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (b : Bell)
    (nm : Nomm) {str : Straight TM} (S : MemberSteps env snd b nm Option.none str)
    (hL : ∀ lib' : Lib, @RunEqO lib' ⟨⟩ env code Option.none nm CGoalL.done (GenSf.ofGen gen0) S.s1 S.nex gul)
    (hpT : Drv.PureOKT (gul := gul) env code)
    (hsT : ∀ b ned, env.need b = some ned → needSoft ned (env.sure b) b.less = some false →
      Drv.SureAtT (gul := gul) code b ned)
    (hrT : ∀ b, Drv.SureReadAtT (gul := gul) code b (env.sure b))
    (hCo : ∀ lib' : Lib, @CoerceLaw1 lib' ⟨⟩ _ blurFrame blurFrame (fun _ => True) blurCoarse b.less S.s1 S.nex S.nedF S.s3 gul)
    (hBa : ∀ lib' : Lib, @BakeLaw lib' ⟨⟩ b.less S.nedF S.bak S.nex.th.there S.g3 S.g4)
    (hSt : StraightLaw S.g4 S.bak.1 S.nex.th.there str) :
    FinBwdXL (gul := gul) env.need code b nm str := by
  intro σ O st trace subj vals hO hF hB hsp hrun
  obtain ⟨hneed, hrunS⟩ := hSt
  rw [hneed] at hsp
  obtain ⟨mB, hmB⟩ := fill_of_split whole S.bak.1 subj vals HoonMap.empty hsp
  rw [hrunS O st trace gul subj vals mB hsp hmB] at hrun
  exact bwd_tail1L env snd code b nm S hL hpT hsT hrT hCo hBa O st trace subj mB hO hF hB hmB hrun

/-- `finBwdX_of_open_pes` at every scry gate. -/
theorem finBwdXL_of_open_pes (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (b : Bell)
    (nm : Nomm) {np : NeedOrd} {str : Straight TM} (S : MemberSteps env snd b nm (some np) str)
    (hL : ∀ lib' : Lib, @RunEqO lib' ⟨⟩ env code Option.none nm CGoalL.done (GenSf.ofGen gen0) S.s1 S.nex gul)
    (hpT : Drv.PureOKT (gul := gul) env code)
    (hsT : ∀ b ned, env.need b = some ned → needSoft ned (env.sure b) b.less = some false →
      Drv.SureAtT (gul := gul) code b ned)
    (hrT : ∀ b, Drv.SureReadAtT (gul := gul) code b (env.sure b))
    (hCo : ∀ lib' : Lib, @CoerceLaw1 lib' ⟨⟩ _ blurFrame blurFrame (fun _ => True) blurCoarse b.less S.s1 S.nex S.nedF S.s3 gul)
    (hBa : ∀ lib' : Lib, @BakeLaw lib' ⟨⟩ b.less S.nedF S.bak S.nex.th.there S.g3 S.g4)
    (hSo : ∀ nd first g', coerceSoftM b (env.ring b) np S.bak.1 S.nex.th.there S.g4 = some ((nd, first), g') →
      toStraightF g'.cond g'.blocks nd first = some str →
      SoftLaw b S.g4 S.bak.1 S.nex.th.there g' nd first ∧ StraightLaw g' nd first str)
    {nmc : Nomm} (hcb : code b = some nmc) (hin : Annot libT code (SkaModel.Fits b.less) b.fol nm)
    (hc : CodeOK libT code) (hnb : env.need b = some str.need) :
    FinBwdXL (gul := gul) env.need code b nm str := by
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
    rw [hrunS O st trace gul subj vals m' hsp' hm'] at hrun
    have hS := hSoft O st trace gul subj m' hB hm'
    cases hfb : fillNeed whole S.bak.1 subj HoonMap.empty with
    | some mB =>
      rw [hfb] at hS
      rw [hS] at hrun
      exact bwd_tail1L env snd code b nm S hL hpT hsT hrT hCo hBa O st trace subj mB hO hF hB hfb hrun
    | none =>
      rw [hfb] at hS
      obtain ⟨x, hx, hrun'⟩ := hS
      rw [hrun'] at hrun
      cases ha : O.call st b true [x] trace gul with
      | none => rw [ha] at hrun; cases hrun
      | some a =>
        obtain ⟨m, r, hr, -⟩ := hO.bwd.soft st b nmc str.need subj x trace a hcb hnb hB (hneed ▸ hx) ha
        -- (INLINE): the fall runs the nomm of the code table, the straight is the compile of `nm`
        obtain ⟨m', hm'⟩ := (inl_same libT gul hc hcb hin hB trace r).mp ⟨m, hr⟩
        exact ⟨m', by rw [hm']; rfl⟩

/-- **(BWD) of a function by arguments at a shape that is not pessimized, from `Cls` and (CAPE-NORM), at every
scry gate.**  `CodeOK`, `EnvOK`, `SureRead` at every library; the total facts of the environment and (NEED-DET)
at the section's library. -/
theorem finBwdL_of_cls_cn (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (b : Bell)
    (nm : Nomm) {str : Straight TM} (S : MemberSteps env snd b nm Option.none str)
    (hc : ∀ lib' : Lib, CodeOK lib' code) (hen : ∀ lib' : Lib, @EnvOK lib' ⟨⟩ env snd code gul)
    (hsr : ∀ lib' : Lib, @SureRead lib' ⟨⟩ env code gul) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf Option.none nm)
    (hpT : Drv.PureOKT (gul := gul) env code) (hrT : ∀ b, Drv.SureReadAtT (gul := gul) code b (env.sure b))
    (hcn : capeNorm S.cape = true)
    (h1 : NeedDet (gul := gul) code env.need) (h2 : NeedDetT (gul := gul) code env.need) :
    FinBwdL (gul := gul) env.need code b nm str :=
  have P := fun lib' : Lib => @MemberSteps.pieces_of_cls lib' ⟨⟩ gul env snd code b nm (hc lib') (hen lib')
    (hsr lib') sf hcl Option.none str S hcn
  have D := S.doneLeaves_of (hc libS) (hen libS) (hsr libS) hcl (P libS).1
  finBwdL_of_exact h1 h2
    (finBwdXL_of_open env snd code b nm S
      (fun lib' => @runEqO_of_runEqA lib' ⟨⟩ gul env code Option.none nm CGoalL.done (GenSf.ofGen gen0) S.s1
        S.nex (@runEqA_root lib' ⟨⟩ gul env snd code nm (hc lib') (hen lib') (hsr lib') sf hcl S.nex S.s1 S.run))
      hpT (fun b _ _ hn => Drv.sureAtT_of_sureReadAtT (hrT b) hn) hrT (fun lib' => (P lib').2)
      (fun lib' => @bake_law lib' ⟨⟩ env snd b nm Option.none str S D) (straight_law S D))

/-- **The same at a pessimized shape.** -/
theorem finBwdL_of_cls_pes_cn (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (b : Bell)
    (nm : Nomm) {np : NeedOrd} {str : Straight TM} (S : MemberSteps env snd b nm (some np) str)
    (hc : ∀ lib' : Lib, CodeOK lib' code) (hen : ∀ lib' : Lib, @EnvOK lib' ⟨⟩ env snd code gul)
    (hsr : ∀ lib' : Lib, @SureRead lib' ⟨⟩ env code gul) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf Option.none nm)
    (hpT : Drv.PureOKT (gul := gul) env code) (hrT : ∀ b, Drv.SureReadAtT (gul := gul) code b (env.sure b))
    (hcn : capeNorm S.cape = true)
    {nmc : Nomm} (hcb : code b = some nmc) (hin : Annot libT code (SkaModel.Fits b.less) b.fol nm)
    (hnb : env.need b = some str.need)
    (h1 : NeedDet (gul := gul) code env.need) (h2 : NeedDetT (gul := gul) code env.need) :
    FinBwdL (gul := gul) env.need code b nm str :=
  have P := fun lib' : Lib => @MemberSteps.pieces_of_cls lib' ⟨⟩ gul env snd code b nm (hc lib') (hen lib')
    (hsr lib') sf hcl (some np) str S hcn
  have D := S.doneLeaves_of (hc libS) (hen libS) (hsr libS) hcl (P libS).1
  finBwdL_of_exact h1 h2
    (finBwdXL_of_open_pes env snd code b nm S
      (fun lib' => @runEqO_of_runEqA lib' ⟨⟩ gul env code Option.none nm CGoalL.done (GenSf.ofGen gen0) S.s1
        S.nex (@runEqA_root lib' ⟨⟩ gul env snd code nm (hc lib') (hen lib') (hsr lib') sf hcl S.nex S.s1 S.run))
      hpT (fun b _ _ hn => Drv.sureAtT_of_sureReadAtT (hrT b) hn) hrT (fun lib' => (P lib').2)
      (fun lib' => @bake_law lib' ⟨⟩ env snd b nm (some np) str S D)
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
      hcb hin (hc libS) hnb)

/-! ## 2. An entry that is the model's compile, every gate -/

/-- **(K) of an environment, at every library**: the constant of `+mean-konst` at a bell with code is `+mack` of
every trap of the bell (the node fact of `FrameRel.meac`; FIN's `mackRel_tabX` at the tables of the pokes). -/
def KonstL (env : CallEnv) (code : Bell → Option Nomm) : Prop :=
  ∀ lib' : Lib, ∀ b n trap, meanKonst env b = some n → (∃ nb, code b = some nb) → SkaModel.Fits b.less trap →
    (∃ t, trap = C b.fol t) → MackRel lib' trap n

/-- `MonoOKB` in one environment that is right at every library, with (K). -/
def MonoOKBL (need : Bell → Option NeedOrd) (code : Bell → Option Nomm) (nm : Nomm) (str : Straight TM)
    (gul : Noun := A 0) : Prop :=
  ∃ (env : CallEnv) (snd : Nomm → NeedOrd → Bool),
    (∀ a nd, env.need a = some nd → need a = some nd) ∧ (∀ lib' : Lib, @EnvOK lib' ⟨⟩ env snd code gul) ∧
    unaryDone env snd nm = some str ∧
    Drv.PureOKT (gul := gul) env code ∧ Drv.SureReadT (gul := gul) env code ∧ KonstL env code

/-- `NaryOKB` in one environment that is right at every library, with (K). -/
def NaryOKBL (need : Bell → Option NeedOrd) (code : Bell → Option Nomm) (b : Bell) (nm : Nomm) (str : Straight TM)
    (gul : Noun := A 0) : Prop :=
  ∃ (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sf : Bool) (keep : Bool) (was prev : Option NeedOrd)
    (topB : NeedOrd) (out : MemOut TM),
    (∀ a nd, env.need a = some nd → need a = some nd) ∧ (∀ lib' : Lib, @EnvOK lib' ⟨⟩ env snd code gul) ∧
    (∀ lib' : Lib, @SureRead lib' ⟨⟩ env code gul) ∧
    Cls (gul := gul) env snd code false sf none nm ∧
    memberDone env snd b nm keep was prev topB = some out ∧ out.str = str ∧
    (∀ (pes : Option NeedOrd) (S : MemberSteps env snd b nm pes str),
      capeNorm S.cape = true ∧
      (pes.isSome = true → env.need b = some str.need)) ∧
    Drv.PureOKT (gul := gul) env code ∧ Drv.SureReadT (gul := gul) env code ∧ KonstL env code

theorem MonoOKBL.toMonoOKB {need : Bell → Option NeedOrd} {code : Bell → Option Nomm} {nm : Nomm}
    {str : Straight TM} (h : MonoOKBL (gul := gul) need code nm str) : MonoOKB (gul := gul) need code nm str := by
  obtain ⟨env, snd, hle, hen, hu, hpT, hrT, -⟩ := h
  exact ⟨env, snd, hle, hen libS, hu, hpT, hrT⟩

theorem NaryOKBL.toNaryOKB {need : Bell → Option NeedOrd} {code : Bell → Option Nomm} {b : Bell} {nm : Nomm}
    {str : Straight TM} (h : NaryOKBL (gul := gul) need code b nm str) :
    NaryOKB (gul := gul) need code b nm str := by
  obtain ⟨env, snd, sf, keep, was, prev, topB, out, hle, hen, hsr, hcl, hm, hstr, hOw, hpT, hrT, -⟩ := h
  exact ⟨env, snd, sf, keep, was, prev, topB, out, hle, hen libS, hsr libS, hcl, hm, hstr, hOw, hpT, hrT⟩

/-- (BWD) of a straight at fewer needs gives it at more, `L` form. -/
theorem FinBwdL.need_le {need need' : Bell → Option NeedOrd} {code : Bell → Option Nomm} {b : Bell} {nm : Nomm}
    {str : Straight TM} (h : FinBwdL (gul := gul) need' code b nm str)
    (hle : ∀ b nd, need' b = some nd → need b = some nd) : FinBwdL (gul := gul) need code b nm str := by
  intro σ O st trace subj vals hO hT hF hx hv hr
  exact h O st trace subj vals (hO.need_le hle) hT hF hx hv hr

/-- The same at `mono` `&`. -/
theorem FinMonoBwdL.need_le {need need' : Bell → Option NeedOrd} {code : Bell → Option Nomm} {nm : Nomm}
    {str : Straight TM} (h : FinMonoBwdL (gul := gul) need' code nm str)
    (hle : ∀ b nd, need' b = some nd → need b = some nd) : FinMonoBwdL (gul := gul) need code nm str := by
  intro σ O st trace subj hO hT hF hr
  exact h O st trace subj (hO.need_le hle) hT hF hr

/-- **(BWD) at `mono` `&` from `unaryDone` in an environment with the total facts, at every scry gate.** -/
theorem finMonoBwdL_of_env (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (nm : Nomm)
    {str : Straight TM} (hc : ∀ lib' : Lib, CodeOK lib' code) (hen : ∀ lib' : Lib, @EnvOK lib' ⟨⟩ env snd code gul)
    (hu : unaryDone env snd nm = some str)
    (hpT : Drv.PureOKT (gul := gul) env code) (hrT : Drv.SureReadT (gul := gul) env code)
    (h1 : NeedDet (gul := gul) code env.need) (h2 : NeedDetT (gul := gul) code env.need) :
    FinMonoBwdL (gul := gul) env.need code nm str :=
  finMonoBwdL_of_all env snd code nm hc hen hu hpT (fun b _ _ hn => Drv.sureAtT_of_sureReadAtT (hrT b) hn) hrT
    h1 h2

/-- **(BWD) of a function by arguments from `memberDone` in an environment with the total facts, at every scry
gate.** -/
theorem finBwdL_of_env (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (b : Bell)
    (nm : Nomm) (hc : ∀ lib' : Lib, CodeOK lib' code) {nmc : Nomm} (hcb : code b = some nmc) (hin : Annot libT code (SkaModel.Fits b.less) b.fol nm)
    (hen : ∀ lib' : Lib, @EnvOK lib' ⟨⟩ env snd code gul)
    (hsr : ∀ lib' : Lib, @SureRead lib' ⟨⟩ env code gul) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf none nm)
    {keep : Bool} {was prev : Option NeedOrd} {topB : NeedOrd} {out : MemOut TM}
    (hm : memberDone env snd b nm keep was prev topB = some out)
    (hOw : ∀ (pes : Option NeedOrd) (S : MemberSteps env snd b nm pes out.str),
      capeNorm S.cape = true ∧ (pes.isSome = true → env.need b = some out.str.need))
    (hpT : Drv.PureOKT (gul := gul) env code) (hrT : Drv.SureReadT (gul := gul) env code)
    (h1 : NeedDet (gul := gul) code env.need) (h2 : NeedDetT (gul := gul) code env.need) :
    FinBwdL (gul := gul) env.need code b nm out.str := by
  obtain ⟨pes, ⟨S⟩⟩ := memberDone_steps hm
  obtain ⟨hcn, hnb⟩ := hOw pes S
  cases pes with
  | none => exact finBwdL_of_cls_cn env snd code b nm S hc hen hsr hcl hpT hrT hcn h1 h2
  | some np => exact finBwdL_of_cls_pes_cn env snd code b nm S hc hen hsr hcl hpT hrT hcn hcb hin (hnb rfl) h1 h2

/-- **(BWD) at `mono` `&` of an entry that is the model's compile, at every scry gate**, at the needs of the
table. -/
theorem finMonoBwdL_of_monoB {need : Bell → Option NeedOrd} {code : Bell → Option Nomm} {nm : Nomm}
    {str : Straight TM} (hc : ∀ lib' : Lib, CodeOK lib' code) (h1 : NeedDet (gul := gul) code need)
    (h2 : NeedDetT (gul := gul) code need) (h : MonoOKBL (gul := gul) need code nm str) :
    FinMonoBwdL (gul := gul) need code nm str := by
  obtain ⟨env, snd, hle, hen, hu, hpT, hrT, -⟩ := h
  have H : FinMonoBwdL (gul := gul) env.need code nm str :=
    finMonoBwdL_of_env env snd code nm hc hen hu hpT hrT (h1.need_le hle) (h2.need_le hle)
  intro σ
  exact H.need_le hle

/-- **(BWD) of an entry by arguments that is the model's compile, at every scry gate**, at the needs of the
table. -/
theorem finBwdL_of_naryB {need : Bell → Option NeedOrd} {code : Bell → Option Nomm} {b : Bell} {nm : Nomm}
    {str : Straight TM} (hc : ∀ lib' : Lib, CodeOK lib' code) {nmc : Nomm} (hcb : code b = some nmc) (hin : Annot libT code (SkaModel.Fits b.less) b.fol nm)
    (h1 : NeedDet (gul := gul) code need) (h2 : NeedDetT (gul := gul) code need)
    (h : NaryOKBL (gul := gul) need code b nm str) : FinBwdL (gul := gul) need code b nm str := by
  obtain ⟨env, snd, sf, keep, was, prev, topB, out, hle, hen, hsr, hcl, hm, hstr, hOw, hpT, hrT, -⟩ := h
  subst hstr
  have H : FinBwdL (gul := gul) env.need code b nm out.str :=
    finBwdL_of_env env snd code b nm hc hcb hin hen hsr hcl hm hOw hpT hrT (h1.need_le hle) (h2.need_le hle)
  intro σ
  exact H.need_le hle

end Formalization.SkaModel.RunSpec

open Formalization.SkaModel.RunSpec in
#print axioms bwd_tail1L
open Formalization.SkaModel.RunSpec in
#print axioms finBwdL_of_cls_cn
open Formalization.SkaModel.RunSpec in
#print axioms finBwdL_of_cls_pes_cn
open Formalization.SkaModel.RunSpec in
#print axioms finMonoBwdL_of_monoB
open Formalization.SkaModel.RunSpec in
#print axioms finBwdL_of_naryB
