import proofs.Sound.Backward.BwdLiftFin
import proofs.Sound.Backward.BwdProgTop
import proofs.Sound.Analysis.AnnotSame

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # Backward: the code of an entry that the model compiled, at every scry gate

Backward means: where the compiled code returns, the reference returns the same (`FinBwdL` for an entry by
arguments, `FinMonoBwdL` for an entry by subject).  This file proves it from the laws of the pieces of a compile, for
an entry that is the model's compile (`NaryOKBL`, `MonoOKBL`).  What the forward law is derived from is taken at
every library: `CodeOK`, `EnvOK`, `SureRead`, and with them the laws of baking and of `+coerce-lazy`, which are
theorems from those.  The other facts are taken at the library of the section.

* `bwd_tail1L`, `finBwdXL_of_open`, `finBwdXL_of_open_pes`: from the run of the final block code back to the run of
  the open code, that is of blocks that read registers no block writes yet.
* `finBwdL_of_cls_cn`, `finBwdL_of_cls_pes_cn`: the backward statement of a function by arguments from `Cls` and the
  normal form of the socks.
* `MonoOKBL`, `NaryOKBL`: an entry is the model's compile in ONE environment that is right at every library
  (the environment is chosen before the library).
* `finMonoBwdL_of_env`, `finBwdL_of_env`, `finMonoBwdL_of_monoB`, `finBwdL_of_naryB`: the backward statement of such
  an entry at every scry gate, at the needs of the environment and of the table.
* `FinBwdL.need_le`, `FinMonoBwdL.need_le`: the backward statement at larger needs.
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

/-- At every scry gate: the run of the final block code grows with the library and the oracle, and
at every library and every oracle that is right for the answers it is what the reference over the answers gives
there ((BAKE), the one-directional (COERCE) and the open law over answers, all three at that library).  The code
returns its product in the shape `env.mine`; the open law is taken at the runs whose reference returns a product
with the pairs of that shape, which is true of the products of the reference at the section's library (`hmine`)
and so of its products over the fakes (`ret_of_totL`). -/
theorem bwd_tail1L (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (b : Bell) (nm : Nomm)
    {pes : Option NeedOrd} {str : Straight TM} (S : MemberSteps env snd b nm pes str)
    (hL : ∀ lib' : Lib, @RunEqO lib' ⟨⟩ env code nm CGoalL.done (GenSf.ofGen gen0) S.s1 S.nex gul env.mine)
    (hpT : Drv.PureOKT (gul := gul) env code)
    (hsT : ∀ b ned, env.need b = some ned → needSoft ned (env.sure b) b.less = some false →
      Drv.SureAtT (gul := gul) code b ned)
    (hrT : ∀ b, Drv.SureReadAtT (gul := gul) code b (env.sure b))
    (hCo : ∀ lib' : Lib, @CoerceLaw1 lib' ⟨⟩ _ blurFrame blurFrame (fun _ => True) blurCoarse env.mine b.less S.s1 S.nex S.nedF S.s3 gul)
    (hBa : ∀ lib' : Lib, @BakeLaw lib' ⟨⟩ b.less S.nedF S.bak S.nex.th.there S.g3 S.g4)
    (O : Oracle σ) (st : σ) (trace : Trace) (subj : Noun) (mB : Regs)
    (hO : OracleX (gul := gul) O code env.need env.rets) (hF : FitsL (gul := gul) code nm subj)
    (hB : SkaModel.Fits b.less subj)
    (hmB : fillNeed whole S.bak.1 subj HoonMap.empty = some mB)
    (hmine : ∀ m v, nommF libT gul code m trace subj nm = some (Tone.zero v) → (env.mine.parts v).isSome = true)
    (hrun : (runFrom O (unpM S.g4) [] gul st mB trace (jmp0 S.nex.th.there)).isSome = true) :
    ∃ fuel, (nommF libT gul code fuel trace subj nm).isSome = true := by
  refine ret_of_totL env code nm trace subj
    (fun lib' O' => (@runFrom lib' ⟨⟩ σ O' (unpM S.g4) [] gul st mB trace (jmp0 S.nex.th.there)).map (·.1)) hO
    (fun lib' O' a hl hle ha => ?_) (Z := fun v => (env.mine.parts v).isSome = true) hmine
    (fun lib' O' ask mk0 hA hOO hs hz => ?_) hpT hsT hrT
    (by rw [Option.isSome_map]; exact hrun)
  · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 ha
    exact Option.map_eq_some_iff.2
      ⟨y, runFrom_lib hl _ _ _ _ _ _ _ _ y (runFrom_mono hle _ _ _ _ _ _ _ y hy), rfl⟩
  · obtain ⟨mF, hmF, hbk⟩ := hBa lib' O' st trace gul subj mB hB hmB
    obtain ⟨f, hf⟩ := hCo lib' (by rw [S.done]; rfl) O' st trace subj mF hOO.trace hB hmF
    have hopen := @runS_done_enterO lib' ⟨⟩ σ gul env code nm S.s1 S.nex (hL lib') O' st trace subj ask mk0 f hA
      hOO (hF lib') hs hz
    show RunSpec.blur ((@runFrom lib' ⟨⟩ σ O' (unpM S.g4) [] gul st mB trace (jmp0 S.nex.th.there)).map (·.1)) = _
    rw [hbk, ← @run_closed lib' ⟨⟩ σ gul env.mine O' st mF trace S.s3 S.g3 (jmp0 S.nex.th.there) S.done]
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

/-- (BWD) of a straight by arguments under an exact oracle, from the open law over answers and the laws of the pieces,
at every scry gate. -/
theorem finBwdXL_of_open (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (b : Bell)
    (nm : Nomm) {str : Straight TM} (S : MemberSteps env snd b nm Option.none str)
    (hL : ∀ lib' : Lib, @RunEqO lib' ⟨⟩ env code nm CGoalL.done (GenSf.ofGen gen0) S.s1 S.nex gul env.mine)
    (hpT : Drv.PureOKT (gul := gul) env code)
    (hsT : ∀ b ned, env.need b = some ned → needSoft ned (env.sure b) b.less = some false →
      Drv.SureAtT (gul := gul) code b ned)
    (hrT : ∀ b, Drv.SureReadAtT (gul := gul) code b (env.sure b))
    (hCo : ∀ lib' : Lib, @CoerceLaw1 lib' ⟨⟩ _ blurFrame blurFrame (fun _ => True) blurCoarse env.mine b.less S.s1 S.nex S.nedF S.s3 gul)
    (hBa : ∀ lib' : Lib, @BakeLaw lib' ⟨⟩ b.less S.nedF S.bak S.nex.th.there S.g3 S.g4)
    (hSt : StraightLaw S.g4 S.bak.1 S.nex.th.there str)
    (hrm : ∀ subj, SkaModel.Fits b.less subj → ∀ fuel trace v,
      nommF libT gul code fuel trace subj nm = some (Tone.zero v) → (env.mine.parts v).isSome = true) :
    FinBwdXL (gul := gul) env.need env.rets code b nm str := by
  intro σ O st trace subj vals hO hF hB hsp hrun
  obtain ⟨hneed, hrunS⟩ := hSt
  rw [hneed] at hsp
  obtain ⟨mB, hmB⟩ := fill_of_split whole S.bak.1 subj vals HoonMap.empty hsp
  rw [hrunS O st trace gul subj vals mB hsp hmB] at hrun
  exact bwd_tail1L env snd code b nm S hL hpT hsT hrT hCo hBa O st trace subj mB hO hF hB hmB
    (fun m v hv => hrm subj hB m trace v hv) hrun

/-- `finBwdXL_of_open` at a pessimized shape. -/
theorem finBwdXL_of_open_pes (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (b : Bell)
    (nm : Nomm) {np : NeedOrd} {str : Straight TM} (S : MemberSteps env snd b nm (some np) str)
    (hL : ∀ lib' : Lib, @RunEqO lib' ⟨⟩ env code nm CGoalL.done (GenSf.ofGen gen0) S.s1 S.nex gul env.mine)
    (hpT : Drv.PureOKT (gul := gul) env code)
    (hsT : ∀ b ned, env.need b = some ned → needSoft ned (env.sure b) b.less = some false →
      Drv.SureAtT (gul := gul) code b ned)
    (hrT : ∀ b, Drv.SureReadAtT (gul := gul) code b (env.sure b))
    (hCo : ∀ lib' : Lib, @CoerceLaw1 lib' ⟨⟩ _ blurFrame blurFrame (fun _ => True) blurCoarse env.mine b.less S.s1 S.nex S.nedF S.s3 gul)
    (hBa : ∀ lib' : Lib, @BakeLaw lib' ⟨⟩ b.less S.nedF S.bak S.nex.th.there S.g3 S.g4)
    (hSo : ∀ nd first g', coerceSoftM env.mine b (env.ring b) np S.bak.1 S.nex.th.there S.g4 = some ((nd, first), g') →
      toStraightF g'.cond g'.blocks nd first = some str →
      SoftLaw env.mine b S.g4 S.bak.1 S.nex.th.there g' nd first ∧ StraightLaw g' nd first str)
    {nmc : Nomm} (hcb : code b = some nmc) (hin : Annot libT code (SkaModel.Fits b.less) b.fol nm)
    (hc : CodeOK libT code) (hnb : env.need b = some str.need)
    (hrm : ∀ subj, SkaModel.Fits b.less subj → ∀ fuel trace v,
      nommF libT gul code fuel trace subj nm = some (Tone.zero v) → (env.mine.parts v).isSome = true) :
    FinBwdXL (gul := gul) env.need env.rets code b nm str := by
  intro σ O st trace subj vals hO hF hB hsp hrun
  have hfin := S.fin
  simp only [Option.map_some, finPes] at hfin
  cases hcs : coerceSoftM env.mine b (env.ring b) np S.bak.1 S.nex.th.there S.g4 with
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
      exact bwd_tail1L env snd code b nm S hL hpT hsT hrT hCo hBa O st trace subj mB hO hF hB hfb
        (fun m v hv => hrm subj hB m trace v hv) hrun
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
    (hcl : Cls (gul := gul) env snd code false sf nm)
    (hpT : Drv.PureOKT (gul := gul) env code) (hrT : ∀ b, Drv.SureReadAtT (gul := gul) code b (env.sure b))
    (hcn : capeNorm S.cape = true)
    (hrm : ∀ subj, SkaModel.Fits b.less subj → ∀ fuel trace v,
      nommF libT gul code fuel trace subj nm = some (Tone.zero v) → (env.mine.parts v).isSome = true)
    (h1 : NeedDet (gul := gul) code env.need) (h2 : NeedDetT (gul := gul) code env.need) :
    FinBwdL (gul := gul) env.need env.rets code b nm str :=
  have P := fun lib' : Lib => @MemberSteps.pieces_of_cls lib' ⟨⟩ gul env snd code b nm (hc lib') (hen lib')
    (hsr lib') sf hcl Option.none str S hcn
  have D := S.doneLeaves_of (hc libS) (hen libS) (hsr libS) hcl (P libS).1
  finBwdL_of_exact h1 h2
    (finBwdXL_of_open env snd code b nm S
      (fun lib' => @runEqO_of_runEqA lib' ⟨⟩ gul env code nm CGoalL.done (GenSf.ofGen gen0) S.s1
        S.nex env.mine (@runEqA_root lib' ⟨⟩ gul env snd code nm (hc lib') (hen lib') (hsr lib') sf hcl S.nex S.s1 S.run))
      hpT (fun b _ _ hn => Drv.sureAtT_of_sureReadAtT (hrT b) hn) hrT (fun lib' => (P lib').2)
      (fun lib' => @bake_law lib' ⟨⟩ env snd b nm Option.none str S D) (straight_law S D) hrm)

/-- **The same at a pessimized shape.** -/
theorem finBwdL_of_cls_pes_cn (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (b : Bell)
    (nm : Nomm) {np : NeedOrd} {str : Straight TM} (S : MemberSteps env snd b nm (some np) str)
    (hc : ∀ lib' : Lib, CodeOK lib' code) (hen : ∀ lib' : Lib, @EnvOK lib' ⟨⟩ env snd code gul)
    (hsr : ∀ lib' : Lib, @SureRead lib' ⟨⟩ env code gul) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf nm)
    (hpT : Drv.PureOKT (gul := gul) env code) (hrT : ∀ b, Drv.SureReadAtT (gul := gul) code b (env.sure b))
    (hcn : capeNorm S.cape = true)
    {nmc : Nomm} (hcb : code b = some nmc) (hin : Annot libT code (SkaModel.Fits b.less) b.fol nm)
    (hnb : env.need b = some str.need)
    (hrm : ∀ subj, SkaModel.Fits b.less subj → ∀ fuel trace v,
      nommF libT gul code fuel trace subj nm = some (Tone.zero v) → (env.mine.parts v).isSome = true)
    (h1 : NeedDet (gul := gul) code env.need) (h2 : NeedDetT (gul := gul) code env.need) :
    FinBwdL (gul := gul) env.need env.rets code b nm str :=
  have P := fun lib' : Lib => @MemberSteps.pieces_of_cls lib' ⟨⟩ gul env snd code b nm (hc lib') (hen lib')
    (hsr lib') sf hcl (some np) str S hcn
  have D := S.doneLeaves_of (hc libS) (hen libS) (hsr libS) hcl (P libS).1
  finBwdL_of_exact h1 h2
    (finBwdXL_of_open_pes env snd code b nm S
      (fun lib' => @runEqO_of_runEqA lib' ⟨⟩ gul env code nm CGoalL.done (GenSf.ofGen gen0) S.s1
        S.nex env.mine (@runEqA_root lib' ⟨⟩ gul env snd code nm (hc lib') (hen lib') (hsr lib') sf hcl S.nex S.s1 S.run))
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
      hcb hin (hc libS) hnb hrm)

/-! ## 2. An entry that is the model's compile, every gate -/

/-- **(K) of an environment, at every library**: the constant of `+mean-konst` at a bell with code is `+mack` of every
trap of the bell (the node fact of `FrameRel.meac`; `mackRel_tabX` at the tables of the pokes). -/
def KonstL (env : CallEnv) (code : Bell → Option Nomm) : Prop :=
  ∀ lib' : Lib, ∀ b n trap, meanKonst env b = some n → (∃ nb, code b = some nb) → SkaModel.Fits b.less trap →
    (∃ t, trap = C b.fol t) → MackRel lib' trap n

/-- `MonoOKB` in one environment that is right at every library, with (K), and whose shapes are in the table
`rts` (the last clause: the oracles of the converse read the shapes of `rts`, the code was compiled against those of
the environment). -/
def MonoOKBL (need : Bell → Option NeedOrd) (rts : Bell → Option Rets) (code : Bell → Option Nomm) (nm : Nomm)
    (str : Straight TM) (gul : Noun := A 0) : Prop :=
  ∃ (env : CallEnv) (snd : Nomm → NeedOrd → Bool),
    (∀ a nd, env.need a = some nd → need a = some nd) ∧ (∀ lib' : Lib, @EnvOK lib' ⟨⟩ env snd code gul) ∧
    unaryDone env snd nm = some str ∧
    Drv.PureOKT (gul := gul) env code ∧ Drv.SureReadT (gul := gul) env code ∧ KonstL env code ∧
    (∀ a r, env.rets a = some r → rts a = some r)

/-- `NaryOKB` in one environment that is right at every library, with (K), whose shapes are in the table
`rts`, and where the shape `env.mine` of the member is true of the products of the bell's formula at every
library (the last clause, P1 of the member's own shape: `RetsSound`, `proofs/Sound/Rets/RetsSound.lean`; it gives
`RetsAt` at the code table, takes the `fitRet` off the fall of a pessimized member, and is what the open law
toward `%done` asks of a product). -/
def NaryOKBL (need : Bell → Option NeedOrd) (rts : Bell → Option Rets) (code : Bell → Option Nomm) (b : Bell)
    (nm : Nomm) (str : Straight TM) (gul : Noun := A 0) : Prop :=
  ∃ (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sf : Bool) (keep : Bool) (was prev : Option NeedOrd)
    (topB : NeedOrd) (hel fre : Cape) (out : MemOut TM),
    (∀ a nd, env.need a = some nd → need a = some nd) ∧ (∀ lib' : Lib, @EnvOK lib' ⟨⟩ env snd code gul) ∧
    (∀ lib' : Lib, @SureRead lib' ⟨⟩ env code gul) ∧
    Cls (gul := gul) env snd code false sf nm ∧
    memberDone env snd b nm hel fre keep was prev topB = some out ∧ out.str = str ∧
    (∀ (pes : Option NeedOrd) (S : MemberSteps env snd b nm pes str),
      capeNorm S.cape = true ∧
      (pes.isSome = true → env.need b = some str.need)) ∧
    Drv.PureOKT (gul := gul) env code ∧ Drv.SureReadT (gul := gul) env code ∧ KonstL env code ∧
    (∀ a r, env.rets a = some r → rts a = some r) ∧
    (∀ lib' : Lib, RetsSound lib' b env.mine)

theorem MonoOKBL.toMonoOKB {need : Bell → Option NeedOrd} {rts : Bell → Option Rets} {code : Bell → Option Nomm}
    {nm : Nomm}
    {str : Straight TM} (h : MonoOKBL (gul := gul) need rts code nm str) :
    MonoOKB (gul := gul) need rts code nm str := by
  obtain ⟨env, snd, hle, hen, hu, hpT, hrT, -, hrl⟩ := h
  exact ⟨env, snd, hle, hen libS, hu, hrl, hpT, hrT⟩

theorem NaryOKBL.toNaryOKB {need : Bell → Option NeedOrd} {rts : Bell → Option Rets} {code : Bell → Option Nomm}
    {b : Bell} {nm : Nomm}
    {str : Straight TM} (hc : CodeOK libT code) (h : NaryOKBL (gul := gul) need rts code b nm str) :
    NaryOKB (gul := gul) need rts code b nm str := by
  obtain ⟨env, snd, sf, keep, was, prev, topB, hel, fre, out, hle, hen, hsr, hcl, hm, hstr, hOw, hpT, hrT, -, hrl,
    hRS⟩ := h
  exact ⟨env, snd, sf, keep, was, prev, topB, hel, fre, out, hle, hen libS, hsr libS, hcl, hm, hstr, hOw, hrl,
    fun nb hcb => retsSound_nomm hc (hRS libS) hcb gul, hpT, hrT⟩

/-- (BWD) of a straight at fewer needs gives it at more, `L` form. -/
theorem FinBwdL.need_le {need need' : Bell → Option NeedOrd} {rts : Bell → Option Rets} {code : Bell → Option Nomm}
    {b : Bell} {nm : Nomm}
    {str : Straight TM} (h : FinBwdL (gul := gul) need' rts code b nm str)
    (hle : ∀ b nd, need' b = some nd → need b = some nd) : FinBwdL (gul := gul) need rts code b nm str := by
  intro σ O st trace subj vals hO hT hF hx hv hr
  exact h O st trace subj vals (hO.need_le hle) hT hF hx hv hr

/-- (BWD) of a straight at fewer shapes gives it at more, `L` form. -/
theorem FinBwdL.rets_le {need : Bell → Option NeedOrd} {rts rts' : Bell → Option Rets} {code : Bell → Option Nomm}
    {b : Bell} {nm : Nomm}
    {str : Straight TM} (h : FinBwdL (gul := gul) need rts' code b nm str)
    (hle : ∀ b r, rts' b = some r → rts b = some r) : FinBwdL (gul := gul) need rts code b nm str := by
  intro σ O st trace subj vals hO hT hF hx hv hr
  exact h O st trace subj vals (hO.rets_le hle) hT hF hx hv hr

/-- The same at `mono` `&`. -/
theorem FinMonoBwdL.need_le {need need' : Bell → Option NeedOrd} {rts : Bell → Option Rets}
    {code : Bell → Option Nomm} {nm : Nomm}
    {str : Straight TM} (h : FinMonoBwdL (gul := gul) need' rts code nm str)
    (hle : ∀ b nd, need' b = some nd → need b = some nd) : FinMonoBwdL (gul := gul) need rts code nm str := by
  intro σ O st trace subj hO hT hF hr
  exact h O st trace subj (hO.need_le hle) hT hF hr

/-- The same for the shapes, at `mono` `&`. -/
theorem FinMonoBwdL.rets_le {need : Bell → Option NeedOrd} {rts rts' : Bell → Option Rets}
    {code : Bell → Option Nomm} {nm : Nomm}
    {str : Straight TM} (h : FinMonoBwdL (gul := gul) need rts' code nm str)
    (hle : ∀ b r, rts' b = some r → rts b = some r) : FinMonoBwdL (gul := gul) need rts code nm str := by
  intro σ O st trace subj hO hT hF hr
  exact h O st trace subj (hO.rets_le hle) hT hF hr

/-- **(BWD) at `mono` `&` from `unaryDone` in an environment with the total facts, at every scry gate.** -/
theorem finMonoBwdL_of_env (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (nm : Nomm)
    {str : Straight TM} (hc : ∀ lib' : Lib, CodeOK lib' code) (hen : ∀ lib' : Lib, @EnvOK lib' ⟨⟩ env snd code gul)
    (hu : unaryDone env snd nm = some str)
    (hpT : Drv.PureOKT (gul := gul) env code) (hrT : Drv.SureReadT (gul := gul) env code)
    (h1 : NeedDet (gul := gul) code env.need) (h2 : NeedDetT (gul := gul) code env.need) :
    FinMonoBwdL (gul := gul) env.need env.rets code nm str :=
  finMonoBwdL_of_all env snd code nm hc hen hu hpT (fun b _ _ hn => Drv.sureAtT_of_sureReadAtT (hrT b) hn) hrT
    h1 h2

/-- **(BWD) of a function by arguments from `memberDone` in an environment with the total facts, at every scry
gate.** -/
theorem finBwdL_of_env (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (b : Bell)
    (nm : Nomm) (hc : ∀ lib' : Lib, CodeOK lib' code) {nmc : Nomm} (hcb : code b = some nmc) (hin : Annot libT code (SkaModel.Fits b.less) b.fol nm)
    (hen : ∀ lib' : Lib, @EnvOK lib' ⟨⟩ env snd code gul)
    (hsr : ∀ lib' : Lib, @SureRead lib' ⟨⟩ env code gul) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf nm)
    {keep : Bool} {was prev : Option NeedOrd} {topB : NeedOrd} {out : MemOut TM}
    (hm : memberDone env snd b nm hel fre keep was prev topB = some out)
    (hOw : ∀ (pes : Option NeedOrd) (S : MemberSteps env snd b nm pes out.str),
      capeNorm S.cape = true ∧ (pes.isSome = true → env.need b = some out.str.need))
    (hpT : Drv.PureOKT (gul := gul) env code) (hrT : Drv.SureReadT (gul := gul) env code)
    (hrm : ∀ subj, SkaModel.Fits b.less subj → ∀ fuel trace v,
      nommF libT gul code fuel trace subj nm = some (Tone.zero v) → (env.mine.parts v).isSome = true)
    (h1 : NeedDet (gul := gul) code env.need) (h2 : NeedDetT (gul := gul) code env.need) :
    FinBwdL (gul := gul) env.need env.rets code b nm out.str := by
  obtain ⟨pes, ⟨S⟩⟩ := memberDone_steps hm
  obtain ⟨hcn, hnb⟩ := hOw pes S
  cases pes with
  | none => exact finBwdL_of_cls_cn env snd code b nm S hc hen hsr hcl hpT hrT hcn hrm h1 h2
  | some np => exact finBwdL_of_cls_pes_cn env snd code b nm S hc hen hsr hcl hpT hrT hcn hcb hin (hnb rfl) hrm h1 h2

/-- **(BWD) at `mono` `&` of an entry that is the model's compile, at every scry gate**, at the needs of the
table. -/
theorem finMonoBwdL_of_monoB {need : Bell → Option NeedOrd} {rts : Bell → Option Rets} {code : Bell → Option Nomm}
    {nm : Nomm}
    {str : Straight TM} (hc : ∀ lib' : Lib, CodeOK lib' code) (h1 : NeedDet (gul := gul) code need)
    (h2 : NeedDetT (gul := gul) code need) (h : MonoOKBL (gul := gul) need rts code nm str) :
    FinMonoBwdL (gul := gul) need rts code nm str := by
  obtain ⟨env, snd, hle, hen, hu, hpT, hrT, -, hrl⟩ := h
  have H : FinMonoBwdL (gul := gul) env.need env.rets code nm str :=
    finMonoBwdL_of_env env snd code nm hc hen hu hpT hrT (h1.need_le hle) (h2.need_le hle)
  intro σ
  exact FinMonoBwdL.rets_le (FinMonoBwdL.need_le H hle) hrl

/-- **(BWD) of an entry by arguments that is the model's compile, at every scry gate**, at the needs of the
table. -/
theorem finBwdL_of_naryB {need : Bell → Option NeedOrd} {rts : Bell → Option Rets} {code : Bell → Option Nomm}
    {b : Bell} {nm : Nomm}
    {str : Straight TM} (hc : ∀ lib' : Lib, CodeOK lib' code) {nmc : Nomm} (hcb : code b = some nmc) (hin : Annot libT code (SkaModel.Fits b.less) b.fol nm)
    (h1 : NeedDet (gul := gul) code need) (h2 : NeedDetT (gul := gul) code need)
    (h : NaryOKBL (gul := gul) need rts code b nm str) : FinBwdL (gul := gul) need rts code b nm str := by
  obtain ⟨env, snd, sf, keep, was, prev, topB, hel, fre, out, hle, hen, hsr, hcl, hm, hstr, hOw, hpT, hrT, -, hrl,
    hRS⟩ := h
  subst hstr
  have H : FinBwdL (gul := gul) env.need env.rets code b nm out.str :=
    finBwdL_of_env env snd code b nm hc hcb hin hen hsr hcl hm hOw hpT hrT
      (retsSound_annot (hc libS) (hRS libS) hin gul) (h1.need_le hle) (h2.need_le hle)
  intro σ
  exact FinBwdL.rets_le (FinBwdL.need_le H hle) hrl

end Formalization.SkaModel.RunSpec
