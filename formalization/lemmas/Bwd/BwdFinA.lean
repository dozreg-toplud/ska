import lemmas.Fin.FinInlineW
import lemmas.Fin.FinMono

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # (FIN) over answers: the port of FIN's forward chain (track BWD, run five)

FIN's law at a straight (`FinAt`, `FinAtF`, `lemmas/Fin/Fin.lean`) compares the run of the straight with the
reference `nommF`.  Route (B) of the converse needs the same law with the reference OVER ANSWERS (`nommA`, any
`ans : CallAns`, and an oracle that is right for the answers, `OracleAtA`): the law that (LAW-IN) of
`BwdLawInF.lean` is, once the answers are constant and the oracle is asked at the traces that stand.  The walk's
law has the answers as a parameter already (`cls_lawRUNSP_doneA`, `all_lawRUN_H_doneA`, `RunS/RunClose.lean`), so
the port is FIN's chain with those two in the place of their instances at the reference.

* `FinAtA ans env code b nm str gul`, `FinMonoAtA ans env code nm str gul`: the statements (ruled 2026-12-23 as
  `LawA` / `LawAMono`; those names are the walk's in `RunSpec`).  By arguments it is the disjunction of `FinAtF`:
  the straight falls (`IsFall`), or the law holds, at slack 0.
* The kernel, the four lemmas of `FinOpen.lean` that read the reference: `runS_done_enterA`, `law_tail1`,
  `law_of_leaves1`, `law_of_leaves_pes1` (the case in which the baked split does not fill the registers of the body
  is the fall, decided before any oracle; `code b = some nm` is not read, so a birth at the inlined nomm is
  covered with no `inl_same`).
* The ladder above it, FIN's terms unchanged: `law_of_sim`, `law_of_pre`, `law_of_walk`, `law_of_s1`,
  `law_of_cls`, each with its `_pes` twin.  FIN's static lemmas are read as they are.
* The tops: **`finAtA_of_member`** (from the facts of `NaryOK` in one environment) and **`finMonoAtA`** (from
  `unaryDone`; FIN's `fin_mono_open` and `all_lawRUN_H_doneA`).

GENERIC IN THE CLASS `BlurAt` (run six, after RN1's spread): the file has the class line, so both statements and
every lemma stand at every instance; the law is entered at a trace of the set (`traceG trace →` in front of the
oracle).  ONE POINT IS NOT GENERIC YET: FIN's simulation across `+coerce-lazy` (`CoerceSim`, `FinOpen.lean`;
proved in `FinCoWalk.lean`) concludes the COARSE likeness of outcomes, and its chain has no class line.  So

* `CoerceLaw1G`, `coerceLaw1G_of_sim` are the generic twins of FIN's `CoerceLaw1`, `coerceLaw1_of_sim` (the oracle
  is read through the generic `OracleTrace`; the closing `soft_done_rec` is RN1's, generic), and
* the twin and the ladder by arguments take `hbl`: the outcome function of the instance is no finer than the
  coarse one (`blurO blurFrame r = blurO blurFrame r' → blur r = blur r'`).  IT IS A HYPOTHESIS ON THE INSTANCE,
  NOT A PREMISE ABOUT THE COMPILER: at the coarse instance and at every instance with `bfO := blurFrame`
  (`blurStand` of the converse, `standT` of `BwdBlurStand.lean`) it is `id` after `blurO_coarse` /
  `blur_eq_blurO`.  It goes when FIN's chain to `CoerceSim` has the class line.  The law at `mono` `&` (`finMonoAtA`) reads no `CoerceSim` and has no such premise.

NOT HERE: the step to `NaryLawIn` / `MonoLawIn` (`BwdLawInF.lean`): `BwdLawInB.lean`.
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {gul : Noun}
variable {ans : CallAns}

/-- **The law over answers at a straight by arguments**: decided by the subject alone, the straight falls to
its bell by subject, or its run is the reference over the answers, up to the content of mean frames. -/
def FinAtA (ans : CallAns) (env : CallEnv) (code : Bell → Option Nomm) (b : Bell) (nm : Nomm) (str : Straight TM)
    (gul : Noun := A 0) : Prop :=
  ∀ (subj : Noun) (vals : List Noun), SkaModel.Fits b.less subj → split str.need subj = some vals →
    IsFall env.need b str subj vals ∨
    ∀ {σ : Type} (O : Oracle σ) (st : σ) (trace : Trace) (fuel : Nat),
      traceG trace → OracleAtA O ans gul code env fuel 0 → Fits (gul := gul) code nm subj →
      (nommA libT gul ans fuel trace subj nm).isSome = true →
      blur ((execEntry libT O st str vals trace gul).map (·.1)) = blur (nommA libT gul ans fuel trace subj nm)

/-- **The law over answers at `mono` `&`.** -/
def FinMonoAtA (ans : CallAns) (env : CallEnv) (code : Bell → Option Nomm) (nm : Nomm) (str : Straight TM)
    (gul : Noun := A 0) : Prop :=
  ∀ {σ : Type} (O : Oracle σ) (st : σ) (trace : Trace) (subj : Noun) (fuel : Nat),
    traceG trace → OracleAtA O ans gul code env fuel 0 → Fits (gul := gul) code nm subj →
    (nommA libT gul ans fuel trace subj nm).isSome = true →
    blur ((execEntry libT O st str [subj] trace gul).map (·.1)) = blur (nommA libT gul ans fuel trace subj nm)

/-! ## 0. The generic twins of FIN's `CoerceLaw1`, `coerceLaw1_of_sim` -/

/-- `CoerceLaw1` (`FinOpen.lean`) at the instance of the section: the oracle does not tell apart two traces alike
as trace registers (`OracleTrace`, generic), and the two results are alike as outcomes of the instance. -/
def CoerceLaw1G (less : Sock) (s1 : GenSf TM) (nex : NextL LS) (nedF : Need)
    (s3 : GenSf TM) (gul : Noun := A 0) : Prop :=
  (softDone softEmit TreapMap.tap s3).isSome = true →
  ∀ {σ : Type} (O : Oracle σ) (st : σ) (trace : Trace) (subj : Noun) (mF : Regs),
    OracleTrace O → SkaModel.Fits less subj → fillNeed whole nedF subj HoonMap.empty = some mF →
    ∃ f : Form, ∀ r, RunS (gul := gul) (World.enter O st trace) s1 nex.th (about subj nex.th.there nex.laz f) = some r →
      ∃ r', Run (gul := gul) ⟨O, st, mF, [], trace⟩ s3 (jmp0 nex.th.there) [] = some r' ∧ blur (some r) = blur (some r')

/-- `coerceLaw1_of_sim` at the instance of the section.  FIN's `CoerceSim` concludes the coarse likeness, so the
outcome function of the instance must be no finer than the coarse one (`hbl`). -/
theorem coerceLaw1G_of_sim (hbl : ∀ r r' : Option Tone, blurO blurFrame r = blurO blurFrame r' → blur r = blur r')
    {need : Bell → Option NeedOrd} {less : Sock} {s1 s3 : GenSf TM} {nex : NextL LS}
    {nedF : Need} (hSim : CoerceSim (gul := gul) less s1 nex nedF s3) (hok : StOK s3) (hD : DoneAt need s3 nex.th.there) :
    CoerceLaw1G (gul := gul) less s1 nex nedF s3 := by
  intro hcl σ O st trace subj mF hB hfit hfill
  obtain ⟨f, hf⟩ := hSim O st trace subj mF hfit hfill
  refine ⟨f, fun r hr => ?_⟩
  obtain ⟨r3, hr3, hb3⟩ := hf r hr
  rw [← blurO_coarse] at hb3
  obtain ⟨r', hr', hb'⟩ := soft_done_rec (need := need) ⟨O, st, mF, [], trace⟩ s3 (jmp0 nex.th.there) [] hok
    ⟨fun _ hq => (by cases hq), fun _ hq => (by cases hq), List.Pairwise.nil, hD.lab, fun _ hq => (by cases hq)⟩
    (hD.doneOK O st mF trace)
    (by simpa [Closes, softRecord] using hcl) hB r3 hr3
  exact ⟨r', hr', (hbl _ _ hb3).trans hb'⟩

/-! ## 1. The kernel: the four lemmas of `FinOpen.lean` that read the reference -/

/-- `runS_done_enter` over answers. -/
theorem runS_done_enterA (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (nm : Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf none nm)
    (nex : NextL LS) (s1 : GenSf TM)
    (h : runModel false env snd none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1))
    (O : Oracle σ) (st : σ) (trace : Trace) (subj : Noun) (fuel : Nat) (f : Form)
    (hG : traceG trace)
    (hO : OracleAtA O ans gul code env fuel 0) (hF : Fits (gul := gul) code nm subj)
    (hs : (nommA libT gul ans fuel trace subj nm).isSome = true) :
    blur (RunS (gul := gul) (World.enter O st trace) s1 nex.th (about subj nex.th.there nex.laz f)) =
      blur (nommA libT gul ans fuel trace subj nm) := by
  obtain ⟨f', he⟩ := cls_lawRUNSP_doneA (gul := gul) (ans := ans) env snd code nm hc hen hsr hcl (GenSf.ofGen gen0) s1 [] nex h
    stOK_gen0 ⟨fun _ hl => (by cases hl), fun _ hl => (by cases hl), fun _ hl => (by cases hl)⟩
    (World.enter O st trace) subj fuel f (okS_enter O st trace) hO hF hs hG
  have he' : blur (RunS (gul := gul) (World.enter O st trace) s1 nex.th
      (about subj nex.th.there nex.laz f ++ riders nex.th.there [])) =
      blur (match nommA libT gul ans fuel trace subj nm with
        | some (Tone.zero v) => KS (gul := gul) (World.enter O st trace) (GenSf.ofGen gen0) CGoalL.done v f' []
        | r => r) := he
  have e1 : about subj nex.th.there nex.laz f ++ riders nex.th.there [] = about subj nex.th.there nex.laz f := by
    simp [riders]
  rw [e1] at he'
  rw [he']
  cases hn : nommA libT gul ans fuel trace subj nm with
  | none => rfl
  | some r => cases r <;> rfl

/-- `fin_tail1` over answers. -/
theorem law_tail1 (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (b : Bell) (nm : Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf none nm) {pes : Option NeedOrd} {str : Straight TM}
    (S : MemberSteps env snd b nm pes str)
    (hCo : CoerceLaw1G (gul := gul) b.less S.s1 S.nex S.nedF S.s3)
    (hBa : BakeLaw b.less S.nedF S.bak S.nex.th.there S.g3 S.g4)
    (O : Oracle σ) (st : σ) (trace : Trace) (subj : Noun) (fuel : Nat) (mB : Regs)
    (hG : traceG trace)
    (hO : OracleAtA O ans gul code env fuel 0) (hF : Fits (gul := gul) code nm subj)
    (hB : SkaModel.Fits b.less subj)
    (hs : (nommA libT gul ans fuel trace subj nm).isSome = true)
    (hmB : fillNeed whole S.bak.1 subj HoonMap.empty = some mB) :
    blur ((runFrom O (unpM S.g4) [] gul st mB trace (jmp0 S.nex.th.there)).map (·.1)) =
      blur (nommA libT gul ans fuel trace subj nm) := by
  obtain ⟨mF, hmF, hbk⟩ := hBa O st trace gul subj mB hB hmB
  obtain ⟨f, hf⟩ := hCo (by rw [S.done]; rfl) O st trace subj mF hO.trace hB hmF
  have hopen := runS_done_enterA (gul := gul) (ans := ans) env snd code nm hc hen hsr hcl S.nex S.s1 S.run O st trace subj fuel f hG hO hF hs
  rw [hbk, ← run_closed O st mF trace S.s3 S.g3 (jmp0 S.nex.th.there) S.done]
  cases hr : RunS (gul := gul) (World.enter O st trace) S.s1 S.nex.th (about subj S.nex.th.there S.nex.laz f) with
  | none =>
    have := blur_isSome hopen
    rw [hr, hs] at this
    cases this
  | some r =>
    obtain ⟨r', hr', hb⟩ := hf r hr
    rw [hr', ← hb, ← hr]
    exact hopen

/-- `fin_of_leaves1` over answers: no fall at a shape that is not pessimized. -/
theorem law_of_leaves1 (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (b : Bell)
    (nm : Nomm) (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf none nm) {str : Straight TM}
    (S : MemberSteps env snd b nm Option.none str) (L : S.runLeaves)
    (hCo : CoerceLaw1G (gul := gul) b.less S.s1 S.nex S.nedF S.s3) :
    FinAtA ans env code b nm str gul := by
  have D := S.doneLeaves_of hc hen hsr hcl L
  intro subj vals hB hsp
  refine Or.inr ?_
  intro σ O st trace fuel hG hO hF hs
  obtain ⟨hneed, hrunS⟩ := straight_law S D
  rw [hneed] at hsp
  obtain ⟨mB, hmB⟩ := fill_of_split whole S.bak.1 subj vals HoonMap.empty hsp
  rw [hrunS O st trace gul subj vals mB hsp hmB]
  exact law_tail1 (gul := gul) env snd code b nm hc hen hsr hcl S hCo (bake_law S D) O st trace subj fuel mB
    hG hO hF hB hs hmB

/-- `fin_of_leaves_pes1` over answers: the case in which the baked split does not fill the registers of the
body is the fall, decided before the oracle; `hcb` is not read. -/
theorem law_of_leaves_pes1 (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (b : Bell)
    (nm : Nomm) (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf none nm) {np : NeedOrd} {str : Straight TM}
    (S : MemberSteps env snd b nm (some np) str) (L : S.runLeaves)
    (hCo : CoerceLaw1G (gul := gul) b.less S.s1 S.nex S.nedF S.s3)
    (hnb : env.need b = some str.need) :
    FinAtA ans env code b nm str gul := by
  have D := S.doneLeaves_of hc hen hsr hcl L
  intro subj vals hB hsp
  have hfin := S.fin
  simp only [Option.map_some, finPes] at hfin
  cases hcs : coerceSoftM b (env.ring b) np S.bak.1 S.nex.th.there S.g4 with
  | none => rw [hcs] at hfin; cases hfin
  | some x =>
    obtain ⟨⟨nd, first⟩, g'⟩ := x
    rw [hcs] at hfin
    simp only [Option.bind_some] at hfin
    obtain ⟨hok4, _⟩ := S.ok4 D
    obtain ⟨_, ⟨b4, hb4, _⟩, h0, htgt0, hback, hnd, hlt, hnp⟩ := S.at4 D
    have ho : S.nex.th.there < S.g4.bo := (hok4.lab _ b4 hb4).1
    have ho0 : 0 < S.nex.th.there := by
      cases e : S.nex.th.there with
      | zero => rw [e] at hb4; rw [h0] at hb4; cases hb4
      | succ k => exact Nat.succ_pos k
    obtain ⟨hSoft, a1, a2, a3, a4⟩ :=
      soft_law hok4 (bakeGo_noLax _ _ _ _ S.bake) hnd hlt hnp ho ho0 htgt0 hback hcs
    obtain ⟨hneed, hrunS⟩ := straight_law_of hfin a1 a2 a3 a4
    have hsp' := hsp
    rw [hneed] at hsp'
    obtain ⟨m', hm'⟩ := fill_of_split whole nd subj vals HoonMap.empty hsp'
    cases hfb : fillNeed whole S.bak.1 subj HoonMap.empty with
    | some mB =>
      refine Or.inr ?_
      intro σ O st trace fuel hG hO hF hs
      rw [hrunS O st trace gul subj vals m' hsp' hm']
      have hS := hSoft O st trace gul subj m' hB hm'
      rw [hfb] at hS
      rw [hS]
      exact law_tail1 (gul := gul) env snd code b nm hc hen hsr hcl S hCo (bake_law S D) O st trace subj fuel mB
        hG hO hF hB hs hfb
    | none =>
      refine Or.inl ⟨hnb, ?_⟩
      intro σ O st t g
      have hS := hSoft O st t g subj m' hB hm'
      rw [hfb] at hS
      obtain ⟨x, hx, hrun⟩ := hS
      exact ⟨x, hneed ▸ hx, (hrunS O st t g subj vals m' hsp' hm').trans hrun⟩

/-! ## 2. The ladder above the kernel: the same terms as FIN's, the law passed through -/

theorem law_of_sim (hbl : ∀ r r' : Option Tone, blurO blurFrame r = blurO blurFrame r' → blur r = blur r')
    (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (b : Bell)
    (nm : Nomm) (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf none nm) {str : Straight TM}
    (S : MemberSteps env snd b nm Option.none str) (L : S.runLeaves)
    (hSim : CoerceSim (gul := gul) b.less S.s1 S.nex S.nedF S.s3) (hok3 : StOK S.s3)
    (hD : DoneAt env.need S.s3 S.nex.th.there) :
    FinAtA ans env code b nm str gul :=
  law_of_leaves1 (gul := gul) env snd code b nm hc hen hsr hcl S L (coerceLaw1G_of_sim hbl hSim hok3 hD)

theorem law_of_sim_pes (hbl : ∀ r r' : Option Tone, blurO blurFrame r = blurO blurFrame r' → blur r = blur r')
    (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (b : Bell)
    (nm : Nomm) (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf none nm) {np : NeedOrd} {str : Straight TM}
    (S : MemberSteps env snd b nm (some np) str) (L : S.runLeaves)
    (hSim : CoerceSim (gul := gul) b.less S.s1 S.nex S.nedF S.s3) (hok3 : StOK S.s3)
    (hD : DoneAt env.need S.s3 S.nex.th.there)
    (hnb : env.need b = some str.need) :
    FinAtA ans env code b nm str gul :=
  law_of_leaves_pes1 (gul := gul) env snd code b nm hc hen hsr hcl S L (coerceLaw1G_of_sim hbl hSim hok3 hD) hnb

theorem law_of_pre (hbl : ∀ r r' : Option Tone, blurO blurFrame r = blurO blurFrame r' → blur r = blur r')
    (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (b : Bell)
    (nm : Nomm) (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf none nm) {str : Straight TM}
    (S : MemberSteps env snd b nm Option.none str) (L : RunLeaves S.s1 S.nex.th.there)
    (hSim : CoerceSim (gul := gul) b.less S.s1 S.nex S.nedF S.s3)
    {P : Nat → Nat → Prop} (hP : PreR env.need S.s3 P) (hT : TriesAll S.s3)
    (hS : ∀ x e, HoonMap.get S.s3.soft x = some e →
      StartOK ⟨S.s3.g, S.s3.soft, HoonMap.empty⟩ x e (jmp0 S.nex.th.there))
    (hlab : S.nex.th.there < S.s3.g.bo) :
    FinAtA ans env code b nm str gul :=
  have hD := doneAt_of_preR hP hT hS hlab
  law_of_sim hbl env snd code b nm hc hen hsr hcl S ⟨L, S.d6_of_doneAt hD⟩ hSim hP.ok hD

theorem law_of_pre_pes (hbl : ∀ r r' : Option Tone, blurO blurFrame r = blurO blurFrame r' → blur r = blur r')
    (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (b : Bell)
    (nm : Nomm) (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf none nm) {np : NeedOrd} {str : Straight TM}
    (S : MemberSteps env snd b nm (some np) str) (L : RunLeaves S.s1 S.nex.th.there)
    (hSim : CoerceSim (gul := gul) b.less S.s1 S.nex S.nedF S.s3)
    {P : Nat → Nat → Prop} (hP : PreR env.need S.s3 P) (hT : TriesAll S.s3)
    (hS : ∀ x e, HoonMap.get S.s3.soft x = some e →
      StartOK ⟨S.s3.g, S.s3.soft, HoonMap.empty⟩ x e (jmp0 S.nex.th.there))
    (hlab : S.nex.th.there < S.s3.g.bo)
    (hnb : env.need b = some str.need) :
    FinAtA ans env code b nm str gul :=
  have hD := doneAt_of_preR hP hT hS hlab
  law_of_sim_pes hbl env snd code b nm hc hen hsr hcl S ⟨L, S.d6_of_doneAt hD⟩ hSim hP.ok hD hnb

theorem law_of_walk (hbl : ∀ r r' : Option Tone, blurO blurFrame r = blurO blurFrame r' → blur r = blur r')
    (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (b : Bell)
    (nm : Nomm) (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf none nm) {str : Straight TM}
    (S : MemberSteps env snd b nm Option.none str) (L : RunLeaves S.s1 S.nex.th.there)
    (hSim : CoerceSim (gul := gul) b.less S.s1 S.nex S.nedF S.s3)
    {P : Nat → Nat → Prop}
    (hPre : WalkIn env.need ({ S.s1 with g := S.g2 } : GenSf TM) P S.nedF S.nex.th.there S.nex.laz)
    (hT : (coerceLazyLT S.nedF S.cape S.nex.th.there S.nex.laz ({ S.s1 with g := S.g2 } : GenSf TM)).isSome = true)
    (hS : ∀ x e, HoonMap.get S.s1.soft x = some e →
      StartOK ({ S.s1 with g := S.g2 } : GenSf TM) x e (jmp0 S.nex.th.there))
    (hlab : S.nex.th.there < S.g2.bo) :
    FinAtA ans env code b nm str gul :=
  (walk_s3 S hPre hT hS hlab).elim fun _ h' =>
    law_of_pre (gul := gul) hbl env snd code b nm hc hen hsr hcl S L hSim h'.1 h'.2.1 h'.2.2.1 h'.2.2.2

theorem law_of_walk_pes (hbl : ∀ r r' : Option Tone, blurO blurFrame r = blurO blurFrame r' → blur r = blur r')
    (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (b : Bell)
    (nm : Nomm) (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf none nm) {np : NeedOrd} {str : Straight TM}
    (S : MemberSteps env snd b nm (some np) str) (L : RunLeaves S.s1 S.nex.th.there)
    (hSim : CoerceSim (gul := gul) b.less S.s1 S.nex S.nedF S.s3)
    {P : Nat → Nat → Prop}
    (hPre : WalkIn env.need ({ S.s1 with g := S.g2 } : GenSf TM) P S.nedF S.nex.th.there S.nex.laz)
    (hT : (coerceLazyLT S.nedF S.cape S.nex.th.there S.nex.laz ({ S.s1 with g := S.g2 } : GenSf TM)).isSome = true)
    (hS : ∀ x e, HoonMap.get S.s1.soft x = some e →
      StartOK ({ S.s1 with g := S.g2 } : GenSf TM) x e (jmp0 S.nex.th.there))
    (hlab : S.nex.th.there < S.g2.bo)
    (hnb : env.need b = some str.need) :
    FinAtA ans env code b nm str gul :=
  (walk_s3 S hPre hT hS hlab).elim fun _ h' =>
    law_of_pre_pes (gul := gul) hbl env snd code b nm hc hen hsr hcl S L hSim h'.1 h'.2.1 h'.2.2.1 h'.2.2.2 hnb

theorem law_of_s1 (hbl : ∀ r r' : Option Tone, blurO blurFrame r = blurO blurFrame r' → blur r = blur r')
    (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (b : Bell)
    (nm : Nomm) (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf none nm) {str : Straight TM}
    (S : MemberSteps env snd b nm Option.none str) (L : RunLeaves S.s1 S.nex.th.there)
    (hSim : CoerceSim (gul := gul) b.less S.s1 S.nex S.nedF S.s3)
    {P : Nat → Nat → Prop} (h1 : S1Pre env.need S.s1 P S.nex.th.there S.nex.laz)
    (hT : (coerceLazyLT S.nedF S.cape S.nex.th.there S.nex.laz ({ S.s1 with g := S.g2 } : GenSf TM)).isSome = true) :
    FinAtA ans env code b nm str gul :=
  have hf := collapseShapeS_fresh S.col
  have hw := walkIn_of_s1 (nedF := S.nedF) h1 hf.1 hf.2.1 hf.2.2
  law_of_walk hbl env snd code b nm hc hen hsr hcl S L hSim hw.1 hT hw.2.1 hw.2.2

theorem law_of_s1_pes (hbl : ∀ r r' : Option Tone, blurO blurFrame r = blurO blurFrame r' → blur r = blur r')
    (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (b : Bell)
    (nm : Nomm) (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf none nm) {np : NeedOrd} {str : Straight TM}
    (S : MemberSteps env snd b nm (some np) str) (L : RunLeaves S.s1 S.nex.th.there)
    (hSim : CoerceSim (gul := gul) b.less S.s1 S.nex S.nedF S.s3)
    {P : Nat → Nat → Prop} (h1 : S1Pre env.need S.s1 P S.nex.th.there S.nex.laz)
    (hT : (coerceLazyLT S.nedF S.cape S.nex.th.there S.nex.laz ({ S.s1 with g := S.g2 } : GenSf TM)).isSome = true)
    (hnb : env.need b = some str.need) :
    FinAtA ans env code b nm str gul :=
  have hf := collapseShapeS_fresh S.col
  have hw := walkIn_of_s1 (nedF := S.nedF) h1 hf.1 hf.2.1 hf.2.2
  law_of_walk_pes hbl env snd code b nm hc hen hsr hcl S L hSim hw.1 hT hw.2.1 hw.2.2 hnb

/-- `fin_of_cls` over answers. -/
theorem law_of_cls (hbl : ∀ r r' : Option Tone, blurO blurFrame r = blurO blurFrame r' → blur r = blur r')
    (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (b : Bell)
    (nm : Nomm) (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf none nm) {str : Straight TM}
    (S : MemberSteps env snd b nm Option.none str)
    (hcn : capeNorm S.cape = true) :
    FinAtA ans env code b nm str gul :=
  have h := S.sim_T_of hc hen hsr hcl hcn
  law_of_s1 hbl env snd code b nm hc hen hsr hcl S (S.runLeaves_of hc hen hsr hcl) h.1
    (s1Pre_of (S.preStS_of hc hen hsr hcl) (S.reqCov_of hc hen hsr hcl) (S.reqN_of hc hen hsr hcl)
      (S.reqFree_of hc hen hsr hcl) (S.free_of hc hen hsr hcl) (S.epi_of hc hen hsr hcl)
      (S.before_of hc hen hsr hcl) (S.preR_of hc hen hsr hcl)) h.2

/-- `fin_of_cls_pes` over answers; `code b = some nm` is not asked. -/
theorem law_of_cls_pes (hbl : ∀ r r' : Option Tone, blurO blurFrame r = blurO blurFrame r' → blur r = blur r')
    (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (b : Bell)
    (nm : Nomm) (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf none nm) {np : NeedOrd} {str : Straight TM}
    (S : MemberSteps env snd b nm (some np) str)
    (hcn : capeNorm S.cape = true)
    (hnb : env.need b = some str.need) :
    FinAtA ans env code b nm str gul :=
  have h := S.sim_T_of hc hen hsr hcl hcn
  law_of_s1_pes hbl env snd code b nm hc hen hsr hcl S (S.runLeaves_of hc hen hsr hcl) h.1
    (s1Pre_of (S.preStS_of hc hen hsr hcl) (S.reqCov_of hc hen hsr hcl) (S.reqN_of hc hen hsr hcl)
      (S.reqFree_of hc hen hsr hcl) (S.free_of hc hen hsr hcl) (S.epi_of hc hen hsr hcl)
      (S.before_of hc hen hsr hcl) (S.preR_of hc hen hsr hcl)) h.2 hnb

/-! ## 3. The tops -/

/-- **THE LAW OVER ANSWERS AT THE STRAIGHT OF A COMPILE BY ARGUMENTS**, for every answers: from the facts of
`NaryOK` in one environment. -/
theorem finAtA_of_member (hbl : ∀ r r' : Option Tone, blurO blurFrame r = blurO blurFrame r' → blur r = blur r')
    (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (b : Bell)
    (nm : Nomm) (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf none nm) {keep : Bool} {was prev : Option NeedOrd} {topB : NeedOrd}
    {out : MemOut TM} (hm : memberDone env snd b nm keep was prev topB = some out)
    (hOw : ∀ (pes : Option NeedOrd) (S : MemberSteps env snd b nm pes out.str),
      capeNorm S.cape = true ∧ (pes.isSome = true → env.need b = some out.str.need)) :
    FinAtA ans env code b nm out.str gul := by
  obtain ⟨pes, ⟨S⟩⟩ := memberDone_steps hm
  obtain ⟨hcn, hnb⟩ := hOw pes S
  cases pes with
  | none => exact law_of_cls hbl env snd code b nm hc hen hsr hcl S hcn
  | some np => exact law_of_cls_pes hbl env snd code b nm hc hen hsr hcl S hcn (hnb rfl)

/-- **THE LAW OVER ANSWERS AT THE STRAIGHT OF A COMPILE BY SUBJECT**, for every answers (`fin_mono` over
answers). -/
theorem finMonoAtA (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (nm : Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) {str : Straight TM}
    (h : unaryDone env snd nm = some str) : FinMonoAtA ans env code nm str gul := by
  obtain ⟨nex, s1, hr, hsf1, hneed, hopen⟩ := fin_mono_open (gul := gul) env snd code nm hc hen h
  intro σ O st trace subj fuel hG hO hF hs
  obtain ⟨f', hrun⟩ := all_lawRUN_H_doneA (gul := gul) (ans := ans) env snd code nm hc hen (GenSf.ofGen gen0) s1 [] nex hr stOK_gen0
    ⟨fun _ hl => (by cases hl), fun _ hl => (by cases hl), fun _ hl => (by cases hl)⟩ hsf1
    (World.enter O st trace) subj fuel whole rfl hO hF hs hG
  have hrun' : blur (Run (gul := gul) (World.enter O st trace) s1 nex.th (about subj nex.th.there nex.laz whole)) =
      blur (nommA libT gul ans fuel trace subj nm) := by
    unfold Eqn.holdsIn at hrun
    rw [if_pos hsf1] at hrun
    unfold Eqn.holds Eqn.blur eqRUNA RunNex at hrun
    simp only [World.enter, riders, List.flatMap_nil, List.append_nil] at hrun
    cases hn : nommA libT gul ans fuel trace subj nm with
    | none => rw [hn] at hrun; exact hrun
    | some t =>
      rw [hn] at hrun
      cases t <;> exact hrun
  rw [hopen O st trace subj]
  exact hrun'

end Formalization.SkaModel.RunSpec

#print axioms Formalization.SkaModel.RunSpec.coerceLaw1G_of_sim
#print axioms Formalization.SkaModel.RunSpec.runS_done_enterA
#print axioms Formalization.SkaModel.RunSpec.law_tail1
#print axioms Formalization.SkaModel.RunSpec.law_of_leaves1
#print axioms Formalization.SkaModel.RunSpec.law_of_leaves_pes1
#print axioms Formalization.SkaModel.RunSpec.law_of_cls
#print axioms Formalization.SkaModel.RunSpec.law_of_cls_pes
#print axioms Formalization.SkaModel.RunSpec.finAtA_of_member
#print axioms Formalization.SkaModel.RunSpec.finMonoAtA
