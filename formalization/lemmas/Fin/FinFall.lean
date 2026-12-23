import lemmas.Fin.FinProgTop

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# (FIN) in the disjunctive shape: the fall is a fact of the subject (track FIN, run nineteen)

`FinAt` (`Fin.lean`) is the forward law of an entry by arguments against an oracle that is right on the calls by
subject at the fuel of the run itself (`OracleAt .. fuel 1`): the slack is there for ONE line, the fall of a
pessimized shape, where the code calls the bell itself by subject on a rebuilt subject and the law reads
`OracleAt.soft` at the nomm of the code table (`hcb`).  That line is what ties the fuel of the birth nomm to the
fuel of `+mink` in the contract, and the tie is false for an inlined birth (`FinInlineW.lean`, `inl_fuel_gap`) and
for any static offset (the backward track's `Tie.lean`).

The ruling (2026-12-23): the law does not answer the fall.  Whether a pessimized straight falls is decided by the
subject and the baked need alone, before any oracle is asked (`fillNeed whole ned.bak subj` in `SoftLaw`), and in
that case the run IS the oracle call.  So the law exports the fall as a static fact (`IsFall`, `Fin.lean`) and is
stated where the straight does not fall, at slack 0 (`FinAtF`, `Fin.lean`).  The reader of the contract answers the
fall by itself: `OracleFwdAt.call` at `m = true` on the rebuilt subject, after (NEED-DET-M) at the same fuel.

This file proves `FinAtF` of an entry by arguments that is the model's compile (`finAtF_of_nary`), with NO reading
of the code table (`hcb` is gone, so the birth at an inlined nomm needs no law of its own), and gives the old law
back (`FinAtF.toAt`).  The chain of `FinOpen.lean`, `FinPre.lean`, `FinAdapt.lean` is repeated once for both
shapes (its pieces never asked which shape it is), the old theorems are not touched.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {gul : Noun}

/-! ## 1. The two forms of the law -/

/-- The fall at the needs of a smaller table is the fall at the needs of the table. -/
theorem IsFall.need_le {need need' : Bell → Option NeedOrd} {b : Bell} {str : Straight TM} {subj : Noun}
    {vals : List Noun} (h : IsFall need' b str subj vals) (hle : ∀ b nd, need' b = some nd → need b = some nd) :
    IsFall need b str subj vals :=
  ⟨hle _ _ h.1, h.2⟩

theorem FinAtF.need_le {need need' : Bell → Option NeedOrd} {code : Bell → Option Nomm} {b : Bell} {nm : Nomm}
    {str : Straight TM} (h : FinAtF (gul := gul) need' code b nm str)
    (hle : ∀ b nd, need' b = some nd → need b = some nd) : FinAtF (gul := gul) need code b nm str :=
  fun subj vals hB hsp => (h subj vals hB hsp).imp (fun hf => hf.need_le hle)
    (fun hl _ O st trace fuel hO => hl O st trace fuel (hO.need_le hle))

/-- **The old law from the disjunctive one**, where the birth nomm is the nomm of the code table: at the fall the
run is the call of the bell by subject on a rebuilt subject, and an oracle with the slack 1 answers it as the
reference (`OracleAt.soft`); elsewhere the law at slack 0. -/
theorem FinAtF.toAt {need : Bell → Option NeedOrd} {code : Bell → Option Nomm} {b : Bell} {nm : Nomm}
    {str : Straight TM} (h : FinAtF (gul := gul) need code b nm str) (hcb : code b = some nm) :
    FinAt (gul := gul) need code b nm str := by
  intro σ O st trace subj vals fuel hO hF hB hs hsp
  rcases h subj vals hB hsp with hfall | hlaw
  · obtain ⟨hnb, hf⟩ := hfall
    obtain ⟨y, hy, hrun⟩ := hf O st trace gul
    rw [hrun]
    cases hr : nommF libT gul code fuel trace subj nm with
    | none => rw [hr] at hs; cases hs
    | some r => exact (hO.soft st b nm str.need subj y trace r fuel (by omega) hcb hnb hB hy hr).1
  · exact hlaw O st trace fuel (hO.weaken (Nat.le_refl _) (by omega)) hF hs

/-! ## 2. The two leaves -/

/-- **(FIN), disjunctive, at a shape that is not pessimized**: the straight never falls. -/
theorem finF_of_leaves1 (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (b : Bell)
    (nm : Nomm) (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf none nm) {str : Straight TM}
    (S : MemberSteps env snd b nm Option.none str) (L : S.runLeaves)
    (hCo : CoerceLaw1 (gul := gul) b.less S.s1 S.nex S.nedF S.s3) :
    FinAtF (gul := gul) env.need code b nm str := by
  have D := S.doneLeaves_of hc hen hsr hcl L
  intro subj vals hB hsp
  refine Or.inr ?_
  intro σ O st trace fuel hO hF hs
  obtain ⟨hneed, hrunS⟩ := straight_law S D
  rw [hneed] at hsp
  obtain ⟨mB, hmB⟩ := fill_of_split whole S.bak.1 subj vals HoonMap.empty hsp
  rw [hrunS O st trace gul subj vals mB hsp hmB]
  exact fin_tail1 (gul := gul) env snd code b nm hc hen hsr hcl S hCo (bake_law S D) O st trace subj fuel mB
    hO hF hB hs hmB

/-- **(FIN), disjunctive, at a pessimized shape**: the split of `SoftLaw` on the baked need of the code and the
subject, taken before any oracle.  Where the subject has the parts the code is the body (`fin_tail1`, slack 0);
where it has not, the run is the call of the bell by subject on a rebuilt subject, for every oracle. -/
theorem finF_of_leaves_pes1 (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (b : Bell)
    (nm : Nomm) (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf none nm) {np : NeedOrd} {str : Straight TM}
    (S : MemberSteps env snd b nm (some np) str) (L : S.runLeaves)
    (hCo : CoerceLaw1 (gul := gul) b.less S.s1 S.nex S.nedF S.s3)
    (hnb : env.need b = some str.need) :
    FinAtF (gul := gul) env.need code b nm str := by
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
      intro σ O st trace fuel hO hF hs
      rw [hrunS O st trace gul subj vals m' hsp' hm']
      have hS := hSoft O st trace gul subj m' hB hm'
      rw [hfb] at hS
      rw [hS]
      exact fin_tail1 (gul := gul) env snd code b nm hc hen hsr hcl S hCo (bake_law S D) O st trace subj fuel mB
        hO hF hB hs hfb
    | none =>
      refine Or.inl ⟨hnb, ?_⟩
      intro σ O st t g
      have hS := hSoft O st t g subj m' hB hm'
      rw [hfb] at hS
      obtain ⟨x, hx, hrun⟩ := hS
      refine ⟨x, hneed ▸ hx, ?_⟩
      rw [hrunS O st t g subj vals m' hsp' hm']
      exact hrun

/-- The two leaves in one statement: at a pessimized shape the need of the bell itself is asked. -/
theorem finF_of_leaves (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (b : Bell)
    (nm : Nomm) (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf none nm) {pes : Option NeedOrd} {str : Straight TM}
    (S : MemberSteps env snd b nm pes str) (L : S.runLeaves)
    (hCo : CoerceLaw1 (gul := gul) b.less S.s1 S.nex S.nedF S.s3)
    (hnb : pes.isSome = true → env.need b = some str.need) :
    FinAtF (gul := gul) env.need code b nm str := by
  cases pes with
  | none => exact finF_of_leaves1 (gul := gul) env snd code b nm hc hen hsr hcl S L hCo
  | some np => exact finF_of_leaves_pes1 (gul := gul) env snd code b nm hc hen hsr hcl S L hCo (hnb rfl)

/-! ## 3. From `Cls`, and the entry that is the model's compile -/

/-- **(FIN), disjunctive, from `Cls`**, both shapes: the chain of `fin_of_cls` (`sim_T_of`, `s1Pre_of`,
`walkIn_of_s1`, `walk_s3`, `doneAt_of_preR`, `coerceLaw1_of_sim`) composed once.  What it still takes:
(CAPE-NORM) for the cape of the bell, and at a pessimized shape the need of the bell itself. -/
theorem finF_of_cls (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (b : Bell)
    (nm : Nomm) (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf none nm) {pes : Option NeedOrd} {str : Straight TM}
    (S : MemberSteps env snd b nm pes str)
    (hcn : capeNorm S.cape = true)
    (hnb : pes.isSome = true → env.need b = some str.need) :
    FinAtF (gul := gul) env.need code b nm str := by
  have h := S.sim_T_of hc hen hsr hcl hcn
  have h1 := s1Pre_of (need := env.need) (S.preStS_of hc hen hsr hcl) (S.reqCov_of hc hen hsr hcl)
    (S.reqN_of hc hen hsr hcl) (S.reqFree_of hc hen hsr hcl) (S.free_of hc hen hsr hcl) (S.epi_of hc hen hsr hcl)
    (S.before_of hc hen hsr hcl) (S.preR_of hc hen hsr hcl)
  have hf := collapseShapeS_fresh S.col
  have hw := walkIn_of_s1 (nedF := S.nedF) h1 hf.1 hf.2.1 hf.2.2
  obtain ⟨P', h'⟩ := walk_s3 S hw.1 h.2 hw.2.1 hw.2.2
  have hD := doneAt_of_preR h'.1 h'.2.1 h'.2.2.1 h'.2.2.2
  exact finF_of_leaves (gul := gul) env snd code b nm hc hen hsr hcl S
    ⟨S.runLeaves_of hc hen hsr hcl, S.d6_of_doneAt hD⟩ (coerceLaw1_of_sim h.1 h'.1.ok hD) hnb

/-- **(FIN), disjunctive, of an entry by arguments that is the model's compile**: from the facts of `NaryOK`
alone.  No reading of the code table: the nomm may be the inlined nomm of the birth. -/
theorem finAtF_of_nary {need : Bell → Option NeedOrd} {code : Bell → Option Nomm} {b : Bell} {nm : Nomm}
    {str : Straight TM} (hc : CodeOK libT code) (h : NaryOK (gul := gul) need code b nm str) :
    FinAtF (gul := gul) need code b nm str := by
  obtain ⟨env, snd, sf, keep, was, prev, topB, out, hle, hen, hsr, hcl, hm, hstr, hOw⟩ := h
  subst hstr
  obtain ⟨pes, ⟨S⟩⟩ := memberDone_steps hm
  obtain ⟨hcn, hnb⟩ := hOw pes S
  exact FinAtF.need_le (gul := gul) (finF_of_cls env snd code b nm hc hen hsr hcl S hcn hnb) hle

/-- `finAt_of_nary` (`FinProgTop.lean`) again, through the disjunctive law. -/
theorem finAt_of_naryF {need : Bell → Option NeedOrd} {code : Bell → Option Nomm} {b : Bell} {nm : Nomm}
    {str : Straight TM} (hc : CodeOK libT code) (hcb : code b = some nm)
    (h : NaryOK (gul := gul) need code b nm str) : FinAt (gul := gul) need code b nm str :=
  (finAtF_of_nary (gul := gul) hc h).toAt hcb

end Formalization.SkaModel.RunSpec

#print axioms Formalization.SkaModel.RunSpec.FinAtF.toAt
#print axioms Formalization.SkaModel.RunSpec.finF_of_leaves1
#print axioms Formalization.SkaModel.RunSpec.finF_of_leaves_pes1
#print axioms Formalization.SkaModel.RunSpec.finF_of_cls
#print axioms Formalization.SkaModel.RunSpec.finAtF_of_nary
#print axioms Formalization.SkaModel.RunSpec.finAt_of_naryF
