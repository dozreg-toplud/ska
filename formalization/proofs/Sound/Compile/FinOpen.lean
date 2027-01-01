import proofs.Sound.Compile.FinStraight
import proofs.Sound.Compile.FinBake
import proofs.Sound.Compile.FinLeavesT
import proofs.Sound.Compile.FinSoft
import proofs.Sound.Run.RunSoftRecord
import proofs.Sound.Run.RunSoftHyb
import proofs.Sound.Run.RunSoftPre

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # (FIN) on the OPEN law of `+run`

In the member compile `+soft-done` runs on s3, the state behind
`+coerce-lazy`, with no request left.  So (FIN) is composed of

* the open law at `s1` (`proofs/Sound/Run/RunClose.lean`), through the adapter `runS_done_enter`;
* (COERCE) ONE-DIRECTIONALLY on the open code of s1: `CoerceLaw1` (a result of `RunS` at s1 under the requests of
  the need is, up to the content of mean frames, the result of `Run` at s3 with no request, from the store of the
  parts by `ned-final`);
* and `CoerceLaw1` itself is (`coerceLaw1_of_sim`) the simulation across `+coerce-lazy`, open code to open code
  (`CoerceSim`), followed by the closing at s3, `soft_done_rec` (`RunSoftRecord.lean`) with no request, which
  takes `StOK` of s3 and `DoneAt` (`AllOK` at s3 with the soft labels forgotten, `StartOK` of every open call at
  the entry jump, the entry label below `bo-gen`: the premises of `doneOK_of`).

The FORM: the laws are for ONE form of the requests (`∃ f`): the
code of `+coerce-sure` makes one form, and the open law holds at every form, so the composition is free to take
it. -/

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

variable {mine : Formalization.SkaModel.Rets}

/-! ## 1. The laws -/

section blurGen
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-- **(COERCE), open code to open code**: `s1` the state after `+run` toward `%done` and `nex` what it hands back,
`nedF` `ned-final`, `s3` the state after `+coerce-lazy`, `less` the sock of the bell.  For every subject that the
sock fits, with the parts of `ned-final`: in ONE form of the requests of the need, a result of the open code of
`s1` under those requests is, up to the content of mean frames, the result of the open code of `s3` from the
store of the parts by `ned-final`, with no request. -/
def CoerceSim (less : Sock) (s1 : GenSf TM) (nex : NextL LS) (nedF : Need) (s3 : GenSf TM) (gul : Noun := A 0) : Prop :=
  ∀ {σ : Type} (O : Oracle σ) (st : σ) (trace : Trace) (subj : Noun) (mF : Regs),
    SkaModel.Fits less subj → fillNeed whole nedF subj HoonMap.empty = some mF →
    ∃ f : Form, ∀ r, RunS (gul := gul) (World.enter O st trace) s1 nex.th (about subj nex.th.there nex.laz f) = some r →
      ∃ r', RunS (gul := gul) ⟨O, st, mF, [], trace⟩ s3 (jmp0 nex.th.there) [] = some r' ∧ blur (some r) = blur (some r')

/-- **(COERCE), one direction, on the open code of `s1`**: when `+soft-done` closes `s3`, then for an oracle that
does not read the content of mean frames (`OracleTrace`, the clause `trace` of `OracleAt`)
and every subject that the sock fits, with the parts of `ned-final`: in ONE form of the requests of the need, a
result of the open code of `s1` under those requests is, up to the content of mean frames, the result of the
closed code of `s3` from the store of the parts by `ned-final`, with no request.  `mine` is the shape the
function returns in: `+soft-done` and `Run` are at that shape. -/
def CoerceLaw1 (mine : Rets) (less : Sock) (s1 : GenSf TM) (nex : NextL LS) (nedF : Need)
    (s3 : GenSf TM) (gul : Noun := A 0) : Prop :=
  (softDone (softEmit mine) TreapMap.tap s3).isSome = true →
  ∀ {σ : Type} (O : Oracle σ) (st : σ) (trace : Trace) (subj : Noun) (mF : Regs),
    OracleTrace O → SkaModel.Fits less subj → fillNeed whole nedF subj HoonMap.empty = some mF →
    ∃ f : Form, ∀ r, RunS (gul := gul) (World.enter O st trace) s1 nex.th (about subj nex.th.there nex.laz f) = some r →
      ∃ r', Run (gul := gul) (mine := mine) ⟨O, st, mF, [], trace⟩ s3 (jmp0 nex.th.there) [] = some r' ∧
        blur (some r) = blur (some r')

/-- **What the closing at s3 takes** (the premises of `doneOK_of` with no request and no other frame): `AllOK` of
the state with its soft labels forgotten, `StartOK` of every open call at the entry jump, the entry label below
`bo-gen`. -/
structure DoneAt (mine : Rets) (need : Bell → Option NeedOrd) (s3 : GenSf TM) (o : Nat) : Prop where
  all : AllOK mine need ⟨s3.g, s3.soft, HoonMap.empty⟩
  start : ∀ x e, HoonMap.get s3.soft x = some e → StartOK ⟨s3.g, s3.soft, HoonMap.empty⟩ x e (jmp0 o)
  lab : o < s3.g.bo

theorem DoneAt.doneOK {need : Bell → Option NeedOrd} {s3 : GenSf TM} {o : Nat} (h : DoneAt mine need s3 o)
    (O : Oracle σ) (st : σ) (m : Regs) (trace : Trace) :
    DoneOK mine need (⟨O, st, m, [], trace⟩ : World σ) s3 (jmp0 o) [] :=
  doneOK_of (by
    intro sR rq1 store1 hrec
    have e : some (s3, ([] : List Req), m) = some (sR, rq1, store1) := hrec
    cases e
    exact ⟨h.all, ⟨fun _ hq => (by cases hq), fun _ hq => (by cases hq), fun _ hq => (by cases hq)⟩, h.lab, h.start⟩)

/-- **The closing at s3**: the one-directional (COERCE) from the simulation, `StOK` of s3 and `DoneAt`.  (The run law
of the calls whose fall walks a noun of the cuts, (WALK-LAW), is the theorem `soft_emit_one` of
`proofs/Sound/Run/RunSoftDone.lean`.) -/
theorem coerceLaw1_of_sim {need : Bell → Option NeedOrd} {less : Sock} {s1 s3 : GenSf TM} {nex : NextL LS}
    {nedF : Need} (hSim : CoerceSim (gul := gul) less s1 nex nedF s3) (hok : StOK s3)
    (hD : DoneAt mine need s3 nex.th.there) :
    CoerceLaw1 (gul := gul) mine less s1 nex nedF s3 := by
  intro hcl σ O st trace subj mF hB hfit hfill
  obtain ⟨f, hf⟩ := hSim O st trace subj mF hfit hfill
  refine ⟨f, fun r hr => ?_⟩
  obtain ⟨r3, hr3, hb3⟩ := hf r hr
  obtain ⟨r', hr', hb'⟩ := soft_done_rec (need := need) ⟨O, st, mF, [], trace⟩ s3 (jmp0 nex.th.there) [] hok
    ⟨fun _ hq => (by cases hq), fun _ hq => (by cases hq), List.Pairwise.nil, hD.lab, fun _ hq => (by cases hq)⟩
    (hD.doneOK O st mF trace)
    (by simpa [Closes, softRecord] using hcl) hB r3 hr3
  exact ⟨r', hr', hb3.trans hb'⟩

end blurGen

/-! ## 2. The adapter of the open law -/

/-- **THE ADAPTER of `cls_lawRUNSP_done`**: the OPEN law for a function body, at the state that a compile starts from
and for the world of a function entered from outside.  Every use of that law in `proofs/Sound/Compile` goes through
this lemma. -/
theorem runS_done_enter (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (nm : Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf nm)
    (nex : NextL LS) (s1 : GenSf TM)
    (h : runModel false env snd nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1))
    (O : Oracle σ) (st : σ) (trace : Trace) (subj : Noun) (fuel : Nat) (f : Form)
    (hO : OracleAt (gul := gul) O code env.need fuel 0) (hR : OracleRetsAt O gul env.rets)
    (hF : Fits (gul := gul) code nm subj)
    (hs : (nommF libT gul code fuel trace subj nm).isSome = true)
    (hmine : ∀ v, nommF libT gul code fuel trace subj nm = some (Tone.zero v) → (env.mine.parts v).isSome = true) :
    blur (RunS (gul := gul) (World.enter O st trace) s1 nex.th (about subj nex.th.there nex.laz f)) =
      blur (nommF libT gul code fuel trace subj nm) := by
  obtain ⟨f', he⟩ := cls_lawRUNSP_done (gul := gul) env snd code nm hc hen hsr hcl (GenSf.ofGen gen0) s1 [] nex h stOK_gen0
    ⟨fun _ hl => (by cases hl), fun _ hl => (by cases hl), fun _ hl => (by cases hl)⟩
    (World.enter O st trace) subj fuel f (okS_enter O st trace) hO hR hF hs hmine
  have he' : blur (RunS (gul := gul) (World.enter O st trace) s1 nex.th
      (about subj nex.th.there nex.laz f ++ riders nex.th.there [])) =
      blur (match nommF libT gul code fuel trace subj nm with
        | some (Tone.zero v) => KS (gul := gul) (World.enter O st trace) (GenSf.ofGen gen0) CGoalL.done v f' []
        | r => r) := he
  have e1 : about subj nex.th.there nex.laz f ++ riders nex.th.there [] = about subj nex.th.there nex.laz f := by
    simp [riders]
  rw [e1] at he'
  rw [he']
  cases hn : nommF libT gul code fuel trace subj nm with
  | none => rfl
  | some r => cases r <;> rfl

/-! ## 3. The composition -/

/-- **From the block code after the load of the baked registers to Nock**: (BAKE), the one-directional (COERCE)
and the open law. -/
theorem fin_tail1 (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (b : Bell) (nm : Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf nm) {pes : Option NeedOrd} {str : Straight TM}
    (S : MemberSteps env snd b nm pes str)
    (hCo : CoerceLaw1 (gul := gul) env.mine b.less S.s1 S.nex S.nedF S.s3)
    (hBa : BakeLaw b.less S.nedF S.bak S.nex.th.there S.g3 S.g4)
    (O : Oracle σ) (st : σ) (trace : Trace) (subj : Noun) (fuel : Nat) (mB : Regs)
    (hO : OracleAt (gul := gul) O code env.need fuel 0) (hR : OracleRetsAt O gul env.rets)
    (hF : Fits (gul := gul) code nm subj)
    (hB : SkaModel.Fits b.less subj)
    (hs : (nommF libT gul code fuel trace subj nm).isSome = true)
    (hmine : ∀ v, nommF libT gul code fuel trace subj nm = some (Tone.zero v) → (env.mine.parts v).isSome = true)
    (hmB : fillNeed whole S.bak.1 subj HoonMap.empty = some mB) :
    blur ((runFrom O (unpM S.g4) [] gul st mB trace (jmp0 S.nex.th.there)).map (·.1)) =
      blur (nommF libT gul code fuel trace subj nm) := by
  obtain ⟨mF, hmF, hbk⟩ := hBa O st trace gul subj mB hB hmB
  obtain ⟨f, hf⟩ := hCo (by rw [S.done]; rfl) O st trace subj mF hO.trace hB hmF
  have hopen := runS_done_enter (gul := gul) env snd code nm hc hen hsr hcl S.nex S.s1 S.run O st trace subj fuel f hO hR hF hs hmine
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

/-- **(FIN) at a shape that is not pessimized**, from the leaves of `+run` and the one-directional (COERCE).
`hrm`: a product of the member's own nomm has the pairs of the member's shape (what the open law asks of the
product at `%done`). -/
theorem fin_of_leaves1 (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (b : Bell)
    (nm : Nomm) (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf nm) {str : Straight TM}
    (S : MemberSteps env snd b nm Option.none str) (L : S.runLeaves)
    (hCo : CoerceLaw1 (gul := gul) env.mine b.less S.s1 S.nex S.nedF S.s3)
    (hrm : ∀ subj, SkaModel.Fits b.less subj → ∀ fuel trace v,
      nommF libT gul code fuel trace subj nm = some (Tone.zero v) → (env.mine.parts v).isSome = true) :
    FinAt (gul := gul) env.need env.rets code b nm str := by
  have D := S.doneLeaves_of hc hen hsr hcl L
  intro σ O st trace subj vals fuel hO hR hF hB hs hsp
  obtain ⟨hneed, hrunS⟩ := straight_law S D
  rw [hneed] at hsp
  obtain ⟨mB, hmB⟩ := fill_of_split whole S.bak.1 subj vals HoonMap.empty hsp
  rw [hrunS O st trace gul subj vals mB hsp hmB]
  exact fin_tail1 (gul := gul) env snd code b nm hc hen hsr hcl S hCo (bake_law S D) O st trace subj fuel mB
    (hO.weaken (Nat.le_refl _) (by omega)) hR hF hB hs (fun v hv => hrm subj hB fuel trace v hv) hmB

/-- **(FIN) at a shape that is not pessimized**, with the closing at s3 put in: from the leaves of `+run`, the
simulation across `+coerce-lazy`, `StOK` of s3 and `DoneAt`. -/
theorem fin_of_sim (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (b : Bell)
    (nm : Nomm) (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf nm) {str : Straight TM}
    (S : MemberSteps env snd b nm Option.none str) (L : S.runLeaves)
    (hSim : CoerceSim (gul := gul) b.less S.s1 S.nex S.nedF S.s3) (hok3 : StOK S.s3)
    (hD : DoneAt env.mine env.need S.s3 S.nex.th.there)
    (hrm : ∀ subj, SkaModel.Fits b.less subj → ∀ fuel trace v,
      nommF libT gul code fuel trace subj nm = some (Tone.zero v) → (env.mine.parts v).isSome = true) :
    FinAt (gul := gul) env.need env.rets code b nm str :=
  fin_of_leaves1 (gul := gul) env snd code b nm hc hen hsr hcl S L (coerceLaw1_of_sim hSim hok3 hD) hrm

/-! ## 4. From the pre-record invariant at s3; D6 is no hypothesis

`PreR need s3 P` (`proofs/Sound/Run/RunSoftPre.lean`; the fold over `+coerce-lazy` is to give it from `PreOK` at s1)
with `TriesAll s3` gives `AllOK` at s3, with and without its soft labels, hence `DoneAt` (with `StartOK` at the entry
jump), `StOK` of s3, and D6: `StOK (GenSf.ofGen g3)` by `softDone_ofGen`. -/

/-- `DoneAt` from `PreR` and `TriesAll` at s3 and `StartOK` of the open calls at the entry jump. -/
theorem doneAt_of_preR {need : Bell → Option NeedOrd} {s3 : GenSf TM} {P : Nat → Nat → Prop} {o : Nat}
    (hP : PreR mine need s3 P) (hT : TriesAll s3)
    (hS : ∀ x e, HoonMap.get s3.soft x = some e → StartOK ⟨s3.g, s3.soft, HoonMap.empty⟩ x e (jmp0 o))
    (hlab : o < s3.g.bo) : DoneAt mine need s3 o :=
  have hA : AllOK mine need s3 := hP.allOK hT
  have hok0 : StOK ⟨s3.g, s3.soft, HoonMap.empty⟩ := (hA.sok.noLab (fun l => HoonMap.get_empty l)).ok
  ⟨(hP.sofp hok0).allOK hT, hS, hlab⟩

/-- **D6 from `DoneAt`**: the state that `+soft-done` leaves is well formed. -/
theorem MemberSteps.d6_of_doneAt {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {b : Bell} {nm : Nomm}
    {pes : Option NeedOrd} {str : Straight TM} (S : MemberSteps env snd b nm pes str)
    {need : Bell → Option NeedOrd} {o : Nat} (hD : DoneAt env.mine need S.s3 o) : StOK (GenSf.ofGen S.g3) :=
  softDone_ofGen (st := ⟨S.s3.g, S.s3.soft, HoonMap.empty⟩) hD.all.sok S.done

/-- **(FIN) at a shape that is not pessimized, without D6**: from the three facts of the state behind `+run`
(`RunLeaves`), the simulation across `+coerce-lazy`, and at s3 `PreR`, `TriesAll`, `StartOK` of the open calls at
the entry jump and the entry label below `bo-gen`. -/
theorem fin_of_pre (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (b : Bell)
    (nm : Nomm) (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf nm) {str : Straight TM}
    (S : MemberSteps env snd b nm Option.none str) (L : RunLeaves S.s1 S.nex.th.there)
    (hSim : CoerceSim (gul := gul) b.less S.s1 S.nex S.nedF S.s3)
    {P : Nat → Nat → Prop} (hP : PreR env.mine env.need S.s3 P) (hT : TriesAll S.s3)
    (hS : ∀ x e, HoonMap.get S.s3.soft x = some e →
      StartOK ⟨S.s3.g, S.s3.soft, HoonMap.empty⟩ x e (jmp0 S.nex.th.there))
    (hlab : S.nex.th.there < S.s3.g.bo)
    (hrm : ∀ subj, SkaModel.Fits b.less subj → ∀ fuel trace v,
      nommF libT gul code fuel trace subj nm = some (Tone.zero v) → (env.mine.parts v).isSome = true) :
    FinAt (gul := gul) env.need env.rets code b nm str :=
  have hD := doneAt_of_preR hP hT hS hlab
  fin_of_sim env snd code b nm hc hen hsr hcl S ⟨L, S.d6_of_doneAt hD⟩ hSim hP.ok hD hrm

end Formalization.SkaModel.RunSpec
