import lemmas.Fin.FinKeep
import lemmas.Fin.FinRe
import lemmas.RunS.RunSoftRecord

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The leaves of `+soft-done` are a theorem (track FIN, run three, 2026-12-17)

`DoneLeaves` (D1 to D5 of `FinLeaves.lean`: what the blocks behind `+coerce-lazy` and `+soft-done` are asked to
hold by (BAKE) and (STRAIGHT)) from `S.runLeaves`, which is three facts of the state `s1` behind `+run` (`NoJmp s1
0`, `NoJmp s1 then.nex`, `plain` of every open soft call of kind 0 is the block of its call by subject) and D6.

* D1 (`drop`) and D2 (no register of `ned-final` is a proxy) take NO field: `softDone_keeps` (the soft-call
  track: `+soft-done` keeps `cond.gen` and `drop`), `MemberSteps.run_to_done` (`+coerce-lazy` keeps them),
  `MemberSteps.alloc` (the registers of `ned-final` are at or above `re-gen` of `s1`) and `StOK` of `s1` from the
  post of (RUN) at `gen0` (`post_gen0`).
* D3, D4, D5 are the statics `softDone_noTarget`, `softDone_noBlock`, `softDone_par` of `RunS/SoftBlocks.lean`
  with their premises carried from `s1` to the state that `+soft-done` closes by `MemberSteps.run_to_done`.  What
  `Post` at `gen0` gives of them: no block at the label 0 (`frame`), the block of `then.nex` with no parameter
  (`th_blk`), both labels below `bo-gen` (`bo_le`, `StOK.lab`).
* D6 is the field. -/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {gul : Noun}

/-- **The post of (RUN) at the state that a compile starts from** (the one place in `lemmas/Fin` where `closesP`
is read for its static half). -/
theorem post_gen0 (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (nm : Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf none nm) (nex : NextL LS) (s1 : GenSf TM)
    (h : runModel false env snd none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1)) :
    Post (GenSf.ofGen gen0) s1 CGoalL.done [] nex := by
  have h' : runLCS2 env snd none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1) := by
    simpa [runModel] using h
  exact ((closesP (gul := gul) (Ev := False) env snd code hc hen hsr hcl).flat CGoalL.done [] _ s1 nex h' trivial (EnvIf.any _) stOK_gen0 trivial
    ⟨fun _ hl => (by cases hl), fun _ hl => (by cases hl), fun _ hl => (by cases hl)⟩).2.1

/-- **`DoneLeaves` from `RunLeaves` and D6.** -/
theorem MemberSteps.doneLeaves_of {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {code : Bell → Option Nomm}
    {b : Bell} {nm : Nomm} (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code) (hsr : SureRead (gul := gul) env code) {sf : Bool}
    (hcl : Cls (gul := gul) env snd code false sf none nm) {pes : Option NeedOrd} {str : Straight TM}
    (S : MemberSteps env snd b nm pes str) (L : S.runLeaves) : S.doneLeaves := by
  have hP := post_gen0 (gul := gul) env snd code nm hc hen hsr hcl S.nex S.s1 S.run
  have hok := hP.ok
  obtain ⟨hcond, hdrop, hbo, _, hblk, hkeep, hsoft⟩ := S.run_to_done
  obtain ⟨kc, kd⟩ := softDone_keeps TreapMap.tap S.done
  obtain ⟨_, _, _, hreg, _⟩ := S.alloc
  have hlab : ∀ x b', HoonMap.get S.s3.g.blocks x = some b' → x < S.s3.g.bo := fun x b' hb' => by
    obtain ⟨b0, h0, _, _⟩ := hblk x b' hb'
    rw [hbo]; exact (hok.lab x b0 h0).1
  have hpl : ∀ p ∈ TreapMap.tap S.s3.soft, p.2.kin = 0 → Blk S.s3.g p.2.plain := fun p hp hk => by
    obtain ⟨c, rq, hc1, e⟩ := hsoft p.1 p.2 ((TreapMap.mem_tap _ _ _).1 hp)
    rw [e] at hk ⊢
    exact hkeep _ _ (L.1.plain0 p.1 c hc1 hk)
  have noT : ∀ z, z < S.s1.g.bo → NoJmp S.s1 z →
      ∀ x b', HoonMap.get S.g3.blocks x = some b' → z ∉ finTargets b'.fin := fun z hz hj =>
    softDone_noTarget TreapMap.tap S.done z (by rw [hbo]; exact hz) hlab
      (fun x b' hb' => by
        obtain ⟨b0, h0, _, hf⟩ := hblk x b' hb'
        rw [hf]; exact hj.blk x b0 h0)
      (fun p hp hk => by
        obtain ⟨c, rq, hc1, e⟩ := hsoft p.1 p.2 ((TreapMap.mem_tap _ _ _).1 hp)
        rw [e] at hk ⊢
        exact hj.out p.1 c hc1 hk)
      hpl
  -- the block of `then.nex` in `s1`
  obtain ⟨bo', hbo', hpar'⟩ := hP.th_blk
  rw [get_unpM] at hbo'
  cases ho1 : HoonMap.get S.s1.g.blocks S.nex.th.there with
  | none => rw [ho1] at hbo'; cases hbo'
  | some b0 =>
    rw [ho1] at hbo'
    simp only [Option.map_some, Option.some.injEq] at hbo'
    have hb0par : b0.par = [] := by
      rw [← hbo'] at hpar'
      exact List.map_eq_nil_iff.1 hpar'
    have ho_lt : S.nex.th.there < S.s1.g.bo := (hok.lab _ b0 ho1).1
    -- the label 0
    have h0_lt : 0 < S.s1.g.bo := Nat.lt_of_lt_of_le (by decide : 0 < (GenSf.ofGen (gen0 : Gen TM)).g.bo) hP.bo_le
    have h0none : HoonMap.get S.s1.g.blocks 0 = none := by
      have hf := hP.frame 0 (by decide)
      rw [get_unpM, get_unpM] at hf
      have e0 : HoonMap.get (GenSf.ofGen (gen0 : Gen TM)).g.blocks 0 = none := HoonMap.get_empty _
      rw [e0] at hf
      cases hz : HoonMap.get S.s1.g.blocks 0 with
      | none => rfl
      | some bz => rw [hz] at hf; cases hf
    have h0none3 : HoonMap.get S.s3.g.blocks 0 = none := by
      cases hz : HoonMap.get S.s3.g.blocks 0 with
      | none => rfl
      | some bz =>
        obtain ⟨b1, h1, _⟩ := hblk 0 bz hz
        rw [h0none] at h1; cases h1
    have ho3 : ∃ b3, HoonMap.get S.s3.g.blocks S.nex.th.there = some b3 ∧ b3.par = [] := by
      have hs := hkeep _ b0 ho1
      cases h3 : HoonMap.get S.s3.g.blocks S.nex.th.there with
      | none => rw [h3] at hs; cases hs
      | some b3 =>
        obtain ⟨b1, h1, hp, _⟩ := hblk _ b3 h3
        rw [ho1] at h1
        cases h1
        exact ⟨b3, rfl, hp.trans hb0par⟩
    refine ⟨?_, fun r hr => ?_, noT _ ho_lt L.1.jmpO, ?_, noT 0 h0_lt L.1.jmp0, ?_, L.2⟩
    · rw [kd, hdrop]; exact hok.nodrop
    · rw [kc, hcond]
      cases hk : HoonMap.get S.s1.g.cond r with
      | none => rfl
      | some e =>
        have h1 := (hok.cond r e hk).1
        have h2 := (hreg r hr).1
        omega
    · exact softDone_noBlock TreapMap.tap S.done hlab hpl (by rw [hbo]; exact h0_lt) h0none3
    · exact softDone_par TreapMap.tap S.done hlab hpl ho3

/-- `re-gen` from the state after `+run` to the blocks behind the loads: it does not go down, the loads leave it,
and the registers of `ned-final` (so those of `ned.bak`) are below it. -/
theorem MemberSteps.re_chain {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {b : Bell} {nm : Nomm}
    {pes : Option NeedOrd} {str : Straight TM} (S : MemberSteps env snd b nm pes str) :
    S.s1.g.re ≤ S.g3.re ∧ ∀ x ∈ flattenNeed S.nedF, S.s1.g.re ≤ x ∧ x < S.g3.re := by
  obtain ⟨_, h12, _, hreg, _⟩ := S.alloc
  have h23 : S.g2.re ≤ S.s3.g.re := S.coKeeps.re
  have h34 : S.s3.g.re ≤ S.g3.re := softDone_reLe TreapMap.tap S.done
  exact ⟨by omega, fun x hx => ⟨(hreg x hx).1, by have := (hreg x hx).2; omega⟩⟩

end Formalization.SkaModel.RunSpec
