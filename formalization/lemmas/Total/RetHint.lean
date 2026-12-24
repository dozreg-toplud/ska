import lemmas.Total.RetKerf
import lemmas.Run.Model.Ska.SoundFar

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # `+past-if`, `+lazy-bound` and the cases `%11` at mono `|` (track TOT, run five, 2026-12-17)

* `SndOK snd` (SND): `+sound` answers `&` at a need `%none`, `%this` or `%lax` (the first line of `+sound-far`,
  Hoon 7999 on: `?:  ?=(?(%none %this %lax) -.ned)  &`).  It is a hypothesis on the parameter `snd` of the model
  and is PROVED of the instance `sndOf cod` (`sndOK_sndOf`), so it is no premise of the final theorem.  Rows
  `totSndTriv` (every sub-run), `totPastIfElse`, `totPastIfEmpty` (run T15).
* `pastIfL_keeps`: `+past-if` (Hoon 5198) returns under (SND): where its test is false the sure need asks
  something (an empty sure need has the need `%none`, where `+sound` holds), so `+ent-ne` does not crash, and the
  arm is `+past` of a hinted formula.
* `lazyBound_keeps`: `+lazy-bound` (Hoon 5861) returns where the jump of the need has no argument ((TH)).
* The tools for a case with a need that waits: `RunPost.thenL`, `RunPost.past`, `run_copy` (a sub-run toward one
  need while another waits, then `+copy`), `ConsPost.seq`, `ConsPost.afterRun`, `RunPost.hint`.
* The cases: `runKeeps_n11s`, `runKeeps_n11d`.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Lazy

/-! ## (SND) -/

/-- (SND): `+sound` holds at a need `%none`, `%this` or `%lax`. -/
def SndOK (snd : Nomm → NeedOrd → Bool) : Prop :=
  ∀ nm, snd nm NeedOrd.none = true ∧ snd nm NeedOrd.this = true ∧ ∀ h t, snd nm (NeedOrd.lax h t) = true

/-- (SND) of the model of `+sound` on a code table. -/
theorem sndOK_sndOf (cod : Bell → Option Nomm) : SndOK (sndOf cod) := by
  intro nm
  refine ⟨?_, ?_, fun h t => ?_⟩ <;> cases nm <;> rfl

/-! ## What `+past-if` and `+lazy-bound` hand back -/

/-- A need with an empty sure part, without the sure part. -/
theorem GoalOK.dropSure {s : GenSf TM} {laz : Lazy LS} (h : GoalOK s laz) (hn : laz.sure.ned = Need.none) :
    GoalOK s ⟨Sure.bunt, laz.ents⟩ :=
  ⟨fun h0 => HoonSet.mem_empty 0 h0,
    ⟨by simp [Sure.bunt, flattenNeed], fun x hx => by simp [Sure.bunt, flattenNeed] at hx⟩,
    h.ents, h.old, h.tag,
    ⟨h.tidy.keys, (by
      have e : lazRegs (⟨Sure.bunt, laz.ents⟩ : Lazy LS) = lazRegs laz := by
        simp [lazRegs, Sure.bunt, flattenNeed, hn]
      rw [e]; exact h.tidy.regs), h.tidy.ne, trivial, h.tidy.norm.2⟩⟩

/-- What `+past-if` and `+lazy-bound` leave: `sofp.gen` as it was, a need with `GoalOK` and a jump with (TH);
each entry of the need is new at the old `bo-gen` with the empty way, or an entry of the need given; each register
is a register of the need given. -/
structure PastLike (s s' : GenSf TM) (nex r : NextL LS) : Prop where
  keeps : KeepsL s s'
  need : GoalOK s' r.laz
  th : ThOK s' r.th
  ents : ∀ e ∈ r.laz.ents, (e.o = s.g.bo ∧ e.way = []) ∨ e ∈ nex.laz.ents
  regs : ∀ x ∈ lazRegs r.laz, x ∈ lazRegs nex.laz

theorem PastLike.of_past {s s' : GenSf TM} {nex r : NextL LS} (hf : Fresh s) (ht : ThOK s nex.th)
    (k : KeepsL s s') (hg : GoalOK s' r.laz) (hp : r = nex ∨
      (r = ⟨⟨Sure.bunt, ⟨s.g.bo, [], nex.laz.sure⟩ :: nex.laz.ents⟩, jmp0 s.g.bo⟩ ∧ s'.g.bo = s.g.bo + 1)) :
    PastLike s s' nex r := by
  have hpo : PastOf s.g.bo nex r := hp.imp id And.left
  refine ⟨k, hg, past_th hf ht k hg hp, fun e he => ?_, fun x hx => by rw [past_regs hpo] at hx; exact hx⟩
  rcases hpo with rfl | rfl
  · exact Or.inr he
  · rcases List.mem_cons.1 he with rfl | he
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr he

/-- **`+past-if` returns and keeps the clauses** under (SND). -/
theorem pastIfL_keeps {snd : Nomm → NeedOrd → Bool} (hs : SndOK snd) {nex : NextL LS} (nom : Nomm)
    (region : List Nat) {s : GenSf TM} (hf : Fresh s) (hg : GoalOK s nex.laz) (ht : ThOK s nex.th) :
    Ret (Comp.liftS (pastIfL snd nex nom region) : CMS TM (NextL LS)) s (fun r s' => PastLike s s' nex r) := by
  by_cases htest : HoonSet.small nex.laz.sure.lok = true ∧ snd nom (needToOrd nex.laz.sure.ned) = true
  · have e : (pastIfL snd nex nom region : CM TM (NextL LS)) = pure nex := by
      unfold pastIfL; rw [if_pos htest]
    rw [e]
    exact ⟨nex, s, rfl, KeepsL.refl s, hg, ht, fun e he => Or.inr he, fun x hx => hx⟩
  · have he : sureEmpty nex.laz.sure = false := by
      cases hse : sureEmpty nex.laz.sure with
      | false => rfl
      | true =>
        exfalso; apply htest
        simp only [sureEmpty, Bool.and_eq_true, decide_eq_true_eq] at hse
        refine ⟨hse.2, ?_⟩
        rw [hse.1]; exact (hs nom).1
    have e : (pastIfL snd nex nom region : CM TM (NextL LS)) =
        pastL (fun _ => Option.none) nex (Nomm.n12 (Nomm.n0 0) (Nomm.n0 0)) region := by
      have hl : ∀ x : LazyEnt LS, (liftO (some x) : CM TM (LazyEnt LS)) = pure x := fun _ => rfl
      unfold pastIfL pastL
      rw [if_neg htest]
      simp [hinted, entNe, he, hl]
    rw [e]
    exact (pastL_keeps ⟨true, rfl⟩ region hf hg ht).mono fun r s' h => PastLike.of_past hf ht h.1 h.2.1 h.2.2

/-- **`+lazy-bound` returns and keeps the clauses** where the jump of the need has no argument ((TH)). -/
theorem lazyBound_keeps {nex : NextL LS} (region : List Nat) {s : GenSf TM} (hf : Fresh s)
    (hg : GoalOK s nex.laz) (ht : ThOK s nex.th) :
    Ret (Comp.liftS (lazyBound nex region) : CMS TM (NextL LS)) s (fun r s' => PastLike s s' nex r) := by
  cases he : sureEmpty nex.laz.sure with
  | false =>
    have e : (lazyBound nex region : CM TM (NextL LS)) =
        pastL (fun _ => Option.none) nex (Nomm.n12 (Nomm.n0 0) (Nomm.n0 0)) region := by
      unfold lazyBound pastL
      simp [hinted, entIf, he, ht.args]
    rw [e]
    exact (pastL_keeps ⟨true, rfl⟩ region hf hg ht).mono fun r s' h => PastLike.of_past hf ht h.1 h.2.1 h.2.2
  | true =>
    have hn : nex.laz.sure.ned = Need.none := by
      simp only [sureEmpty, Bool.and_eq_true, decide_eq_true_eq] at he; exact he.1
    have core : Ret (lazyBound nex region : CM TM (NextL LS)) s.g (fun r g' => KeepsR s.g g' ∧
        r = ⟨⟨Sure.bunt, nex.laz.ents⟩, jmp0 s.g.bo⟩ ∧ Blk g' s.g.bo ∧ g'.bo = s.g.bo + 1) := by
      unfold lazyBound
      refine Ret.bind (emit_retB _ s.g ht.hop) fun o g1 h1 => ?_
      obtain ⟨k1, eo, eb, hbo⟩ := h1
      subst eo
      refine Ret.bind (setTag_retT k1 s.g.bo region (Nat.le_refl _) (by omega)) fun _ g2 h2 => ?_
      obtain ⟨k2, -, hbo2, -, hb2, -⟩ := h2
      rw [if_pos ht.args]
      refine Ret.pure ⟨k2, ?_, hb2 _ eb, by rw [hbo2, hbo]⟩
      simp [entIf, he]
    refine (Ret.liftS core).mono fun r s' h => ?_
    obtain ⟨⟨kR, hr, hb, hbo⟩, hsoft, hsofp⟩ := h
    have kl : KeepsL s s' := ⟨kR, hsofp, SoftHeads.of_eq (by rw [hsoft])⟩
    have hbo' : s'.g.bo = s.g.bo + 1 := hbo
    subst hr
    exact ⟨kl, (hg.keepL kl).dropSure hn, ThOK.fresh hf kl hb (by omega), fun e he => Or.inr he,
      fun x hx => by
        have e : lazRegs (⟨Sure.bunt, nex.laz.ents⟩ : Lazy LS) = lazRegs nex.laz := by
          simp [lazRegs, Sure.bunt, flattenNeed, hn]
        rw [← e]; exact hx⟩

/-! ## Tools for a case -/

/-- `+simple-next` in `CMS`, with the clauses of what it hands back. -/
theorem simpleNextS_keeps {goal : CGoalL LS} {s : GenSf TM} (hf : Fresh s) (h0 : GoalPre s goal) :
    Ret (Comp.liftS (simpleNextL goal) : CMS TM (NextL LS)) s (fun nex s1 => KeepsL s s1 ∧ GoalOK s1 nex.laz ∧
      ThOK s1 nex.th ∧ (∀ e ∈ nex.laz.ents, e ∈ goalEnts goal) ∧
      ∀ x ∈ lazRegs nex.laz, s.g.re ≤ x ∨ x ∈ goalRegs goal) := by
  refine (Ret.liftS (simpleNextL_retT goal s.g h0.goalB)).mono fun nex s1 h => ?_
  obtain ⟨⟨k1, hc⟩, hsoft, hsofp⟩ := h
  have kl : KeepsL s s1 := ⟨k1, hsofp, SoftHeads.of_eq (by rw [hsoft])⟩
  rcases hc with ⟨laz, th, rfl, rfl, eg⟩ | ⟨r, rfl, hr, hge, hb, hbo⟩
  · have es : s1 = s := by
      cases s1; cases s; simp only [GenSf.mk.injEq]; exact ⟨eg, hsoft, hsofp⟩
    rw [es]; exact ⟨KeepsL.refl s, h0.1, h0.2, fun e he => he, fun x hx => Or.inr hx⟩
  · have hbo' : s1.g.bo = s.g.bo + 1 := hbo
    refine ⟨kl, GoalOK.reg hr, ThOK.fresh hf kl hb (by omega), fun e he => (by cases he), fun x hx => ?_⟩
    have hx' : x ∈ lazRegs (ofSure (lazyReg r) : Lazy LS) := hx
    rw [lazRegs_reg] at hx'
    have : x = r := by simpa using hx'
    exact Or.inl (by omega)

/-- What a case leaves, after a step that leaves `sofp.gen` as it is and hands back a need made of the need the
case handed back and of new entries and registers. -/
theorem RunPost.thenL {s s1 s' : GenSf TM} {goal : CGoalL LS} {r r' : NextL LS} (P : RunPost s goal r s1)
    (k : KeepsL s1 s') (hg : GoalOK s' r'.laz) (ht : ThOK s' r'.th)
    (he : ∀ e ∈ r'.laz.ents, s1.g.bo ≤ e.o ∨ e ∈ r.laz.ents)
    (hr : ∀ x ∈ lazRegs r'.laz, s1.g.re ≤ x ∨ x ∈ lazRegs r.laz) : RunPost s goal r' s' := by
  have b01 : s.g.bo ≤ s1.g.bo := P.keeps.g.keep.bo
  have r01 : s.g.re ≤ s1.g.re := P.keeps.g.re
  refine ⟨P.keeps.trans k.keepsM.keepsF, P.fresh.keepM k.keepsM, hg, P.retire.thenL k, fun e' he' hs => ?_,
    fun e' he' => ?_, fun x hx => ?_, ht⟩
  · rcases he e' he' with lo | hm
    · exact Or.inl (by omega)
    · exact P.origin e' hm (by rw [← k.sofp]; exact hs)
  · rcases he e' he' with lo | hm
    · exact Or.inl (by omega)
    · exact P.originW e' hm
  · rcases hr x hx with lo | hm
    · exact Or.inl (by omega)
    · exact P.regOrigin x hm

/-- What a case leaves, after `+past`, `+past-if` or `+lazy-bound`. -/
theorem RunPost.past {s s1 s' : GenSf TM} {goal : CGoalL LS} {r r' : NextL LS} (P : RunPost s goal r s1)
    (L : PastLike s1 s' r r') : RunPost s goal r' s' :=
  P.thenL L.keeps L.need L.th (fun e he => (L.ents e he).imp (fun h => Nat.le_of_eq h.1.symm) id)
    (fun x hx => Or.inr (L.regs x hx))

/-- **A sub-run toward the need `H` while the need `W` waits, then `+copy`.** -/
theorem run_copy {env : CallEnv} {R : RunFn} {p : Nomm} (hp : RunKeepsR env R p)
    (hhp : Hinted env.cod p) (sup : Option Nomm) (region : List Nat) {H W : Lazy LS} (th : Jmp) {s : GenSf TM}
    (hf : Fresh s) (hH : GoalOK s H) (hW : GoalOK s W) (ht : ThOK s th) (hs : SoftApart s W.ents H.ents)
    (ha : ApartT W H) :
    Ret (do
        let nex1 ← R sup p (CGoalL.next H th) region
        copyLS nex1 W : CMS TM (NextL LS)) s (ConsPost s H W) := by
  refine Ret.bind (hp hhp sup (CGoalL.next H th) region s hf (GoalPre.next hH ht)) fun nex1 s4 P4 => ?_
  have hN4 : GoalOK s4 W := hW.across P4.keeps P4.retire hs
  have hs4 : SoftApart s4 W.ents nex1.laz.ents := hs.post hW.old P4.keeps P4.origin
  have ha4 : ApartT W nex1.laz := ha.post hW P4.originW (fun x hx => P4.regOrigin x hx)
  refine (copyLS_keepsH P4.fresh P4.need hN4 hs4.symm ha4.symm P4.th).mono fun r s5 P5 => ?_
  obtain ⟨⟨k5, hg5, horg5, hreg5, ht5⟩, hd5⟩ := P5
  have e53 : s5.sofp = s4.sofp := k5.sofp
  have b34 : s.g.bo ≤ s4.g.bo := P4.keeps.g.keep.bo
  have r34 : s.g.re ≤ s4.g.re := P4.keeps.g.re
  refine ⟨P4.keeps.trans k5.keepsM.keepsF, P4.fresh.keepM k5.keepsM, hg5, ?ret, ?org, ?orgW, ?regs, ht5,
    ⟨by have := hd5.1; omega, hd5.2⟩⟩
  case ret =>
    intro l p' hl
    rcases P4.retire l p' hl with h4 | ⟨e, he, eo⟩
    · exact Or.inl (by rw [e53]; exact h4)
    · exact Or.inr ⟨e, List.mem_append_left _ he, eo⟩
  case org =>
    intro e' he' hsome
    obtain ⟨p', hp'⟩ := hsome
    obtain ⟨e, he, eo, _⟩ := horg5 e' he'
    have hp4 : HoonMap.get s4.sofp e.o = some p' := by rw [← e53, eo]; exact hp'
    rw [← eo]
    rcases he with he | he
    · rcases P4.origin e he ⟨p', hp4⟩ with lo | ⟨e0, he0, eo0⟩
      · exact Or.inl lo
      · exact Or.inr ⟨e0, List.mem_append_left _ he0, eo0⟩
    · exact Or.inr ⟨e, List.mem_append_right _ he, rfl⟩
  case orgW =>
    intro e' he'
    obtain ⟨e, he, eo, ew⟩ := horg5 e' he'
    rw [← eo, ← ew]
    rcases he with he | he
    · rcases P4.originW e he with lo | ⟨e0, he0, h0⟩
      · exact Or.inl lo
      · exact Or.inr ⟨e0, List.mem_append_left _ he0, h0⟩
    · exact Or.inr ⟨e, List.mem_append_right _ he, rfl, rfl⟩
  case regs =>
    intro x hx
    rcases hreg5 x hx with lo | h1 | h2
    · exact Or.inl (by omega)
    · rcases P4.regOrigin x h1 with lo | h
      · exact Or.inl lo
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h2)

/-- **What `run_copy` leaves, seen from before a step** that retires only labels of the goal and whose two
needs have their entries and registers from the goal or new. -/
theorem ConsPost.seq {s s1 s' : GenSf TM} {goal : CGoalL LS} {H W : Lazy LS} {r : NextL LS}
    (C : ConsPost s1 H W r s') (hf : Fresh s) (k : KeepsF s s1) (hret : Retire s s1 (goalEnts goal))
    (hor : Origin s s1 (goalEnts goal) (H.ents ++ W.ents))
    (horW : OriginW s.g.bo (goalEnts goal) (H.ents ++ W.ents))
    (hold : ∀ e ∈ H.ents ++ W.ents, e.o < s1.g.bo)
    (hr : ∀ x, x ∈ lazRegs H ∨ x ∈ lazRegs W → s.g.re ≤ x ∨ x ∈ goalRegs goal) : RunPost s goal r s' := by
  have b01 : s.g.bo ≤ s1.g.bo := k.g.keep.bo
  have r01 : s.g.re ≤ s1.g.re := k.g.re
  refine ⟨k.trans C.keeps, C.fresh, C.need, ?ret, ?org, ?orgW, ?regs, C.th⟩
  case ret =>
    intro l p hl
    have hlt : l < s.g.bo := Nat.lt_of_not_le fun hle => by rw [(hf l hle).1] at hl; cases hl
    rcases hret l p hl with h1 | hx
    · rcases C.retire l p h1 with h5 | ⟨e, he, eo⟩
      · exact Or.inl h5
      · rcases hor e he ⟨p, by rw [eo]; exact h1⟩ with lo | ⟨e0, he0, eo0⟩
        · exfalso; omega
        · exact Or.inr ⟨e0, he0, eo0.trans eo⟩
    · exact Or.inr hx
  case org =>
    intro e' he' hsome
    obtain ⟨p, hp⟩ := hsome
    rcases C.origin e' he' ⟨p, hp⟩ with lo | ⟨e, he, eo⟩
    · exact Or.inl (by omega)
    · have hp1 : HoonMap.get s1.sofp e.o = some p := C.keeps.sofp e.o (hold e he) p (by rw [eo]; exact hp)
      rcases hor e he ⟨p, hp1⟩ with lo | ⟨e0, he0, eo0⟩
      · exact Or.inl (by omega)
      · exact Or.inr ⟨e0, he0, eo0.trans eo⟩
  case orgW =>
    intro e' he'
    rcases C.originW e' he' with lo | ⟨e, he, eo, ew⟩
    · exact Or.inl (by omega)
    · rcases horW e he with lo | ⟨e0, he0, eo0, ew0⟩
      · exact Or.inl (by omega)
      · exact Or.inr ⟨e0, he0, eo0.trans eo, ew0.trans ew⟩
  case regs =>
    intro x hx
    rcases C.regOrigin x hx with lo | h | h
    · exact Or.inl (by omega)
    · exact hr x (Or.inl h)
    · exact hr x (Or.inr h)

/-- `ConsPost.seq` where the need that waited is the need a case handed back, and the other has no entry. -/
theorem ConsPost.afterRun {s s1 s' : GenSf TM} {goal : CGoalL LS} {H : Lazy LS} {w r : NextL LS}
    (C : ConsPost s1 H w.laz r s') (hf : Fresh s) (P : RunPost s goal w s1) (hH : H.ents = [])
    (hr : ∀ x ∈ lazRegs H, s.g.re ≤ x ∨ x ∈ goalRegs goal) : RunPost s goal r s' :=
  C.seq hf P.keeps P.retire (by rw [hH]; exact P.origin) (by rw [hH]; exact P.originW)
    (by rw [hH]; exact P.need.old) fun x hx => hx.elim (hr x) (P.regOrigin x)

/-- **The common part of the hint cases**, as a fact about its states: `+simple-next` (to `s1`), `+past-if` (to
`s2`), steps that leave `sofp.gen` (to `s3`: the register of the token, the epilogue), the hinted formula (to
`s4`), `+lazy-bound` (to `s5`), the prologue (to `s6`). -/
theorem RunPost.hint {s s1 s2 s3 s4 s5 s6 : GenSf TM} {goal : CGoalL LS} {nex nex' nexFol nexFol2 : NextL LS}
    {th th' : Jmp} (hf : Fresh s) (k1 : KeepsL s s1) (L2 : PastLike s1 s2 nex nex')
    (he1 : ∀ e ∈ nex.laz.ents, e ∈ goalEnts goal) (hr1 : ∀ x ∈ lazRegs nex.laz, s.g.re ≤ x ∨ x ∈ goalRegs goal)
    (k3 : KeepsL s2 s3) (P4 : RunPost s3 (CGoalL.next nex'.laz th) nexFol s4)
    (L5 : PastLike s4 s5 nexFol nexFol2) (k6 : KeepsL s5 s6) (ht : ThOK s6 th') :
    RunPost s goal ⟨nexFol2.laz, th'⟩ s6 := by
  have k03 : KeepsL s s3 := (k1.trans L2.keeps).trans k3
  have b01 : s.g.bo ≤ s1.g.bo := k1.g.keep.bo
  have P0 : RunPost s goal nexFol s4 := P4.seq hf k03.keepsM.keepsF (Retire.ofL k03 _)
    (fun e he _ => (L2.ents e he).elim (fun h => Or.inl (by have := h.1; omega))
      fun h => Or.inr ⟨e, he1 e h, rfl⟩)
    (fun e he => (L2.ents e he).elim (fun h => Or.inl (by have := h.1; omega))
      fun h => Or.inr ⟨e, he1 e h, rfl, rfl⟩)
    (fun e he => Nat.lt_of_lt_of_le (L2.need.old e he) k3.g.keep.bo)
    (fun x hx => hr1 x (L2.regs x hx))
  have P5 : RunPost s goal nexFol2 s5 := P0.past L5
  exact P5.thenL k6 (L5.need.keepL k6) ht (fun e he => Or.inr he) (fun x hx => Or.inr hx)

/-! ## The cases `%11` -/

/-- **`[%11 tag q]`**, the static hint. -/
theorem runKeeps_n11s {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {R : RunFn} (hs : SndOK snd) {tag : Nat} {q : Nomm}
    {body : Noun} (hq : RunKeepsR env R q) : StepKeeps env snd R (Nomm.n11s tag q body) := by
  intro hh sup goal region s hf h0
  obtain ⟨-, hhq⟩ := hh
  simp only [stepS]
  split
  · exact hq hhq sup goal region s hf h0
  · refine Ret.bind (simpleNextS_keeps hf h0) fun nex s1 h1 => ?_
    obtain ⟨k1, hg1, ht1, he1, hr1⟩ := h1
    refine Ret.bind (pastIfL_keeps hs q region (hf.keepM k1.keepsM) hg1 ht1) fun nex' s2 L2 => ?_
    have hf2 : Fresh s2 := (hf.keepM k1.keepsM).keepM L2.keeps.keepsM
    refine Ret.bind (emitS_ret _ s2 L2.th.hop) fun epil s3 h => ?_
    obtain ⟨rfl, k3, hb3, hre3, hbo3⟩ := h
    refine Ret.bind (hq hhq sup _ region s3 (hf2.keepM k3.keepsM)
      (GoalPre.next (L2.need.keepL k3) (ThOK.fresh hf2 k3 hb3 (by omega)))) fun nexFol s4 P4 => ?_
    refine Ret.bind (lazyBound_keeps region P4.fresh P4.need P4.th) fun nexFol2 s5 L5 => ?_
    refine Ret.bind (emitS_ret _ s5 L5.th.hop) fun prol s6 h => ?_
    obtain ⟨rfl, k6, hb6, hre6, hbo6⟩ := h
    exact Ret.pure (RunPost.hint hf k1 L2 he1 hr1 k3 P4 L5 k6
      (ThOK.fresh (P4.fresh.keepM L5.keeps.keepsM) k6 hb6 (by omega)))

/-- **`[%11 [tag h] q]`**, the dynamic hint. -/
theorem runKeeps_n11d {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {R : RunFn} (hs : SndOK snd) {tag : Nat} {h q : Nomm}
    {body : Noun} (hh' : RunKeepsR env R h) (hq : RunKeepsR env R q) :
    StepKeeps env snd R (Nomm.n11d tag h q body) := by
  intro hh sup goal region s hf h0
  obtain ⟨-, hhh, hhq⟩ := hh
  simp only [stepS]
  split
  · refine Ret.bind (hq hhq sup goal region s hf h0) fun nexFol s1 P1 => ?_
    split
    · exact Ret.pure P1
    · refine Ret.bind (pastL_keeps (Hinted.some hhh) region P1.fresh P1.need P1.th) fun nexFol' s2 h2 => ?_
      obtain ⟨k2, hg2, hpast⟩ := h2
      have L2 : PastLike s1 s2 nexFol nexFol' := PastLike.of_past P1.fresh P1.th k2 hg2 hpast
      have P2 : RunPost s goal nexFol' s2 := P1.past L2
      refine (run_copy hh' hhh sup region nexFol'.th P2.fresh (GoalOK.bunt s2) hg2 P2.th
        (fun e he g hg => by cases hg)
        ⟨fun e he x hx => (by cases hx), fun x hx hx' => (by rw [lazRegs_bunt] at hx'; cases hx')⟩).mono
        fun r s3 C => ?_
      exact C.afterRun hf P2 rfl (fun x hx => by rw [lazRegs_bunt] at hx; cases hx)
  · refine Ret.bind (simpleNextS_keeps hf h0) fun nex s1 h1 => ?_
    obtain ⟨k1, hg1, ht1, he1, hr1⟩ := h1
    refine Ret.bind (pastIfL_keeps hs q region (hf.keepM k1.keepsM) hg1 ht1) fun nex' s2 L2 => ?_
    have hf2 : Fresh s2 := (hf.keepM k1.keepsM).keepM L2.keeps.keepsM
    refine Ret.bind (reS_ret s2) fun toke s2' h => ?_
    obtain ⟨rfl, k2', hre2', hbo2'⟩ := h
    refine Ret.bind (emitS_ret _ s2' (L2.th.keepF k2'.keepsM.keepsF).hop) fun epil s3 h => ?_
    obtain ⟨rfl, k3, hb3, hre3, hbo3⟩ := h
    have k23 : KeepsL s2 s3 := k2'.trans k3
    have hf2' : Fresh s2' := hf2.keepM k2'.keepsM
    refine Ret.bind (hq hhq sup _ region s3 (hf2.keepM k23.keepsM)
      (GoalPre.next (L2.need.keepL k23) (ThOK.fresh hf2' k3 hb3 (by omega)))) fun nexFol s4 P4 => ?_
    refine Ret.bind (lazyBound_keeps region P4.fresh P4.need P4.th) fun nexFol2 s5 L5 => ?_
    refine Ret.bind (emitS_ret _ s5 L5.th.hop) fun prol s6 h => ?_
    obtain ⟨rfl, k6, hb6, hre6, hbo6⟩ := h
    have hf5 : Fresh s5 := P4.fresh.keepM L5.keeps.keepsM
    have ht6 : ThOK s6 (jmp0 s5.g.bo) := ThOK.fresh hf5 k6 hb6 (by omega)
    have P6 : RunPost s goal ⟨nexFol2.laz, jmp0 s5.g.bo⟩ s6 := RunPost.hint hf k1 L2 he1 hr1 k23 P4 L5 k6 ht6
    have r34 : s3.g.re ≤ s4.g.re := P4.keeps.g.re
    have r45 : s4.g.re ≤ s5.g.re := L5.keeps.g.re
    have r01 : s.g.re ≤ s1.g.re := k1.g.re
    have r12 : s1.g.re ≤ s2.g.re := L2.keeps.g.re
    have hlt : s2.g.re < s6.g.re := by omega
    refine (run_copy hh' hhh sup region (jmp0 s5.g.bo) P6.fresh (GoalOK.reg hlt) P6.need ht6
      (fun e he g hg => by cases hg)
      ⟨fun e he x hx => (by cases hx), fun x hx hx' => ?_⟩).mono fun r s7 C => ?_
    · rw [lazRegs_reg] at hx'
      have a : x = s2.g.re := by simpa using hx'
      rcases P4.regOrigin x (L5.regs x hx) with lo | hm
      · omega
      · have := hg1.regsLt x (L2.regs x hm); omega
    · exact C.afterRun hf P6 rfl (fun x hx => by
        rw [lazRegs_reg] at hx
        have a : x = s2.g.re := by simpa using hx
        exact Or.inl (by omega))

/-- **`[%11 tag q]`**, the static hint, with (ENT): the prologue is made last. -/
theorem runKeepsE_n11s {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {R : RunFn} (hs : SndOK snd) {tag : Nat} {q : Nomm}
    {body : Noun} (hqE : RunKeepsE env R q) : StepKeepsE env snd R (Nomm.n11s tag q body) := by
  have hq := hqE.toR
  intro hh sup goal region s hf h0
  obtain ⟨-, hhq⟩ := hh
  simp only [stepS]
  split
  · exact hqE hhq sup goal region s hf h0
  · refine Ret.bind (simpleNextS_keeps hf h0) fun nex s1 h1 => ?_
    obtain ⟨k1, hg1, ht1, he1, hr1⟩ := h1
    refine Ret.bind (pastIfL_keeps hs q region (hf.keepM k1.keepsM) hg1 ht1) fun nex' s2 L2 => ?_
    have hf2 : Fresh s2 := (hf.keepM k1.keepsM).keepM L2.keeps.keepsM
    refine Ret.bind (emitS_ret _ s2 L2.th.hop) fun epil s3 h => ?_
    obtain ⟨rfl, k3, hb3, hre3, hbo3⟩ := h
    refine Ret.bind (hq hhq sup _ region s3 (hf2.keepM k3.keepsM)
      (GoalPre.next (L2.need.keepL k3) (ThOK.fresh hf2 k3 hb3 (by omega)))) fun nexFol s4 P4 => ?_
    refine Ret.bind (lazyBound_keeps region P4.fresh P4.need P4.th) fun nexFol2 s5 L5 => ?_
    refine Ret.bind (emitS_retH _ s5 L5.th.hop (P4.fresh.keepM L5.keeps.keepsM).term) fun prol s6 h => ?_
    obtain ⟨⟨rfl, k6, hb6, hre6, hbo6⟩, hd6⟩ := h
    have b05 : s.g.bo ≤ s5.g.bo := by
      have := k1.g.keep.bo; have := L2.keeps.g.keep.bo; have := k3.g.keep.bo; have := P4.keeps.g.keep.bo
      have := L5.keeps.g.keep.bo; omega
    exact Ret.pure ⟨RunPost.hint hf k1 L2 he1 hr1 k3 P4 L5 k6
      (ThOK.fresh (P4.fresh.keepM L5.keeps.keepsM) k6 hb6 (by omega)), EntG.new b05 hd6⟩

/-- **`[%11 [tag h] q]`**, the dynamic hint, with (ENT). -/
theorem runKeepsE_n11d {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {R : RunFn} (hs : SndOK snd) {tag : Nat} {h q : Nomm}
    {body : Noun} (hh' : RunKeepsR env R h) (hqE : RunKeepsE env R q) :
    StepKeepsE env snd R (Nomm.n11d tag h q body) := by
  have hq := hqE.toR
  intro hh sup goal region s hf h0
  obtain ⟨-, hhh, hhq⟩ := hh
  simp only [stepS]
  split
  · refine Ret.bind (hqE hhq sup goal region s hf h0) fun nexFol s1 P1E => ?_
    have P1 := P1E.1
    split
    · exact Ret.pure P1E
    · refine Ret.bind (pastL_keeps (Hinted.some hhh) region P1.fresh P1.need P1.th) fun nexFol' s2 h2 => ?_
      obtain ⟨k2, hg2, hpast⟩ := h2
      have L2 : PastLike s1 s2 nexFol nexFol' := PastLike.of_past P1.fresh P1.th k2 hg2 hpast
      have P2 : RunPost s goal nexFol' s2 := P1.past L2
      refine (run_copy hh' hhh sup region nexFol'.th P2.fresh (GoalOK.bunt s2) hg2 P2.th
        (fun e he g hg => by cases hg)
        ⟨fun e he x hx => (by cases hx), fun x hx hx' => (by rw [lazRegs_bunt] at hx'; cases hx')⟩).mono
        fun r s3 C => ?_
      exact ⟨C.afterRun hf P2 rfl (fun x hx => by rw [lazRegs_bunt] at hx; cases hx),
        (C.ent.mono P2.keeps.g.keep.bo).ent⟩
  · refine Ret.bind (simpleNextS_keeps hf h0) fun nex s1 h1 => ?_
    obtain ⟨k1, hg1, ht1, he1, hr1⟩ := h1
    refine Ret.bind (pastIfL_keeps hs q region (hf.keepM k1.keepsM) hg1 ht1) fun nex' s2 L2 => ?_
    have hf2 : Fresh s2 := (hf.keepM k1.keepsM).keepM L2.keeps.keepsM
    refine Ret.bind (reS_ret s2) fun toke s2' h => ?_
    obtain ⟨rfl, k2', hre2', hbo2'⟩ := h
    refine Ret.bind (emitS_ret _ s2' (L2.th.keepF k2'.keepsM.keepsF).hop) fun epil s3 h => ?_
    obtain ⟨rfl, k3, hb3, hre3, hbo3⟩ := h
    have k23 : KeepsL s2 s3 := k2'.trans k3
    have hf2' : Fresh s2' := hf2.keepM k2'.keepsM
    refine Ret.bind (hq hhq sup _ region s3 (hf2.keepM k23.keepsM)
      (GoalPre.next (L2.need.keepL k23) (ThOK.fresh hf2' k3 hb3 (by omega)))) fun nexFol s4 P4 => ?_
    refine Ret.bind (lazyBound_keeps region P4.fresh P4.need P4.th) fun nexFol2 s5 L5 => ?_
    refine Ret.bind (emitS_ret _ s5 L5.th.hop) fun prol s6 h => ?_
    obtain ⟨rfl, k6, hb6, hre6, hbo6⟩ := h
    have hf5 : Fresh s5 := P4.fresh.keepM L5.keeps.keepsM
    have ht6 : ThOK s6 (jmp0 s5.g.bo) := ThOK.fresh hf5 k6 hb6 (by omega)
    have P6 : RunPost s goal ⟨nexFol2.laz, jmp0 s5.g.bo⟩ s6 := RunPost.hint hf k1 L2 he1 hr1 k23 P4 L5 k6 ht6
    have r34 : s3.g.re ≤ s4.g.re := P4.keeps.g.re
    have r45 : s4.g.re ≤ s5.g.re := L5.keeps.g.re
    have r01 : s.g.re ≤ s1.g.re := k1.g.re
    have r12 : s1.g.re ≤ s2.g.re := L2.keeps.g.re
    have hlt : s2.g.re < s6.g.re := by omega
    refine (run_copy hh' hhh sup region (jmp0 s5.g.bo) P6.fresh (GoalOK.reg hlt) P6.need ht6
      (fun e he g hg => by cases hg)
      ⟨fun e he x hx => (by cases hx), fun x hx hx' => ?_⟩).mono fun r s7 C => ?_
    · rw [lazRegs_reg] at hx'
      have a : x = s2.g.re := by simpa using hx'
      rcases P4.regOrigin x (L5.regs x hx) with lo | hm
      · omega
      · have := hg1.regsLt x (L2.regs x hm); omega
    · exact ⟨C.afterRun hf P6 rfl (fun x hx => by
        rw [lazRegs_reg] at hx
        have a : x = s2.g.re := by simpa using hx
        exact Or.inl (by omega)), (C.ent.mono P6.keeps.g.keep.bo).ent⟩

end Formalization.SkaModel.Total
