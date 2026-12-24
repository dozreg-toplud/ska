import lemmas.Total.Tidy

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The clauses on a goal as ONE bundle that the arms keep (track TOT, 2026-12-17)

The leaf lemmas of `RetSoftLeaf` and `RetSoftMede` take clauses on the goal as hypotheses.  For the induction on
the nomm the clauses have to be KEPT: an arm that is given a state and a goal with the clauses hands back a
state and a need with the clauses.  This file states the bundle and proves it kept by `[%1 k]` (every goal) and
by `[%0 ax]` at the axes 0 and 1.

* `Fresh s`: `sofp.gen` names nothing at `bo-gen` or above (row `totSofpFresh`), and (run five) `soft.gen` has
  no entry there (row `totSoftFresh`, run T16).
* `GoalOK s laz`: (LOOK0) and the registers of the sure part, `EntsOK` of the entries ((LOOK0), registers,
  `LoopOK`, (SOFT-SANE), no `%lax` at a soft label, no two entries at one soft label), every entry below
  `bo-gen`, every entry with a tag (at its block, or at the block of its part), and (run four) `tidy`: the five
  clauses that `+copy` wants, `NeedT` of `Tidy.lean` ((TAG), (REGS), (NE), (NORM)).  Each clause is a row of the
  harness HT1 on the goal of every sub-run: 73,909 of 73,909 in each mode (report, section 5.3).

Not yet proved kept: `[%0 ax]` at an axis above 1 (the need after `+soft-from` and `+from`: it needs
(SOFT-SANE) of the new parts, whose prefix is `(peg ax pre)`, against the looks `(peg ax a)`).
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Lazy

/-- `sofp.gen` names nothing at `bo-gen` or above.  Run thirteen: and (TERM) of the state (`TermOK`), which the
case of a soft call reads where it makes the block of the call (no block hops to a label that is not made yet). -/
def Fresh (s : GenSf TM) : Prop :=
  ∀ l, s.g.bo ≤ l → HoonMap.get s.sofp l = none ∧ HoonMap.get s.soft l = none ∧ HoonMap.get s.g.tags l = none ∧
    TermOK s.g

theorem Fresh.term {s : GenSf TM} (h : Fresh s) : TermOK s.g := (h _ (Nat.le_refl _)).2.2.2

theorem Fresh.keepM {s s' : GenSf TM} (h : Fresh s) (k : KeepsM s s') : Fresh s' :=
  fun l hl => ⟨k.none (h l (Nat.le_trans k.g.keep.bo hl)).1,
    k.soft.2.1 l hl (h l (Nat.le_trans k.g.keep.bo hl)).2.1,
    k.g.keep.untag l (Or.inr hl) (h l (Nat.le_trans k.g.keep.bo hl)).2.2.1, k.g.keep.term h.term⟩

/-- An entry has a tag: at its block, or for a soft label at the block of its part.  Run six: the block of an
entry that is no soft label has no parameter, ends in a hop and is below `bo-gen` (`PlainOK`; row `totEntHop`). -/
def EntTag (s : GenSf TM) (e : LazyEnt LS) : Prop :=
  (HoonMap.get s.sofp e.o = none → PlainOK s.g e.o) ∧ ∀ p, HoonMap.get s.sofp e.o = some p → Tag s.g p.o

/-- **The clauses on the need of a goal.** -/
structure GoalOK (s : GenSf TM) (laz : Lazy LS) : Prop where
  look : Look0 laz.sure
  regs : NeedOK s.g.re laz.sure.ned
  ents : EntsOK s laz.ents
  old : ∀ e ∈ laz.ents, e.o < s.g.bo
  tag : ∀ e ∈ laz.ents, EntTag s e
  tidy : NeedT laz

theorem GoalOK.look0L {s : GenSf TM} {laz : Lazy LS} (h : GoalOK s laz) : Look0L laz :=
  ⟨h.look, fun e he => (h.ents.1 e he).look⟩

theorem GoalOK.regsL {s : GenSf TM} {laz : Lazy LS} (h : GoalOK s laz) : RegsL s.g.re laz :=
  ⟨h.regs, fun e he => (h.ents.1 e he).regs⟩

theorem GoalOK.sane {s : GenSf TM} {laz : Lazy LS} (h : GoalOK s laz) :
    ∀ e ∈ laz.ents, SoftSaneE s e ∧ e.o < s.g.bo :=
  fun e he => ⟨fun p hp => ⟨((h.ents.1 e he).soft p hp).1, by
    obtain ⟨_, _, _, hz⟩ := (h.ents.1 e he).loop.soft p hp
    exact hz⟩, h.old e he⟩

/-- A need with no entry. -/
theorem GoalOK.of_sure {s : GenSf TM} {sur : Sure LS} (h0 : Look0 sur) (hr : NeedOK s.g.re sur.ned)
    (hp : NoPNN sur.ned) : GoalOK s (ofSure sur) :=
  ⟨h0, hr, ⟨fun _ h => (by cases h), List.Pairwise.nil⟩, fun _ h => (by cases h), fun _ h => (by cases h),
    NeedT.of_sure hr.1 hp⟩

theorem GoalOK.bunt (s : GenSf TM) : GoalOK s (ofSure Sure.bunt) :=
  GoalOK.of_sure (fun h => HoonSet.mem_empty 0 h)
    ⟨by simp [Sure.bunt, flattenNeed], fun x hx => by simp [Sure.bunt, flattenNeed] at hx⟩ trivial

theorem GoalOK.reg {s : GenSf TM} {r : Nat} (hr : r < s.g.re) : GoalOK s (ofSure (lazyReg r)) :=
  GoalOK.of_sure (fun h => HoonSet.mem_empty 0 h)
    ⟨by simp [lazyReg, flattenNeed], fun x hx => by simp [lazyReg, flattenNeed] at hx; omega⟩ trivial

/-- The hypotheses of the leaf lemmas follow from the bundle. -/
theorem GoalOK.n0 {s : GenSf TM} {laz : Lazy LS} (h : GoalOK s laz) :
    Look0L laz ∧ ∀ e ∈ laz.ents, SoftSaneE s e ∧ e.o < s.g.bo := ⟨h.look0L, h.sane⟩

theorem GoalOK.n1 {s : GenSf TM} {laz : Lazy LS} (h : GoalOK s laz) (hf : Fresh s) :
    Look0 laz.sure ∧ NeedOK s.g.re laz.sure.ned ∧ HoonMap.get s.sofp s.g.bo = none ∧ EntsOK s laz.ents :=
  ⟨h.look, h.regs, (hf _ (Nat.le_refl _)).1, h.ents⟩

/-! ## The arms -/

/-- A step of `CM` lifted, with a fact about what it returns. -/
theorem Ret.liftLQ {α : Type} {m : CM TM α} {s : GenSf TM} {Q : α → Prop}
    (hm : Ret m s.g (fun a g' => KeepsR s.g g' ∧ Q a)) :
    Ret (Comp.liftS m) s (fun a s' => KeepsL s s' ∧ Q a) :=
  (Ret.liftS hm).mono fun _ _ h => ⟨⟨h.1.1, h.2.2, SoftHeads.of_eq (by rw [h.2.1])⟩, h.1.2⟩

/-- `+bomb` hands back the empty need. -/
theorem bombL_bunt (miss : Option Nat) (g : Gen TM) (hm : ∀ x, miss = some x → Blk g x) :
    Ret (bombL miss : CM TM (NextL LS)) g (fun r g' => KeepsR g g' ∧ r.laz = ofSure Sure.bunt) :=
  Ret.bind (emit_retR _ g (FinB.bom hm)) fun _ _ h => Ret.pure ⟨h.1, rfl⟩

/-- `+simple-next`: the need of the goal from the same state, or a new register below `re-gen`. -/
theorem simpleNextL_retG (goal : CGoalL LS) (g : Gen TM) (hgb : GoalB g goal) :
    Ret (simpleNextL goal : CM TM (NextL LS)) g (fun nex g' => KeepsR g g' ∧
      ((∃ laz th, goal = CGoalL.next laz th ∧ nex.laz = laz ∧ g' = g) ∨
        ∃ r, nex.laz = ofSure (lazyReg r) ∧ r < g'.re ∧ g.re ≤ r)) := by
  cases goal with
  | next laz th => exact Ret.pure ⟨KeepsR.refl g, Or.inl ⟨laz, th, rfl, rfl, rfl⟩⟩
  | done =>
    refine Ret.bind (re_retR g) fun r g1 h1 => ?_
    obtain ⟨rfl, rfl⟩ := h1
    refine Ret.bind (emit_retR _ _ (FinB.leaf rfl rfl)) fun o g2 h2 => ?_
    exact Ret.pure ⟨(OnlyRe.step g).keepsR.trans h2.1,
      Or.inr ⟨g.re, rfl, (by rw [h2.2.2.2]; exact Nat.lt_succ_self _), Nat.le_refl _⟩⟩
  | pick z o =>
    refine Ret.bind (re_retR g) fun r g1 h1 => ?_
    obtain ⟨rfl, rfl⟩ := h1
    refine Ret.bind (emit_retR _ _ (GoalB.brn hgb)) fun o' g2 h2 => ?_
    exact Ret.pure ⟨(OnlyRe.step g).keepsR.trans h2.1,
      Or.inr ⟨g.re, rfl, (by rw [h2.2.2.2]; exact Nat.lt_succ_self _), Nat.le_refl _⟩⟩

section Cases

variable (env : CallEnv)
  (call : (CGoalL LS → List Nat → CM TM (NextL LS)) → (CGoalL LS → List Nat → CM TM (NextL LS)) → Nomm → Nomm →
    Option (Bell × Option Noun) → Option Nomm → CGoalL LS → List Nat → CM TM (NextL LS))
  (hint : Option ((Nomm → NeedOrd → Bool) × Bool)) (sup : Option Nomm) (region : List Nat)

/-- `[%1 k]` toward a goal with no need hands back the empty need. -/
theorem runLCX_n1_bunt (k : Noun) (goal : CGoalL LS) (g : Gen TM) (hg : ∀ laz th, goal ≠ CGoalL.next laz th) :
    Ret (runLCX env call hint sup (Nomm.n1 k) goal region) g
      (fun r g' => KeepsR g g' ∧ r.laz = ofSure Sure.bunt) := by
  simp only [runLCX]
  cases goal with
  | done =>
    exact Ret.bind (re_retRR g) fun r g1 k1 => Ret.bind (emit_retR _ g1 (FinB.leaf rfl rfl)) fun o g2 h2 =>
      Ret.pure ⟨k1.trans h2.1, rfl⟩
  | pick z o =>
    show Ret (if k = A 0 then _ else if k = A 1 then _ else _) g _
    split
    · exact Ret.pure ⟨KeepsR.refl g, rfl⟩
    · split
      · exact Ret.pure ⟨KeepsR.refl g, rfl⟩
      · exact bombL_bunt _ g (fun _ e => by cases e)
  | next laz th => exact absurd rfl (hg laz th)

end Cases

/-- **`[%1 k]` keeps the clauses**: from a state with `Fresh`, toward every goal whose need has `GoalOK`, it
returns, the state has `Fresh`, and the need handed back has `GoalOK`. -/
theorem runLCS2_n1_keeps (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) (k : Noun)
    (goal : CGoalL LS) (region : List Nat) (s : GenSf TM) (hf : Fresh s)
    (h0 : ∀ laz th, goal = CGoalL.next laz th → GoalOK s laz) (hgb : GoalB s.g goal) :
    Ret (runLCS2 env snd sup (Nomm.n1 k) goal region) s
      (fun r s' => KeepsM s s' ∧ Fresh s' ∧ GoalOK s' r.laz) := by
  simp only [runLCS2]
  cases goal with
  | next laz th =>
    have h := h0 laz th rfl
    exact Ret.bind (medeLS_ret h.look h.regs (hf _ (Nat.le_refl _)).1 h.ents th k hgb.hop) fun o s' h' =>
      Ret.pure ⟨h'.1, hf.keepM h'.1, GoalOK.bunt s'⟩
  | done =>
    exact (Ret.liftLQ (runLCX_n1_bunt env _ _ sup region k CGoalL.done s.g (fun _ _ e => by cases e))).mono
      fun r s' h => ⟨h.1.keepsM, hf.keepM h.1.keepsM, by rw [h.2]; exact GoalOK.bunt s'⟩
  | pick z o =>
    exact (Ret.liftLQ (runLCX_n1_bunt env _ _ sup region k (CGoalL.pick z o) s.g
      (fun _ _ e => by cases e))).mono
      fun r s' h => ⟨h.1.keepsM, hf.keepM h.1.keepsM, by rw [h.2]; exact GoalOK.bunt s'⟩

/-- **`[%0 ax]` at the axes 0 and 1 keeps the clauses.** -/
theorem runLCS2_n0_keeps_low (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) (ax : Nat)
    (goal : CGoalL LS) (region : List Nat) (s : GenSf TM) (hax : ax ≤ 1) (hf : Fresh s)
    (h0 : ∀ laz th, goal = CGoalL.next laz th → GoalOK s laz) (hgb : GoalB s.g goal) :
    Ret (runLCS2 env snd sup (Nomm.n0 ax) goal region) s
      (fun r s' => KeepsM s s' ∧ Fresh s' ∧ GoalOK s' r.laz) := by
  simp only [runLCS2]
  split
  · exact (Ret.liftLQ (bombL_bunt _ s.g (by miss_blk goal hgb))).mono
      fun r s' h => ⟨h.1.keepsM, hf.keepM h.1.keepsM, by rw [h.2]; exact GoalOK.bunt s'⟩
  · refine Ret.bind (Ret.liftS (simpleNextL_retG goal s.g hgb)) fun nex s1 h => ?_
    obtain ⟨⟨k1, hc⟩, hsoft, hsofp⟩ := h
    have kl : KeepsL s s1 := ⟨k1, hsofp, SoftHeads.of_eq (by rw [hsoft])⟩
    split
    · refine Ret.pure ⟨kl.keepsM, hf.keepM kl.keepsM, ?_⟩
      rcases hc with ⟨laz, th, rfl, el, eg⟩ | ⟨r, el, hr, _⟩
      · have es : s1 = s := by
          cases s1; cases s; simp only [GenSf.mk.injEq]; exact ⟨eg, hsoft, hsofp⟩
        rw [el, es]; exact h0 laz th rfl
      · rw [el]; exact GoalOK.reg hr
    · exfalso; omega

end Formalization.SkaModel.Total
