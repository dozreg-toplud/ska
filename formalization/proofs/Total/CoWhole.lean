import proofs.Total.ColCover
import proofs.Total.WholeOrd
import proofs.Model.Ska.CoerceLazy

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # `+whole-need` and `+whole-pre` return

`+whole-need` (Hoon `++  whole-need`; `wholeNeed`, `proofs/Model/Ska/CoerceLazy.lean`) conses a noun that the
function has in parts alone: a new register and one `%con` for each cell, inner cells first.  Its crash sites
are `%whole-need-none` (a part with nothing), `%lax-in-a-shape`, and `%whole-need-top` (a half of a cell with no
register for its noun).  `+whole-pre` (`wholePre`) calls it where the target of a block wants whole a noun that
the need has as a plain cell with no whole register above.

What closes the crash sites is a fact of shapes (`proofs/Total/WholeOrd.lean`):

* `wholeNeed_ret`: on a need whose shape is `FullO` (every part has a register: no `%none`, no `%lax` through
  plain cells) `+whole-need` returns.  `%whole-need-top` needs nothing more: what `+whole-need` hands back for a
  half is a `%this` or a `%both`.
* `wholePre_ret`: on a need with no `%lax` under a target `tgt` with `LeH tgt ned` (a target that wants the
  noun whole stands against a `%this`, a `%both`, or a cell that is `FullO`) `+whole-pre` returns, and the need
  it hands back is ABOVE the target in master's order `LeO`: the hypothesis of `sure-loop` (`LoopPre.hle` of
  `ColCoerce.lean`), under which its `?>  ?=(^ up)` is not met.

Both hand back, with the need: only `re-gen` moved (`OnlyRe`); the need has no `%lax`; its registers are those
of the need given and new ones; no register of the need given is lost; its shape is the shape given with a
`%both` at some cells (`BothUp`), from which everything is met that was met before (`BothUp.leH`).

`UpO` is the shape with a `%both` for every cell that can be consed: `LeH t s` is `LeO t (UpO s)`
(`leH_iff_up`), so that master's laws of the order under a shape carry over (`ColLook.lean`).

An attempt to make `%whole-need-none` fire by a value: the need `[this 1] none` against the target `this 9`
(`wholePre (pair (this 1) none) (this 9) []`) is `none` in the model, as in the Hoon.  It is excluded by `LeH`:
the shape `pair this none` is not `FullO`.  Such a shape does not come out of `+held-out`, which fills every
part of a noun that it leaves in parts (`+full-ord`), and a shape that did not go through the `%both` case of
`+held-out` has a `%this` or a `%both` wherever a block wants the noun whole (master's `LeO`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)

/-! ## 1. Shapes -/

/-- Master's order is inside the order with conses. -/
theorem leH_of_leO : ∀ (t s : NeedOrd), LeO t s → LeH t s
  | NeedOrd.none, s, _ => leH_none s
  | t, NeedOrd.this, _ => leH_this t
  | t, NeedOrd.both h u, _ => leH_both t h u
  | NeedOrd.pair tp tq, NeedOrd.pair sp sq, h => by
    simp only [LeO] at h
    exact ⟨leH_of_leO tp sp h.1, leH_of_leO tq sq h.2⟩
  | NeedOrd.lax tp tq, NeedOrd.pair sp sq, h => by
    simp only [LeO] at h
    exact ⟨leH_of_leO tp sp h.1, leH_of_leO tq sq h.2⟩
  | NeedOrd.lax tp tq, NeedOrd.lax sp sq, h => by
    simp only [LeO] at h
    exact ⟨leH_of_leO tp sp h.1, leH_of_leO tq sq h.2⟩
  | NeedOrd.this, NeedOrd.pair _ _, h => by simp [LeO] at h
  | NeedOrd.both _ _, NeedOrd.pair _ _, h => by simp [LeO] at h
  | NeedOrd.this, NeedOrd.none, h => by simp [LeO] at h
  | NeedOrd.both _ _, NeedOrd.none, h => by simp [LeO] at h
  | NeedOrd.pair _ _, NeedOrd.none, h => by simp [LeO] at h
  | NeedOrd.lax _ _, NeedOrd.none, h => by simp [LeO] at h
  | NeedOrd.this, NeedOrd.lax _ _, h => by simp [LeO] at h
  | NeedOrd.both _ _, NeedOrd.lax _ _, h => by simp [LeO] at h
  | NeedOrd.pair _ _, NeedOrd.lax _ _, h => by simp [LeO] at h

theorem needTop_ord {n : Need} {r : Nat} (h : needTop n = some r) :
    needToOrd n = NeedOrd.this ∨ ∃ a b, needToOrd n = NeedOrd.both a b := by
  cases n <;> simp [needTop, needToOrd] at h ⊢

/-- A need with a register for its noun is above every target. -/
theorem leO_of_top {n : Need} {r : Nat} (h : needTop n = some r) (t : NeedOrd) : LeO t (needToOrd n) := by
  rcases needTop_ord h with e | ⟨a, b, e⟩ <;> rw [e] <;> simp

/-- **The shape after conses**: some cells of the shape have a register for their noun now (`%both`). -/
inductive BothUp : NeedOrd → NeedOrd → Prop
  | refl (s : NeedOrd) : BothUp s s
  | pair {p q p' q' : NeedOrd} : BothUp p p' → BothUp q q' → BothUp (NeedOrd.pair p q) (NeedOrd.pair p' q')
  | both (p q a b : NeedOrd) : BothUp (NeedOrd.pair p q) (NeedOrd.both a b)

theorem BothUp.full {s s' : NeedOrd} (h : BothUp s s') : FullO s = true → FullO s' = true := by
  induction h with
  | refl s => exact id
  | both p q a b => exact fun _ => rfl
  | pair _ _ ihp ihq => exact fun hf => fullO_pair.2 ⟨ihp (fullO_pair.1 hf).1, ihq (fullO_pair.1 hf).2⟩

/-- What is met from a shape is met from the shape after conses. -/
theorem BothUp.leH {s s' : NeedOrd} (h : BothUp s s') : ∀ t : NeedOrd, LeH t s → LeH t s' := by
  induction h with
  | refl s => exact fun _ => id
  | both p q a b => exact fun t _ => leH_both t a b
  | @pair p q p' q' hp hq ihp ihq =>
    intro t ht
    cases t with
    | none => exact leH_none _
    | this => exact (BothUp.pair hp hq).full ht
    | both _ _ => exact (BothUp.pair hp hq).full ht
    | pair tp tq => exact ⟨ihp tp ht.1, ihq tq ht.2⟩
    | lax tp tq => exact ⟨ihp tp ht.1, ihq tq ht.2⟩

/-- **The shape with a `%both` for every cell that can be consed**: what is met from the shape with conses is
what is under this shape in master's order (`leH_iff_up`). -/
def UpO : NeedOrd → NeedOrd
  | NeedOrd.pair p q => if (FullO p && FullO q) = true then NeedOrd.both p q else NeedOrd.pair (UpO p) (UpO q)
  | NeedOrd.lax p q => NeedOrd.lax (UpO p) (UpO q)
  | NeedOrd.none => NeedOrd.none
  | NeedOrd.this => NeedOrd.this
  | NeedOrd.both h t => NeedOrd.both h t

theorem upO_pair_full {p q : NeedOrd} (h : (FullO p && FullO q) = true) :
    UpO (NeedOrd.pair p q) = NeedOrd.both p q := by
  rw [UpO, ite_eq_left h]

theorem upO_pair_not {p q : NeedOrd} (h : ¬ (FullO p && FullO q) = true) :
    UpO (NeedOrd.pair p q) = NeedOrd.pair (UpO p) (UpO q) := by
  rw [UpO, ite_eq_right h]

/-- **The order with conses is master's order under the shape with a `%both` for every cell that can be
consed.** -/
theorem leH_iff_up : ∀ (s t : NeedOrd), LeH t s ↔ LeO t (UpO s)
  | NeedOrd.none, t => by cases t <;> simp [LeH, LeO, UpO]
  | NeedOrd.this, t => by simp [UpO]
  | NeedOrd.both h u, t => by simp [UpO]
  | NeedOrd.lax sp sq, t => by
    cases t with
    | lax tp tq =>
      simp only [UpO, LeH, LeO]
      rw [leH_iff_up sp tp, leH_iff_up sq tq]
    | none => simp [UpO]
    | this => simp [LeH, LeO, UpO]
    | both _ _ => simp [LeH, LeO, UpO]
    | pair _ _ => simp [LeH, LeO, UpO]
  | NeedOrd.pair sp sq, t => by
    by_cases hf : (FullO sp && FullO sq) = true
    · rw [upO_pair_full hf]
      simp only [leO_both, iff_true]
      exact leH_of_full _ _ hf
    · rw [upO_pair_not hf]
      cases t with
      | none => simp
      | this =>
        simp only [LeH, LeO, iff_false]
        exact hf
      | both _ _ =>
        simp only [LeH, LeO, iff_false]
        exact hf
      | pair tp tq =>
        simp only [LeH, LeO]
        rw [leH_iff_up sp tp, leH_iff_up sq tq]
      | lax tp tq =>
        simp only [LeH, LeO]
        rw [leH_iff_up sp tp, leH_iff_up sq tq]

/-! ## 2. `+whole-need` -/

/-- **What `+whole-need` hands back**: only `re-gen` moved; the need has a register for its noun and no `%lax`;
its registers are those of the need given and new ones, and none of the need given is lost. -/
structure WholeOut (g g' : Gen TM) (ned bot : Need) : Prop where
  only : OnlyRe g g'
  top : ∃ r, needTop bot = some r
  nolax : noLax bot = true
  regs : ∀ r ∈ flattenNeed bot, r ∈ flattenNeed ned ∨ (g.re ≤ r ∧ r < g'.re)
  old : ∀ r ∈ flattenNeed ned, r ∈ flattenNeed bot
  up : BothUp (needToOrd ned) (needToOrd bot)
  cel : (∃ p q, ned = Need.pair p q) → ∃ w h t, bot = Need.both w h t

/-- **`+whole-need` returns** on a need with no `%lax` whose shape can be consed (`FullO`). -/
theorem wholeNeed_ret : ∀ (ned : Need) (g : Gen TM), noLax ned = true → FullO (needToOrd ned) = true →
    Ret (wholeNeed ned : CM TM (Need × List Pole)) g (fun x g' => WholeOut g g' ned x.1)
  | Need.none, g, _, h => by simp [needToOrd, FullO] at h
  | Need.lax _ _ _ _, g, _, h => by simp [needToOrd, FullO] at h
  | Need.this r, g, _, _ => by
    rw [wholeNeed]
    exact Ret.pure ⟨OnlyRe.refl g, ⟨r, rfl⟩, rfl, fun x hx => Or.inl hx, fun x hx => hx, BothUp.refl _,
      fun ⟨_, _, e⟩ => by cases e⟩
  | Need.both r hh t, g, hn, _ => by
    rw [wholeNeed]
    exact Ret.pure ⟨OnlyRe.refl g, ⟨r, rfl⟩, hn, fun x hx => Or.inl hx, fun x hx => hx, BothUp.refl _,
      fun ⟨_, _, e⟩ => by cases e⟩
  | Need.pair p q, g, hn, h => by
    have hpq := fullO_pair.1 (by simpa [needToOrd] using h)
    have hnl : noLax p = true ∧ noLax q = true := by simpa [noLax] using hn
    rw [wholeNeed]
    refine Ret.bind (wholeNeed_ret p g hnl.1 hpq.1) fun x g1 o1 => ?_
    obtain ⟨h1, a⟩ := x
    refine Ret.bind (wholeNeed_ret q g1 hnl.2 hpq.2) fun y g2 o2 => ?_
    obtain ⟨t1, b⟩ := y
    refine Ret.bind (re_retR g2) fun w g3 hw => ?_
    obtain ⟨rfl, rfl⟩ := hw
    obtain ⟨rh, th⟩ := o1.top
    obtain ⟨rt, tt⟩ := o2.top
    have th' : needTop h1 = some rh := th
    have tt' : needTop t1 = some rt := tt
    simp only [th', tt']
    have l1 := o1.only.le
    have l2 := o2.only.le
    refine Ret.pure ⟨(o1.only.trans o2.only).trans (OnlyRe.step g2), ⟨g2.re, rfl⟩, ?_, ?_, ?_,
      BothUp.both _ _ _ _, fun _ => ⟨g2.re, h1, t1, rfl⟩⟩
    · show noLax (Need.both g2.re h1 t1) = true
      simp only [noLax, Bool.and_eq_true]
      exact ⟨o1.nolax, o2.nolax⟩
    · intro r hr
      have hr' : r ∈ g2.re :: (flattenNeed h1 ++ flattenNeed t1) := hr
      rcases List.mem_cons.1 hr' with rfl | hr2
      · exact Or.inr ⟨Nat.le_trans l1 l2, Nat.lt_succ_self _⟩
      · rcases List.mem_append.1 hr2 with c | c
        · rcases o1.regs r c with c1 | c1
          · exact Or.inl (List.mem_append_left _ c1)
          · exact Or.inr ⟨c1.1, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le c1.2 l2)⟩
        · rcases o2.regs r c with c1 | c1
          · exact Or.inl (List.mem_append_right _ c1)
          · exact Or.inr ⟨Nat.le_trans l1 c1.1, Nat.lt_succ_of_lt c1.2⟩
    · intro r hr
      have hr' : r ∈ flattenNeed p ++ flattenNeed q := hr
      show r ∈ g2.re :: (flattenNeed h1 ++ flattenNeed t1)
      rcases List.mem_append.1 hr' with c | c
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ (o1.old r c))
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ (o2.old r c))

/-! ## 3. `+whole-pre` -/

/-- **What `+whole-pre` hands back** for the need `ned` under the target `tgt`: only `re-gen` moved; the need has
no `%lax` and is above the target in master's order; its registers are those of `ned` and new ones, and none of
`ned` is lost. -/
structure PreOut (g g' : Gen TM) (ned tgt bot : Need) : Prop where
  only : OnlyRe g g'
  nolax : noLax bot = true
  le : LeO (needToOrd tgt) (needToOrd bot)
  regs : ∀ r ∈ flattenNeed bot, r ∈ flattenNeed ned ∨ (g.re ≤ r ∧ r < g'.re)
  old : ∀ r ∈ flattenNeed ned, r ∈ flattenNeed bot
  up : BothUp (needToOrd ned) (needToOrd bot)

theorem PreOut.same (g : Gen TM) {ned tgt : Need} (hn : noLax ned = true)
    (hl : LeO (needToOrd tgt) (needToOrd ned)) : PreOut g g ned tgt ned :=
  ⟨OnlyRe.refl g, hn, hl, fun r hr => Or.inl hr, fun r hr => hr, BothUp.refl _⟩

/-- The two halves of a cell, one after the other. -/
theorem PreOut.pair {g g1 g2 : Gen TM} {p q tp tq h t : Need} (o1 : PreOut g g1 p tp h) (o2 : PreOut g1 g2 q tq t) :
    OnlyRe g g2 ∧ noLax (Need.pair h t) = true ∧
      (∀ r ∈ flattenNeed (Need.pair h t), r ∈ flattenNeed (Need.pair p q) ∨ (g.re ≤ r ∧ r < g2.re)) ∧
      ∀ r ∈ flattenNeed (Need.pair p q), r ∈ flattenNeed (Need.pair h t) := by
  have l1 := o1.only.le
  have l2 := o2.only.le
  refine ⟨o1.only.trans o2.only, ?_, ?_, ?_⟩
  · simp only [noLax, Bool.and_eq_true]
    exact ⟨o1.nolax, o2.nolax⟩
  · intro r hr
    have hr' : r ∈ flattenNeed h ++ flattenNeed t := hr
    show r ∈ flattenNeed p ++ flattenNeed q ∨ _
    rcases List.mem_append.1 hr' with c | c
    · rcases o1.regs r c with c1 | c1
      · exact Or.inl (List.mem_append_left _ c1)
      · exact Or.inr ⟨c1.1, Nat.lt_of_lt_of_le c1.2 l2⟩
    · rcases o2.regs r c with c1 | c1
      · exact Or.inl (List.mem_append_right _ c1)
      · exact Or.inr ⟨Nat.le_trans l1 c1.1, c1.2⟩
  · intro r hr
    have hr' : r ∈ flattenNeed p ++ flattenNeed q := hr
    show r ∈ flattenNeed h ++ flattenNeed t
    rcases List.mem_append.1 hr' with c | c
    · exact List.mem_append_left _ (o1.old r c)
    · exact List.mem_append_right _ (o2.old r c)

/-- **`+whole-pre` returns** on a need with no `%lax` under a target that is met from it with conses (`LeH`),
and hands back a need that is above the target in master's order (`LeO`). -/
theorem wholePre_ret : ∀ (ned tgt : Need) (kon : List Pole) (g : Gen TM), noLax ned = true →
    LeH (needToOrd tgt) (needToOrd ned) →
    Ret (wholePre ned tgt kon : CM TM (Need × List Pole)) g (fun x g' => PreOut g g' ned tgt x.1)
  | Need.none, tgt, kon, g, hn, hl => by
    have ht : needToOrd tgt = NeedOrd.none := leH_of_none hl
    simp only [wholePre]
    exact Ret.pure (PreOut.same g hn (by rw [ht]; simp))
  | Need.this r, tgt, kon, g, hn, _ => by
    simp only [wholePre]
    exact Ret.pure (PreOut.same g hn (by simp [needToOrd]))
  | Need.both r hh t, tgt, kon, g, hn, _ => by
    simp only [wholePre]
    exact Ret.pure (PreOut.same g hn (by simp [needToOrd]))
  | Need.lax _ _ _ _, tgt, kon, g, hn, _ => by simp [noLax] at hn
  | Need.pair p q, tgt, kon, g, hn, hl => by
    have hnl : noLax p = true ∧ noLax q = true := by simpa [noLax] using hn
    cases tgt with
    | none =>
      simp only [wholePre]
      exact Ret.pure (PreOut.same g hn (by simp [needToOrd]))
    | this d =>
      have hf : FullO (needToOrd (Need.pair p q)) = true := by
        simpa [needToOrd, LeH] using hl
      simp only [wholePre]
      refine Ret.bind (wholeNeed_ret (Need.pair p q) g hn hf) fun x g1 o1 => ?_
      obtain ⟨bot, ops⟩ := x
      obtain ⟨rt, ht⟩ := o1.top
      exact Ret.pure ⟨o1.only, o1.nolax, leO_of_top ht _, o1.regs, o1.old, o1.up⟩
    | both d th tt =>
      have hf : FullO (needToOrd (Need.pair p q)) = true := by
        simpa [needToOrd, LeH] using hl
      simp only [wholePre]
      refine Ret.bind (wholeNeed_ret (Need.pair p q) g hn hf) fun x g1 o1 => ?_
      obtain ⟨bot, ops⟩ := x
      obtain ⟨rt, ht⟩ := o1.top
      exact Ret.pure ⟨o1.only, o1.nolax, leO_of_top ht _, o1.regs, o1.old, o1.up⟩
    | lax gg d th tt =>
      have hl' : LeH (needToOrd th) (needToOrd p) ∧ LeH (needToOrd tt) (needToOrd q) := by
        simpa [needToOrd, LeH] using hl
      simp only [wholePre]
      refine Ret.bind (wholePre_ret p th kon g hnl.1 hl'.1) fun x g1 o1 => ?_
      obtain ⟨h1, kon1⟩ := x
      refine Ret.bind (wholePre_ret q tt kon1 g1 hnl.2 hl'.2) fun y g2 o2 => ?_
      obtain ⟨t1, kon2⟩ := y
      obtain ⟨c1, c2, c3, c4⟩ := PreOut.pair o1 o2
      exact Ret.pure ⟨c1, c2, by simp only [needToOrd, LeO]; exact ⟨o1.le, o2.le⟩, c3, c4,
        BothUp.pair o1.up o2.up⟩
    | pair tp tq =>
      have hl' : LeH (needToOrd tp) (needToOrd p) ∧ LeH (needToOrd tq) (needToOrd q) := by
        simpa [needToOrd, LeH] using hl
      simp only [wholePre]
      refine Ret.bind (wholePre_ret p tp kon g hnl.1 hl'.1) fun x g1 o1 => ?_
      obtain ⟨h1, kon1⟩ := x
      refine Ret.bind (wholePre_ret q tq kon1 g1 hnl.2 hl'.2) fun y g2 o2 => ?_
      obtain ⟨t1, kon2⟩ := y
      obtain ⟨c1, c2, c3, c4⟩ := PreOut.pair o1 o2
      exact Ret.pure ⟨c1, c2, by simp only [needToOrd, LeO]; exact ⟨o1.le, o2.le⟩, c3, c4,
        BothUp.pair o1.up o2.up⟩

end Formalization.SkaModel.Total
