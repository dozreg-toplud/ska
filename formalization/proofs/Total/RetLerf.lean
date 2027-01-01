import proofs.Total.RetMeet

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # Totality of `+run`: `+lerf` returns

`LerfOK q r` (`RetFork.lean`) is the statement on `+lerf` for the case `%6` toward a goal `%next` whose need has entries.
This file proves it under (N10-AXIS) of the two branches.

* `Axis10 nm`: the static hypothesis (N10-AXIS): every `%10` inside the formula has an axis that is not 0 (the
  author's type comment at `+$  nomm`, Hoon 707, enforced at Hoon 2931).  `+lay-of` crashes (`+cap` on the axis 0
  in `+lay-edit`) only there: `layOf_some`.
* `allocRegsLax_ret`: `+need-ord-alloc-regs` returns on a shape with `AllocO` (`%lax` allowed, no `%both`).
* `wantEnts_some`: `+lazy-want` is defined under (LOOK0); the want is in normal form and the looked shape of
  every entry is inside it (`LeO`).
* `lazySoftOk_ret`: `+lazy-soft-ok` returns under `GateOK` of the entries and changes nothing; where it says yes
  the looked shape of every soft entry is `+movable` from the shape allocated.
* `lerfGateS_ret`, `walkEntsLerf_sharp`: the gate and the walk of `+lerf` (counterparts of `kernGateS_ret` and
  `walkEntsKern_sharp`).
* `lerfOK : (∃ a, lay q Lay.p = some a) → (∃ b, lay r Lay.p = some b) → LerfOK lay q r`.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Lazy

variable {lay : Nomm → Lay → Option Lay}

/-! ## (N10-AXIS) and `+lay-of` -/

/-- (N10-AXIS), the static hypothesis: every `%10` inside the formula has an axis that is not 0. -/
def Axis10 : Nomm → Prop
  | Nomm.cons p q => Axis10 p ∧ Axis10 q
  | Nomm.n0 _ => True
  | Nomm.n1 _ => True
  | Nomm.n2 p q _ => Axis10 p ∧ Axis10 q
  | Nomm.n3 p => Axis10 p
  | Nomm.n4 p => Axis10 p
  | Nomm.n5 p q => Axis10 p ∧ Axis10 q
  | Nomm.n6 p q r => Axis10 p ∧ Axis10 q ∧ Axis10 r
  | Nomm.n7 p q => Axis10 p ∧ Axis10 q
  | Nomm.n10 a v q => a ≠ 0 ∧ Axis10 v ∧ Axis10 q
  | Nomm.n11s _ q _ => Axis10 q
  | Nomm.n11d _ h q _ => Axis10 h ∧ Axis10 q
  | Nomm.n12 p q => Axis10 p ∧ Axis10 q
  | Nomm.mean p _ q _ _ => Axis10 p ∧ Axis10 q

/-- `+lay-edit` returns at an axis that is not 0. -/
theorem layEdit_some : ∀ (axe : Nat), axe ≠ 0 → ∀ (rec don : Lay), ∃ l, layEdit rec axe don = some l := by
  intro axe
  induction axe using Nat.strongRecOn with
  | ind axe ih =>
    intro h0 rec don
    rw [layEdit]
    by_cases h1 : axe = 1
    · exact ⟨don, by rw [ite_eq_left h1]⟩
    rw [ite_eq_right h1]
    by_cases hx : rec = Lay.x
    · exact ⟨Lay.x, by rw [ite_eq_left hx]⟩
    rw [ite_eq_right hx, dite_eq_right h0]
    have h2 : 2 ≤ axe := by omega
    have hm := mas_pos axe h2
    have hml := mas_lt axe h2
    by_cases hc : cap axe = 2
    · rw [ite_eq_left hc]
      obtain ⟨l, hl⟩ := ih (mas axe) hml (by omega) (layHed rec) don
      exact ⟨Lay.cell l (layTel rec), by rw [hl]; rfl⟩
    · rw [ite_eq_right hc]
      obtain ⟨l, hl⟩ := ih (mas axe) hml (by omega) (layTel rec) don
      exact ⟨Lay.cell (layHed rec) l, by rw [hl]; rfl⟩

/-- **`+lay-of` returns** on a formula with (N10-AXIS). -/
theorem layOf_some : ∀ (nm : Nomm) (sub : Lay), Axis10 nm → ∃ l, layOf nm sub = some l
  | Nomm.cons a b, sub, h => by
    obtain ⟨x, hx⟩ := layOf_some a sub h.1
    obtain ⟨y, hy⟩ := layOf_some b sub h.2
    exact ⟨Lay.cell x y, by simp only [layOf, hx, hy, Option.bind_some, Option.map_some]⟩
  | Nomm.n0 _, _, _ => ⟨_, rfl⟩
  | Nomm.n1 _, _, _ => ⟨_, rfl⟩
  | Nomm.n2 _ _ _, _, _ => ⟨_, rfl⟩
  | Nomm.n3 _, _, _ => ⟨_, rfl⟩
  | Nomm.n4 _, _, _ => ⟨_, rfl⟩
  | Nomm.n5 _ _, _, _ => ⟨_, rfl⟩
  | Nomm.n12 _ _, _, _ => ⟨_, rfl⟩
  | Nomm.n6 _ q r, sub, h => by
    obtain ⟨x, hx⟩ := layOf_some q sub h.2.1
    obtain ⟨y, hy⟩ := layOf_some r sub h.2.2
    exact ⟨layJoin x y, by simp only [layOf, hx, hy, Option.bind_some, Option.map_some]⟩
  | Nomm.n7 p q, sub, h => by
    obtain ⟨x, hx⟩ := layOf_some p sub h.1
    obtain ⟨y, hy⟩ := layOf_some q x h.2
    exact ⟨y, by simp only [layOf, hx, Option.bind_some, hy]⟩
  | Nomm.n10 a v q, sub, h => by
    obtain ⟨x, hx⟩ := layOf_some q sub h.2.2
    obtain ⟨y, hy⟩ := layOf_some v sub h.2.1
    obtain ⟨z, hz⟩ := layEdit_some a h.1 x y
    exact ⟨z, by simp only [layOf, hx, hy, Option.bind_some, hz]⟩
  | Nomm.n11s _ q _, sub, h => by
    obtain ⟨x, hx⟩ := layOf_some q sub h
    exact ⟨x, by simp only [layOf, hx]⟩
  | Nomm.n11d _ _ q _, sub, h => by
    obtain ⟨x, hx⟩ := layOf_some q sub h.2
    exact ⟨x, by simp only [layOf, hx]⟩
  | Nomm.mean _ _ q _ _, sub, h => by
    obtain ⟨x, hx⟩ := layOf_some q sub h.2
    exact ⟨x, by simp only [layOf, hx]⟩

/-! ## `+need-ord-alloc-regs` with `%lax` -/

/-- **`+need-ord-alloc-regs` returns** on a shape with `AllocO` (what `+lax-ord` gives: `laxOrd_alloc`). -/
theorem allocRegsLax_ret : ∀ (ord : NeedOrd) (g : Gen TM), AllocO ord →
    Ret (needOrdAllocRegs ord : CM TM Need) g (fun ned g' => OnlyRe g g' ∧ (flattenNeed ned).Nodup ∧
      (∀ x ∈ flattenNeed ned, g.re ≤ x ∧ x < g'.re) ∧ NoPNN ned ∧ needToOrd ned = ord) := by
  intro ord
  induction ord with
  | none =>
    intro g _
    exact Ret.pure ⟨OnlyRe.refl g, List.nodup_nil, fun x hx => (by cases hx), trivial, rfl⟩
  | this =>
    intro g _
    refine Ret.bind (re_retR g) fun r g1 h => ?_
    obtain ⟨rfl, rfl⟩ := h
    exact Ret.pure ⟨OnlyRe.step g, by simp [flattenNeed], fun x hx => (by
      have : x = g.re := by simpa [flattenNeed] using hx
      subst this; exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩), trivial, rfl⟩
  | pair p q ihp ihq =>
    intro g hsh
    obtain ⟨hnn, hp, hq⟩ := hsh
    simp only [needOrdAllocRegs]
    refine Ret.bind (ihp g hp) fun h g1 h1 => ?_
    obtain ⟨o1, n1, r1, p1, e1⟩ := h1
    refine Ret.bind (ihq g1 hq) fun t g2 h2 => ?_
    obtain ⟨o2, n2, r2, p2, e2⟩ := h2
    have hne : ¬(h = Need.none ∧ t = Need.none) :=
      fun hh => hnn ⟨by rw [← e1, hh.1]; rfl, by rw [← e2, hh.2]; rfl⟩
    rw [ite_eq_right hne]
    have le1 := o1.le
    have le2 := o2.le
    refine Ret.pure ⟨o1.trans o2, ?_, ?_, ⟨hne, p1, p2⟩, by simp [needToOrd, e1, e2]⟩
    · simp only [flattenNeed]
      refine List.nodup_append.2 ⟨n1, n2, fun a ha b hb => ?_⟩
      have := (r1 a ha).2; have := (r2 b hb).1; omega
    · intro x hx
      simp only [flattenNeed, List.mem_append] at hx
      rcases hx with hx | hx
      · have := r1 x hx; omega
      · have := r2 x hx; omega
  | both p q _ _ => intro g hsh; exact hsh.elim
  | lax p q ihp ihq =>
    intro g hsh
    obtain ⟨hp, hq⟩ := hsh
    simp only [needOrdAllocRegs]
    refine Ret.bind (re_retR g) fun gf g0 h => ?_
    obtain ⟨rfl, rfl⟩ := h
    refine Ret.bind (re_retR _) fun r g0' h => ?_
    obtain ⟨rfl, rfl⟩ := h
    refine Ret.bind (ihp _ hp) fun h g1 h1 => ?_
    obtain ⟨o1, n1, r1, p1, e1⟩ := h1
    refine Ret.bind (ihq g1 hq) fun t g2 h2 => ?_
    obtain ⟨o2, n2, r2, p2, e2⟩ := h2
    have le1 := o1.le
    have le2 := o2.le
    have le1' : g.re + 1 + 1 ≤ g1.re := le1
    have r1' : ∀ x ∈ flattenNeed h, g.re + 1 + 1 ≤ x ∧ x < g1.re := r1
    refine Ret.pure ⟨(((OnlyRe.step g).trans (OnlyRe.step _)).trans o1).trans o2, ?_, ?_, ⟨p1, p2⟩,
      by simp [needToOrd, e1, e2]⟩
    · show (g.re :: (g.re + 1) :: (flattenNeed h ++ flattenNeed t)).Nodup
      refine List.nodup_cons.2 ⟨fun hm => ?_, List.nodup_cons.2 ⟨fun hm => ?_,
        List.nodup_append.2 ⟨n1, n2, fun a ha b hb => ?_⟩⟩⟩
      · rcases List.mem_cons.1 hm with hx | hm
        · omega
        · rcases List.mem_append.1 hm with hx | hx
          · have := r1' _ hx; omega
          · have := r2 _ hx; omega
      · rcases List.mem_append.1 hm with hx | hx
        · have := r1' _ hx; omega
        · have := r2 _ hx; omega
      · have := (r1' a ha).2; have := (r2 b hb).1; omega
    · intro x hx
      have hx' : x ∈ g.re :: (g.re + 1) :: (flattenNeed h ++ flattenNeed t) := hx
      simp only [List.mem_cons, List.mem_append] at hx'
      rcases hx' with hx' | hx' | hx' | hx'
      · omega
      · omega
      · have := r1' x hx'; omega
      · have := r2 x hx'; omega

/-! ## `+lazy-want` -/

theorem normO_of_noPNN : ∀ {n : Need}, NoPNN n → NormO (needToOrd n)
  | Need.none, _ => trivial
  | Need.this _, _ => trivial
  | Need.pair _ _, h =>
    ⟨fun hh => h.1 ⟨needToOrd_eq_none.1 hh.1, needToOrd_eq_none.1 hh.2⟩, normO_of_noPNN h.2.1, normO_of_noPNN h.2.2⟩
  | Need.both _ _ _, h => ⟨normO_of_noPNN h.1, normO_of_noPNN h.2⟩
  | Need.lax _ _ _ _, h => ⟨normO_of_noPNN h.1, normO_of_noPNN h.2⟩

/-- **`+lazy-want` over the entries is defined** under (LOOK0); its product is in normal form, the start is
inside it, and so is the looked shape of every entry. -/
theorem wantEnts_some : ∀ (es : List (LazyEnt LS)) (acc : NeedOrd), NormO acc →
    (∀ e ∈ es, Look0 e.sure ∧ NoPNN e.sure.ned) →
    ∃ w, wantEnts es acc = some w ∧ NormO w ∧ LeO acc w ∧
      ∀ e ∈ es, ∃ we, lookOrd (needToOrd e.sure.ned) e.sure.lok = some we ∧ LeO we w
  | [], acc, hn, _ => ⟨acc, rfl, hn, leO_refl acc, fun e he => by cases he⟩
  | e :: rest, acc, hn, h => by
    obtain ⟨we, hwe⟩ := lookOrd_some (h e List.mem_cons_self).1
    have hnwe : NormO we := normO_lookOrd hwe (normO_of_noPNN (h e List.mem_cons_self).2)
    have hu := leO_uni acc we hn hnwe
    obtain ⟨w, hw, hnw, hlew, hrest⟩ := wantEnts_some rest (uniOrd acc we) hu.1.2.2
      fun e' he' => h e' (List.mem_cons_of_mem _ he')
    refine ⟨w, by simp only [wantEnts, hwe, Option.bind_some, hw], hnw, leO_trans hu.1.1 hlew, fun e' he' => ?_⟩
    rcases List.mem_cons.1 he' with he' | he'
    · rw [he']; exact ⟨we, hwe, leO_trans hu.1.2.1 hlew⟩
    · exact hrest e' he'

/-! ## `+lazy-soft-ok` -/

theorem softOkEnt_ret (lo : NeedOrd) {e : LazyEnt LS} {s : GenSf TM} (h : GateOK s e.o e.sure) :
    Ret (softOkEnt lo e : CMS TM Bool) s (fun b s' => s = s' ∧ (b = true → ∀ sp, HoonMap.get s.sofp e.o = some sp →
      ∀ we, lookOrd (needToOrd e.sure.ned) e.sure.lok = some we → movable lo we = true)) := by
  unfold softOkEnt
  refine Ret.bind (sofpGet_ret e.o s) fun sof s0 h0 => ?_
  obtain ⟨rfl, rfl⟩ := h0
  cases hs : HoonMap.get s.sofp e.o with
  | none => exact Ret.pure ⟨rfl, fun _ sp hsp => by cases hsp⟩
  | some sp =>
    obtain ⟨hlook, -, -⟩ := h.soft sp hs
    obtain ⟨we, hwe⟩ := lookOrd_some h.look
    refine Ret.bind (P := fun p s' => p = sp ∧ s = s')
      ⟨sp, s, by unfold softSaneGot; rw [hs]; simp [hlook], rfl, rfl⟩ fun p s1 h1 => ?_
    obtain ⟨rfl, rfl⟩ := h1
    rw [hwe]
    exact Ret.pure ⟨rfl, fun hb sp' _ we' hwe' => by cases hwe'; exact hb⟩

/-- **`+lazy-soft-ok` returns** under `GateOK` of the entries; the state is the same; where it says yes, the
looked shape of every soft entry is `+movable` from `lo`. -/
theorem lazySoftOk_ret (lo : NeedOrd) : ∀ (es : List (LazyEnt LS)) (s : GenSf TM),
    (∀ e ∈ es, GateOK s e.o e.sure) →
    Ret (lazySoftOk lo es : CMS TM Bool) s (fun b s' => s = s' ∧ (b = true → ∀ e ∈ es, ∀ sp,
      HoonMap.get s.sofp e.o = some sp → ∀ we, lookOrd (needToOrd e.sure.ned) e.sure.lok = some we →
      movable lo we = true))
  | [], s, _ => Ret.pure ⟨rfl, fun _ e he => by cases he⟩
  | e :: rest, s, h => by
    rw [lazySoftOk]
    refine Ret.bind (softOkEnt_ret lo (h e List.mem_cons_self)) fun b s1 h1 => ?_
    obtain ⟨rfl, hb⟩ := h1
    cases b with
    | false =>
      rw [ite_eq_right (by simp)]
      exact Ret.pure ⟨rfl, fun hf => by cases hf⟩
    | true =>
      rw [ite_eq_left rfl]
      exact (lazySoftOk_ret lo rest s fun e' he' => h e' (List.mem_cons_of_mem _ he')).mono fun b' s2 h2 =>
        ⟨h2.1, fun hb' e' he' => by
          rcases List.mem_cons.1 he' with he' | he'
          · rw [he']; exact hb rfl
          · exact h2.2 hb' e' he'⟩

/-! ## The gate and the walk of `+lerf` -/

/-- `+sure-require-look` lifted, with the three laws: no op for a need with no `%lax`, the registers, the
shape. -/
theorem sureRequireLook_retY {s : GenSf TM} {sur : Sure LS} (h0 : Look0 sur) (hok : NeedOK s.g.re sur.ned) :
    Ret (Comp.liftS (sureRequireLook sur) : CMS TM (Need × List Pole)) s
      (fun nl s' => KeepsL s s' ∧ (noLax sur.ned = true → nl.2 = []) ∧
        (∀ x ∈ flattenNeed nl.1, x ∈ flattenNeed sur.ned ∨ (s.g.re ≤ x ∧ x < s'.g.re)) ∧
        lookOrd (needToOrd sur.ned) sur.lok = some (needToOrd nl.1)) := by
  refine (Ret.liftS ((sureRequireLook_retR h0 hok).of_law
    (Q := fun nl _ => (noLax sur.ned = true → nl.2 = []) ∧
      lookOrd (needToOrd sur.ned) sur.lok = some (needToOrd nl.1))
    fun nl g' e => ⟨fun hn => sureRequireLook_lop_noLax hn e, sureRequireLook_ord e⟩)).mono fun nl s' h => ?_
  obtain ⟨⟨⟨ho, -, hreg⟩, hl, hord⟩, hsoft, hsofp⟩ := h
  exact ⟨⟨ho.keepsR, hsofp, SoftHeads.of_eq (by rw [hsoft])⟩, hl, hreg, hord⟩

/-- The gate of `+lerf` at the new block with the empty need: nothing is asked. -/
theorem lerfGateS_bunt {s : GenSf TM} {l : Need} {o : Nat} (hpl : HoonMap.get s.sofp o = none) :
    Ret (lerfGateS l o (Sure.bunt : Sure LS) : CMS TM Unit) s (fun _ s' => KeepsL s s') := by
  unfold lerfGateS
  refine Ret.bind (sofpGet_ret o s) fun sof s0 h0 => ?_
  obtain ⟨rfl, rfl⟩ := h0
  cases hs : HoonMap.get s.sofp o with
  | some sp => rw [hpl] at hs; cases hs
  | none =>
    refine Ret.bind (P := fun _ s' => s = s') ⟨(), s, rfl, rfl⟩ fun _ s0 e0 => ?_
    subst e0
    have hsr : sureRequireLook (Sure.bunt : Sure LS) s.g = some ((Need.none, []), s.g) := by
      unfold sureRequireLook
      rw [show looks (Sure.bunt : Sure LS).lok = [] from looks_empty]
      rfl
    refine Ret.bind (Ret.liftS (Q := fun nl g' => nl = (Need.none, []) ∧ g' = s.g) ⟨_, _, hsr, rfl, rfl⟩)
      fun nl s1 h1 => ?_
    obtain ⟨⟨rfl, hg⟩, hsoft, hsofp⟩ := h1
    have k : KeepsL s s1 := ⟨by rw [hg]; exact KeepsR.refl _, hsofp, SoftHeads.of_eq (by rw [hsoft])⟩
    dsimp only
    rw [ite_eq_left rfl]
    exact Ret.pure k

/-- **The gate of `+lerf` returns** at a label with `GateOK`, for a need `l` of the shape
`lo`: at a block that is no soft label under `PlainOK` and `MeetO` of `lo` and the looked shape; at a soft label
with the tag of the block of its part and `+movable`.  Only the label `oLaz` can stop naming a part. -/
theorem lerfGateS_ret {s : GenSf TM} {l : Need} {oLaz : Nat} {sur : Sure LS} {lo : NeedOrd}
    (h : GateOK s oLaz sur) (hl : needToOrd l = lo)
    (hP : HoonMap.get s.sofp oLaz = none → PlainOK s.g oLaz)
    (htS : ∀ sp, HoonMap.get s.sofp oLaz = some sp → Tag s.g sp.o)
    (hmeet : ∀ we, lookOrd (needToOrd sur.ned) sur.lok = some we → MeetO lo we = true)
    (hmov : ∀ sp, HoonMap.get s.sofp oLaz = some sp → ∀ we,
      lookOrd (needToOrd sur.ned) sur.lok = some we → movable lo we = true) :
    Ret (lerfGateS l oLaz sur : CMS TM Unit) s
      (fun _ s' => KeepsM s s' ∧ ∀ x, x ≠ oLaz → HoonMap.get s'.sofp x = HoonMap.get s.sofp x) := by
  unfold lerfGateS
  refine Ret.bind (sofpGet_ret oLaz s) fun sof s0 h0 => ?_
  obtain ⟨rfl, rfl⟩ := h0
  have finL : ∀ s', KeepsL s s' → KeepsM s s' ∧ ∀ x, x ≠ oLaz → HoonMap.get s'.sofp x = HoonMap.get s.sofp x :=
    fun s' k => ⟨k.keepsM, fun x _ => by rw [k.sofp]⟩
  cases hs : HoonMap.get s.sofp oLaz with
  | none =>
    refine Ret.bind (P := fun _ s' => s = s') ⟨(), s, rfl, rfl⟩ fun _ s0 e0 => ?_
    subst e0
    refine Ret.bind (sureRequireLook_retY h.look h.regs) fun nl s1 h1 => ?_
    obtain ⟨t, lop⟩ := nl
    obtain ⟨k1, -, hreg, hord⟩ := h1
    have hreg' : ∀ x ∈ flattenNeed t, x ∈ flattenNeed sur.ned ∨ (s.g.re ≤ x ∧ x < s1.g.re) := hreg
    have hord' : lookOrd (needToOrd sur.ned) sur.lok = some (needToOrd t) := hord
    dsimp only
    by_cases hn : t = Need.none
    · rw [ite_eq_left hn]; exact Ret.pure (finL s1 k1)
    · rw [ite_eq_right hn]
      have hre1 : s.g.re ≤ s1.g.re := k1.g.re
      have hlt1 : ∀ x ∈ flattenNeed t, x < s1.g.re := fun x hx => by
        rcases hreg' x hx with h' | h'
        · have := h.regs.2 x h'; omega
        · omega
      have P1 : PlainOK s1.g oLaz := (hP hs).keep k1.g.keep
      exact (Ret.liftL (Ret.bind (addOps_retR P1.2.1.blk lop) fun _ g2 h2 =>
        (meet_ret (l := l) (P1.keep h2.1.keep) (fun x hx => by have := hlt1 x hx; have := h2.1.re; omega)
          (by rw [hl]; exact hmeet _ hord')).mono fun _ _ k3 => h2.1.trans k3)).mono
        fun _ s2 k2 => finL s2 (k1.trans k2)
  | some sp =>
    obtain ⟨hlook, hnl, hbsp⟩ := h.soft sp hs
    refine Ret.bind (P := fun _ s' => s = s')
      ⟨(), s, by unfold softLookA; simp only [hlook]; first | done | rfl, rfl⟩ fun _ s0 e0 => ?_
    subst e0
    refine Ret.bind (sureRequireLook_retY h.look h.regs) fun nl s1 h1 => ?_
    obtain ⟨t, lop⟩ := nl
    obtain ⟨k1, hlop, -, hord⟩ := h1
    have hlop' : lop = [] := hlop hnl
    subst hlop'
    have hord' : lookOrd (needToOrd sur.ned) sur.lok = some (needToOrd t) := hord
    dsimp only
    have fin : ∀ s3, KeepsL s s3 → Ret (softEnd oLaz : CMS TM Unit) s3
        (fun _ s' => KeepsM s s' ∧ ∀ x, x ≠ oLaz → HoonMap.get s'.sofp x = HoonMap.get s.sofp x) := by
      intro s3 k
      refine ⟨(), { s3 with sofp := HoonMap.del s3.sofp oLaz }, rfl, ⟨k.g, fun x p hp => ?_, k.soft⟩,
        fun x hx => ?_⟩
      · have hp' : HoonMap.get (HoonMap.del s3.sofp oLaz) x = some p := hp
        rw [HoonMap.get_del] at hp'
        split at hp'
        · cases hp'
        · rw [k.sofp] at hp'; exact hp'
      · show HoonMap.get (HoonMap.del s3.sofp oLaz) x = _
        rw [HoonMap.get_del, ite_eq_right hx, k.sofp]
    by_cases hn : t = Need.none
    · rw [ite_eq_left hn]; exact fin s1 k1
    · rw [ite_eq_right hn]
      show Ret (ite _ crashS _) s1 _
      rw [ite_eq_right (by simp)]
      have ht1 : Tag s1.g sp.o := (htS sp hs).keep k1.g.keep
      refine Ret.bind (Ret.liftL (meetMoves_ret t l s1.g ht1 (by rw [hl]; exact hmov sp hs _ hord')))
        fun ops s2 k2 => ?_
      refine Ret.bind (Ret.liftL (addOps_retRR ((hbsp.keep k1.g.keep).keep k2.g.keep) ops)) fun _ s3 k3 => ?_
      exact fin s3 ((k1.trans k2).trans k3)

/-- The walk of `+lerf` over the entries: only the labels of the entries change in `sofp.gen`. -/
theorem walkEntsLerf_sharp {l : Need} {lo : NeedOrd} (hl : needToOrd l = lo) :
    ∀ (es : List (LazyEnt LS)) (s : GenSf TM), EntsOK s es → (∀ e ∈ es, EntTag s e) →
    (∀ e ∈ es, ∀ we, lookOrd (needToOrd e.sure.ned) e.sure.lok = some we → MeetO lo we = true) →
    (∀ e ∈ es, ∀ sp, HoonMap.get s.sofp e.o = some sp → ∀ we,
      lookOrd (needToOrd e.sure.ned) e.sure.lok = some we → movable lo we = true) →
    Ret (walkEntsS (lerfGateS l) es : CMS TM Unit) s (fun _ s' => KeepsM s s' ∧
      ∀ x, (∀ e ∈ es, e.o ≠ x) → HoonMap.get s'.sofp x = HoonMap.get s.sofp x) := by
  intro es
  induction es with
  | nil => intro s _ _ _ _; exact Ret.pure ⟨KeepsM.refl s, fun _ _ => rfl⟩
  | cons e rest ih =>
    intro s h htag hme hmo
    obtain ⟨hp1, hp2⟩ := List.pairwise_cons.1 h.2
    have te := htag e List.mem_cons_self
    refine Ret.bind (lerfGateS_ret (h.1 e List.mem_cons_self) hl te.1 te.2 (hme e List.mem_cons_self)
      (hmo e List.mem_cons_self)) fun _ s1 h1 => ?_
    obtain ⟨k1, hsame⟩ := h1
    have hrest : EntsOK s rest := ⟨fun e2 he2 => h.1 e2 (List.mem_cons_of_mem _ he2), hp2⟩
    have hdel : ∀ e2 ∈ rest, HoonMap.get s1.sofp e2.o = none → HoonMap.get s.sofp e2.o = none :=
      fun e2 he2 hn => by
        by_cases heq : e2.o = e.o
        · rw [heq]; exact hp1 e2 he2 heq.symm
        · rw [hsame _ heq] at hn; exact hn
    have hrest1 : EntsOK s1 rest := hrest.keep k1 hdel
    have htag1 : ∀ e2 ∈ rest, EntTag s1 e2 := fun e2 he2 =>
      (htag e2 (List.mem_cons_of_mem _ he2)).keepM k1 (hdel e2 he2)
    exact (ih s1 hrest1 htag1 (fun e2 he2 => hme e2 (List.mem_cons_of_mem _ he2))
      (fun e2 he2 sp hsp => hmo e2 (List.mem_cons_of_mem _ he2) sp (k1.sofp _ sp hsp))).mono
      fun _ s2 ⟨k2, h2⟩ => ⟨k1.trans k2, fun x hx => by
        rw [h2 x (fun e2 he2 => hx e2 (List.mem_cons_of_mem _ he2)),
          hsame x (fun eq => hx e List.mem_cons_self eq.symm)]⟩

/-! ## `+lerf` -/

/-- The join point of a `do` block after an `if` with one empty branch. -/
theorem Ret.joinIf {α β : Type} {c : Prop} [Decidable c] {m : CMS TM α} {a : α} {k : α → CMS TM β}
    {s : GenSf TM} {P : α → GenSf TM → Prop} {Q : β → GenSf TM → Prop}
    (h1 : c → P a s) (h2 : ¬c → Ret m s P) (hk : ∀ x s', P x s' → Ret (k x) s' Q) :
    Ret (if c then k a else m >>= k) s Q := by
  by_cases hc : c
  · rw [ite_eq_left hc]; exact hk a s (h1 hc)
  · rw [ite_eq_right hc]; exact Ret.bind (h2 hc) hk

/-- **`+lerf` returns** where `+lay-of` is defined on the two branches (`layOf_some` under (N10-AXIS) for `layOf`,
`layOfR_called` of `RetInd.lean` for `layOfR`): what `LerfOK` asks. -/
theorem lerfOK {q r : Nomm} (hq : ∃ a, lay q Lay.p = some a) (hr : ∃ b, lay r Lay.p = some b) :
    LerfOK lay q r := by
  intro laz th s hf hg hth _
  unfold lerfS
  obtain ⟨a, ha⟩ := hq
  obtain ⟨b, hb⟩ := hr
  obtain ⟨acc0, hacc0⟩ := lookOrd_some (sur := (Sure.bunt : Sure LS)) (fun h => HoonSet.mem_empty 0 h)
  have hn0 : NormO acc0 := normO_lookOrd hacc0 trivial
  obtain ⟨w, hw, hnw, -, hle⟩ := wantEnts_some laz.ents acc0 hn0
    (fun e he => ⟨(hg.ents.1 e he).look, hg.tidy.norm.2 e he⟩)
  have hlo : ((lazyWant (⟨Sure.bunt, laz.ents⟩ : Lazy LS)).bind fun w => (lay q Lay.p).bind fun a =>
      (lay r Lay.p).map fun b => laxOrd w a b) = some (laxOrd w a b) := by
    have e0 : lazyWant (⟨Sure.bunt, laz.ents⟩ : Lazy LS) = some w := by
      show (lookOrd (needToOrd (Sure.bunt : Sure LS).ned) (Sure.bunt : Sure LS).lok).bind
        (fun acc => wantEnts laz.ents acc) = some w
      rw [hacc0]; exact hw
    rw [e0, ha, hb]; rfl
  refine Ret.bind (P := fun lo s' => lo = laxOrd w a b ∧ s = s') ⟨laxOrd w a b, s, ?_, rfl, rfl⟩
    fun lo s0 h0 => ?_
  · show Comp.liftS (liftO ((lazyWant (⟨Sure.bunt, laz.ents⟩ : Lazy LS)).bind fun w =>
      (lay q Lay.p).bind fun a => (lay r Lay.p).map fun b => laxOrd w a b)) s = _
    rw [hlo]; rfl
  obtain ⟨rfl, rfl⟩ := h0
  refine Ret.bind (lazySoftOk_ret (laxOrd w a b) laz.ents s hg.ents.1) fun ok s1 h1 => ?_
  obtain ⟨rfl, hok⟩ := h1
  cases ok with
  | false =>
    rw [ite_eq_left (by simp)]
    exact Ret.pure (KeepsL.refl s)
  | true =>
    rw [ite_eq_right (by simp)]
    have hmov := hok rfl
    refine Ret.bind (Ret.liftS (allocRegsLax_ret (laxOrd w a b) s.g (laxOrd_alloc _ w a b (Nat.le_refl _))))
      fun l s2 h2 => ?_
    obtain ⟨⟨o2, nd2, rg2, pn2, el2⟩, hsoft2, hsofp2⟩ := h2
    have k2 : KeepsL s s2 := ⟨o2.keepsR, hsofp2, SoftHeads.of_eq (by rw [hsoft2])⟩
    refine Ret.bind (emitS_ret _ s2 (hth.keepF k2.keepsM.keepsF).hop) fun o s3 h3 => ?_
    obtain ⟨rfl, k3, hb3, hre3, hbo3⟩ := h3
    refine Ret.bind (P := fun ss s' => s3 = ss ∧ s3 = s') ⟨s3, s3, rfl, rfl, rfl⟩ fun ss s4 h4 => ?_
    obtain ⟨rfl, rfl⟩ := h4
    have k13 : KeepsL s s3 := k2.trans k3
    have hbo2 : s.g.bo ≤ s2.g.bo := k2.g.keep.bo
    refine Ret.joinIf (a := ()) (P := fun _ s5 => KeepsM s3 s5 ∧ ∀ x, (∀ e ∈ laz.ents, e.o ≠ x) →
      HoonMap.get s5.sofp x = HoonMap.get s3.sofp x) (fun _ => ⟨KeepsM.refl s3, fun _ _ => rfl⟩)
      (fun _ => ?_) fun _ s5 h5 => ?_
    · unfold walkLazyS
      have hpl3 : HoonMap.get s3.sofp s2.g.bo = none := by
        rw [k3.sofp, k2.sofp]; exact (hf _ hbo2).1
      refine Ret.bind (lerfGateS_bunt hpl3) fun _ s4 k4 => ?_
      have k14 : KeepsL s s4 := k13.trans k4
      exact (walkEntsLerf_sharp el2 laz.ents s4
        (hg.ents.keep k14.keepsM (fun e he hn => by rw [k14.sofp] at hn; exact hn))
        (fun e he => (hg.tag e he).keepM k14.keepsM (fun hn => by rw [k14.sofp] at hn; exact hn))
        (fun e he we hwe => by
          obtain ⟨we', hwe', hle'⟩ := hle e he
          rw [hwe'] at hwe; cases hwe
          exact laxOrd_meetO _ w a b _ (Nat.le_refl _) hle')
        (fun e he sp hsp we hwe => hmov e he sp (by rw [k14.sofp] at hsp; exact hsp) we hwe)).mono
        fun _ s5 ⟨k5, h5⟩ => ⟨k4.keepsM.trans k5, fun x hx => by rw [h5 x hx, k4.sofp]⟩
    obtain ⟨k5, hsame5⟩ := h5
    refine Ret.bind (Ret.liftS ((copyNeed_keeps laz.sure.ned l [] s5.g).of_law (Q := fun x _ => NoPNN x.1)
      fun x g' e => ((copyNeed_rel _ _ _ _ _ x.1 x.2 e).norm hg.tidy.norm.1 pn2).1)) fun no s6 h6 => ?_
    obtain ⟨ned, ops⟩ := no
    obtain ⟨⟨⟨o6, -⟩, pn6⟩, hsoft6, hsofp6⟩ := h6
    have k6 : KeepsL s5 s6 := ⟨o6.keepsR, hsofp6, SoftHeads.of_eq (by rw [hsoft6])⟩
    refine Ret.bind (Ret.liftL (addOps_retRR ((hb3.keep k5.g.keep).keep k6.g.keep) ops)) fun _ s7 k7 => ?_
    have kM : KeepsM s s7 := (k13.keepsM.trans k5).trans (k6.trans k7).keepsM
    refine Ret.pure (show KeepsF s s7 ∧ Fresh s7 ∧ Look0 laz.sure ∧ NoPNN ned ∧ Retire s s7 laz.ents ∧
        Blk s7.g s2.g.bo from
      ⟨kM.keepsF, hf.keepM kM, hg.look, pn6, fun x p hx => ?_,
        ((hb3.keep k5.g.keep).keep k6.g.keep).keep k7.g.keep⟩)
    by_cases hxe : ∃ e ∈ laz.ents, e.o = x
    · exact Or.inr hxe
    · refine Or.inl ?_
      rw [k7.sofp, k6.sofp, hsame5 x (fun e he eo => hxe ⟨e, he, eo⟩), k13.sofp]
      exact hx

end Formalization.SkaModel.Total
