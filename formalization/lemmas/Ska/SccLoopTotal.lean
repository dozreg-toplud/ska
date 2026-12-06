import lemmas.Ska.SccLoop
import lemmas.Ska.SccLoopCycle

/-! # When the loop of `+compile-scc-in` ends: `Ranked` (README Gaps 21.8.5)

`cyc_never` (`Ska/SccLoopCycle.lean`) shows that `Hyp` does not make the sweep loop end: a
member compile whose `need-new` follows `this ↦ bTT ↦ bBig ↦ this` keeps changing its entry.
`Ranked` is the hypothesis on the member compile and the two joins that excludes such a fall:
an invariant `inv` of the entries of `map-local` that every `need-new` of a `%must` compile has
(so every first entry) and that the join of the sweeps (`c.msg`) keeps; a potential `pt` of the
entries that the join lowers at every change of an entry that has `inv`; a size `sz` that
`+meet-sure` (`c.meet`) lowers at every change.  None of them asks a bound.

**The end of the loop is a THEOREM (`Ranked.ends`)**, by a lexicographic well-founded induction
on four counts over `order` (`loopMu`): the members without an entry, the potentials of the entries,
the `free` members (never ran, or a need of the SCC changed at or after their last compile), and
the sizes of `sur` at the members that are not free.  A compile of a dirty member (`sweepStep_mu`):
* gives a member its first entry: the first count falls;
* changes the need of its entry: the second falls (`up`), whatever the free members and `sur` do;
* keeps the need of its entry, the member free: it is not free after (`ned` stays below the tick
  of the compile), the third falls, whatever its fresh `sur` is;
* keeps the need, the member not free: `sur` is met with the entry of `sure.cache` (`keep`), so it
  stays or its size falls (`meet_lt`), and the compile reports a change exactly when it moves.
So a compile never raises `loopMu` and a compile that reports a change lowers it; a sweep without a
change is followed by a sweep that compiles nothing (`quiet_clean`).  `loop_total` is the loop's
end for ANY such measure into a well-founded order; `compileSccIn_total` the model's return at
`r.fuel st0` (a fuel chosen from `Ranked.ends`).

`cyc_not_ranked`: the configuration of `cyc_never` is not `Ranked`. -/

namespace Formalization.SkaModel.SccLoop
open Formalization.SkaModel Formalization.SkaModel.Comp

variable {B N : Type} [DecidableEq B] [DecidableEq N]

/-- **The hypothesis under which the loop ends.**  `inv`: an invariant of the entries that every
`need-new` of a `%must` compile has (`inv_comp`: so every first entry, which is `need-new` as it
is) and that the join with the entry keeps (`inv_msg`); `pt`: a potential of the entries that the
join lowers whenever it changes an entry with `inv` (`up`; the entry `vn b` the join is taken with
is the member's own view of itself: `+callee-need` reads the entry of `map-local`); `sz`: a size
that `+meet-sure` lowers whenever it changes the entry of `sure.cache` (`meet_lt`).  On the real
compiler: `ranked_real` (`Ska/SccLoopRanked.lean`). -/
structure Ranked (c : Cfg B N) where
  inv : B → N → Prop
  pt : B → N → Nat
  sz : N → Nat
  inv_comp : ∀ b (vn vs : B → N), inv b (c.comp b Mode.must vn vs).nn
  inv_msg : ∀ b (vn vs : B → N), inv b (vn b) →
    inv b (c.msg b (c.comp b Mode.must vn vs).nn (vn b))
  up : ∀ b (vn vs : B → N), inv b (vn b) →
    c.msg b (c.comp b Mode.must vn vs).nn (vn b) ≠ vn b →
    pt b (c.msg b (c.comp b Mode.must vn vs).nn (vn b)) < pt b (vn b)
  meet_lt : ∀ s w : N, c.meet s w ≠ w → sz (c.meet s w) < sz w

/-- The compiles that reported a change (ghost: from the trace). -/
def nch (st : St B N) : Nat := (st.tr.filter (fun e => e.ch)).length

/-- What the loop keeps: a member with an entry, or that ran, has an entry of `sure.cache`, and
the ticks of the changes and of the last change of a need are at most `tick`. -/
structure Ok (st : St B N) : Prop where
  ml : ∀ b, (st.ml b).isSome → (st.sure b).isSome
  chg : ∀ k, (st.chg k).getD 0 ≤ st.tick
  ned : st.ned ≤ st.tick
  ran : ∀ b, (st.ran b).isSome → (st.sure b).isSome

/-- Every entry has the invariant `inv` (the one of `Ranked`, or any other). -/
def EntInv (inv : B → N → Prop) (st : St B N) : Prop :=
  ∀ b p, st.ml b = some p → inv b p

theorem sum_map_le {l : List B} {f g : B → Nat} (h : ∀ x ∈ l, g x ≤ f x) :
    (l.map g).sum ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h a (by simp)
    have h2 := ih (fun x hx => h x (by simp [hx]))
    omega

theorem sum_map_lt {l : List B} {f g : B → Nat} (h : ∀ x ∈ l, g x ≤ f x) {b : B} (hb : b ∈ l)
    (hlt : g b < f b) : (l.map g).sum < (l.map f).sum := by
  induction l with
  | nil => cases hb
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h a (by simp)
    have h2 := sum_map_le (l := l) (f := f) (g := g) (fun x hx => h x (by simp [hx]))
    rcases List.mem_cons.mp hb with e | hb'
    · subst e; omega
    · have := ih (fun x hx => h x (by simp [hx])) hb'; omega

/-- Two sums over `l` whose terms agree but at `b`: they compare as the terms at `b`. -/
theorem sum_map_at {l : List B} {f g : B → Nat} {b : B} (h : ∀ x, x ≠ b → g x = f x) (hb : b ∈ l) :
    (g b = f b → (l.map g).sum = (l.map f).sum) ∧ (g b < f b → (l.map g).sum < (l.map f).sum) := by
  have hle : g b ≤ f b → ∀ x ∈ l, g x ≤ f x := fun e x _ => by
    by_cases hx : x = b
    · subst hx; exact e
    · rw [h x hx]; exact Nat.le_refl _
  refine ⟨fun e => ?_, fun e => sum_map_lt (hle (Nat.le_of_lt e)) hb e⟩
  have h1 := sum_map_le (hle (Nat.le_of_eq e))
  have h2 := sum_map_le (l := l) (f := g) (g := f) (fun x _ => by
    by_cases hx : x = b
    · subst hx; exact Nat.le_of_eq e.symm
    · rw [h x hx]; exact Nat.le_refl _)
  omega

/-! ## The order -/

/-- The lexicographic order on four counts. -/
def Lt4 : Nat × Nat × Nat × Nat → Nat × Nat × Nat × Nat → Prop :=
  Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)))

theorem lt4_iff {x y : Nat × Nat × Nat × Nat} : Lt4 x y ↔
    x.1 < y.1 ∨ x.1 = y.1 ∧ (x.2.1 < y.2.1 ∨ x.2.1 = y.2.1 ∧
      (x.2.2.1 < y.2.2.1 ∨ x.2.2.1 = y.2.2.1 ∧ x.2.2.2 < y.2.2.2)) := by
  simp only [Lt4, Prod.lex_def]

theorem lt4_wf : WellFounded Lt4 :=
  (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel Nat.lt_wfRel))).wf

theorem lt4_trans (x y z : Nat × Nat × Nat × Nat) (h1 : Lt4 x y) (h2 : Lt4 y z) : Lt4 x z := by
  rw [lt4_iff] at h1 h2 ⊢; omega

/-! ## The measure -/

/-- A member without an entry counts `1`. -/
def muE (st : St B N) (b : B) : Nat := if (st.ml b).isSome then 0 else 1

/-- The potential of the entry of a member. -/
def muP {c : Cfg B N} (r : Ranked c) (st : St B N) (b : B) : Nat :=
  match st.ml b with
  | none => 0
  | some p => r.pt b p

/-- A free member counts `1`. -/
def muF (st : St B N) (b : B) : Nat := if free st b then 1 else 0

/-- The size of `sur` at a member that is not free. -/
def muS {c : Cfg B N} (r : Ranked c) (st : St B N) (b : B) : Nat :=
  if free st b then 0 else r.sz ((st.sure b).getD c.none)

/-- **The measure of the loop**, lexicographic: the members without an entry, the potentials of
the entries, the free members, the sizes of `sur` at the members that are not free. -/
def loopMu {c : Cfg B N} (r : Ranked c) (st : St B N) : Nat × Nat × Nat × Nat :=
  ((c.order.map (muE st)).sum, (c.order.map (muP r st)).sum, (c.order.map (muF st)).sum,
    (c.order.map (muS r st)).sum)

theorem free_congr {s t : St B N} {b : B} (h1 : s.ran b = t.ran b) (h2 : s.ned = t.ned) :
    free s b = free t b := by
  unfold free; rw [h1, h2]

/-! ## One compile -/

theorem filter_ch_snoc (l : List (Ev B N)) (e : Ev B N) :
    ((l ++ [e]).filter (fun e => e.ch)).length =
      (l.filter (fun e => e.ch)).length + (if e.ch then 1 else 0) := by
  cases h : e.ch <;> simp [List.filter_append, h]

theorem member_tr (c : Cfg B N) (top : B → N) (b : B) (m : Mode) (keep : Bool) (st : St B N) :
    nch (member c top b m keep st).2 = nch st + (if (member c top b m keep st).1 then 1 else 0) := by
  unfold nch member
  exact filter_ch_snoc _ _

/-- The state after the compile of a dirty member, field by field. -/
theorem sweepStep_dirty (c : Cfg B N) (top : B → N) (st : St B N) (b : B)
    (hd : dirty c st b = true) :
    (sweepStep c top st b).ml = (member c top b Mode.must (!free st b) st).2.ml ∧
    (sweepStep c top st b).sure = (member c top b Mode.must (!free st b) st).2.sure ∧
    (sweepStep c top st b).ran = upd st.ran b (some (st.tick + 1)) ∧
    (sweepStep c top st b).ned =
      (if nee st (member c top b Mode.must (!free st b) st).2.ml b then st.tick + 1 else st.ned) ∧
    nch (sweepStep c top st b) =
      nch st + (if (member c top b Mode.must (!free st b) st).1 then 1 else 0) := by
  unfold sweepStep; rw [if_pos hd]
  exact ⟨rfl, rfl, by simp only [member_ran], rfl, member_tr c top b Mode.must (!free st b) st⟩

/-- **One step of a sweep** keeps `Ok`. -/
theorem sweepStep_ok (c : Cfg B N) (top : B → N) (st : St B N) (b : B) (h : Ok st) :
    Ok (sweepStep c top st b) := by
  unfold sweepStep
  split
  · next hd =>
    obtain ⟨ch, st', hm⟩ : ∃ ch st', member c top b Mode.must (!free st b) st = (ch, st') :=
      ⟨_, _, rfl⟩
    have hms := member_ml_some c top b Mode.must (!free st b) st
    have hne : ∀ x, x ≠ b → st'.ml x = st.ml x ∧ st'.sure x = st.sure x := by
      intro x hx
      have e2 := member_ml_ne c top b Mode.must (!free st b) st hx
      rw [hm] at e2; exact ⟨e2.1, e2.2.1⟩
    have hcg := member_chg c top b Mode.must (!free st b) st
    have hrn := member_ran c top b Mode.must (!free st b) st
    simp only
    rw [hm] at hms hcg hrn ⊢
    simp only at hms hcg hrn ⊢
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      by_cases hxb : x = b
      · subst hxb; exact hms.2
      · have hx' : (st'.ml x).isSome = true := hx
        show (st'.sure x).isSome = true
        rw [(hne x hxb).1] at hx'; rw [(hne x hxb).2]; exact h.ml x hx'
    · intro k
      show ((if ch = true then upd st'.chg b (some (st.tick + 1)) else st'.chg) k).getD 0 ≤
        st.tick + 1
      have := h.chg k
      cases ch with
      | false => simp only [Bool.false_eq_true, ite_false, hcg]; omega
      | true =>
        simp only [ite_true]
        by_cases hkb : k = b
        · subst hkb; simp
        · rw [upd_ne _ _ hkb, hcg]; omega
    · show (if nee st st'.ml b = true then st.tick + 1 else st.ned) ≤ st.tick + 1
      have := h.ned
      split <;> omega
    · intro x hx
      by_cases hxb : x = b
      · subst hxb; exact hms.2
      · have hx' : (upd st'.ran b (some (st.tick + 1)) x).isSome = true := hx
        show (st'.sure x).isSome = true
        rw [upd_ne _ _ hxb, hrn] at hx'; rw [(hne x hxb).2]; exact h.ran x hx'
  · exact h

/-- **A compile of a member keeps `EntInv inv`** when its `need-new` has `inv` (a first entry is
`need-new` as it is) and the join with the member's entry (its own view of itself) keeps it. -/
theorem member_ent (c : Cfg B N) (inv : B → N → Prop) (top : B → N) (b : B) (m : Mode) (keep : Bool)
    (hc : ∀ vn vs : B → N, inv b (c.comp b m vn vs).nn)
    (hm : ∀ vn vs : B → N, inv b (vn b) → inv b (c.msg b (c.comp b m vn vs).nn (vn b)))
    (st : St B N) (h : EntInv inv st) : EntInv inv (member c top b m keep st).2 := by
  intro x p hx
  by_cases hxb : x = b
  · subst hxb
    rcases hml : st.ml x with _ | q
    · simp only [member, hml, upd_same, Option.some.injEq] at hx
      subst hx; exact hc _ _
    · have hv : viewN top st x = q := by simp [viewN, hml]
      simp only [member, hml, upd_same, Option.some.injEq] at hx
      subst hx
      have := hm (viewN top st) (viewS c st)
      rw [hv] at this; exact this (h x q hml)
  · rw [(member_ml_ne c top b m keep st hxb).1] at hx; exact h x p hx

/-- **One step of a sweep** keeps `EntInv`: a first entry is `need-new`, a later one the join
(`inv_comp`, `inv_msg` of `Ranked`, here as premises). -/
theorem sweepStep_ent {c : Cfg B N} (inv : B → N → Prop)
    (hc : ∀ b (vn vs : B → N), inv b (c.comp b Mode.must vn vs).nn)
    (hm : ∀ b (vn vs : B → N), inv b (vn b) → inv b (c.msg b (c.comp b Mode.must vn vs).nn (vn b)))
    (top : B → N) (st : St B N) (b : B) (h : EntInv inv st) : EntInv inv (sweepStep c top st b) := by
  by_cases hd : dirty c st b = true
  · intro x p hx
    rw [(sweepStep_dirty c top st b hd).1] at hx
    exact member_ent c inv top b Mode.must _ (hc b) (hm b) st h x p hx
  · have : sweepStep c top st b = st := by unfold sweepStep; simp [hd]
    rw [this]; exact h

/-- **One step of a sweep never raises the measure, and lowers it when it reports a change.** -/
theorem sweepStep_mu {c : Cfg B N} (r : Ranked c) (top : B → N) (st : St B N) (b : B)
    (hb : b ∈ c.order) (hok : Ok st) (hen : EntInv r.inv st) :
    Lt4 (loopMu r (sweepStep c top st b)) (loopMu r st) ∨
      (loopMu r (sweepStep c top st b) = loopMu r st ∧ nch (sweepStep c top st b) = nch st) := by
  by_cases hd0 : dirty c st b = false
  · have : sweepStep c top st b = st := by unfold sweepStep; simp [hd0]
    rw [this]; exact Or.inr ⟨rfl, rfl⟩
  have hd : dirty c st b = true := by simpa using hd0
  obtain ⟨hml', hsu', hran', hned', hnch'⟩ := sweepStep_dirty c top st b hd
  have hne : ∀ x, x ≠ b → (sweepStep c top st b).ml x = st.ml x ∧
      (sweepStep c top st b).sure x = st.sure x := fun x hx => by
    rw [hml', hsu']; exact ⟨(member_ml_ne c top b Mode.must _ st hx).1,
      (member_ml_ne c top b Mode.must _ st hx).2.1⟩
  have hE : ∀ x, x ≠ b → muE (sweepStep c top st b) x = muE st x := fun x hx => by
    unfold muE; rw [(hne x hx).1]
  have hP : ∀ x, x ≠ b → muP r (sweepStep c top st b) x = muP r st x := fun x hx => by
    unfold muP; rw [(hne x hx).1]
  have hms := (member_ml_some c top b Mode.must (!free st b) st).1
  rw [← hml'] at hms
  have hEb : muE (sweepStep c top st b) b = 0 := by unfold muE; rw [hms]; rfl
  rcases hml : st.ml b with _ | p
  · -- the first entry
    have hlt := (sum_map_at (l := c.order) hE hb).2 (by rw [hEb]; simp [muE, hml])
    exact Or.inl (lt4_iff.mpr (Or.inl hlt))
  have hEq := (sum_map_at (l := c.order) hE hb).1 (by rw [hEb]; simp [muE, hml])
  have hv : viewN top st b = p := by simp [viewN, hml]
  have hmb : (sweepStep c top st b).ml b =
      some (c.msg b (c.comp b Mode.must (viewN top st) (viewS c st)).nn p) := by
    rw [hml']; simp only [member, hml, upd_same]
  by_cases he : c.msg b (c.comp b Mode.must (viewN top st) (viewS c st)).nn p ≠ p
  · -- the need of the entry changes
    have hup := r.up b (viewN top st) (viewS c st)
    rw [hv] at hup
    have hlt := (sum_map_at (l := c.order) hP hb).2 (by
      unfold muP; rw [hmb, hml]; exact hup (hen b p hml) he)
    exact Or.inl (lt4_iff.mpr (Or.inr ⟨hEq, Or.inl hlt⟩))
  -- the need of the entry stays
  have he : c.msg b (c.comp b Mode.must (viewN top st) (viewS c st)).nn p = p := by
    simpa using he
  rw [he] at hmb
  have hPq := (sum_map_at (l := c.order) hP hb).1 (by unfold muP; rw [hmb, hml])
  have hnee : nee st (member c top b Mode.must (!free st b) st).2.ml b = false := by
    rw [← hml']; simp [nee, hml, hmb]
  rw [hnee] at hned'
  simp only [Bool.false_eq_true, if_false] at hned'
  have hfx : ∀ x, x ≠ b → free (sweepStep c top st b) x = free st x := fun x hx =>
    free_congr (by rw [hran', upd_ne _ _ hx]) hned'
  have hfb : free (sweepStep c top st b) b = false := by
    unfold free; rw [hran', upd_same, hned']; have := hok.ned; simp; omega
  have hF : ∀ x, x ≠ b → muF (sweepStep c top st b) x = muF st x := fun x hx => by
    unfold muF; rw [hfx x hx]
  have hS : ∀ x, x ≠ b → muS r (sweepStep c top st b) x = muS r st x := fun x hx => by
    unfold muS; rw [hfx x hx, (hne x hx).2]
  cases hf : free st b with
  | true =>
    -- a free member is not free after
    have hlt := (sum_map_at (l := c.order) hF hb).2 (by unfold muF; rw [hfb, hf]; decide)
    exact Or.inl (lt4_iff.mpr (Or.inr ⟨hEq, Or.inr ⟨hPq, Or.inl hlt⟩⟩))
  | false =>
    -- `sur` is met with the entry of `sure.cache`
    have hFq := (sum_map_at (l := c.order) hF hb).1 (by unfold muF; rw [hfb, hf])
    obtain ⟨l, hl⟩ : ∃ l, st.ran b = some l := by
      unfold free at hf; split at hf
      · cases hf
      · next l hl => exact ⟨l, hl⟩
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hok.ran b (by rw [hl]; rfl))
    have hsb : (sweepStep c top st b).sure b =
        some (c.meet (c.comp b Mode.must (viewN top st) (viewS c st)).sur w) := by
      rw [hsu']; simp [member, hf, hw, keptSur]
    have hch : (member c top b Mode.must (!free st b) st).1 =
        (c.meet (c.comp b Mode.must (viewN top st) (viewS c st)).sur w != w) := by
      simp [member, hml, hf, hw, keptSur, he]
    by_cases hmw : c.meet (c.comp b Mode.must (viewN top st) (viewS c st)).sur w = w
    · have hSq := (sum_map_at (l := c.order) hS hb).1 (by unfold muS; rw [hfb, hf, hsb, hw, hmw])
      rw [hch, hmw] at hnch'
      simp only [bne_self_eq_false, Bool.false_eq_true, if_false, Nat.add_zero] at hnch'
      refine Or.inr ⟨?_, hnch'⟩
      simp only [loopMu]; rw [hEq, hPq, hFq, hSq]
    · have hlt := (sum_map_at (l := c.order) hS hb).2 (by
        unfold muS; rw [hfb, hf, hsb, hw]; exact r.meet_lt _ _ hmw)
      exact Or.inl (lt4_iff.mpr (Or.inr ⟨hEq, Or.inr ⟨hPq, Or.inr ⟨hFq, hlt⟩⟩⟩))

/-! ## A sweep -/

theorem foldl_ok (c : Cfg B N) (top : B → N) (l : List B) (st : St B N) (h : Ok st) :
    Ok (l.foldl (sweepStep c top) st) := by
  induction l generalizing st with
  | nil => exact h
  | cons b l ih => exact ih _ (sweepStep_ok c top st b h)

theorem sweepStep_nch (c : Cfg B N) (top : B → N) (st : St B N) (b : B) :
    nch st ≤ nch (sweepStep c top st b) ∧
    (nch (sweepStep c top st b) = nch st → (sweepStep c top st b).chg = st.chg) := by
  unfold sweepStep
  split
  · have hmt := member_tr c top b Mode.must (!free st b) st
    have hcg := member_chg c top b Mode.must (!free st b) st
    obtain ⟨ch, st', hm⟩ : ∃ ch st', member c top b Mode.must
        (!free st b) st = (ch, st') := ⟨_, _, rfl⟩
    simp only
    rw [hm] at hmt hcg ⊢
    simp only at hmt hcg ⊢
    show nch st ≤ nch st' ∧ (nch st' = nch st →
      (if ch = true then upd st'.chg b (some (st.tick + 1)) else st'.chg) = st.chg)
    cases ch with
    | false => simp only [Bool.false_eq_true, ite_false] at hmt ⊢; exact ⟨by omega, fun _ => hcg⟩
    | true => simp only [ite_true] at hmt ⊢; exact ⟨by omega, fun e => by omega⟩
  · exact ⟨Nat.le_refl _, fun _ => rfl⟩

theorem foldl_nch (c : Cfg B N) (top : B → N) (l : List B) (st : St B N) :
    nch st ≤ nch (l.foldl (sweepStep c top) st) := by
  induction l generalizing st with
  | nil => exact Nat.le_refl _
  | cons b l ih => exact Nat.le_trans (sweepStep_nch c top st b).1 (ih _)

theorem loopDirty_congr (c : Cfg B N) {s t : St B N} (b : B) (h1 : s.ran b = t.ran b)
    (h2 : s.chg = t.chg) : dirty c s b = dirty c t b := by
  unfold dirty; rw [h1, h2]

/-- A step that reports no change leaves every clean member clean. -/
theorem sweepStep_clean (c : Cfg B N) (top : B → N) (st : St B N) (x b : B)
    (hq : nch (sweepStep c top st x) = nch st) (hb : dirty c st b = false) :
    dirty c (sweepStep c top st x) b = false := by
  have hc := (sweepStep_nch c top st x).2 hq
  by_cases hd : dirty c st x = true
  · have hxb : b ≠ x := by intro e; subst e; rw [hb] at hd; cases hd
    have hr : (sweepStep c top st x).ran b = st.ran b := by
      unfold sweepStep; rw [if_pos hd]
      simp only [upd_ne _ _ hxb, member_ran]
    rw [loopDirty_congr c b hr hc]; exact hb
  · have : sweepStep c top st x = st := by unfold sweepStep; simp [hd]
    rw [this]; exact hb

/-- A step that compiles `x` and reports no change leaves `x` clean. -/
theorem sweepStep_self_clean (c : Cfg B N) (top : B → N) (st : St B N) (x : B) (h : Ok st)
    (hq : nch (sweepStep c top st x) = nch st) : dirty c (sweepStep c top st x) x = false := by
  have hc := (sweepStep_nch c top st x).2 hq
  by_cases hd : dirty c st x = true
  · have hr : (sweepStep c top st x).ran x = some (st.tick + 1) := by
      unfold sweepStep; rw [if_pos hd]; simp
    unfold dirty; rw [hr]
    simp only [List.any_eq_false, decide_eq_true_eq]
    intro k _
    rw [hc]; have := h.chg k; omega
  · have : sweepStep c top st x = st := by unfold sweepStep; simp [hd]
    rw [this]; simpa using hd

theorem foldl_clean (c : Cfg B N) (top : B → N) (l : List B) (st : St B N) (b : B)
    (hq : nch (l.foldl (sweepStep c top) st) = nch st) (hb : dirty c st b = false) :
    dirty c (l.foldl (sweepStep c top) st) b = false := by
  induction l generalizing st with
  | nil => exact hb
  | cons x l ih =>
    simp only [List.foldl_cons] at hq ⊢
    have h1 := (sweepStep_nch c top st x).1
    have h2 := foldl_nch c top l (sweepStep c top st x)
    exact ih _ (by omega) (sweepStep_clean c top st x b (by omega) hb)

/-- **A sweep that reports no change leaves every member clean**, so the next sweep compiles
nothing. -/
theorem quiet_clean (c : Cfg B N) (top : B → N) (l : List B) (st : St B N) (h : Ok st)
    (hq : nch (l.foldl (sweepStep c top) st) = nch st) :
    ∀ b ∈ l, dirty c (l.foldl (sweepStep c top) st) b = false := by
  induction l generalizing st with
  | nil => intro b hb; cases hb
  | cons x l ih =>
    simp only [List.foldl_cons] at hq ⊢
    have h1 := (sweepStep_nch c top st x).1
    have h2 := foldl_nch c top l (sweepStep c top st x)
    have hok := sweepStep_ok c top st x h
    intro b hb
    rcases List.mem_cons.mp hb with e | hb'
    · subst e
      exact foldl_clean c top l _ b (by omega) (sweepStep_self_clean c top st b h (by omega))
    · exact ih _ hok (by omega) b hb'

theorem foldl_clean_id (c : Cfg B N) (top : B → N) (l : List B) (st : St B N)
    (h : ∀ b ∈ l, dirty c st b = false) : l.foldl (sweepStep c top) st = st := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.foldl_cons]
    have : sweepStep c top st x = st := by unfold sweepStep; simp [h x (by simp)]
    rw [this]; exact ih (fun b hb => h b (by simp [hb]))

theorem loop_clean (c : Cfg B N) (top : B → N) (m : Nat) (s : St B N)
    (hs : sweep c top s = s) (ha : s.any = false) : (loop c top (m + 1) s).isSome := by
  simp only [loop, hs, ha]; simp

/-! ## The loop ends -/

/-- **The loop returns** from a state where `P` holds, for an invariant `P` of the steps of a
sweep that gives `Ok`, and a measure `mu` (of the state the Hoon has: not of `any`, not of the
ghost `sw`) into a well-founded order `R` such that a step lowers `mu` or keeps it and reports no
change. -/
theorem loop_total {c : Cfg B N} (top : B → N) {α : Type} {R : α → α → Prop} (wf : WellFounded R)
    (tr : ∀ x y z, R x y → R y z → R x z) (P : St B N → Prop) (mu : St B N → α)
    (hok : ∀ st, P st → Ok st)
    (hgh : ∀ (s : St B N) (a : Bool) (w : List Bool), P s →
      P { s with any := a, sw := w } ∧ mu { s with any := a, sw := w } = mu s)
    (hP : ∀ st b, b ∈ c.order → P st → P (sweepStep c top st b))
    (hmu : ∀ st b, b ∈ c.order → P st →
      R (mu (sweepStep c top st b)) (mu st) ∨
        (mu (sweepStep c top st b) = mu st ∧ nch (sweepStep c top st b) = nch st)) :
    ∀ st, P st → ∃ n, (loop c top n st).isSome := by
  have hsw : ∀ l : List B, (∀ b ∈ l, b ∈ c.order) → ∀ st, P st →
      P (l.foldl (sweepStep c top) st) ∧
      (R (mu (l.foldl (sweepStep c top) st)) (mu st) ∨
        (mu (l.foldl (sweepStep c top) st) = mu st ∧
          nch (l.foldl (sweepStep c top) st) = nch st)) := by
    intro l
    induction l with
    | nil => intro _ st h; exact ⟨h, Or.inr ⟨rfl, rfl⟩⟩
    | cons b l ih =>
      intro hl st h
      have h1 := hmu st b (hl b (by simp)) h
      obtain ⟨hp2, h2⟩ := ih (fun x hx => hl x (by simp [hx])) _ (hP st b (hl b (by simp)) h)
      simp only [List.foldl_cons]
      refine ⟨hp2, ?_⟩
      rcases h1 with h1 | ⟨e1, n1⟩ <;> rcases h2 with h2 | ⟨e2, n2⟩
      · exact Or.inl (tr _ _ _ h2 h1)
      · exact Or.inl (by rw [e2]; exact h1)
      · exact Or.inl (by rw [← e1]; exact h2)
      · exact Or.inr ⟨e2.trans e1, n2.trans n1⟩
  intro st
  refine (InvImage.wf mu wf).induction st
    (C := fun st => P st → ∃ n, (loop c top n st).isSome) ?_
  intro st ih hst
  obtain ⟨hps, hm⟩ := hsw c.order (fun b hb => hb) st hst
  have hg := hgh (sweep c top st) false ((sweep c top st).sw ++ [(sweep c top st).any]) hps
  by_cases ha : (sweep c top st).any = true
  · rcases hm with hlt | ⟨_, hq⟩
    · obtain ⟨n, hn⟩ := ih _ (show R _ (mu st) by rw [hg.2]; exact hlt) hg.1
      refine ⟨n + 1, ?_⟩
      simp only [loop]
      rw [if_pos ha]; exact hn
    · have hcl : ∀ b ∈ c.order, dirty c (sweep c top st) b = false :=
        quiet_clean c top c.order st (hok st hst) hq
      refine ⟨2, ?_⟩
      simp only [loop]
      rw [if_pos ha]
      exact loop_clean c top 0 _ (foldl_clean_id c top c.order _ hcl) rfl
  · refine ⟨1, ?_⟩
    simp only [loop]
    rw [if_neg ha]; rfl

/-- **The loop of `+compile-scc-in` ends under `Ranked`**, from every `sure.cache`: the measure
`loopMu` into the lexicographic order `Lt4`. -/
theorem Ranked.ends {c : Cfg B N} (r : Ranked c) (st0 : St B N) :
    ∃ n, (compileSccIn c false n st0).isSome := by
  obtain ⟨n, hn⟩ := loop_total (top := topOf c (maySweep c st0)) lt4_wf lt4_trans
    (fun st => Ok st ∧ EntInv r.inv st) (loopMu r) (fun _ h => h.1)
    (fun _ _ _ h => ⟨⟨⟨h.1.ml, h.1.chg, h.1.ned, h.1.ran⟩, h.2⟩, rfl⟩)
    (fun st b _ h => ⟨sweepStep_ok c _ st b h.1, sweepStep_ent r.inv r.inv_comp r.inv_msg _ st b h.2⟩)
    (fun st b hb h => sweepStep_mu r _ st b hb h.1 h.2)
    { maySweep c st0 with ml := fun _ => none, tick := 0, ned := 0, ran := fun _ => none,
                          chg := fun _ => none, any := false, rd := fun _ => none }
    ⟨⟨fun _ h => by simp at h, fun _ => by simp, Nat.le_refl _, fun _ h => by simp at h⟩,
      fun _ _ h => by simp at h⟩
  exact ⟨n, by simp only [compileSccIn, Bool.false_eq_true, if_false, Option.isSome_map]; exact hn⟩

/-- A fuel on which the model returns from `st0`. -/
noncomputable def Ranked.fuel {c : Cfg B N} (r : Ranked c) (st0 : St B N) : Nat :=
  Classical.choose (r.ends st0)

/-- **`+compile-scc-in` returns** under `Ranked`, at the fuel `r.fuel st0` and above. -/
theorem compileSccIn_total {c : Cfg B N} (r : Ranked c) (done : Bool) (st0 : St B N) (n : Nat)
    (hn : r.fuel st0 ≤ n) : (compileSccIn c done n st0).isSome := by
  cases done
  · obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (Classical.choose_spec (r.ends st0))
    rw [compileSccIn_mono c false st0 hs hn]; rfl
  · simp [compileSccIn]

/-- The configuration of `cyc_never` is not `Ranked`: its entries `this`, `bTT`, `bBig` are
`need-new`s, so they have the invariant, and their potentials would need
`pt this > pt bTT > pt bBig > pt this`. -/
theorem cyc_not_ranked (r : Ranked cyc) : False := by
  have i1 : r.inv 0 NeedOrd.this := r.inv_comp 0 (fun _ => bBig) (fun _ => NeedOrd.none)
  have i2 : r.inv 0 bTT := r.inv_comp 0 (fun _ => NeedOrd.this) (fun _ => NeedOrd.none)
  have i3 : r.inv 0 bBig := r.inv_comp 0 (fun _ => bTT) (fun _ => NeedOrd.none)
  have h1 : r.pt 0 bTT < r.pt 0 NeedOrd.this :=
    r.up 0 (fun _ => NeedOrd.this) (fun _ => NeedOrd.none) i1 (by decide)
  have h2 : r.pt 0 bBig < r.pt 0 bTT :=
    r.up 0 (fun _ => bTT) (fun _ => NeedOrd.none) i2 (by decide)
  have h3 : r.pt 0 NeedOrd.this < r.pt 0 bBig :=
    r.up 0 (fun _ => bBig) (fun _ => NeedOrd.none) i3 (by decide)
  omega

/-! ## An invariant of the entries at every state of the loop (track W6) -/

/-- **An invariant of the entries that every compile keeps**, at every mode and view: every
`need-new` has it, and the join of a `need-new` that has it keeps it.  On the real compiler:
`Canon` (`entKeep_real`, `Ska/SccLoopRanked.lean`) and the author's normal form `OrdAlloc`
(`entKeep_alloc`).  Track W12: the join is asked at a joined need that has the invariant (it is
always a `need-new`, `member_ent`); `Canon` is kept whatever is joined, `OrdAlloc` is not. -/
structure EntKeep (c : Cfg B N) (inv : B → N → Prop) : Prop where
  comp : ∀ b m (vn vs : B → N), inv b (c.comp b m vn vs).nn
  msg : ∀ b a p, inv b a → inv b p → inv b (c.msg b a p)

theorem EntKeep.member {c : Cfg B N} {inv : B → N → Prop} (h : EntKeep c inv) (top : B → N) (b : B)
    (m : Mode) (keep : Bool) {st : St B N} (hs : EntInv inv st) : EntInv inv (SccLoop.member c top b m keep st).2 :=
  member_ent c inv top b m keep (h.comp b m) (fun vn vs hp => h.msg b _ _ (h.comp b m vn vs) hp) st hs

/-- Every fold of member compiles keeps `EntInv` (the `%may` sweep, the final pass). -/
theorem EntKeep.foldl_member {c : Cfg B N} {inv : B → N → Prop} (h : EntKeep c inv) (top : B → N)
    (m : Mode) (keep : Bool) :
    ∀ (l : List B) {st : St B N}, EntInv inv st →
      EntInv inv (l.foldl (fun st b => (SccLoop.member c top b m keep st).2) st)
  | [], _, hs => hs
  | b :: l, _, hs => EntKeep.foldl_member h top m keep l (h.member top b m keep hs)

/-- Every fold of sweep steps keeps `EntInv` (a prefix of a `%must` sweep, a sweep). -/
theorem EntKeep.foldl_sweepStep {c : Cfg B N} {inv : B → N → Prop} (h : EntKeep c inv) (top : B → N) :
    ∀ (l : List B) {st : St B N}, EntInv inv st → EntInv inv (l.foldl (sweepStep c top) st)
  | [], _, hs => hs
  | b :: l, st, hs => EntKeep.foldl_sweepStep h top l
      (sweepStep_ent inv (fun b => h.comp b Mode.must) (fun b vn vs hp => h.msg b _ _ (h.comp b Mode.must vn vs) hp)
        top st b hs)

theorem EntKeep.loop {c : Cfg B N} {inv : B → N → Prop} (h : EntKeep c inv) (top : B → N) :
    ∀ (n : Nat) {st s : St B N}, EntInv inv st → SccLoop.loop c top n st = some s → EntInv inv s
  | 0, _, _, _, he => by simp [SccLoop.loop] at he
  | n + 1, st, s, hs, he => by
    have h1 : EntInv inv (sweep c top st) := h.foldl_sweepStep top c.order hs
    simp only [SccLoop.loop] at he
    split at he
    · refine EntKeep.loop h top n ?_ he; exact h1
    · cases he; exact h1

/-- **`EntInv` at the end of `+compile-scc-in`**, from `EntInv` at its start. -/
theorem EntKeep.compileSccIn {c : Cfg B N} {inv : B → N → Prop} (h : EntKeep c inv) (done : Bool) (n : Nat)
    {st0 s : St B N} (hs : EntInv inv st0) (he : SccLoop.compileSccIn c done n st0 = some s) :
    EntInv inv s := by
  unfold SccLoop.compileSccIn at he
  split at he
  · cases he; exact h.foldl_member _ _ _ c.scc hs
  · obtain ⟨s1, hl, rfl⟩ := Option.map_eq_some_iff.1 he
    exact h.foldl_member _ _ _ c.scc (h.loop _ n (fun _ _ hp => by simp at hp) hl)

#check @member_ent
#check @sweepStep_ent
#check @EntKeep.compileSccIn

end Formalization.SkaModel.SccLoop
