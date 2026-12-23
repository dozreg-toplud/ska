import lemmas.RunS.RunMede

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # `+fork-sure`: two needs of one shape and their join block (track RN1, 2026-12-10)

`+fork-need` (Hoon line 6022) gives a need two copies with new registers, at two blocks `o-0` and `o-1` that hop
with their registers to a join block `barg`, whose parameters are the registers of the need and which hops to
the block `o` of the need.  The law: **a request for a copy at its block does what the request for the need does
at `o`**: the run from `o-0` under the request of the copy is the run from `o` under the request of the need.

1. `Shape`, `forkNeedGo_sem`: the two copies have the shape of the need and new registers, none twice.
2. `Holds`: the registers of a need hold the parts of a noun, a `%lax` part as (LAX) says, with no form named.
   `holds_fill`: a request in any form leaves the need held.  `formOf`, `holds_refill`: a store that holds a need
   is the need filled in the form that the store shows.  `pass_need`: passing the registers of a copy that hold
   the parts of a noun to the parameters of the join leaves the need held.
3. `join_entry`: the copy's request and the pass against the need's request in the form that the store shows
   after the pass, with requests apart in between.
4. `runFrom_hop_block`, `runFrom_join_block`, `runFrom_tail_prep`, `runFrom_join`: the run across the two blocks.
5. `noneEq_noop`: the requests of a need that `+none-equivalent` accepts do nothing.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. Two needs of one shape -/

/-- Two needs of one shape. -/
inductive Shape : Need → Need → Prop
  | none : Shape Need.none Need.none
  | this (a b : Nat) : Shape (Need.this a) (Need.this b)
  | pair {p q p' q' : Need} : Shape p p' → Shape q q' → Shape (Need.pair p q) (Need.pair p' q')
  | both (a b : Nat) {h t h' t' : Need} : Shape h h' → Shape t t' → Shape (Need.both a h t) (Need.both b h' t')
  | lax (g0 r0 g r : Nat) {h t h' t' : Need} : Shape h h' → Shape t t' →
      Shape (Need.lax g0 r0 h t) (Need.lax g r h' t')

/-- The four new registers of a `%lax` part and those of its halves, in the two copies. -/
theorem fork_fresh_lax {B E1 E2 : Nat} {h0 h1 t0 t1 : List Nat} (hB : B + 4 ≤ E1) (hE : E1 ≤ E2)
    (a5 : h0.Nodup) (a6 : h1.Nodup) (a7 : ∀ x ∈ h0, x ∉ h1) (a8 : ∀ x, x ∈ h0 ∨ x ∈ h1 → B + 4 ≤ x ∧ x < E1)
    (b5 : t0.Nodup) (b6 : t1.Nodup) (b7 : ∀ x ∈ t0, x ∉ t1) (b8 : ∀ x, x ∈ t0 ∨ x ∈ t1 → E1 ≤ x ∧ x < E2) :
    (B :: (B + 1 + 1) :: (h0 ++ t0)).Nodup ∧ ((B + 1) :: (B + 1 + 1 + 1) :: (h1 ++ t1)).Nodup ∧
    (∀ x ∈ B :: (B + 1 + 1) :: (h0 ++ t0), x ∉ (B + 1) :: (B + 1 + 1 + 1) :: (h1 ++ t1)) ∧
    ∀ x, x ∈ B :: (B + 1 + 1) :: (h0 ++ t0) ∨ x ∈ (B + 1) :: (B + 1 + 1 + 1) :: (h1 ++ t1) → B ≤ x ∧ x < E2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [List.nodup_cons, List.nodup_cons, List.nodup_append]
    refine ⟨fun hx => ?_, fun hx => ?_, a5, b5, fun x hx y hy e => ?_⟩
    · rcases List.mem_cons.1 hx with e | hx
      · omega
      · rcases List.mem_append.1 hx with hx | hx
        · have := (a8 _ (Or.inl hx)).1; omega
        · have := (b8 _ (Or.inl hx)).1; omega
    · rcases List.mem_append.1 hx with hx | hx
      · have := (a8 _ (Or.inl hx)).1; omega
      · have := (b8 _ (Or.inl hx)).1; omega
    · have := (a8 x (Or.inl hx)).2
      have := (b8 y (Or.inl hy)).1
      omega
  · rw [List.nodup_cons, List.nodup_cons, List.nodup_append]
    refine ⟨fun hx => ?_, fun hx => ?_, a6, b6, fun x hx y hy e => ?_⟩
    · rcases List.mem_cons.1 hx with e | hx
      · omega
      · rcases List.mem_append.1 hx with hx | hx
        · have := (a8 _ (Or.inr hx)).1; omega
        · have := (b8 _ (Or.inr hx)).1; omega
    · rcases List.mem_append.1 hx with hx | hx
      · have := (a8 _ (Or.inr hx)).1; omega
      · have := (b8 _ (Or.inr hx)).1; omega
    · have := (a8 x (Or.inr hx)).2
      have := (b8 y (Or.inr hy)).1
      omega
  · intro x hx hx'
    simp only [List.mem_cons, List.mem_append] at hx hx'
    rcases hx with hx | hx | hx | hx <;> rcases hx' with hx' | hx' | hx' | hx'
    all_goals first
      | omega
      | exact a7 x hx hx'
      | exact b7 x hx hx'
      | (have h1 := a8 x (Or.inl hx); omega)
      | (have h1 := b8 x (Or.inl hx); omega)
      | (have h1 := a8 x (Or.inr hx'); omega)
      | (have h1 := b8 x (Or.inr hx'); omega)
      | (have h1 := a8 x (Or.inl hx); have h2 := b8 x (Or.inr hx'); omega)
      | (have h1 := b8 x (Or.inl hx); have h2 := a8 x (Or.inr hx'); omega)
  · intro x hx
    simp only [List.mem_cons, List.mem_append] at hx
    rcases hx with (hx | hx | hx | hx) | (hx | hx | hx | hx)
    all_goals first
      | omega
      | (have h1 := a8 x (Or.inl hx); omega)
      | (have h1 := b8 x (Or.inl hx); omega)
      | (have h1 := a8 x (Or.inr hx); omega)
      | (have h1 := b8 x (Or.inr hx); omega)

/-- **The loop of `+fork-need`**: two needs of the shape of `ned` on new registers, none twice.  Only `re-gen`
grows. -/
theorem forkNeedGo_sem : ∀ (ned : Need) (g g' : Gen TM) (n0 n1 : Need),
    forkNeedGo ned g = some ((n0, n1), g') →
    g' = { g with re := g'.re } ∧ g.re ≤ g'.re ∧ Shape n0 ned ∧ Shape n1 ned ∧
    (flattenNeed n0).Nodup ∧ (flattenNeed n1).Nodup ∧ (∀ x ∈ flattenNeed n0, x ∉ flattenNeed n1) ∧
    ∀ x, x ∈ flattenNeed n0 ∨ x ∈ flattenNeed n1 → g.re ≤ x ∧ x < g'.re
  | Need.none, g, g', n0, n1, h => by
    have h' : some ((Need.none, Need.none), g) = some ((n0, n1), g') := h
    cases h'
    exact ⟨rfl, Nat.le_refl _, Shape.none, Shape.none, by simp [flattenNeed], by simp [flattenNeed],
      by simp [flattenNeed], by simp [flattenNeed]⟩
  | Need.this r, g, g', n0, n1, h => by
    have h' : some ((Need.this g.re, Need.this (g.re + 1)), { g with re := g.re + 1 + 1 }) =
        some ((n0, n1), g') := h
    cases h'
    refine ⟨rfl, by show g.re ≤ g.re + 1 + 1; omega, Shape.this _ _, Shape.this _ _, by simp [flattenNeed],
      by simp [flattenNeed], by simp [flattenNeed], ?_⟩
    intro x hx
    simp only [flattenNeed, List.mem_singleton] at hx
    show g.re ≤ x ∧ x < g.re + 1 + 1
    omega
  | Need.pair p q, g, g', n0, n1, h => by
    simp only [forkNeedGo] at h
    obtain ⟨⟨h0, h1⟩, g1, e1, h⟩ := bindC_some h
    obtain ⟨⟨t0, t1⟩, g2, e2, h⟩ := bindC_some h
    have h' : some ((Need.pair h0 t0, Need.pair h1 t1), g2) = some ((n0, n1), g') := h
    cases h'
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := forkNeedGo_sem p g g1 h0 h1 e1
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := forkNeedGo_sem q g1 _ t0 t1 e2
    refine ⟨by have e := b1; rw [a1] at e; exact e, Nat.le_trans a2 b2, Shape.pair a3 b3, Shape.pair a4 b4, ?_, ?_, ?_, ?_⟩
    · show (flattenNeed h0 ++ flattenNeed t0).Nodup
      rw [List.nodup_append]
      refine ⟨a5, b5, fun x hx y hy e => ?_⟩
      have := (a8 x (Or.inl hx)).2
      have := (b8 y (Or.inl hy)).1
      omega
    · show (flattenNeed h1 ++ flattenNeed t1).Nodup
      rw [List.nodup_append]
      refine ⟨a6, b6, fun x hx y hy e => ?_⟩
      have := (a8 x (Or.inr hx)).2
      have := (b8 y (Or.inr hy)).1
      omega
    · intro x hx hx'
      simp only [flattenNeed, List.mem_append] at hx hx'
      rcases hx with hx | hx <;> rcases hx' with hx' | hx'
      · exact a7 x hx hx'
      · have := (a8 x (Or.inl hx)).2
        have := (b8 x (Or.inr hx')).1
        omega
      · have := (b8 x (Or.inl hx)).1
        have := (a8 x (Or.inr hx')).2
        omega
      · exact b7 x hx hx'
    · intro x hx
      simp only [flattenNeed, List.mem_append] at hx
      rcases hx with (hx | hx) | (hx | hx)
      · exact ⟨(a8 x (Or.inl hx)).1, Nat.lt_of_lt_of_le (a8 x (Or.inl hx)).2 b2⟩
      · exact ⟨Nat.le_trans a2 (b8 x (Or.inl hx)).1, (b8 x (Or.inl hx)).2⟩
      · exact ⟨(a8 x (Or.inr hx)).1, Nat.lt_of_lt_of_le (a8 x (Or.inr hx)).2 b2⟩
      · exact ⟨Nat.le_trans a2 (b8 x (Or.inr hx)).1, (b8 x (Or.inr hx)).2⟩
  | Need.both r hh tt, g, g', n0, n1, h => by
    simp only [forkNeedGo] at h
    obtain ⟨r0, g01, e01, h⟩ := bindC_some h
    have e01' : some (g.re, { g with re := g.re + 1 }) = some (r0, g01) := e01
    cases e01'
    obtain ⟨r1, g02, e02, h⟩ := bindC_some h
    have e02' : some (g.re + 1, { g with re := g.re + 1 + 1 }) = some (r1, g02) := e02
    cases e02'
    obtain ⟨⟨h0, h1⟩, g1, e1, h⟩ := bindC_some h
    obtain ⟨⟨t0, t1⟩, g2, e2, h⟩ := bindC_some h
    have h' : some ((Need.both g.re h0 t0, Need.both (g.re + 1) h1 t1), g2) = some ((n0, n1), g') := h
    cases h'
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := forkNeedGo_sem hh _ g1 h0 h1 e1
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := forkNeedGo_sem tt g1 _ t0 t1 e2
    have a2' : g.re + 1 + 1 ≤ g1.re := a2
    have a8' : ∀ x, x ∈ flattenNeed h0 ∨ x ∈ flattenNeed h1 → g.re + 1 + 1 ≤ x ∧ x < g1.re := a8
    refine ⟨by have e := b1; rw [a1] at e; exact e, by omega, Shape.both _ _ a3 b3, Shape.both _ _ a4 b4, ?_, ?_, ?_, ?_⟩
    · show (g.re :: (flattenNeed h0 ++ flattenNeed t0)).Nodup
      rw [List.nodup_cons, List.nodup_append]
      refine ⟨fun hx => ?_, a5, b5, fun x hx y hy e => ?_⟩
      · rcases List.mem_append.1 hx with hx | hx
        · have := (a8' _ (Or.inl hx)).1; omega
        · have := (b8 _ (Or.inl hx)).1; omega
      · have := (a8' x (Or.inl hx)).2
        have := (b8 y (Or.inl hy)).1
        omega
    · show ((g.re + 1) :: (flattenNeed h1 ++ flattenNeed t1)).Nodup
      rw [List.nodup_cons, List.nodup_append]
      refine ⟨fun hx => ?_, a6, b6, fun x hx y hy e => ?_⟩
      · rcases List.mem_append.1 hx with hx | hx
        · have := (a8' _ (Or.inr hx)).1; omega
        · have := (b8 _ (Or.inr hx)).1; omega
      · have := (a8' x (Or.inr hx)).2
        have := (b8 y (Or.inr hy)).1
        omega
    · intro x hx hx'
      simp only [flattenNeed, List.mem_cons, List.mem_append] at hx hx'
      rcases hx with hx | hx | hx <;> rcases hx' with hx' | hx' | hx'
      · omega
      · have := (a8' x (Or.inr hx')).1; omega
      · have := (b8 x (Or.inr hx')).1; omega
      · have := (a8' x (Or.inl hx)).1; omega
      · exact a7 x hx hx'
      · have := (a8' x (Or.inl hx)).2
        have := (b8 x (Or.inr hx')).1
        omega
      · have := (b8 x (Or.inl hx)).1; omega
      · have := (b8 x (Or.inl hx)).1
        have := (a8' x (Or.inr hx')).2
        omega
      · exact b7 x hx hx'
    · intro x hx
      simp only [flattenNeed, List.mem_cons, List.mem_append] at hx
      rcases hx with (hx | hx | hx) | (hx | hx | hx)
      · omega
      · have := a8' x (Or.inl hx); omega
      · have := b8 x (Or.inl hx); omega
      · omega
      · have := a8' x (Or.inr hx); omega
      · have := b8 x (Or.inr hx); omega

  | Need.lax gg rr hh tt, g, g', n0, n1, h => by
    simp only [forkNeedGo] at h
    obtain ⟨x0, s1, e01, h⟩ := bindC_some h
    have e01' : some (g.re, { g with re := g.re + 1 }) = some (x0, s1) := e01
    cases e01'
    obtain ⟨x1, s2, e02, h⟩ := bindC_some h
    have e02' : some (g.re + 1, { g with re := g.re + 1 + 1 }) = some (x1, s2) := e02
    cases e02'
    obtain ⟨x2, s3, e03, h⟩ := bindC_some h
    have e03' : some (g.re + 1 + 1, { g with re := g.re + 1 + 1 + 1 }) = some (x2, s3) := e03
    cases e03'
    obtain ⟨x3, s4, e04, h⟩ := bindC_some h
    have e04' : some (g.re + 1 + 1 + 1, { g with re := g.re + 1 + 1 + 1 + 1 }) = some (x3, s4) := e04
    cases e04'
    obtain ⟨⟨h0, h1⟩, g1, e1, h⟩ := bindC_some h
    obtain ⟨⟨t0, t1⟩, g2, e2, h⟩ := bindC_some h
    have h' : some ((Need.lax g.re (g.re + 1 + 1) h0 t0, Need.lax (g.re + 1) (g.re + 1 + 1 + 1) h1 t1), g2) =
        some ((n0, n1), g') := h
    cases h'
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := forkNeedGo_sem hh _ g1 h0 h1 e1
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := forkNeedGo_sem tt g1 _ t0 t1 e2
    have a2' : g.re + 4 ≤ g1.re := a2
    have a8' : ∀ x, x ∈ flattenNeed h0 ∨ x ∈ flattenNeed h1 → g.re + 4 ≤ x ∧ x < g1.re := a8
    obtain ⟨c1, c2, c3, c4⟩ := fork_fresh_lax a2' b2 a5 a6 a7 a8' b5 b6 b7 b8
    exact ⟨by have e := b1; rw [a1] at e; exact e, by omega, Shape.lax _ _ _ _ a3 b3, Shape.lax _ _ _ _ a4 b4,
      c1, c2, c3, c4⟩

theorem Shape.length : ∀ {a b : Need}, Shape a b → (flattenNeed a).length = (flattenNeed b).length
  | _, _, Shape.none => rfl
  | _, _, Shape.this _ _ => rfl
  | _, _, Shape.pair sp sq => by simp only [flattenNeed, List.length_append, sp.length, sq.length]
  | _, _, Shape.both _ _ sh st => by simp only [flattenNeed, List.length_cons, List.length_append, sh.length, st.length]
  | _, _, Shape.lax _ _ _ _ sh st => by
    simp only [flattenNeed, List.length_cons, List.length_append, sh.length, st.length]

theorem Shape.fits : ∀ {a b : Need}, Shape a b → ∀ v, fits a v = fits b v
  | _, _, Shape.none, v => by cases v <;> rfl
  | _, _, Shape.this _ _, v => by cases v <;> rfl
  | _, _, Shape.pair _ _, Noun.atom _ => rfl
  | _, _, Shape.pair sp sq, Noun.cell c d => by simp only [RunSpec.fits, sp.fits c, sq.fits d]
  | _, _, Shape.both _ _ _ _, Noun.atom _ => rfl
  | _, _, Shape.both _ _ sh st, Noun.cell c d => by simp only [RunSpec.fits, sh.fits c, st.fits d]
  | _, _, Shape.lax _ _ _ _ _ _, v => by cases v <;> rfl

/-! ## 2. Registers that hold the parts of a noun -/

/-- Every register of the list holds a noun. -/
def Defd (xs : List Nat) (m : Regs) : Prop := ∀ x ∈ xs, ∃ u, HoonMap.get m x = some (some u)

/-- The registers of the need hold the parts of the noun.  A `%lax` part is met as (LAX) says: every register of
it holds a noun, and either the flag holds 0 and the register the noun, or the flag holds 1, the noun is a cell
and the parts are met for its head and its tail. -/
def Holds : Need → Noun → Regs → Prop
  | Need.none, _, _ => True
  | Need.this r, v, m => HoonMap.get m r = some (some v)
  | Need.pair p q, Noun.cell a b, m => Holds p a m ∧ Holds q b m
  | Need.pair _ _, Noun.atom _, _ => False
  | Need.both r h t, Noun.cell a b, m =>
      HoonMap.get m r = some (some (Noun.cell a b)) ∧ Holds h a m ∧ Holds t b m
  | Need.both _ _ _, Noun.atom _, _ => False
  | Need.lax g r h t, Noun.cell a b, m =>
      Defd (g :: r :: (flattenNeed h ++ flattenNeed t)) m ∧
      ((HoonMap.get m g = some (some (A 0)) ∧ HoonMap.get m r = some (some (Noun.cell a b))) ∨
        (HoonMap.get m g = some (some (A 1)) ∧ Holds h a m ∧ Holds t b m))
  | Need.lax g r h t, Noun.atom k, m =>
      Defd (g :: r :: (flattenNeed h ++ flattenNeed t)) m ∧
      HoonMap.get m g = some (some (A 0)) ∧ HoonMap.get m r = some (some (Noun.atom k))

theorem Defd.congr {xs : List Nat} {m m' : Regs} (h : Defd xs m)
    (e : ∀ x ∈ xs, HoonMap.get m' x = HoonMap.get m x) : Defd xs m' :=
  fun x hx => by rw [e x hx]; exact h x hx

theorem Holds.congr : ∀ (n : Need) (v : Noun) (m m' : Regs),
    (∀ x ∈ flattenNeed n, HoonMap.get m' x = HoonMap.get m x) → Holds n v m → Holds n v m'
  | Need.none, _, _, _, _, _ => trivial
  | Need.this r, v, m, m', h, hh => by
    show HoonMap.get m' r = some (some v)
    rw [h r (by simp [flattenNeed])]; exact hh
  | Need.pair p q, Noun.cell a b, m, m', h, hh =>
    ⟨Holds.congr p a m m' (fun x hx => h x (by simp [flattenNeed, hx])) hh.1,
      Holds.congr q b m m' (fun x hx => h x (by simp [flattenNeed, hx])) hh.2⟩
  | Need.pair _ _, Noun.atom _, _, _, _, hh => hh.elim
  | Need.both r hd tl, Noun.cell a b, m, m', h, hh =>
    ⟨by rw [h r (by simp [flattenNeed])]; exact hh.1,
      Holds.congr hd a m m' (fun x hx => h x (by simp [flattenNeed, hx])) hh.2.1,
      Holds.congr tl b m m' (fun x hx => h x (by simp [flattenNeed, hx])) hh.2.2⟩
  | Need.both _ _ _, Noun.atom _, _, _, _, hh => hh.elim
  | Need.lax g r hd tl, Noun.cell a b, m, m', h, hh =>
    ⟨hh.1.congr h, hh.2.elim
      (fun w => Or.inl ⟨by rw [h g (by simp [flattenNeed])]; exact w.1, by rw [h r (by simp [flattenNeed])]; exact w.2⟩)
      (fun w => Or.inr ⟨by rw [h g (by simp [flattenNeed])]; exact w.1,
        Holds.congr hd a m m' (fun x hx => h x (by simp [flattenNeed, hx])) w.2.1,
        Holds.congr tl b m m' (fun x hx => h x (by simp [flattenNeed, hx])) w.2.2⟩)⟩
  | Need.lax g r hd tl, Noun.atom k, m, m', h, hh =>
    ⟨hh.1.congr h, by rw [h g (by simp [flattenNeed])]; exact hh.2.1, by rw [h r (by simp [flattenNeed])]; exact hh.2.2⟩

/-- Every register of a need that holds the parts of a noun holds a noun. -/
theorem Holds.defd : ∀ (n : Need) (v : Noun) (m : Regs), Holds n v m → Defd (flattenNeed n) m
  | Need.none, _, _, _ => fun x hx => by simp [flattenNeed] at hx
  | Need.this r, v, m, h => fun x hx => by
    simp only [flattenNeed, List.mem_singleton] at hx
    subst hx; exact ⟨v, h⟩
  | Need.pair p q, Noun.cell a b, m, h => fun x hx => by
    simp only [flattenNeed, List.mem_append] at hx
    rcases hx with hx | hx
    · exact Holds.defd p a m h.1 x hx
    · exact Holds.defd q b m h.2 x hx
  | Need.pair _ _, Noun.atom _, _, h => h.elim
  | Need.both r hd tl, Noun.cell a b, m, h => fun x hx => by
    simp only [flattenNeed, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | hx | hx
    · exact ⟨_, h.1⟩
    · exact Holds.defd hd a m h.2.1 x hx
    · exact Holds.defd tl b m h.2.2 x hx
  | Need.both _ _ _, Noun.atom _, _, h => h.elim
  | Need.lax _ _ _ _, Noun.cell _ _, _, h => h.1
  | Need.lax _ _ _ _, Noun.atom _, _, h => h.1

/-- A noun whose parts the registers of a need hold has the parts that the need names. -/
theorem Holds.fits : ∀ (n : Need) (v : Noun) (m : Regs), Holds n v m → fits n v = true
  | Need.none, v, _, _ => by cases v <;> rfl
  | Need.this _, v, _, _ => by cases v <;> rfl
  | Need.pair p q, Noun.cell a b, m, h => by
    simp only [RunSpec.fits, Holds.fits p a m h.1, Holds.fits q b m h.2, Bool.and_self]
  | Need.pair _ _, Noun.atom _, _, h => h.elim
  | Need.both r hd tl, Noun.cell a b, m, h => by
    simp only [RunSpec.fits, Holds.fits hd a m h.2.1, Holds.fits tl b m h.2.2, Bool.and_self]
  | Need.both _ _ _, Noun.atom _, _, h => h.elim
  | Need.lax _ _ _ _, v, _, _ => by cases v <;> rfl

theorem rests_get_mem (d : Nat → Noun) : ∀ (rs : List Nat) (m : Regs) (x : Nat), x ∈ rs →
    HoonMap.get (rests d rs m) x = some (some (d x))
  | a :: rs, m, x, hx => by
    show HoonMap.get (rests d rs (HoonMap.put m a (some (d a)))) x = _
    by_cases hin : x ∈ rs
    · exact rests_get_mem d rs _ x hin
    · rcases List.mem_cons.1 hx with rfl | hx
      · rw [rests_get d rs _ x hin, HoonMap.get_put, if_pos rfl]
      · exact (hin hx).elim

/-- A `%lax` part met whole: what its registers hold. -/
theorem fillWhole_vals (d : Nat → Noun) (g r : Nat) (h t : Need) (v : Noun) (m : Regs)
    (hnd : (g :: r :: (flattenNeed h ++ flattenNeed t)).Nodup) :
    HoonMap.get (fillWhole d g r h t v m) g = some (some (A 0)) ∧
    HoonMap.get (fillWhole d g r h t v m) r = some (some v) ∧
    ∀ x ∈ flattenNeed h ++ flattenNeed t, HoonMap.get (fillWhole d g r h t v m) x = some (some (d x)) := by
  rw [List.nodup_cons, List.nodup_cons] at hnd
  obtain ⟨hg, hr, _⟩ := hnd
  unfold fillWhole
  refine ⟨?_, ?_, fun x hx => rests_get_mem d _ _ x hx⟩
  · rw [rests_get d _ _ g (fun e => hg (by simp [e])), HoonMap.get_put, if_neg (fun e => hg (by simp [e])),
      HoonMap.get_put, if_pos rfl]
  · rw [rests_get d _ _ r hr, HoonMap.get_put, if_pos rfl]

theorem fillWhole_defd (d : Nat → Noun) (g r : Nat) (h t : Need) (v : Noun) (m : Regs)
    (hnd : (g :: r :: (flattenNeed h ++ flattenNeed t)).Nodup) :
    Defd (g :: r :: (flattenNeed h ++ flattenNeed t)) (fillWhole d g r h t v m) := by
  obtain ⟨a, b, c⟩ := fillWhole_vals d g r h t v m hnd
  intro x hx
  rcases List.mem_cons.1 hx with rfl | hx
  · exact ⟨_, a⟩
  · rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨_, b⟩
    · exact ⟨_, c x hx⟩

/-- A need that names no register twice holds the parts of the noun it was filled from, in any form. -/
theorem holds_fill (f : Form) : ∀ (n : Need) (v : Noun) (m m1 : Regs), fillNeed f n v m = some m1 →
    (flattenNeed n).Nodup → Holds n v m1
  | Need.none, _, _, _, _, _ => trivial
  | Need.this r, v, m, m1, h, _ => by
    rw [fillNeed_this] at h
    cases h
    show HoonMap.get (HoonMap.put m r (some v)) r = some (some v)
    rw [HoonMap.get_put, if_pos rfl]
  | Need.pair p q, Noun.cell a b, m, m1, h, hnd => by
    have hnd' : (flattenNeed p ++ flattenNeed q).Nodup := hnd
    rw [List.nodup_append] at hnd'
    simp only [fillNeed] at h
    cases e : fillNeed f p a m with
    | none => rw [e] at h; cases h
    | some mp =>
      rw [e] at h
      have h' : fillNeed f q b mp = some m1 := h
      exact ⟨Holds.congr p a mp m1 (fun x hx => fillNeed_get f q b mp m1 h' x (fun hq => hnd'.2.2 x hx x hq rfl))
        (holds_fill f p a m mp e hnd'.1), holds_fill f q b mp m1 h' hnd'.2.1⟩
  | Need.pair _ _, Noun.atom _, _, _, h, _ => by simp [fillNeed] at h
  | Need.both r hd tl, Noun.cell a b, m, m1, h, hnd => by
    have hnd' : (r :: (flattenNeed hd ++ flattenNeed tl)).Nodup := hnd
    rw [List.nodup_cons, List.nodup_append] at hnd'
    obtain ⟨hr, hnh, hnt, hht⟩ := hnd'
    simp only [fillNeed] at h
    cases e : fillNeed f hd a (HoonMap.put m r (some (Noun.cell a b))) with
    | none => rw [e] at h; cases h
    | some mp =>
      rw [e] at h
      have h' : fillNeed f tl b mp = some m1 := h
      refine ⟨?_, Holds.congr hd a mp m1 (fun x hx => fillNeed_get f tl b mp m1 h' x (fun hq => hht x hx x hq rfl))
        (holds_fill f hd a _ mp e hnh), holds_fill f tl b mp m1 h' hnt⟩
      rw [fillNeed_get f tl b mp m1 h' r (fun hq => hr (by simp [hq])),
        fillNeed_get f hd a _ mp e r (fun hq => hr (by simp [hq])), HoonMap.get_put, if_pos rfl]
  | Need.both _ _ _, Noun.atom _, _, _, h, _ => by simp [fillNeed] at h
  | Need.lax g r hd tl, Noun.atom k, m, m1, h, hnd => by
    have h' : some (fillWhole f.rest g r hd tl (Noun.atom k) m) = some m1 := h
    cases h'
    obtain ⟨a, b, _⟩ := fillWhole_vals f.rest g r hd tl (Noun.atom k) m hnd
    exact ⟨fillWhole_defd f.rest g r hd tl _ m hnd, a, b⟩
  | Need.lax g r hd tl, Noun.cell a b, m, m1, h, hnd => by
    rw [fillNeed_lax_cell] at h
    split at h
    · cases h
      obtain ⟨a', b', _⟩ := fillWhole_vals f.rest g r hd tl (Noun.cell a b) m hnd
      exact ⟨fillWhole_defd f.rest g r hd tl _ m hnd, Or.inl ⟨a', b'⟩⟩
    · have hnd' : (g :: r :: (flattenNeed hd ++ flattenNeed tl)).Nodup := hnd
      rw [List.nodup_cons, List.nodup_cons, List.nodup_append] at hnd'
      obtain ⟨hg, hr, hnh, hnt, hht⟩ := hnd'
      cases e : fillNeed f hd a (HoonMap.put (HoonMap.put m g (some (A 1))) r (some (f.rest r))) with
      | none => rw [e] at h; cases h
      | some mp =>
        rw [e] at h
        have h' : fillNeed f tl b mp = some m1 := h
        have hh : Holds hd a m1 := Holds.congr hd a mp m1
          (fun x hx => fillNeed_get f tl b mp m1 h' x (fun hq => hht x hx x hq rfl)) (holds_fill f hd a _ mp e hnh)
        have ht : Holds tl b m1 := holds_fill f tl b mp m1 h' hnt
        have eg : HoonMap.get m1 g = some (some (A 1)) := by
          rw [fillNeed_get f tl b mp m1 h' g (fun hq => hg (by simp [hq])),
            fillNeed_get f hd a _ mp e g (fun hq => hg (by simp [hq])), HoonMap.get_put,
            if_neg (fun e => hg (by simp [e])), HoonMap.get_put, if_pos rfl]
        have er : HoonMap.get m1 r = some (some (f.rest r)) := by
          rw [fillNeed_get f tl b mp m1 h' r (fun hq => hr (by simp [hq])),
            fillNeed_get f hd a _ mp e r (fun hq => hr (by simp [hq])), HoonMap.get_put, if_pos rfl]
        refine ⟨fun x hx => ?_, Or.inr ⟨eg, hh, ht⟩⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨_, eg⟩
        · rcases List.mem_cons.1 hx with rfl | hx
          · exact ⟨_, er⟩
          · rcases List.mem_append.1 hx with hx | hx
            · exact Holds.defd hd a m1 hh x hx
            · exact Holds.defd tl b m1 ht x hx

/-- The form that a store shows: a `%lax` part is whole where its flag holds 0, and the registers of the form not
taken hold what they hold. -/
def formOf (m : Regs) : Form :=
  ⟨fun g => decide (HoonMap.get m g = some (some (A 0))),
   fun x => match HoonMap.get m x with
     | some (some u) => u
     | _ => A 0⟩

theorem formOf_rest {m : Regs} {x : Nat} {u : Noun} (h : HoonMap.get m x = some (some u)) : (formOf m).rest x = u := by
  show (match HoonMap.get m x with | some (some u) => u | _ => A 0) = u
  rw [h]

theorem formOf_rest_get {m : Regs} {x : Nat} (h : ∃ u, HoonMap.get m x = some (some u)) :
    some (some ((formOf m).rest x)) = HoonMap.get m x := by
  obtain ⟨u, hu⟩ := h
  rw [formOf_rest hu, hu]

/-- A `%lax` part that a store holds whole, filled whole in the form of the store: the same registers. -/
theorem whole_form (g r : Nat) (hd tl : Need) (v : Noun) (m2 m : Regs)
    (hdf : Defd (g :: r :: (flattenNeed hd ++ flattenNeed tl)) m2) (hg : HoonMap.get m2 g = some (some (A 0)))
    (hr : HoonMap.get m2 r = some (some v)) (hnd : (g :: r :: (flattenNeed hd ++ flattenNeed tl)).Nodup) :
    ∀ x ∈ g :: r :: (flattenNeed hd ++ flattenNeed tl),
      HoonMap.get (fillWhole (formOf m2).rest g r hd tl v m) x = HoonMap.get m2 x := by
  obtain ⟨a, b, c⟩ := fillWhole_vals (formOf m2).rest g r hd tl v m hnd
  intro x hx
  rcases List.mem_cons.1 hx with rfl | hx'
  · rw [a, hg]
  · rcases List.mem_cons.1 hx' with rfl | hx''
    · rw [b, hr]
    · rw [c x hx'']
      exact formOf_rest_get (hdf x hx)

/-- **A need that a store holds is the need filled in the form of the store**: the registers of the need are the
same after. -/
theorem holds_form : ∀ (n : Need) (v : Noun) (m2 m m1 : Regs), Holds n v m2 → (flattenNeed n).Nodup →
    fillNeed (formOf m2) n v m = some m1 → ∀ x ∈ flattenNeed n, HoonMap.get m1 x = HoonMap.get m2 x
  | Need.none, _, _, _, _, _, _, _ => fun x hx => by simp [flattenNeed] at hx
  | Need.this r, v, m2, m, m1, hh, _, h => fun x hx => by
    rw [fillNeed_this] at h
    cases h
    simp only [flattenNeed, List.mem_singleton] at hx
    subst hx
    rw [HoonMap.get_put, if_pos rfl]
    exact hh.symm
  | Need.pair p q, Noun.cell a b, m2, m, m1, hh, hnd, h => fun x hx => by
    have hnd' : (flattenNeed p ++ flattenNeed q).Nodup := hnd
    rw [List.nodup_append] at hnd'
    simp only [fillNeed] at h
    cases e : fillNeed (formOf m2) p a m with
    | none => rw [e] at h; cases h
    | some mp =>
      rw [e] at h
      have h' : fillNeed (formOf m2) q b mp = some m1 := h
      simp only [flattenNeed, List.mem_append] at hx
      rcases hx with hx | hx
      · rw [fillNeed_get _ q b mp m1 h' x (fun hq => hnd'.2.2 x hx x hq rfl)]
        exact holds_form p a m2 m mp hh.1 hnd'.1 e x hx
      · exact holds_form q b m2 mp m1 hh.2 hnd'.2.1 h' x hx
  | Need.pair _ _, Noun.atom _, _, _, _, hh, _, _ => hh.elim
  | Need.both r hd tl, Noun.cell a b, m2, m, m1, hh, hnd, h => fun x hx => by
    have hnd' : (r :: (flattenNeed hd ++ flattenNeed tl)).Nodup := hnd
    rw [List.nodup_cons, List.nodup_append] at hnd'
    obtain ⟨hr, hnh, hnt, hht⟩ := hnd'
    simp only [fillNeed] at h
    cases e : fillNeed (formOf m2) hd a (HoonMap.put m r (some (Noun.cell a b))) with
    | none => rw [e] at h; cases h
    | some mp =>
      rw [e] at h
      have h' : fillNeed (formOf m2) tl b mp = some m1 := h
      simp only [flattenNeed, List.mem_cons, List.mem_append] at hx
      rcases hx with rfl | hx | hx
      · rw [fillNeed_get _ tl b mp m1 h' x (fun hq => hr (by simp [hq])),
          fillNeed_get _ hd a _ mp e x (fun hq => hr (by simp [hq])), HoonMap.get_put, if_pos rfl]
        exact hh.1.symm
      · rw [fillNeed_get _ tl b mp m1 h' x (fun hq => hht x hx x hq rfl)]
        exact holds_form hd a m2 _ mp hh.2.1 hnh e x hx
      · exact holds_form tl b m2 mp m1 hh.2.2 hnt h' x hx
  | Need.both _ _ _, Noun.atom _, _, _, _, hh, _, _ => hh.elim
  | Need.lax g r hd tl, Noun.atom k, m2, m, m1, hh, hnd, h => by
    have h' : some (fillWhole (formOf m2).rest g r hd tl (Noun.atom k) m) = some m1 := h
    cases h'
    exact whole_form g r hd tl _ m2 m hh.1 hh.2.1 hh.2.2 hnd
  | Need.lax g r hd tl, Noun.cell a b, m2, m, m1, hh, hnd, h => by
    rw [fillNeed_lax_cell] at h
    rcases hh.2 with ⟨hg, hr⟩ | ⟨hg, hh1, hh2⟩
    · have hw : (formOf m2).isWhole g = true := decide_eq_true hg
      rw [if_pos (Or.inl hw)] at h
      cases h
      exact whole_form g r hd tl _ m2 m hh.1 hg hr hnd
    · have hw : ¬((formOf m2).isWhole g = true) := by
        show ¬(decide (HoonMap.get m2 g = some (some (A 0))) = true)
        rw [decide_eq_true_eq, hg]
        intro e; cases e
      rw [if_neg (by
        rw [Holds.fits hd a m2 hh1, Holds.fits tl b m2 hh2]
        intro e
        rcases e with e | e
        · exact hw e
        · exact e ⟨rfl, rfl⟩)] at h
      have hnd' : (g :: r :: (flattenNeed hd ++ flattenNeed tl)).Nodup := hnd
      rw [List.nodup_cons, List.nodup_cons, List.nodup_append] at hnd'
      obtain ⟨hgn, hrn, hnh, hnt, hht⟩ := hnd'
      cases e : fillNeed (formOf m2) hd a (HoonMap.put (HoonMap.put m g (some (A 1))) r (some ((formOf m2).rest r))) with
      | none => rw [e] at h; cases h
      | some mp =>
        rw [e] at h
        have h' : fillNeed (formOf m2) tl b mp = some m1 := h
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx'
        · rw [fillNeed_get _ tl b mp m1 h' x (fun hq => hgn (by simp [hq])),
            fillNeed_get _ hd a _ mp e x (fun hq => hgn (by simp [hq])), HoonMap.get_put,
            if_neg (fun e => hgn (by simp [e])), HoonMap.get_put, if_pos rfl, hg]
        · rcases List.mem_cons.1 hx' with rfl | hx''
          · rw [fillNeed_get _ tl b mp m1 h' x (fun hq => hrn (by simp [hq])),
              fillNeed_get _ hd a _ mp e x (fun hq => hrn (by simp [hq])), HoonMap.get_put, if_pos rfl]
            exact formOf_rest_get (hh.1 x hx)
          · rcases List.mem_append.1 hx'' with hx3 | hx3
            · rw [fillNeed_get _ tl b mp m1 h' x (fun hq => hht x hx3 x hq rfl)]
              exact holds_form hd a m2 _ mp hh1 hnh e x hx3
            · exact holds_form tl b m2 mp m1 hh2 hnt h' x hx3

/-- **A store that holds a need and is another store elsewhere is that store with the need filled** in the form
that it shows. -/
theorem holds_refill (n : Need) (v : Noun) (m2 m : Regs) (hh : Holds n v m2) (hnd : (flattenNeed n).Nodup)
    (hfr : ∀ x, x ∉ flattenNeed n → HoonMap.get m2 x = HoonMap.get m x) :
    ∃ m1, fillNeed (formOf m2) n v m = some m1 ∧ ∀ x, HoonMap.get m1 x = HoonMap.get m2 x := by
  have hs := fillNeed_isSome (formOf m2) n v m
  rw [Holds.fits n v m2 hh] at hs
  cases e : fillNeed (formOf m2) n v m with
  | none => rw [e] at hs; cases hs
  | some m1 =>
    refine ⟨m1, rfl, fun x => ?_⟩
    by_cases hx : x ∈ flattenNeed n
    · exact holds_form n v m2 m m1 hh hnd e x hx
    · rw [fillNeed_get _ n v m m1 e x hx, hfr x hx]

/-! ### The pass -/

/-- The registers `ys` of one store hold what the registers `xs` of another hold, one by one. -/
inductive Par (m m2 : Regs) : List Nat → List Nat → Prop
  | nil : Par m m2 [] []
  | cons {x y : Nat} {xs ys : List Nat} : HoonMap.get m2 y = HoonMap.get m x → Par m m2 xs ys →
      Par m m2 (x :: xs) (y :: ys)

theorem Par.mono {m m' m2 : Regs} : ∀ {xs ys : List Nat}, Par m' m2 xs ys →
    (∀ w ∈ xs, HoonMap.get m' w = HoonMap.get m w) → Par m m2 xs ys
  | _, _, Par.nil, _ => Par.nil
  | _, _, Par.cons e h, hm => Par.cons (e.trans (hm _ (by simp))) (Par.mono h (fun w hw => hm w (by simp [hw])))

theorem Par.split {m m2 : Regs} : ∀ {xs ys xs' ys' : List Nat}, Par m m2 (xs ++ xs') (ys ++ ys') →
    xs.length = ys.length → Par m m2 xs ys ∧ Par m m2 xs' ys'
  | [], [], _, _, h, _ => ⟨Par.nil, h⟩
  | x :: xs, y :: ys, _, _, h, hl => by
    cases h with
    | cons e h' =>
      obtain ⟨a, b⟩ := Par.split h' (by simpa using hl)
      exact ⟨Par.cons e a, b⟩
  | [], _ :: _, _, _, _, hl => by cases hl
  | _ :: _, [], _, _, _, hl => by cases hl

theorem Par.defd {m m2 : Regs} : ∀ {xs ys : List Nat}, Par m m2 xs ys → Defd xs m → Defd ys m2
  | _, _, Par.nil, _ => fun x hx => by cases hx
  | _, _, Par.cons e h, hd => fun z hz => by
    rcases List.mem_cons.1 hz with rfl | hz
    · rw [e]; exact hd _ (by simp)
    · exact Par.defd h (fun w hw => hd w (by simp [hw])) z hz

/-- Registers that hold what the registers of a need of the same shape hold: they hold the parts of the same
noun. -/
theorem Holds.par {m m2 : Regs} : ∀ {n0 ned : Need}, Shape n0 ned → ∀ (v : Noun),
    Par m m2 (flattenNeed n0) (flattenNeed ned) → Holds n0 v m → Holds ned v m2
  | _, _, Shape.none, _, _, _ => trivial
  | _, _, Shape.this a b, v, hp, hh => by
    cases hp with
    | cons e _ => show HoonMap.get m2 b = some (some v); rw [e]; exact hh
  | _, _, Shape.pair _ _, Noun.atom _, _, hh => hh.elim
  | _, _, Shape.pair sp sq, Noun.cell c d, hp, hh => by
    obtain ⟨p1, p2⟩ := Par.split hp sp.length
    exact ⟨Holds.par sp c p1 hh.1, Holds.par sq d p2 hh.2⟩
  | _, _, Shape.both _ _ _ _, Noun.atom _, _, hh => hh.elim
  | _, _, Shape.both a b sh st, Noun.cell c d, hp, hh => by
    cases hp with
    | cons e hp' =>
      obtain ⟨p1, p2⟩ := Par.split hp' sh.length
      exact ⟨by rw [e]; exact hh.1, Holds.par sh c p1 hh.2.1, Holds.par st d p2 hh.2.2⟩
  | _, _, Shape.lax g0 r0 g r sh st, Noun.atom k, hp, hh => by
    have hdf := Par.defd hp hh.1
    cases hp with
    | cons e hp' =>
      cases hp' with
      | cons e' _ => exact ⟨hdf, by rw [e]; exact hh.2.1, by rw [e']; exact hh.2.2⟩
  | _, _, Shape.lax g0 r0 g r sh st, Noun.cell c d, hp, hh => by
    have hdf := Par.defd hp hh.1
    cases hp with
    | cons e hp' =>
      cases hp' with
      | cons e' hp'' =>
        obtain ⟨p1, p2⟩ := Par.split hp'' sh.length
        refine ⟨hdf, hh.2.elim (fun w => Or.inl ⟨by rw [e]; exact w.1, by rw [e']; exact w.2⟩)
          (fun w => Or.inr ⟨by rw [e]; exact w.1, Holds.par sh c p1 w.2.1, Holds.par st d p2 w.2.2⟩)⟩

/-- The loop of `+eval-pass` over registers that hold nouns, then more: the parameters hold what the registers
held, nothing else changes, and the rest is passed. -/
theorem pass_list : ∀ (xs ys : List Nat) (as' : List (Option Nat)) (ps' : List Nat) (m : Regs),
    xs.length = ys.length → Defd xs m → (∀ x ∈ xs, x ∉ ys) → ys.Nodup →
    ∃ m2, evalPassLoop (xs.map some ++ as') (ys ++ ps') m = evalPassLoop as' ps' m2 ∧ Par m m2 xs ys ∧
      ∀ z, z ∉ ys → HoonMap.get m2 z = HoonMap.get m z
  | [], [], _, _, m, _, _, _, _ => ⟨m, rfl, Par.nil, fun _ _ => rfl⟩
  | [], _ :: _, _, _, _, hl, _, _, _ => by cases hl
  | _ :: _, [], _, _, _, hl, _, _, _ => by cases hl
  | x :: xs, y :: ys, as', ps', m, hl, hd, hdis, hnd => by
    obtain ⟨u, hu⟩ := hd x (by simp)
    rw [List.nodup_cons] at hnd
    have hput : ∀ z, z ≠ y → HoonMap.get (HoonMap.put m y (some u)) z = HoonMap.get m z :=
      fun z hz => by rw [HoonMap.get_put, if_neg hz]
    have hxy : ∀ w ∈ xs, w ≠ y := fun w hw e => hdis w (by simp [hw]) (by simp [e])
    obtain ⟨m2, e2, p2, f2⟩ := pass_list xs ys as' ps' (HoonMap.put m y (some u)) (by simpa using hl)
      (fun w hw => by rw [hput w (hxy w hw)]; exact hd w (by simp [hw]))
      (fun w hw hw' => hdis w (by simp [hw]) (by simp [hw'])) hnd.2
    refine ⟨m2, ?_, Par.cons ?_ ?_, fun z hz => ?_⟩
    · show (move x y m).bind (evalPassLoop _ _) = _
      unfold move
      rw [hu]
      exact e2
    · rw [f2 y hnd.1, HoonMap.get_put, if_pos rfl, hu]
    · exact Par.mono p2 (fun w hw => hput w (hxy w hw))
    · rw [f2 z (fun h => hz (by simp [h])), hput z (fun e => hz (by simp [e]))]

/-- **The pass at the join**: the registers of a copy that hold the parts of a noun, passed to the parameters of
the join: the need holds the parts of the noun after, and nothing else changes. -/
theorem pass_need {n0 ned : Need} (hs : Shape n0 ned) (v : Noun) (m : Regs) (hh : Holds n0 v m)
    (hd : ∀ x ∈ flattenNeed n0, x ∉ flattenNeed ned) (hnd : (flattenNeed ned).Nodup) :
    ∃ m2, evalPass ((flattenNeed n0).map some) (flattenNeed ned) m = some m2 ∧ Holds ned v m2 ∧
      ∀ z, z ∉ flattenNeed ned → HoonMap.get m2 z = HoonMap.get m z := by
  obtain ⟨m2, e2, p2, f2⟩ := pass_list (flattenNeed n0) (flattenNeed ned) [] [] m hs.length
    (Holds.defd n0 v m hh) hd hnd
  simp only [List.append_nil] at e2
  refine ⟨m2, ?_, Holds.par hs v p2 hh, f2⟩
  unfold evalPass
  split
  · rw [e2]; rfl
  · rename_i hneg
    exfalso
    apply hneg
    rw [List.all_eq_true]
    intro a ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
    simpa using hd x hx

/-- Two needs of one shape are filled from the same nouns. -/
theorem shape_isSome {n0 ned : Need} (hs : Shape n0 ned) (f0 f : Form) (v : Noun) (m m' : Regs) :
    (fillNeed f0 n0 v m).isSome = (fillNeed f ned v m').isSome := by
  rw [fillNeed_isSome, fillNeed_isSome, hs.fits v]

/-- A need on registers from `N` up leaves a store as it is below `N`. -/
theorem fillNeed_above {N : Nat} (f : Form) (n : Need) (v : Noun) (m m1 : Regs) (h : fillNeed f n v m = some m1)
    (hn : ∀ x ∈ flattenNeed n, N ≤ x) : Agree N m m1 := by
  intro x hx
  exact fillNeed_get f n v m m1 h x (fun hx' => by have := hn x hx'; omega)

/-! ## 3. The entry of a copy against the entry of the need -/

/-- **The request of a copy and the pass, against the request of the need**, each followed by requests `RS`
apart from both in registers.  For the form `f0` of the copy's request there is a form of the need's request, the
one that the store shows after the pass, such that: where the need's side cannot be honoured, the copy's side
cannot.  Where it gives a store, the copy's side gives one, the pass succeeds, and the store after the pass agrees
with it below `N`. -/
theorem join_entry {N : Nat} {n0 ned : Need} (hs : Shape n0 ned) (lok : LS) (v : Noun) (o0 t : Nat) (f0 : Form)
    (RS : List Req) (m : Regs) (hnd0 : (flattenNeed n0).Nodup) (hnd : (flattenNeed ned).Nodup)
    (h0 : ∀ x ∈ flattenNeed n0, N ≤ x) (hned : ∀ x ∈ flattenNeed ned, x < N)
    (hRS : ∀ q ∈ RS, ∀ x ∈ flattenNeed q.sur.ned, x < N ∧ x ∉ flattenNeed ned) :
    ∃ f : Form,
    (fills m (⟨t, ⟨ned, lok⟩, v, f⟩ :: RS) = none ∧ fills m (⟨o0, ⟨n0, lok⟩, v, f0⟩ :: RS) = none) ∨
    ∃ a1 m1 m2, fills m (⟨t, ⟨ned, lok⟩, v, f⟩ :: RS) = some a1 ∧ fills m (⟨o0, ⟨n0, lok⟩, v, f0⟩ :: RS) = some m1 ∧
      evalPass ((flattenNeed n0).map some) (flattenNeed ned) m1 = some m2 ∧ Agree N a1 m2 := by
  have hdis : ∀ x ∈ flattenNeed n0, x ∉ flattenNeed ned := fun x hx hx' => by
    have := h0 x hx; have := hned x hx'; omega
  -- the need's side: the riders first
  have hsw : ∀ f : Form, fills m (⟨t, ⟨ned, lok⟩, v, f⟩ :: RS) =
      (fills m RS).bind (fun mB => fillReq mB ⟨t, ⟨ned, lok⟩, v, f⟩) := fun f => by
    have := fills_swap [⟨t, ⟨ned, lok⟩, v, f⟩] RS m (fun q hq e he r hr hr' => by
      simp only [List.mem_singleton] at hq
      subst hq
      exact (hRS e he r hr').2 hr)
    rw [show (⟨t, ⟨ned, lok⟩, v, f⟩ :: RS : List Req) = [⟨t, ⟨ned, lok⟩, v, f⟩] ++ RS from rfl, this, fills_append]
    congr 1; funext mB; exact fills_one mB _
  have hcp : fills m (⟨o0, ⟨n0, lok⟩, v, f0⟩ :: RS) =
      (fillReq m ⟨o0, ⟨n0, lok⟩, v, f0⟩).bind (fun m' => fills m' RS) := fills_cons _ _ _
  by_cases hc : (HoonSet.toList lok).all (fun a => (slot? a v).isSome) = true
  · have eR : ∀ (mm : Regs) (o : Nat) (n : Need) (f : Form), fillReq mm ⟨o, ⟨n, lok⟩, v, f⟩ = fillNeed f n v mm :=
      fun mm o n f => by unfold fillReq; rw [if_pos hc]
    rw [hcp, eR m o0 n0 f0]
    cases eA : fillNeed f0 n0 v m with
    | none =>
      refine ⟨whole, Or.inl ⟨?_, rfl⟩⟩
      rw [hsw]
      cases eB : fills m RS with
      | none => rfl
      | some mB =>
        show fillReq mB ⟨t, ⟨ned, lok⟩, v, whole⟩ = none
        rw [eR mB t ned]
        have := shape_isSome hs f0 whole v m mB
        rw [eA] at this
        cases e : fillNeed whole ned v mB with
        | none => rfl
        | some y => rw [e] at this; cases this
    | some mA =>
      have hAg : Agree N m mA := fillNeed_above f0 n0 v m mA eA h0
      have hHA : Holds n0 v mA := holds_fill f0 n0 v m mA eA hnd0
      have hf := fills_agree RS m mA hAg
      cases eB : fills m RS with
      | none =>
        refine ⟨whole, Or.inl ?_⟩
        rw [hsw, eB]
        cases eB' : fills mA RS with
        | none => exact ⟨rfl, eB'⟩
        | some y => rw [eB, eB'] at hf; exact hf.elim
      | some mB =>
        cases eB' : fills mA RS with
        | none => rw [eB, eB'] at hf; exact hf.elim
        | some mB' =>
          rw [eB, eB'] at hf
          have hHB : Holds n0 v mB' := Holds.congr n0 v mA mB'
            (fun x hx => fills_get RS mA mB' eB' x (fun q hq hx' => by
              have := (hRS q hq x hx').1; have := h0 x hx; omega)) hHA
          obtain ⟨m2, hp, hH2, hfr⟩ := pass_need hs v mB' hHB hdis hnd
          obtain ⟨m1', e1', heq⟩ := holds_refill ned v m2 mB' hH2 hnd hfr
          have hr := FRel.fillNeed (formOf m2) ned v hf
          rw [e1'] at hr
          refine ⟨formOf m2, Or.inr ?_⟩
          rw [hsw, eB]
          cases eC : fillNeed (formOf m2) ned v mB with
          | none => rw [eC] at hr; exact hr.elim
          | some a1 =>
            rw [eC] at hr
            exact ⟨a1, mB', m2, by show fillReq mB ⟨t, ⟨ned, lok⟩, v, formOf m2⟩ = some a1; rw [eR mB t ned]; exact eC,
              eB', hp, fun x hx => (heq x).symm.trans (hr x hx)⟩
  · have eR : ∀ (mm : Regs) (o : Nat) (n : Need) (f : Form), fillReq mm ⟨o, ⟨n, lok⟩, v, f⟩ = none :=
      fun mm o n f => by unfold fillReq; rw [if_neg hc]
    refine ⟨whole, Or.inl ⟨?_, ?_⟩⟩
    · rw [hsw]
      cases fills m RS with
      | none => rfl
      | some mB => exact eR mB t ned whole
    · rw [hcp, eR m o0 n0 f0]; rfl

/-! ## 4. The run across the two blocks -/

/-- A block `[~ ~ %hop j]`: its requests, then the jump. -/
theorem runFrom_hop_block {O : Oracle σ} {scry : Noun} {bl : TM Blob} {rq : List Req} (o : Nat) (j : Jmp)
    (ho : HoonMap.get bl o = some ⟨[], [], Termin.hop j⟩) (st : σ) (m : Regs) (tr : Trace) :
    runFrom O bl rq scry st m tr ⟨[], o⟩ =
      match fills m (rq.filter (·.o == o)) with
      | none => some (Tone.two tr, st)
      | some m1 => runFrom O bl rq scry st m1 tr j := by
  rw [runFrom_eq]
  show (HoonMap.get bl o).bind _ = _
  rw [ho]
  simp only [Option.bind_some]
  rw [blockStep_nopar O scry _ rfl]
  unfold blockRest fills
  cases List.foldlM fillReq m (rq.filter (·.o == o)) <;> rfl

/-- A block `[par ~ %hop j]` with no request at it: the pass, then the jump. -/
theorem runFrom_join_block {O : Oracle σ} {scry : Noun} {bl : TM Blob} {rq : List Req} (b : Nat) (par : List Nat)
    (j : Jmp) (args : List (Option Nat)) (hb : HoonMap.get bl b = some ⟨par, [], Termin.hop j⟩)
    (hrq : rq.filter (·.o == b) = []) (st : σ) (m : Regs) (tr : Trace) :
    runFrom O bl rq scry st m tr ⟨args, b⟩ =
      (evalPass args par m).bind fun m2 => runFrom O bl rq scry st m2 tr j := by
  rw [runFrom_eq]
  show (HoonMap.get bl b).bind _ = _
  rw [hb]
  simp only [Option.bind_some]
  unfold blockStep
  rw [hrq]
  cases evalPass args par m <;> rfl

/-- A block without parameters whose requests cannot be honoured: a crash with the trace. -/
theorem runFrom_entry_crash {O : Oracle σ} {scry : Noun} {bl : TM Blob} {rq : List Req} {t : Nat} {bt : Blob}
    (hbt : HoonMap.get bl t = some bt) (hpar : bt.par = []) (st : σ) (m : Regs) (tr : Trace)
    (hf : fills m (rq.filter (·.o == t)) = none) :
    runFrom O bl rq scry st m tr ⟨[], t⟩ = some (Tone.two tr, st) := by
  rw [runFrom_eq]
  show (HoonMap.get bl t).bind _ = _
  rw [hbt]
  simp only [Option.bind_some]
  rw [blockStep_nopar O scry _ hpar]
  unfold blockRest
  unfold fills at hf
  rw [hf]; rfl

/-- An entry with no ops: the two sides' requests give stores that agree below `N`, or neither can be
honoured. -/
theorem entryRel_nil {N : Nat} (O : Oracle σ) (scry : Noun) (st : σ) (tr : Trace) (x : Option Regs) (a' : Regs)
    (M : List Req) (h : FRel N x (fills a' M)) : EntryRel O scry N (fun _ => True) [] st tr x a' M := by
  unfold EntryRel
  cases x with
  | none => exact Or.inl (FRel.none_left h)
  | some m2 =>
    cases e : fills a' M with
    | none => rw [e] at h; exact h.elim
    | some m2' =>
      rw [e] at h
      exact ⟨m2', m2', rfl, rfl, h, trivial⟩

/-- **The run across a copy's block and the join.**  The code `bl'` has the block `o0`, which hops with the
registers of the copy `n0` to the join `barg`, whose parameters are the registers of `ned` and which hops to `t`,
and the code `bl` at `t` and on a closed set `C` that holds what `t` jumps to.  The run of `bl'` from `o0` is the
run of `bl` from `t`, when either neither side's first requests can be honoured, or the requests at `o0` and the
pass give a store from which the requests of `bl'` at `t` do what all the requests of `bl` at `t` do, and at
every block of `C` the requests of the two sides do the same to stores that agree below `N`, up to the registers
from `N` on. -/
theorem runFrom_join {N : Nat} (C : Nat → Prop) {O : Oracle σ} {scry : Noun} {bl bl' : TM Blob}
    {rq rq' : List Req} (o0 barg t : Nat) (n0 ned : Need) (bt : Blob)
    (ho0 : HoonMap.get bl' o0 = some ⟨[], [], Termin.hop ⟨(flattenNeed n0).map some, barg⟩⟩)
    (hbarg : HoonMap.get bl' barg = some ⟨flattenNeed ned, [], Termin.hop ⟨[], t⟩⟩)
    (hrqb : rq'.filter (·.o == barg) = [])
    (hbt : HoonMap.get bl t = some bt) (hpar : bt.par = []) (hbt' : HoonMap.get bl' t = some bt)
    (hrt : RegsBelow N bt) (hsucc : ∀ j ∈ Opt.getJmps bt.fin, C j.there)
    (hbl : ∀ x, C x → HoonMap.get bl' x = HoonMap.get bl x)
    (hreg : ∀ x b, C x → HoonMap.get bl x = some b → RegsBelow N b ∧ ∀ j ∈ Opt.getJmps b.fin, C j.there)
    (hrq : ∀ x, C x → ∀ a a', Agree N a a' →
      FRel N (fills a (rq.filter (·.o == x))) (fills a' (rq'.filter (·.o == x))))
    (st : σ) (m : Regs) (tr : Trace)
    (h : (fills m (rq'.filter (·.o == o0)) = none ∧ fills m (rq.filter (·.o == t)) = none) ∨
      ∃ m1 m2, fills m (rq'.filter (·.o == o0)) = some m1 ∧
        evalPass ((flattenNeed n0).map some) (flattenNeed ned) m1 = some m2 ∧
        FRel N (fills m (rq.filter (·.o == t))) (fills m2 (rq'.filter (·.o == t)))) :
    runFrom O bl' rq' scry st m tr ⟨[], o0⟩ = runFrom O bl rq scry st m tr ⟨[], t⟩ := by
  rw [runFrom_hop_block o0 _ ho0]
  rcases h with ⟨h1, h2⟩ | ⟨m1, m2, h1, h2, h3⟩
  · rw [h1, runFrom_entry_crash hbt hpar st m tr h2]
  · rw [h1]
    show runFrom O bl' rq' scry st m1 tr ⟨(flattenNeed n0).map some, barg⟩ = _
    rw [runFrom_join_block barg _ _ _ hbarg hrqb, h2]
    show runFrom O bl' rq' scry st m2 tr ⟨[], t⟩ = _
    symm
    refine runFrom_tail_prep (Stable.true N) C (fun _ => []) t bt hbt hpar (by rw [hbt']; rfl) hrt hsucc
      (fun x hx => by rw [hbl x hx]; cases HoonMap.get bl x <;> rfl) hreg ?_ st m m2 tr
      (entryRel_nil O scry st tr _ m2 _ h3)
    intro x hx st' tr' a a' hA _
    exact entryRel_nil O scry st' tr' _ a' _ (hrq x hx a a' hA)

/-! ## 5. Needs that `+none-equivalent` accepts -/

/-- The request of a sure need that asks for nothing does nothing. -/
theorem sureEmpty_noop (sur : Sure LS) (h : sureEmpty sur = true) (o : Nat) (v : Noun) (f : Form) (m : Regs) :
    fillReq m ⟨o, sur, v, f⟩ = some m := by
  unfold sureEmpty at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hall : (HoonSet.toList sur.lok).all (fun a => (slot? a v).isSome) = true := by
    rw [List.all_eq_true]
    intro a ha
    rw [(HoonSet.small_iff sur.lok).1 h.2 a ha, slot?_one]; rfl
  unfold fillReq
  rw [if_pos hall]
  show fillNeed f sur.ned v m = some m
  rw [h.1]; exact fillNeed_none f v m

/-- The requests of a need that `+none-equivalent` accepts do nothing. -/
theorem noneEq_noop (v : Noun) (f : Form) (o : Nat) (l : Lazy LS) (h : noneEquivalentL l = true) :
    ∀ q ∈ about v o l f, ∀ m, fillReq m q = some m := by
  intro q hq m
  unfold noneEquivalentL at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  rw [about_eq] at hq
  rcases List.mem_cons.1 hq with rfl | hq
  · exact sureEmpty_noop _ h.1 o v f m
  · unfold entries at hq
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hq
    exact sureEmpty_noop _ (h.2 e he) e.o v f m

end Formalization.SkaModel.RunSpec
