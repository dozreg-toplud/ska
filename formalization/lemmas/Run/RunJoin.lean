import lemmas.Run.RunMede

/-! # `+fork-sure`: two needs of one shape and their join block (track RN1, 2026-12-10)

`+fork-need` (Hoon line 6022) gives a need two copies with new registers, at two blocks `o-0` and `o-1` that hop
with their registers to a join block `barg`, whose parameters are the registers of the need and which hops to
the block `o` of the need.  The law: **a request for a copy at its block does what the request for the need does
at `o`**: the run from `o-0` under the request of the copy is the run from `o` under the request of the need.

1. `Shape`, `forkNeedGo_sem`: the two copies have the shape of the need and new registers, none twice.
2. `Holds`, `pass_need`: passing the registers of a copy that hold the parts of a noun to the parameters of the
   join fills the need from the noun.
3. `join_entry`: the copy's request and the pass against the need's request, with requests apart in between.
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

/-! ## 2. Registers that hold the parts of a noun -/

/-- The registers of the need hold the parts of the noun. -/
def Holds : Need → Noun → Regs → Prop
  | Need.none, _, _ => True
  | Need.this r, v, m => HoonMap.get m r = some (some v)
  | Need.pair p q, Noun.cell a b, m => Holds p a m ∧ Holds q b m
  | Need.pair _ _, Noun.atom _, _ => False
  | Need.both r h t, Noun.cell a b, m =>
      HoonMap.get m r = some (some (Noun.cell a b)) ∧ Holds h a m ∧ Holds t b m
  | Need.both _ _ _, Noun.atom _, _ => False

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

/-- A need that names no register twice holds the parts of the noun it was filled from. -/
theorem holds_fill : ∀ (n : Need) (v : Noun) (m m1 : Regs), fillNeed n v m = some m1 → (flattenNeed n).Nodup →
    Holds n v m1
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
    cases e : fillNeed p a m with
    | none => rw [e] at h; cases h
    | some mp =>
      rw [e] at h
      have h' : fillNeed q b mp = some m1 := h
      exact ⟨Holds.congr p a mp m1 (fun x hx => fillNeed_get q b mp m1 h' x (fun hq => hnd'.2.2 x hx x hq rfl))
        (holds_fill p a m mp e hnd'.1), holds_fill q b mp m1 h' hnd'.2.1⟩
  | Need.pair _ _, Noun.atom _, _, _, h, _ => by simp [fillNeed] at h
  | Need.both r hd tl, Noun.cell a b, m, m1, h, hnd => by
    have hnd' : (r :: (flattenNeed hd ++ flattenNeed tl)).Nodup := hnd
    rw [List.nodup_cons, List.nodup_append] at hnd'
    obtain ⟨hr, hnh, hnt, hht⟩ := hnd'
    simp only [fillNeed] at h
    cases e : fillNeed hd a (HoonMap.put m r (some (Noun.cell a b))) with
    | none => rw [e] at h; cases h
    | some mp =>
      rw [e] at h
      have h' : fillNeed tl b mp = some m1 := h
      refine ⟨?_, Holds.congr hd a mp m1 (fun x hx => fillNeed_get tl b mp m1 h' x (fun hq => hht x hx x hq rfl))
        (holds_fill hd a _ mp e hnh), holds_fill tl b mp m1 h' hnt⟩
      rw [fillNeed_get tl b mp m1 h' r (fun hq => hr (by simp [hq])),
        fillNeed_get hd a _ mp e r (fun hq => hr (by simp [hq])), HoonMap.get_put, if_pos rfl]
  | Need.both _ _ _, Noun.atom _, _, _, h, _ => by simp [fillNeed] at h

/-- The loop of `+eval-pass` over the registers of a copy that holds the parts of a noun, then more: the need is
filled from the noun, then the rest is passed. -/
theorem pass_loop : ∀ {n0 ned : Need}, Shape n0 ned → ∀ (v : Noun) (as' : List (Option Nat)) (ps' : List Nat)
    (m : Regs), Holds n0 v m → (∀ x ∈ flattenNeed n0, x ∉ flattenNeed ned) →
    evalPassLoop ((flattenNeed n0).map some ++ as') (flattenNeed ned ++ ps') m =
      (fillNeed ned v m).bind (evalPassLoop as' ps')
  | _, _, Shape.none, v, as', ps', m, _, _ => by
    rw [fillNeed_none]; rfl
  | _, _, Shape.this a b, v, as', ps', m, hh, _ => by
    have hg : HoonMap.get m a = some (some v) := hh
    rw [fillNeed_this]
    show (move a b m).bind (evalPassLoop as' ps') = _
    unfold move
    rw [hg]; rfl
  | _, _, @Shape.pair p q p' q' sp sq, Noun.atom _, _, _, _, hh, _ => hh.elim
  | _, _, @Shape.pair p q p' q' sp sq, Noun.cell c d, as', ps', m, hh, hd => by
    have e1 : (flattenNeed (Need.pair p q)).map some ++ as' =
        (flattenNeed p).map some ++ ((flattenNeed q).map some ++ as') := by
      simp [flattenNeed, List.append_assoc]
    have e2 : flattenNeed (Need.pair p' q') ++ ps' = flattenNeed p' ++ (flattenNeed q' ++ ps') := by
      simp [flattenNeed, List.append_assoc]
    rw [e1, e2, pass_loop sp c _ _ m hh.1 (fun x hx hx' => hd x (by simp [flattenNeed, hx]) (by simp [flattenNeed, hx']))]
    simp only [fillNeed]
    rw [Option.bind_assoc]
    cases e : fillNeed p' c m with
    | none => rfl
    | some mp =>
      show evalPassLoop _ _ mp = _
      exact pass_loop sq d as' ps' mp
        (Holds.congr q d m mp (fun x hx => fillNeed_get p' c m mp e x
          (fun hx' => hd x (by simp [flattenNeed, hx]) (by simp [flattenNeed, hx']))) hh.2)
        (fun x hx hx' => hd x (by simp [flattenNeed, hx]) (by simp [flattenNeed, hx']))
  | _, _, @Shape.both a b h t h' t' sh st, Noun.atom _, _, _, _, hh, _ => hh.elim
  | _, _, @Shape.both a b h t h' t' sh st, Noun.cell c d, as', ps', m, hh, hd => by
    have hg : HoonMap.get m a = some (some (Noun.cell c d)) := hh.1
    have hbn : ∀ x ∈ flattenNeed h ++ flattenNeed t, x ≠ b := fun x hx e =>
      hd x (by simp only [flattenNeed, List.mem_cons]; exact Or.inr hx) (by simp [flattenNeed, e])
    have e1 : (flattenNeed (Need.both a h t)).map some ++ as' =
        some a :: ((flattenNeed h).map some ++ ((flattenNeed t).map some ++ as')) := by
      simp [flattenNeed, List.append_assoc]
    have e2 : flattenNeed (Need.both b h' t') ++ ps' = b :: (flattenNeed h' ++ (flattenNeed t' ++ ps')) := by
      simp [flattenNeed, List.append_assoc]
    rw [e1, e2]
    show (move a b m).bind (evalPassLoop _ _) = _
    unfold move
    rw [hg]
    show evalPassLoop _ _ (HoonMap.put m b (some (Noun.cell c d))) = _
    have hput : ∀ x, x ≠ b → HoonMap.get (HoonMap.put m b (some (Noun.cell c d))) x = HoonMap.get m x :=
      fun x hx => by rw [HoonMap.get_put, if_neg hx]
    rw [pass_loop sh c _ _ _
      (Holds.congr h c m _ (fun x hx => hput x (hbn x (by simp [hx]))) hh.2.1)
      (fun x hx hx' => hd x (by simp [flattenNeed, hx]) (by simp [flattenNeed, hx']))]
    simp only [fillNeed]
    rw [Option.bind_assoc]
    cases e : fillNeed h' c (HoonMap.put m b (some (Noun.cell c d))) with
    | none => rfl
    | some mp =>
      show evalPassLoop _ _ mp = _
      exact pass_loop st d as' ps' mp
        (Holds.congr t d m mp (fun x hx => (fillNeed_get h' c _ mp e x
          (fun hx' => hd x (by simp [flattenNeed, hx]) (by simp [flattenNeed, hx']))).trans
            (hput x (hbn x (by simp [hx])))) hh.2.2)
        (fun x hx hx' => hd x (by simp [flattenNeed, hx]) (by simp [flattenNeed, hx']))

/-- **The pass at the join**: the registers of a copy that hold the parts of a noun, passed to the parameters of
the join, fill the need from the noun. -/
theorem pass_need {n0 ned : Need} (hs : Shape n0 ned) (v : Noun) (m : Regs) (hh : Holds n0 v m)
    (hd : ∀ x ∈ flattenNeed n0, x ∉ flattenNeed ned) :
    evalPass ((flattenNeed n0).map some) (flattenNeed ned) m = fillNeed ned v m := by
  unfold evalPass
  split
  · have := pass_loop hs v [] [] m hh hd
    simp only [List.append_nil] at this
    rw [this]
    cases fillNeed ned v m <;> rfl
  · rename_i hneg
    exfalso
    apply hneg
    rw [List.all_eq_true]
    intro a ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
    simpa using hd x hx

/-- Two needs of one shape are filled from the same nouns. -/
theorem shape_isSome : ∀ {n0 ned : Need}, Shape n0 ned → ∀ (v : Noun) (m m' : Regs),
    (fillNeed n0 v m).isSome = (fillNeed ned v m').isSome
  | _, _, Shape.none, v, m, m' => by rw [fillNeed_none, fillNeed_none]; rfl
  | _, _, Shape.this a b, v, m, m' => by rw [fillNeed_this, fillNeed_this]; rfl
  | _, _, @Shape.pair p q p' q' sp sq, Noun.atom _, _, _ => rfl
  | _, _, @Shape.pair p q p' q' sp sq, Noun.cell c d, m, m' => by
    simp only [fillNeed]
    have h1 := shape_isSome sp c m m'
    cases e1 : fillNeed p c m with
    | none =>
      rw [e1] at h1
      cases e2 : fillNeed p' c m' with
      | none => rfl
      | some y => rw [e2] at h1; cases h1
    | some x =>
      rw [e1] at h1
      cases e2 : fillNeed p' c m' with
      | none => rw [e2] at h1; cases h1
      | some y => exact shape_isSome sq d x y
  | _, _, @Shape.both a b h t h' t' sh st, Noun.atom _, _, _ => rfl
  | _, _, @Shape.both a b h t h' t' sh st, Noun.cell c d, m, m' => by
    simp only [fillNeed]
    have h1 := shape_isSome sh c (HoonMap.put m a (some (Noun.cell c d))) (HoonMap.put m' b (some (Noun.cell c d)))
    cases e1 : fillNeed h c (HoonMap.put m a (some (Noun.cell c d))) with
    | none =>
      rw [e1] at h1
      cases e2 : fillNeed h' c (HoonMap.put m' b (some (Noun.cell c d))) with
      | none => rfl
      | some y => rw [e2] at h1; cases h1
    | some x =>
      rw [e1] at h1
      cases e2 : fillNeed h' c (HoonMap.put m' b (some (Noun.cell c d))) with
      | none => rw [e2] at h1; cases h1
      | some y => exact shape_isSome st d x y

/-- A need on registers from `N` up leaves a store as it is below `N`. -/
theorem fillNeed_above {N : Nat} (n : Need) (v : Noun) (m m1 : Regs) (h : fillNeed n v m = some m1)
    (hn : ∀ x ∈ flattenNeed n, N ≤ x) : Agree N m m1 := by
  intro x hx
  exact fillNeed_get n v m m1 h x (fun hx' => by have := hn x hx'; omega)

/-! ## 3. The entry of a copy against the entry of the need -/

/-- **The request of a copy and the pass, against the request of the need**, each followed by requests `RS`
apart from both in registers.  Where the need's side cannot be honoured, the copy's side cannot.  Where it gives a
store, the copy's side gives one, the pass succeeds, and the store after the pass agrees with it below `N`. -/
theorem join_entry {N : Nat} {n0 ned : Need} (hs : Shape n0 ned) (lok : LS) (v : Noun) (o0 t : Nat)
    (RS : List Req) (m : Regs) (hnd0 : (flattenNeed n0).Nodup) (h0 : ∀ x ∈ flattenNeed n0, N ≤ x)
    (hned : ∀ x ∈ flattenNeed ned, x < N)
    (hRS : ∀ q ∈ RS, ∀ x ∈ flattenNeed q.sur.ned, x < N ∧ x ∉ flattenNeed ned) :
    (fills m (⟨t, ⟨ned, lok⟩, v⟩ :: RS) = none ∧ fills m (⟨o0, ⟨n0, lok⟩, v⟩ :: RS) = none) ∨
    ∃ a1 m1 m2, fills m (⟨t, ⟨ned, lok⟩, v⟩ :: RS) = some a1 ∧ fills m (⟨o0, ⟨n0, lok⟩, v⟩ :: RS) = some m1 ∧
      evalPass ((flattenNeed n0).map some) (flattenNeed ned) m1 = some m2 ∧ Agree N a1 m2 := by
  have hdis : ∀ x ∈ flattenNeed n0, x ∉ flattenNeed ned := fun x hx hx' => by
    have := h0 x hx; have := hned x hx'; omega
  -- the need's side: the riders first
  have hsw : fills m (⟨t, ⟨ned, lok⟩, v⟩ :: RS) = (fills m RS).bind (fun mB => fillReq mB ⟨t, ⟨ned, lok⟩, v⟩) := by
    have := fills_swap [⟨t, ⟨ned, lok⟩, v⟩] RS m (fun q hq e he r hr hr' => by
      simp only [List.mem_singleton] at hq
      subst hq
      exact (hRS e he r hr').2 hr)
    rw [show (⟨t, ⟨ned, lok⟩, v⟩ :: RS : List Req) = [⟨t, ⟨ned, lok⟩, v⟩] ++ RS from rfl, this, fills_append]
    congr 1; funext mB; exact fills_one mB _
  rw [hsw, fills_cons]
  by_cases hc : (HoonSet.toList lok).all (fun a => (slot? a v).isSome) = true
  · have eR : ∀ (mm : Regs) (o : Nat) (n : Need), fillReq mm ⟨o, ⟨n, lok⟩, v⟩ = fillNeed n v mm := fun mm o n => by
      unfold fillReq; rw [if_pos hc]
    rw [eR m o0 n0]
    cases eA : fillNeed n0 v m with
    | none =>
      left
      refine ⟨?_, rfl⟩
      cases eB : fills m RS with
      | none => rfl
      | some mB =>
        show fillReq mB ⟨t, ⟨ned, lok⟩, v⟩ = none
        rw [eR mB t ned]
        have := shape_isSome hs v m mB
        rw [eA] at this
        cases e : fillNeed ned v mB with
        | none => rfl
        | some y => rw [e] at this; cases this
    | some mA =>
      have hAg : Agree N m mA := fillNeed_above n0 v m mA eA h0
      have hHA : Holds n0 v mA := holds_fill n0 v m mA eA hnd0
      have hf := fills_agree RS m mA hAg
      cases eB : fills m RS with
      | none =>
        left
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
          have hp := pass_need hs v mB' hHB hdis
          have hr := FRel.fillNeed ned v hf
          have hsome := shape_isSome hs v m mB
          rw [eA] at hsome
          cases eC : fillNeed ned v mB with
          | none => rw [eC] at hsome; cases hsome
          | some a1 =>
            cases eC' : fillNeed ned v mB' with
            | none => rw [eC, eC'] at hr; exact hr.elim
            | some m2 =>
              rw [eC, eC'] at hr
              right
              exact ⟨a1, mB', m2, by show fillReq mB ⟨t, ⟨ned, lok⟩, v⟩ = some a1; rw [eR mB t ned]; exact eC,
                eB', by rw [hp]; exact eC', hr⟩
  · have eR : ∀ (mm : Regs) (o : Nat) (n : Need), fillReq mm ⟨o, ⟨n, lok⟩, v⟩ = none := fun mm o n => by
      unfold fillReq; rw [if_neg hc]
    left
    rw [eR m o0 n0]
    refine ⟨?_, rfl⟩
    cases fills m RS with
    | none => rfl
    | some mB => exact eR mB t ned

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

/-- **From a block `t` on, a code with ops in front of its blocks against the code without them**, when the entry
of `t` on the one side is its entry on the other from a store `a1'` (`EntryRel`), and so at every block of a
closed set that holds what `t` jumps to. -/
theorem runFrom_tail_prep {N : Nat} (C : Nat → Prop) {O : Oracle σ} {scry : Noun} {bl bl' : TM Blob}
    (K : Nat → List Pole) {rq rq' : List Req} (t : Nat) (bt : Blob)
    (hbt : HoonMap.get bl t = some bt) (hpar : bt.par = [])
    (hbt' : HoonMap.get bl' t = some ⟨bt.par, K t ++ bt.body, bt.fin⟩) (hrt : RegsBelow N bt)
    (hsucc : ∀ j ∈ Opt.getJmps bt.fin, C j.there)
    (hbl : ∀ x, C x → HoonMap.get bl' x = (HoonMap.get bl x).map fun b => ⟨b.par, K x ++ b.body, b.fin⟩)
    (hreg : ∀ x b, C x → HoonMap.get bl x = some b → RegsBelow N b ∧ ∀ j ∈ Opt.getJmps b.fin, C j.there)
    (hE : ∀ x, C x → ∀ (st : σ) (tr : Trace) (a a' : Regs), Agree N a a' →
      EntryRel O scry N (fun _ => True) (K x) st tr (fills a (rq.filter (·.o == x))) a' (rq'.filter (·.o == x)))
    (st : σ) (m a1' : Regs) (tr : Trace)
    (hE2 : EntryRel O scry N (fun _ => True) (K t) st tr (fills m (rq.filter (·.o == t))) a1'
      (rq'.filter (·.o == t))) :
    runFrom O bl rq scry st m tr ⟨[], t⟩ = runFrom O bl' rq' scry st a1' tr ⟨[], t⟩ := by
  refine runFrom_step_rel (R := fun a a' => Agree N a a' ∧ True) (J := fun j => j ∈ Opt.getJmps bt.fin)
    (j := ⟨[], t⟩) (j' := ⟨[], t⟩) hbt hbt' ?_ ?_
  · rw [blockStep_nopar O scry _ hpar, blockStep_nopar O scry ⟨bt.par, K t ++ bt.body, bt.fin⟩ hpar]
    exact blockRest_pre (Stable.true N) O scry bt (K t) hrt.body hrt.fin _ _ st tr m a1' hE2
  · intro st1 a a' tr1 j1 hR hJ
    exact runFrom_prep (Stable.true N) C K hbl hreg (fun x hx st tr a a' hA' _ => hE x hx st tr a a' hA')
      st1 a a' tr1 j1 (hsucc j1 hJ) (fun r hr => hrt.fin r (jmpRegs_finRegs hJ r hr)) hR.1 trivial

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
pass give a store from which the requests of `bl'` at `t` do what all the requests of `bl` at `t` do. -/
theorem runFrom_join {N : Nat} (C : Nat → Prop) {O : Oracle σ} {scry : Noun} {bl bl' : TM Blob}
    {rq rq' : List Req} (o0 barg t : Nat) (n0 ned : Need) (bt : Blob)
    (ho0 : HoonMap.get bl' o0 = some ⟨[], [], Termin.hop ⟨(flattenNeed n0).map some, barg⟩⟩)
    (hbarg : HoonMap.get bl' barg = some ⟨flattenNeed ned, [], Termin.hop ⟨[], t⟩⟩)
    (hrqb : rq'.filter (·.o == barg) = [])
    (hbt : HoonMap.get bl t = some bt) (hpar : bt.par = []) (hbt' : HoonMap.get bl' t = some bt)
    (hrt : RegsBelow N bt) (hsucc : ∀ j ∈ Opt.getJmps bt.fin, C j.there)
    (hbl : ∀ x, C x → HoonMap.get bl' x = HoonMap.get bl x)
    (hreg : ∀ x b, C x → HoonMap.get bl x = some b → RegsBelow N b ∧ ∀ j ∈ Opt.getJmps b.fin, C j.there)
    (hrq : ∀ x, C x → ∀ m, fills m (rq'.filter (·.o == x)) = fills m (rq.filter (·.o == x)))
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
    refine runFrom_tail_prep C (fun _ => []) t bt hbt hpar (by rw [hbt']; rfl) hrt hsucc
      (fun x hx => by rw [hbl x hx]; cases HoonMap.get bl x <;> rfl) hreg ?_ st m m2 tr
      (entryRel_nil O scry st tr _ m2 _ h3)
    intro x hx st' tr' a a' hA
    refine entryRel_nil O scry st' tr' _ a' _ ?_
    rw [← hrq x hx a]
    have := fills_agree (rq'.filter (·.o == x)) a a' hA
    cases e1 : fills a (rq'.filter (·.o == x)) <;> cases e2 : fills a' (rq'.filter (·.o == x)) <;>
      rw [e1, e2] at this <;> exact this

/-! ## 5. Needs that `+none-equivalent` accepts -/

mutual
/-- The requests of a need that `+none-equivalent` accepts do nothing. -/
theorem noneEq_noop (v : Noun) : ∀ (o : Nat) (l : Lazy LS), noneEquivalentL l = true →
    ∀ q ∈ about v o l, ∀ m, fillReq m q = some m
  | o, mk s fk bd, h, q, hq, m => by
    simp only [noneEquivalentL, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hn, hs⟩, hf⟩, hb⟩ := h
    simp only [about, List.mem_cons, List.mem_append] at hq
    rcases hq with rfl | hq | hq
    · have hall : (HoonSet.toList s.lok).all (fun a => (slot? a v).isSome) = true := by
        rw [List.all_eq_true]
        intro a ha
        rw [(HoonSet.small_iff s.lok).1 hs a ha, slot?_one]; rfl
      unfold fillReq
      rw [if_pos hall]
      show fillNeed s.ned v m = some m
      rw [hn]; exact fillNeed_none v m
    · exact noneForks_noop v fk hf q hq m
    · exact noneBonds_noop v bd hb q hq m
theorem noneForks_noop (v : Noun) : ∀ (fk : List ((Nat × Lazy LS) × (Nat × Lazy LS))), noneForks fk = true →
    ∀ q ∈ aboutForks v fk, ∀ m, fillReq m q = some m
  | [], _, q, hq, _ => by simp [aboutForks] at hq
  | ((oy, y), (on, n)) :: rest, h, q, hq, m => by
    simp only [noneForks, Bool.and_eq_true] at h
    simp only [aboutForks, List.mem_append] at hq
    rcases hq with (hq | hq) | hq
    · exact noneEq_noop v oy y h.1.1 q hq m
    · exact noneEq_noop v on n h.1.2 q hq m
    · exact noneForks_noop v rest h.2 q hq m
theorem noneBonds_noop (v : Noun) : ∀ (bd : List (Nat × Lazy LS)), noneBonds bd = true →
    ∀ q ∈ aboutBonds v bd, ∀ m, fillReq m q = some m
  | [], _, q, hq, _ => by simp [aboutBonds] at hq
  | (o, l) :: rest, h, q, hq, m => by
    simp only [noneBonds, Bool.and_eq_true] at h
    simp only [aboutBonds, List.mem_append] at hq
    rcases hq with hq | hq
    · exact noneEq_noop v o l h.1 q hq m
    · exact noneBonds_noop v rest h.2 q hq m
end

end Formalization.SkaModel.RunSpec
