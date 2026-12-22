import lemmas.Fin.FinShapeMove

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The looks of a soft block: the clause that the arm `+laze-lerf` reads (track FIN, run twelve)

`+lazy-want` and `+lazy-soft-ok` read every entry of the lazy need through `+look-ord` (the need with its looks
made sure).  The pieces of a soft block are pairwise apart, but the pieces WITH THEIR LOOKS are not: two pieces
of one block may hold one look (row E12: the pieces `(none, {6})` and `(none, {30, 6})`).  What row E12 finds at
every soft block is weaker: the looked pieces AGREE where both need something (`Agr`: a `%this` against a
`%this`, cells by halves), they are pieces, and their union is `+look-ord` of the entry of the `laze`.

This file has the algebra of shapes that agree (`uniOrd_assoc_agr`, `blk_acts_agr`: a block of pieces that
agree acts on every accumulator as its union; `movable_blk`: its union is met by moves alone where every piece
is), the clause as a relation of the entries (`BlkLk`), and from it the two readings of `+lerf`
(`want_of_lk`, `softOk_of_lk`) and the arm (`lerf_rel_lk`).

`BlkLk` is NOT derived from the relation by blocks here: the arms are not shown to keep it.  It is executed
(row E12).
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Formalization.SkaModel.RunSpec
namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Total
open Formalization.SkaModel.Raw.RawStGenCheck (TM)
open Lazy

/-! ## Shapes that agree -/

/-- Two shapes that agree where both need something: a `%none` against anything, a `%this` against a `%this`,
two cells by halves. -/
def Agr : NeedOrd → NeedOrd → Prop
  | NeedOrd.none, _ => True
  | _, NeedOrd.none => True
  | NeedOrd.this, NeedOrd.this => True
  | NeedOrd.pair p q, NeedOrd.pair p' q' => Agr p p' ∧ Agr q q'
  | _, _ => False

theorem Agr.none_l (b : NeedOrd) : Agr NeedOrd.none b := by cases b <;> simp [Agr]
theorem Agr.none_r (a : NeedOrd) : Agr a NeedOrd.none := by cases a <;> simp [Agr]
theorem Agr.this_this : Agr NeedOrd.this NeedOrd.this := by simp [Agr]

theorem Agr.cases {a b : NeedOrd} (h : Agr a b) :
    a = NeedOrd.none ∨ b = NeedOrd.none ∨ (a = NeedOrd.this ∧ b = NeedOrd.this) ∨
      ∃ p q p' q', a = NeedOrd.pair p q ∧ b = NeedOrd.pair p' q' ∧ Agr p p' ∧ Agr q q' := by
  cases a <;> cases b <;> simp only [Agr] at h <;> first
    | exact Or.inl rfl
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    | exact Or.inr (Or.inr (Or.inr ⟨_, _, _, _, rfl, rfl, h.1, h.2⟩))

theorem Agr.symm : ∀ {a b : NeedOrd}, Agr a b → Agr b a := by
  intro a
  induction a with
  | none => intro b _; exact Agr.none_r b
  | this =>
    intro b h
    rcases h.cases with e | e | ⟨_, e⟩ | ⟨_, _, _, _, e, _⟩
    · cases e
    · subst e; exact Agr.none_l _
    · subst e; exact Agr.this_this
    · cases e
  | both a b _ _ =>
    intro u h
    rcases h.cases with e | e | ⟨e, _⟩ | ⟨_, _, _, _, e, _⟩
    · cases e
    · subst e; exact Agr.none_l _
    · cases e
    · cases e
  | lax a b _ _ =>
    intro u h
    rcases h.cases with e | e | ⟨e, _⟩ | ⟨_, _, _, _, e, _⟩
    · cases e
    · subst e; exact Agr.none_l _
    · cases e
    · cases e
  | pair p q ihp ihq =>
    intro u h
    rcases h.cases with e | e | ⟨e, _⟩ | ⟨p0, q0, p', q', e, e', hp, hq⟩
    · cases e
    · subst e; exact Agr.none_l _
    · cases e
    · injection e with e1 e2
      subst e1; subst e2; subst e'
      simp only [Agr]
      exact ⟨ihp hp, ihq hq⟩

theorem Agr.of_apart : ∀ {a b : NeedOrd}, Apart a b → Agr a b := by
  intro a
  induction a with
  | none => intro b _; exact Agr.none_l b
  | this =>
    intro b h
    rcases h.cases with e | e | ⟨_, _, _, _, e, _⟩
    · cases e
    · subst e; exact Agr.none_r _
    · cases e
  | both a b _ _ =>
    intro u h
    rcases h.cases with e | e | ⟨_, _, _, _, e, _⟩
    · cases e
    · subst e; exact Agr.none_r _
    · cases e
  | lax a b _ _ =>
    intro u h
    rcases h.cases with e | e | ⟨_, _, _, _, e, _⟩
    · cases e
    · subst e; exact Agr.none_r _
    · cases e
  | pair p q ihp ihq =>
    intro u h
    rcases h.cases with e | e | ⟨p0, q0, p', q', e, e', hp, hq⟩
    · cases e
    · subst e; exact Agr.none_r _
    · injection e with e1 e2
      subst e1; subst e2; subst e'
      simp only [Agr]
      exact ⟨ihp hp, ihq hq⟩

/-- **`+uni-need-ord` is associative at two pieces that agree**, whatever the third shape. -/
theorem uniOrd_assoc_agr : ∀ (x u : NeedOrd), Agr x u → Pc x → Pc u →
    ∀ c, uniOrd x (uniOrd u c) = uniOrd (uniOrd x u) c := by
  intro x
  induction x with
  | none => intro u _ _ _ c; rw [uni_none_l, uni_none_l]
  | this =>
    intro u h _ _ c
    rcases h.cases with e | e | ⟨_, e⟩ | ⟨_, _, _, _, e, _⟩
    · cases e
    · subst e; rw [uni_none_l, uni_none_r]
    · subst e
      rw [uni_same]
      cases c with
      | none => rw [uni_none_r, uni_same]
      | this => rw [uni_same, uni_same]
      | pair a b => rw [uni_this_pair, uni_this_both]
      | both a b => rw [uni_this_both, uni_this_both]
      | lax a b => rw [uni_this_lax, uni_same]
    · cases e
  | both a b _ _ =>
    intro u h _ _ c
    rcases h.cases with e | e | ⟨e, _⟩ | ⟨_, _, _, _, e, _⟩
    · cases e
    · subst e; rw [uni_none_l, uni_none_r]
    · cases e
    · cases e
  | lax a b _ _ =>
    intro u h _ _ c
    rcases h.cases with e | e | ⟨e, _⟩ | ⟨_, _, _, _, e, _⟩
    · cases e
    · subst e; rw [uni_none_l, uni_none_r]
    · cases e
    · cases e
  | pair p q ihp ihq =>
    intro u h hx hu c
    rcases h.cases with e | e | ⟨e, _⟩ | ⟨p0, q0, p', q', e, e', hp, hq⟩
    · cases e
    · subst e; rw [uni_none_l, uni_none_r]
    · cases e
    · injection e with e1 e2
      subst e1; subst e2; subst e'
      have hx' := hx; have hu' := hu
      simp only [Pc] at hx' hu'
      obtain ⟨hxu, hne⟩ := uni_apart_pair hx.norm hu.norm
      have ip := ihp p' hp hx'.2.1 hu'.2.1
      have iq := ihq q' hq hx'.2.2 hu'.2.2
      have hnc : ∀ a b, ¬(uniOrd p' a = NeedOrd.none ∧ uniOrd q' b = NeedOrd.none) := fun a b ⟨e1, e2⟩ =>
        hu'.1 ⟨uni_none_of a hu'.2.1 e1, uni_none_of b hu'.2.2 e2⟩
      cases c with
      | none => rw [uni_none_r, uni_none_r]
      | this =>
        rw [hxu, uni_pair_this, uni_pair_this, uni_pair_both, uniBoth_of hne]
      | pair a b =>
        rw [hxu, uni_pair_pair' hu'.1, cons_pair_of (hnc a b), uni_pair_pair' hx'.1, uni_pair_pair' hne, ip, iq]
      | both a b =>
        rw [hxu, uni_pair_both, uniBoth_of (hnc a b), uni_pair_both, uni_pair_both, ip, iq]
      | lax a b =>
        rw [hxu, uni_pair_lax, uni_pair_lax, uniOrd_comm a p', uniOrd_comm b q', cons_pair_of (hnc a b),
          uni_pair_pair' hx'.1, ip, iq, uniOrd_comm a, uniOrd_comm b]

/-- The union of two pieces that agree is a piece. -/
theorem pc_uni_agr : ∀ (x u : NeedOrd), Agr x u → Pc x → Pc u → Pc (uniOrd x u) := by
  intro x
  induction x with
  | none => intro u _ _ hu; rw [uni_none_l]; exact hu
  | this =>
    intro u h hx _
    rcases h.cases with e | e | ⟨_, e⟩ | ⟨_, _, _, _, e, _⟩
    · cases e
    · subst e; rw [uni_none_r]; exact hx
    · subst e; rw [uni_same]; exact hx
    · cases e
  | both a b _ _ =>
    intro u h hx _
    rcases h.cases with e | e | ⟨e, _⟩ | ⟨_, _, _, _, e, _⟩
    · cases e
    · subst e; rw [uni_none_r]; exact hx
    · cases e
    · cases e
  | lax a b _ _ => intro u _ hx _; exact hx.elim
  | pair p q ihp ihq =>
    intro u h hx hu
    rcases h.cases with e | e | ⟨e, _⟩ | ⟨p0, q0, p', q', e, e', hp, hq⟩
    · cases e
    · subst e; rw [uni_none_r]; exact hx
    · cases e
    · injection e with e1 e2
      subst e1; subst e2; subst e'
      have hx' := hx; have hu' := hu
      simp only [Pc] at hx' hu'
      obtain ⟨hxu, hne⟩ := uni_apart_pair hx.norm hu.norm
      rw [hxu]
      exact ⟨hne, ihp p' hp hx'.2.1 hu'.2.1, ihq q' hq hx'.2.2 hu'.2.2⟩

/-- A shape that agrees with two pieces agrees with their union. -/
theorem agr_uni : ∀ (y x u : NeedOrd), Agr y x → Agr y u → Pc x → Pc u → Agr y (uniOrd x u) := by
  intro y
  induction y with
  | none => intro x u _ _ _ _; exact Agr.none_l _
  | this =>
    intro x u h1 h2 _ _
    rcases h1.cases with e | e | ⟨_, e⟩ | ⟨_, _, _, _, e, _⟩
    · cases e
    · subst e; rw [uni_none_l]; exact h2
    · subst e
      rcases h2.cases with f | f | ⟨_, f⟩ | ⟨_, _, _, _, f, _⟩
      · cases f
      · subst f; rw [uni_none_r]; exact h1
      · subst f; rw [uni_same]; exact h1
      · cases f
    · cases e
  | both a b _ _ =>
    intro x u h1 h2 _ _
    rcases h1.cases with e | e | ⟨e, _⟩ | ⟨_, _, _, _, e, _⟩
    · cases e
    · subst e; rw [uni_none_l]; exact h2
    · cases e
    · cases e
  | lax a b _ _ =>
    intro x u h1 h2 _ _
    rcases h1.cases with e | e | ⟨e, _⟩ | ⟨_, _, _, _, e, _⟩
    · cases e
    · subst e; rw [uni_none_l]; exact h2
    · cases e
    · cases e
  | pair y1 y2 ih1 ih2 =>
    intro x u h1 h2 hx hu
    rcases h1.cases with e | e | ⟨e, _⟩ | ⟨a0, b0, p, q, e, e', hp, hq⟩
    · cases e
    · subst e; rw [uni_none_l]; exact h2
    · cases e
    · injection e with e1 e2
      subst e1; subst e2; subst e'
      rcases h2.cases with e | e | ⟨e, _⟩ | ⟨a0, b0, p', q', e, e', hp', hq'⟩
      · cases e
      · subst e; rw [uni_none_r]; exact h1
      · cases e
      · injection e with e1 e2
        subst e1; subst e2; subst e'
        have hx' := hx; have hu' := hu
        simp only [Pc] at hx' hu'
        rw [(uni_apart_pair hx.norm hu.norm).1]
        simp only [Agr]
        exact ⟨ih1 p p' hp hp' hx'.2.1 hu'.2.1, ih2 q q' hq hq' hx'.2.2 hu'.2.2⟩

/-- A block of pieces that agree pairwise. -/
def PiecesA (l : List NeedOrd) : Prop := (∀ x ∈ l, Pc x) ∧ l.Pairwise Agr

theorem PiecesA.of_pieces {l : List NeedOrd} (h : Pieces l) : PiecesA l :=
  ⟨h.1, h.2.imp Agr.of_apart⟩

theorem fold_agr : ∀ (l : List NeedOrd) (u : NeedOrd), PiecesA l → Pc u → (∀ x ∈ l, Agr x u) →
    ∀ acc, l.foldl (fun a x => uniOrd x a) (uniOrd u acc) = uniOrd (l.foldl (fun a x => uniOrd x a) u) acc := by
  intro l
  induction l with
  | nil => intro u _ _ _ acc; rfl
  | cons x r ih =>
    intro u hp hu ha acc
    have hxr := List.pairwise_cons.1 hp.2
    have hpx : Pc x := hp.1 x (by simp)
    have hax : Agr x u := ha x (by simp)
    simp only [List.foldl_cons]
    rw [uniOrd_assoc_agr x u hax hpx hu acc]
    exact ih (uniOrd x u) ⟨fun y hy => hp.1 y (by simp [hy]), hxr.2⟩ (pc_uni_agr x u hax hpx hu)
      (fun y hy => agr_uni y x u (Agr.symm (hxr.1 y hy)) (ha y (by simp [hy])) hpx hu) acc

/-- **A block of pieces that agree acts on every accumulator as its union does.** -/
theorem blk_acts_agr {l : List NeedOrd} (h : PiecesA l) (acc : NeedOrd) :
    l.foldl (fun a x => uniOrd x a) acc = uniOrd (blkU l) acc := by
  have := fold_agr l NeedOrd.none h trivial (fun x _ => Agr.none_r x) acc
  rw [uni_none_l] at this
  exact this

/-! ## `+movable` of a union -/

theorem movable_none (lo : NeedOrd) : movable lo NeedOrd.none = true := by cases lo <;> rfl

theorem movable_pair_pair (lp lq p q : NeedOrd) :
    movable (NeedOrd.pair lp lq) (NeedOrd.pair p q) = (movable lp p && movable lq q) := by simp [movable]

theorem movable_npair {lo : NeedOrd} (h : ∀ a b, lo ≠ NeedOrd.pair a b) (p q : NeedOrd) :
    movable lo (NeedOrd.pair p q) = false := by
  cases lo with
  | pair a b => exact absurd rfl (h a b)
  | none => simp [movable]
  | this => simp [movable]
  | both a b => simp [movable]
  | lax a b => simp [movable]

/-- A union of two pieces that agree is met by moves alone where both are. -/
theorem movable_uni : ∀ (x u : NeedOrd), Agr x u → Pc x → Pc u → ∀ lo,
    movable lo (uniOrd x u) = (movable lo x && movable lo u) := by
  intro x
  induction x with
  | none => intro u _ _ _ lo; rw [uni_none_l, movable_none, Bool.true_and]
  | this =>
    intro u h _ _ lo
    rcases h.cases with e | e | ⟨_, e⟩ | ⟨_, _, _, _, e, _⟩
    · cases e
    · subst e; rw [uni_none_r, movable_none, Bool.and_true]
    · subst e; rw [uni_same, Bool.and_self]
    · cases e
  | both a b _ _ =>
    intro u h _ _ lo
    rcases h.cases with e | e | ⟨e, _⟩ | ⟨_, _, _, _, e, _⟩
    · cases e
    · subst e; rw [uni_none_r, movable_none, Bool.and_true]
    · cases e
    · cases e
  | lax a b _ _ => intro u _ hx _; exact hx.elim
  | pair p q ihp ihq =>
    intro u h hx hu lo
    rcases h.cases with e | e | ⟨e, _⟩ | ⟨p0, q0, p', q', e, e', hp, hq⟩
    · cases e
    · subst e; rw [uni_none_r, movable_none, Bool.and_true]
    · cases e
    · injection e with e1 e2
      subst e1; subst e2; subst e'
      have hx' := hx; have hu' := hu
      simp only [Pc] at hx' hu'
      rw [(uni_apart_pair hx.norm hu.norm).1]
      by_cases hl : ∃ a b, lo = NeedOrd.pair a b
      · obtain ⟨lp, lq, rfl⟩ := hl
        rw [movable_pair_pair, movable_pair_pair, movable_pair_pair, ihp p' hp hx'.2.1 hu'.2.1,
          ihq q' hq hx'.2.2 hu'.2.2]
        cases movable lp p <;> cases movable lp p' <;> cases movable lq q <;> cases movable lq q' <;> rfl
      · have hl' : ∀ a b, lo ≠ NeedOrd.pair a b := fun a b e => hl ⟨a, b, e⟩
        rw [movable_npair hl', movable_npair hl', movable_npair hl']
        rfl

theorem movable_fold : ∀ (l : List NeedOrd) (u : NeedOrd), PiecesA l → Pc u → (∀ x ∈ l, Agr x u) → ∀ lo,
    movable lo (l.foldl (fun a x => uniOrd x a) u) = (movable lo u && l.all (movable lo)) := by
  intro l
  induction l with
  | nil => intro u _ _ _ lo; simp
  | cons x r ih =>
    intro u hp hu ha lo
    have hxr := List.pairwise_cons.1 hp.2
    have hpx : Pc x := hp.1 x (by simp)
    have hax : Agr x u := ha x (by simp)
    simp only [List.foldl_cons, List.all_cons]
    rw [ih (uniOrd x u) ⟨fun y hy => hp.1 y (by simp [hy]), hxr.2⟩ (pc_uni_agr x u hax hpx hu)
      (fun y hy => agr_uni y x u (Agr.symm (hxr.1 y hy)) (ha y (by simp [hy])) hpx hu) lo,
      movable_uni x u hax hpx hu lo]
    cases movable lo x <;> cases movable lo u <;> cases r.all (movable lo) <;> rfl

/-- **The union of a block of pieces that agree is met by moves alone where every piece is.** -/
theorem movable_blk {l : List NeedOrd} (h : PiecesA l) (lo : NeedOrd) :
    movable lo (blkU l) = l.all (movable lo) := by
  have := movable_fold l NeedOrd.none h trivial (fun x _ => Agr.none_r x) lo
  rw [movable_none, Bool.true_and] at this
  exact this

/-! ## The clause of the looks, and the two readings of `+lerf` -/

/-- **The clause of the looks** (row E12).  An entry of the `laze` that is not soft stands against one entry
of the lazy need that has no soft label, and `+look-ord` gives the same of both; a soft one stands against a
block of soft labels whose needs with their looks (`ws`) are pieces that agree pairwise, and `+look-ord` of the
entry is their union. -/
inductive BlkLk (sofs : LS) (sofp : TM SoftPart) : List (LazeEnt LS) → List (LazyEnt LS) → Prop
  | nil : BlkLk sofs sofp [] []
  | one (e : LazeEnt LS) (x : LazyEnt LS) {r : List (LazeEnt LS)} {rs : List (LazyEnt LS)} :
      sofsHas sofs e.o = false → HoonMap.get sofp x.o = Option.none →
      lookOrd e.sure.ned e.sure.lok = lookOrd (needToOrd x.sure.ned) x.sure.lok →
      BlkLk sofs sofp r rs → BlkLk sofs sofp (e :: r) (x :: rs)
  | soft (e : LazeEnt LS) (blk : List (LazyEnt LS)) (ws : List NeedOrd) {r : List (LazeEnt LS)}
      {rs : List (LazyEnt LS)} :
      sofsHas sofs e.o = true → (∀ x ∈ blk, ∃ p, HoonMap.get sofp x.o = some p) →
      F2 (fun (x : LazyEnt LS) w => lookOrd (needToOrd x.sure.ned) x.sure.lok = some w) blk ws →
      PiecesA ws → lookOrd e.sure.ned e.sure.lok = some (blkU ws) →
      BlkLk sofs sofp r rs → BlkLk sofs sofp (e :: r) (blk ++ rs)

theorem wantEnts_blk {blk : List (LazyEnt LS)} {ws : List NeedOrd} (rs : List (LazyEnt LS))
    (h : F2 (fun (x : LazyEnt LS) w => lookOrd (needToOrd x.sure.ned) x.sure.lok = some w) blk ws) :
    ∀ acc, wantEnts (blk ++ rs) acc = wantEnts rs (ws.foldl (fun a w => uniOrd a w) acc) := by
  induction h with
  | nil => intro acc; rfl
  | cons hab _ ih =>
    intro acc
    simp only [List.cons_append, wantEnts, hab, Option.bind_some, List.foldl_cons]
    exact ih _

theorem softOkP_blk {sofp : TM SoftPart} {lo : NeedOrd} {blk : List (LazyEnt LS)} {ws : List NeedOrd}
    (rs : List (LazyEnt LS))
    (h : F2 (fun (x : LazyEnt LS) w => lookOrd (needToOrd x.sure.ned) x.sure.lok = some w) blk ws) :
    (∀ x ∈ blk, ∃ p, HoonMap.get sofp x.o = some p) →
    softOkP sofp lo (blk ++ rs) = if ws.all (movable lo) = true then softOkP sofp lo rs else some false := by
  induction h with
  | nil => intro _; simp
  | @cons a b l l' hab _ ih =>
    intro hl
    obtain ⟨p, hp⟩ := hl a (List.mem_cons_self ..)
    simp only [List.cons_append, softOkP, hp, hab, Option.bind_some, List.all_cons]
    rw [ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))]
    by_cases hm : movable lo b = true <;> simp [hm]

/-- **`+laze-want` of the entries is `+lazy-want` of the entries**, from the clause of the looks. -/
theorem want_of_lk {sofs : LS} {sofp : TM SoftPart} {A : List (LazeEnt LS)} {B : List (LazyEnt LS)}
    (h : BlkLk sofs sofp A B) : ∀ acc, lazeWantEnts A acc = wantEnts B acc := by
  induction h with
  | nil => intro acc; rfl
  | one e x h1 h2 h3 _ ih =>
    intro acc
    simp only [lazeWantEnts, wantEnts, h3, ih]
  | soft e blk ws h1 h2 h3 h4 h5 _ ih =>
    intro acc
    rw [wantEnts_blk _ h3]
    simp only [lazeWantEnts, h5, Option.bind_some]
    rw [ih]
    have hf : (fun (a w : NeedOrd) => uniOrd a w) = fun a w => uniOrd w a := by
      funext a w; exact uniOrd_comm a w
    rw [hf, blk_acts_agr h4 acc, uniOrd_comm]

/-- **The `levy` of `+laze-soft-ok` is the `levy` of `+lazy-soft-ok`**, from the clause of the looks. -/
theorem softOk_of_lk {sofs : LS} {sofp : TM SoftPart} {A : List (LazeEnt LS)} {B : List (LazyEnt LS)}
    (h : BlkLk sofs sofp A B) (lo : NeedOrd) : lazeSoftOk sofs lo A = softOkP sofp lo B := by
  induction h with
  | nil => rfl
  | one e x h1 h2 h3 _ ih =>
    simp only [lazeSoftOk, softOkP, h1, h2, Bool.not_false, if_true]
    exact ih
  | soft e blk ws h1 h2 h3 h4 h5 _ ih =>
    rw [softOkP_blk _ h3 h2]
    simp only [lazeSoftOk, h1, h5, Option.bind_some, Bool.not_true]
    rw [movable_blk h4, ih]
    simp

/-- **The arm `+laze-lerf` against `+lerf`, from the relation by blocks and the clause of the looks.** -/
theorem lerf_rel_lk {sofs : LS} {ρ : Rens} {l : Laze LS} {nex : NextL LS} {q r : Nomm} {st st' : GenSf TM}
    {res : Option (NextL LS)} (hR : RelB sofs st.sofp ρ l nex.laz) (hN : NormO l.sure.ned)
    (hL : BlkLk sofs st.sofp l.ents nex.laz.ents) (hrun : lerfS nex q r st = some (res, st')) :
    ∃ res', lazeLerf sofs l q r = some res' ∧
      ((res = Option.none ∧ res' = Option.none ∧ st' = st) ∨
       ∃ nx l', res = some nx ∧ res' = some l' ∧ RelB sofs st'.sofp ρ l' nx.laz ∧ l'.ents = [] ∧
         nx.laz.ents = []) := by
  refine lerf_rel hR hN ?_ (fun lo => softOk_of_lk hL lo) hrun
  unfold lazeWant lazyWant
  simp only [want_of_lk hL]
  rfl

/-! ## Where the goal has no soft entry, the clause of the looks follows from the relation by blocks -/

theorem blkLk_plain {sofs : LS} {sofp : TM SoftPart} {ρ : Rens} {A : List (LazeEnt LS)} {B : List (LazyEnt LS)}
    (h : BlkE sofs sofp ρ A B) : (∀ e ∈ A, sofsHas sofs e.o = false) → BlkLk sofs sofp A B := by
  induction h with
  | nil => intro _; exact BlkLk.nil
  | one e x h1 h2 h3 h4 h5 h6 _ ih =>
    intro hs
    refine BlkLk.one e x h1 h2 ?_ (ih fun e' he' => hs e' (List.mem_cons_of_mem _ he'))
    unfold lookOrd looks
    rw [h5, toList_ext h6]
  | soft e blk c h1 _ _ _ _ _ _ _ _ _ _ =>
    intro hs
    have := hs e List.mem_cons_self
    rw [h1] at this
    cases this

/-- **The arm `+laze-lerf` against `+lerf` where the goal has no soft entry**: from the relation by blocks
alone. -/
theorem lerf_rel_plain {sofs : LS} {ρ : Rens} {l : Laze LS} {nex : NextL LS} {q r : Nomm} {st st' : GenSf TM}
    {res : Option (NextL LS)} (hR : RelB sofs st.sofp ρ l nex.laz) (hN : NormO l.sure.ned)
    (hs : ∀ e ∈ l.ents, sofsHas sofs e.o = false) (hrun : lerfS nex q r st = some (res, st')) :
    ∃ res', lazeLerf sofs l q r = some res' ∧
      ((res = Option.none ∧ res' = Option.none ∧ st' = st) ∨
       ∃ nx l', res = some nx ∧ res' = some l' ∧ RelB sofs st'.sofp ρ l' nx.laz ∧ l'.ents = [] ∧
         nx.laz.ents = []) :=
  lerf_rel_lk hR hN (blkLk_plain hR.ents hs) hrun

end Drv
end Formalization.SkaModel.RunSpec

#print axioms Formalization.SkaModel.RunSpec.Drv.blk_acts_agr
#print axioms Formalization.SkaModel.RunSpec.Drv.movable_blk
#print axioms Formalization.SkaModel.RunSpec.Drv.want_of_lk
#print axioms Formalization.SkaModel.RunSpec.Drv.softOk_of_lk
#print axioms Formalization.SkaModel.RunSpec.Drv.lerf_rel_lk
#print axioms Formalization.SkaModel.RunSpec.Drv.lerf_rel_plain
