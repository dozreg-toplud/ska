import lemmas.RunS.RunSoftSplit
import lemmas.RunS.RunZero
import lemmas.RunS.RunLerfSoft
import lemmas.RunS.RunBorn

/-! # RUN-S: the gate of `+soft-split` (track RN1, Fable 5.2, 2026-12-16)

`+soft-split` (Hoon line 5356) takes the entry `e` of a need at a soft label apart: it retires the label, splits
the sure need by `+split-sure` INTO THE BLOCK OF THE BOND of the call, and names each half anew (`+soft-make`,
with the place that `+soft-rel` gives).  This file derives, from `softSplit e s = some ((bh, bt), s')` of the
model (`CollapseSpecSoft.lean`), what `softX_respKS` of `RunSoftSplit.lean` asks.

1. `SplitN`, `MustN`: what `+split-need` (line 6452) and `+must` (line 6477) give for a need with no `%lax`, as a
   relation: the halves and the ops.  `MustN.cut`: the cut against the need that `+must` gives.
2. `splitCut_need`: **`SplitCut` for every need with no `%lax`** (`%pair` and `%none`: no op, the cut of a cell
   goes into both halves; `%this`: `con h t r`, the finding F-H; `%both`: `con` of the registers that `+must`
   gives the halves).
4. `splitLok_looks`: the looks of the whole are there exactly when those of the halves are.
5. `splitNeed_spec`: `+split-need` of the model gives `SplitN`, and puts the ops in front of the body of the block.
6. `softSplit_gate`: **the gate**: the state after, and `SplitCut` for the entry against its halves.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. What `+split-need` gives for a need with no `%lax` -/

/-- `+must` (Hoon line 6477) for a need with no `%lax`: the register that holds the noun whole, and the need
with it.  A `%both` and a `%this` have one; a `%pair` and a `%none` get a new one, at or above `N`. -/
inductive MustN (N : Nat) : Need → Nat → Need → Prop
  | both (r : Nat) (h t : Need) : MustN N (Need.both r h t) r (Need.both r h t)
  | this (r : Nat) : MustN N (Need.this r) r (Need.this r)
  | pair (p q : Need) (r : Nat) : N ≤ r → MustN N (Need.pair p q) r (Need.both r p q)
  | none (r : Nat) : N ≤ r → MustN N Need.none r (Need.this r)

/-- `+split-need` (Hoon line 6452) for a need with no `%lax`: the two halves and the ops.  A pair gives its
halves and no op; a register `r` gives two new registers and `con h t r`; a `%both` gives `con` of the registers
that `+must` gives its halves. -/
inductive SplitN (N : Nat) : Need → Need → Need → List Pole → Prop
  | pair (p q : Need) : SplitN N (Need.pair p q) p q []
  | none : SplitN N Need.none Need.none Need.none []
  | this (r h t : Nat) : N ≤ h → N ≤ t → h ≠ t →
      SplitN N (Need.this r) (Need.this h) (Need.this t) [Pole.con h t r]
  | both (r : Nat) (h t : Need) (hr tr : Nat) (nh nt : Need) : MustN N h hr nh → MustN N t tr nt →
      SplitN N (Need.both r h t) nh nt [Pole.con hr tr r]

/-- **The cut against the need that `+must` gives** has the tries of the cut against the need, and gives the
noun whole to the register of `+must` beside what that cut gives. -/
theorem MustN.cut {N : Nat} {h nh : Need} {hr : Nat} (M : MustN N h hr nh) (sur : NeedOrd) (k : Sock) (v : Noun)
    (node pre : Nat) :
    match softCut sur k h v node pre with
    | Option.none => softCut sur k nh v node pre = Option.none
    | some c => ∃ c', softCut sur k nh v node pre = some c' ∧ c'.tries = c.tries ∧ (hr, v) ∈ c'.own ∧
        (c'.own = c.own ∨ (c'.own = (hr, v) :: c.own ∧ N ≤ hr)) := by
  cases M with
  | both _ h1 t1 =>
    cases hc : softCut sur k (Need.both hr h1 t1) v node pre with
    | none => rfl
    | some c =>
      refine ⟨c, rfl, rfl, ?_, Or.inl rfl⟩
      cases v with
      | atom n =>
        unfold softCut at hc
        split at hc
        · simp only [Option.some.injEq] at hc; subst hc; exact List.mem_singleton.2 rfl
        · cases hc
      | cell a b =>
        rw [softCut_both_cell] at hc
        cases hx : softCut sur k h1 a ((softHalves node pre).getD ((0, 1), (0, 1))).1.1
            ((softHalves node pre).getD ((0, 1), (0, 1))).1.2 with
        | none => rw [hx] at hc; cases hc
        | some x =>
          cases hy : softCut sur k t1 b ((softHalves node pre).getD ((0, 1), (0, 1))).2.1
              ((softHalves node pre).getD ((0, 1), (0, 1))).2.2 with
          | none => rw [hx, hy] at hc; cases hc
          | some y =>
            rw [hx, hy] at hc
            simp only [Option.bind_some, Option.map_some, Option.some.injEq] at hc
            subst hc
            exact List.mem_cons_self ..
  | this _ =>
    have e : softCut sur k (Need.this hr) v node pre = some ⟨[(hr, v)], []⟩ := by cases v <;> rfl
    rw [e]
    exact ⟨_, rfl, rfl, List.mem_singleton.2 rfl, Or.inl rfl⟩
  | pair p q _ hN =>
    cases v with
    | atom n =>
      by_cases hc : node ≠ 0 ∧ pre = 1 ∧ sureAt node sur k ≠ some true
      · have e1 : softCut sur k (Need.pair p q) (Noun.atom n) node pre =
            some ⟨[], [(node, Noun.atom n, Need.pair p q)]⟩ := by unfold softCut; rw [if_pos hc]
        have e2 : softCut sur k (Need.both hr p q) (Noun.atom n) node pre =
            some ⟨[(hr, Noun.atom n)], [(node, Noun.atom n, Need.pair p q)]⟩ := by unfold softCut; rw [if_pos hc]
        rw [e1]
        exact ⟨_, e2, rfl, List.mem_singleton.2 rfl, Or.inr ⟨rfl, hN⟩⟩
      · have e1 : softCut sur k (Need.pair p q) (Noun.atom n) node pre = Option.none := by
          unfold softCut; rw [if_neg hc]
        have e2 : softCut sur k (Need.both hr p q) (Noun.atom n) node pre = Option.none := by
          unfold softCut; rw [if_neg hc]
        rw [e1]
        exact e2
    | cell a b =>
      rw [softCut_pair_cell, softCut_both_cell]
      cases hx : softCut sur k p a ((softHalves node pre).getD ((0, 1), (0, 1))).1.1
          ((softHalves node pre).getD ((0, 1), (0, 1))).1.2 with
      | none => rfl
      | some x =>
        cases hy : softCut sur k q b ((softHalves node pre).getD ((0, 1), (0, 1))).2.1
            ((softHalves node pre).getD ((0, 1), (0, 1))).2.2 with
        | none => rfl
        | some y => exact ⟨_, rfl, rfl, List.mem_cons_self .., Or.inr ⟨rfl, hN⟩⟩
  | none _ hN =>
    have e : softCut sur k (Need.this hr) v node pre = some ⟨[(hr, v)], []⟩ := by cases v <;> rfl
    rw [softCut_none, e]
    exact ⟨_, rfl, rfl, List.mem_singleton.2 rfl, Or.inr ⟨rfl, hN⟩⟩

/-! ## 2. `SplitCut` for every need with no `%lax` -/

/-- A cut against itself, with no op. -/
theorem splitRel_same {N : Nat} {P : Regs → Prop} (O : Oracle σ) (scry : Noun) (c : Cut)
    (hno : (c.tries.map (·.1)).Nodup) (hnd : (c.own.map (·.1)).Nodup)
    (hap : ∀ o ∈ c.own, ∀ t ∈ c.tries, o.1 ∉ flattenNeed t.2.2) :
    SplitRel O scry N P [] (some c) (some c) :=
  ⟨List.Perm.refl _, hno, hnd, hnd, hap, hap, fun y hy _ => ⟨y, hy, rfl⟩,
    fun _ _ m' hPm hown => ⟨m', A 0, rfl, hPm, fun y hy _ => hown y hy, fun _ _ _ => rfl⟩⟩

/-- The nouns of a half: one noun at the place of the half, or none when the half asks nothing (`+soft-make`,
Hoon line 5320, gives it no label). -/
def HalfG (G : List Taken) (v : Noun) (n : Need) (l : List Nat) (np : Nat × Nat) : Prop :=
  G = [⟨v, n, l, np.1, np.2⟩] ∨ (G = [] ∧ n = Need.none ∧ ∀ a ∈ l, a = 1)

theorem HalfG.cut {G : List Taken} {v : Noun} {n : Need} {l : List Nat} {np : Nat × Nat} (h : HalfG G v n l np)
    (sur : NeedOrd) (k : Sock) : cutAll sur k G = cutOne sur k ⟨v, n, l, np.1, np.2⟩ := by
  rcases h with rfl | ⟨rfl, rfl, hl⟩
  · rw [cutAll_one]
    cases cutOne sur k ⟨v, n, l, np.1, np.2⟩ with
    | none => rfl
    | some c => cases c; simp
  · have hall : l.all (fun a => (slot? a v).isSome) = true :=
      List.all_eq_true.2 fun a ha => by rw [hl a ha, slot?_one]; rfl
    simp only [cutAll_nil, cutOne, hall, if_true, softCut_none]

theorem HalfG.regs {G : List Taken} {v : Noun} {n : Need} {l : List Nat} {np : Nat × Nat} (h : HalfG G v n l np)
    {x : Nat} (hx : TReg G x) : x ∈ flattenNeed n := by
  obtain ⟨t, ht, hx⟩ := hx
  rcases h with rfl | ⟨rfl, _, _⟩
  · rw [List.mem_singleton.1 ht] at hx; exact hx
  · cases ht

set_option maxHeartbeats 800000 in
/-- **`SplitCut` for every need with no `%lax`** (`+split-need`, Hoon line 6452, through `+soft-split`, line
5356).  The whole is the noun `[x y]` for the need at the place `np`; the pieces are `x` for the head's need and
`y` for the tail's at the two halves of the place (none for a half that asks nothing); the ops are those of
`SplitN`.  The need names no register twice and its registers are below `N`; the two halves together name no
register twice; the looks of the whole are there exactly when those of the pieces are. -/
theorem splitCut_need {N : Nat} {P : Regs → Prop} (hP : Stable N P) (O : Oracle σ) (scry : Noun) (sur : NeedOrd)
    (k : Sock) {ned nh nt : Need} {K : List Pole} (S : SplitN N ned nh nt K)
    (hnd : (flattenNeed ned).Nodup) (hnd' : (flattenNeed nh ++ flattenNeed nt).Nodup)
    (hreg : ∀ r ∈ flattenNeed ned, r < N)
    (x y : Noun) (lok lh lt : List Nat) (np : Nat × Nat) {Gh Gt : List Taken}
    (hlok : lok.all (fun a => (slot? a (Noun.cell x y)).isSome) =
      (lh.all (fun a => (slot? a x).isSome) && lt.all (fun a => (slot? a y).isSome)))
    (hGh : HalfG Gh x nh lh (descend np 0)) (hGt : HalfG Gt y nt lt (descend np 1)) :
    SplitCut O scry N P sur k K [⟨Noun.cell x y, ned, lok, np.1, np.2⟩] (Gh ++ Gt) := by
  have hd0 : descend np 0 = ((softHalves np.1 np.2).getD ((0, 1), (0, 1))).1 := (descend_halves np).1
  have hd1 : descend np 1 = ((softHalves np.1 np.2).getD ((0, 1), (0, 1))).2 := (descend_halves np).2
  -- the cut of the whole and the cut of the pieces, the looks apart
  have key : ∀ (cw cp : Option Cut),
      cw = softCut sur k ned (Noun.cell x y) np.1 np.2 →
      cp = ((softCut sur k nh x (descend np 0).1 (descend np 0).2).bind fun a =>
        (softCut sur k nt y (descend np 1).1 (descend np 1).2).map fun b =>
          (⟨a.own ++ b.own, a.tries ++ b.tries⟩ : Cut)) →
      SplitRel O scry N P K cw cp →
      SplitCut O scry N P sur k K [⟨Noun.cell x y, ned, lok, np.1, np.2⟩] (Gh ++ Gt) := by
    intro cw cp ew ep hR
    unfold SplitCut
    rw [cutAll_append, hGh.cut, hGt.cut]
    have e1 : cutAll sur k [(⟨Noun.cell x y, ned, lok, np.1, np.2⟩ : Taken)] =
        cutOne sur k ⟨Noun.cell x y, ned, lok, np.1, np.2⟩ :=
      (HalfG.cut (Or.inl rfl : HalfG _ (Noun.cell x y) ned lok np) sur k)
    rw [e1]
    simp only [cutOne, hlok]
    cases h1 : lh.all (fun a => (slot? a x).isSome) with
    | false => simp [SplitRel]
    | true =>
      cases h2 : lt.all (fun a => (slot? a y).isSome) with
      | false =>
        simp only [Bool.and_false, Bool.false_eq_true, if_false, if_true, Option.map_none]
        cases softCut sur k nh x (descend np 0).1 (descend np 0).2 <;> simp [SplitRel]
      | true =>
        simp only [Bool.and_self, if_true]
        rw [← ew, ← ep]
        exact hR
  cases S with
  | pair _ _ =>
    refine key _ _ rfl rfl ?_
    rw [softCut_pair_cell, hd0, hd1]
    cases hx : softCut sur k nh x ((softHalves np.1 np.2).getD ((0, 1), (0, 1))).1.1
        ((softHalves np.1 np.2).getD ((0, 1), (0, 1))).1.2 with
    | none => trivial
    | some cx =>
      cases hy : softCut sur k nt y ((softHalves np.1 np.2).getD ((0, 1), (0, 1))).2.1
          ((softHalves np.1 np.2).getD ((0, 1), (0, 1))).2.2 with
      | none => trivial
      | some cy =>
        have ok := (softCut_ok sur k nh x _ _ cx hx).pair (softCut_ok sur k nt y _ _ cy hy)
        exact splitRel_same O scry _
          (nodes_halves (softCut_nodes sur k nh x _ _ cx hx) (softCut_nodes sur k nt y _ _ cy hy)).2
          (ok.nodup hnd) (ok.apart hnd)
  | none =>
    refine key _ _ rfl rfl ?_
    rw [softCut_none, softCut_none, softCut_none]
    exact splitRel_same O scry _ List.nodup_nil List.nodup_nil (fun _ ho => by cases ho)
  | this r h t hh ht hne =>
    have eh : Gh = [⟨x, Need.this h, lh, (descend np 0).1, (descend np 0).2⟩] := by
      rcases hGh with e | ⟨_, e, _⟩
      · exact e
      · cases e
    have et : Gt = [⟨y, Need.this t, lt, (descend np 1).1, (descend np 1).2⟩] := by
      rcases hGt with e | ⟨_, e, _⟩
      · exact e
      · cases e
    rw [eh, et]
    exact splitCut_this hP O scry sur k x y r h t lok lh lt np.1 np.2 _ _ _ _
      (hreg r (by simp [flattenNeed])) hh ht hne hlok
  | both r h t hr tr nh nt Mh Mt =>
    refine key _ _ rfl rfl ?_
    rw [softCut_both_cell, hd0, hd1]
    have mh := Mh.cut sur k x ((softHalves np.1 np.2).getD ((0, 1), (0, 1))).1.1
      ((softHalves np.1 np.2).getD ((0, 1), (0, 1))).1.2
    have mt := Mt.cut sur k y ((softHalves np.1 np.2).getD ((0, 1), (0, 1))).2.1
      ((softHalves np.1 np.2).getD ((0, 1), (0, 1))).2.2
    cases hx : softCut sur k h x ((softHalves np.1 np.2).getD ((0, 1), (0, 1))).1.1
        ((softHalves np.1 np.2).getD ((0, 1), (0, 1))).1.2 with
    | none =>
      rw [hx] at mh
      rw [mh]
      trivial
    | some cx =>
      rw [hx] at mh
      obtain ⟨cx', ex', tx', mx', ox'⟩ := mh
      rw [ex']
      cases hy : softCut sur k t y ((softHalves np.1 np.2).getD ((0, 1), (0, 1))).2.1
          ((softHalves np.1 np.2).getD ((0, 1), (0, 1))).2.2 with
      | none =>
        rw [hy] at mt
        rw [mt]
        trivial
      | some cy =>
        rw [hy] at mt
        obtain ⟨cy', ey', ty', my', oy'⟩ := mt
        rw [ey']
        simp only [Option.bind_some, Option.map_some]
        have okx := softCut_ok sur k h x _ _ cx hx
        have oky := softCut_ok sur k t y _ _ cy hy
        have okx' := softCut_ok sur k nh x _ _ cx' ex'
        have oky' := softCut_ok sur k nt y _ _ cy' ey'
        have okp := okx.pair oky
        have okp' := okx'.pair oky'
        have hnd0 : (flattenNeed (Need.pair h t)).Nodup := by
          simp only [flattenNeed] at hnd ⊢; exact (List.nodup_cons.1 hnd).2
        have hrn : r ∉ flattenNeed (Need.pair h t) := by
          simp only [flattenNeed] at hnd ⊢; exact (List.nodup_cons.1 hnd).1
        have hsubx : ∀ z ∈ cx.own, z ∈ cx'.own := fun z hz => by
          rcases ox' with e | ⟨e, _⟩ <;> rw [e]
          · exact hz
          · exact List.mem_cons_of_mem _ hz
        have hsuby : ∀ z ∈ cy.own, z ∈ cy'.own := fun z hz => by
          rcases oy' with e | ⟨e, _⟩ <;> rw [e]
          · exact hz
          · exact List.mem_cons_of_mem _ hz
        have hlowx : ∀ z ∈ cx'.own, z.1 < N → z ∈ cx.own := fun z hz hlt => by
          rcases ox' with e | ⟨e, hN⟩
          · rw [← e]; exact hz
          · rw [e] at hz
            rcases List.mem_cons.1 hz with rfl | hz
            · exact absurd hlt (Nat.not_lt.2 hN)
            · exact hz
        have hlowy : ∀ z ∈ cy'.own, z.1 < N → z ∈ cy.own := fun z hz hlt => by
          rcases oy' with e | ⟨e, hN⟩
          · rw [← e]; exact hz
          · rw [e] at hz
            rcases List.mem_cons.1 hz with rfl | hz
            · exact absurd hlt (Nat.not_lt.2 hN)
            · exact hz
        have htr : cx'.tries ++ cy'.tries = cx.tries ++ cy.tries := by rw [tx', ty']
        refine ⟨by rw [htr], ?_, ?_, okp'.nodup hnd', ?_, ?_, ?_, ?_⟩
        · exact (nodes_halves (softCut_nodes sur k h x _ _ cx hx) (softCut_nodes sur k t y _ _ cy hy)).2
        · show ((r, Noun.cell x y) :: (cx.own ++ cy.own)).map (·.1) |>.Nodup
          rw [List.map_cons]
          exact List.nodup_cons.2 ⟨fun hin => hrn (okp.sub.subset hin), okp.nodup hnd0⟩
        · intro o ho t' ht' hin
          rcases List.mem_cons.1 ho with rfl | ho
          · exact hrn (okp.tries t' ht' _ hin)
          · exact okp.apart hnd0 o ho t' ht' hin
        · intro o ho t' ht' hin
          exact okp'.apart hnd' o ho t' (by show t' ∈ cx'.tries ++ cy'.tries; rw [htr]; exact ht') hin
        · intro z hz hlt
          rcases List.mem_append.1 hz with hz | hz
          · exact ⟨z, List.mem_cons_of_mem _ (List.mem_append_left _ (hlowx z hz hlt)), rfl⟩
          · exact ⟨z, List.mem_cons_of_mem _ (List.mem_append_right _ (hlowy z hz hlt)), rfl⟩
        · intro st tc m' hPm hown
          have gh := hown (hr, x) (List.mem_append_left _ mx')
          have gt := hown (tr, y) (List.mem_append_right _ my')
          have rh : read hr m' = some x := by simp only [read, gh]
          have rt : read tr m' = some y := by simp only [read, gt]
          have hrN : r < N := hreg r (by simp [flattenNeed])
          refine ⟨HoonMap.put m' r (some (Noun.cell x y)), A 0, runOps_con O scry st tc hr tr r m' x y rh rt,
            hP _ _ hPm (Above.put N m' r _ hrN), ?_, ?_⟩
          · intro z hz _
            rcases List.mem_cons.1 hz with rfl | hz
            · rw [HoonMap.get_put, if_pos rfl]
            · have hzr : z.1 ≠ r := fun e => hrn (e ▸ okp.mem hz)
              rw [HoonMap.get_put, if_neg hzr]
              rcases List.mem_append.1 hz with hz | hz
              · exact hown z (List.mem_append_left _ (hsubx z hz))
              · exact hown z (List.mem_append_right _ (hsuby z hz))
          · intro z _ hz
            rw [HoonMap.get_put, if_neg (fun e => hz (r, Noun.cell x y) (List.mem_cons_self ..) e.symm)]

/-! ## 3. The looks of the halves -/

/-- An axis from 2 on goes the way of its `+cap` and then the way of its `+mas`. -/
theorem peg_capmas {a : Nat} (ha : 2 ≤ a) : Hoon.pegF (cap a) (mas a) = a := by
  have hc := cap_cases a ha
  have hc2 : 2 ≤ cap a := by rcases hc with e | e <;> omega
  have hm := mas_pos a ha
  obtain ⟨e1, e2⟩ := capmas_zpeg (cap a) hc2 (mas a) hm
  refine capmas_inj _ _ (Nat.le_trans hc2 (zpeg_ge _ _ hm)) ha ?_ ?_
  · rw [e1]; rcases hc with e | e <;> rw [e] <;> simp [cap]
  · rw [e2]
    have : mas (cap a) = 1 := by rcases hc with e | e <;> rw [e] <;> simp [mas]
    rw [this, zpeg_left _ hm]

theorem slot_capmas {a : Nat} (ha : 2 ≤ a) (s : Noun) : slot? a s = (slot? (cap a) s).bind (slot? (mas a)) := by
  have hc := cap_cases a ha
  have h := slot_zpeg (cap a) (by rcases hc with e | e <;> omega) s (mas a) (mas_pos a ha)
  rw [peg_capmas ha] at h
  exact h

theorem foldl_none_fix {α β : Type} (f : Option α → β → Option α) (hf : ∀ a, f none a = none) :
    ∀ (l : List β), l.foldl f none = none
  | [] => rfl
  | a :: l => by rw [List.foldl_cons, hf, foldl_none_fix f hf l]

/-- The fold of `+split-sure` over the looks (Hoon line 6435): no look is 0, and the looks of the head and of the
tail are the `+mas` of the looks from 4 on, by their `+cap`. -/
theorem splitFold_spec (f : Option (LS × LS) → Nat → Option (LS × LS)) (hf0 : ∀ a, f none a = none)
    (hf : ∀ (h t : LS) a, f (some (h, t)) a = if a = 0 then Option.none
      else if a = 1 ∨ a = 2 ∨ a = 3 then some (h, t)
      else if cap a = 2 then some (HoonSet.put h (mas a), t) else some (h, HoonSet.put t (mas a))) :
    ∀ (l : List Nat) (h t h' t' : LS), l.foldl f (some (h, t)) = some (h', t') →
      (∀ a ∈ l, a ≠ 0) ∧
      (∀ z, z ∈ HoonSet.toList h' ↔ z ∈ HoonSet.toList h ∨ ∃ a ∈ l, 4 ≤ a ∧ cap a = 2 ∧ z = mas a) ∧
      (∀ z, z ∈ HoonSet.toList t' ↔ z ∈ HoonSet.toList t ∨ ∃ a ∈ l, 4 ≤ a ∧ cap a ≠ 2 ∧ z = mas a)
  | [], h, t, h', t', e => by
    simp only [List.foldl_nil, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    simp
  | a :: l, h, t, h', t', e => by
    rw [List.foldl_cons, hf] at e
    by_cases a0 : a = 0
    · rw [if_pos a0, foldl_none_fix f hf0] at e; cases e
    rw [if_neg a0] at e
    by_cases a3 : a = 1 ∨ a = 2 ∨ a = 3
    · rw [if_pos a3] at e
      obtain ⟨i1, i2, i3⟩ := splitFold_spec f hf0 hf l h t h' t' e
      refine ⟨fun b hb => ?_, fun z => ?_, fun z => ?_⟩
      · rcases List.mem_cons.1 hb with rfl | hb
        · exact a0
        · exact i1 b hb
      · rw [i2 z]
        constructor
        · rintro (hz | ⟨b, hb, r⟩)
          · exact Or.inl hz
          · exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, r⟩
        · rintro (hz | ⟨b, hb, r⟩)
          · exact Or.inl hz
          · rcases List.mem_cons.1 hb with rfl | hb
            · omega
            · exact Or.inr ⟨b, hb, r⟩
      · rw [i3 z]
        constructor
        · rintro (hz | ⟨b, hb, r⟩)
          · exact Or.inl hz
          · exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, r⟩
        · rintro (hz | ⟨b, hb, r⟩)
          · exact Or.inl hz
          · rcases List.mem_cons.1 hb with rfl | hb
            · omega
            · exact Or.inr ⟨b, hb, r⟩
    · rw [if_neg a3] at e
      have a4 : 4 ≤ a := by omega
      by_cases hc : cap a = 2
      · rw [if_pos hc] at e
        obtain ⟨i1, i2, i3⟩ := splitFold_spec f hf0 hf l _ t h' t' e
        refine ⟨fun b hb => ?_, fun z => ?_, fun z => ?_⟩
        · rcases List.mem_cons.1 hb with rfl | hb
          · exact a0
          · exact i1 b hb
        · rw [i2 z, HoonSet.mem_put]
          constructor
          · rintro ((hz | hz) | ⟨b, hb, r⟩)
            · exact Or.inr ⟨a, List.mem_cons_self .., a4, hc, hz⟩
            · exact Or.inl hz
            · exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, r⟩
          · rintro (hz | ⟨b, hb, r⟩)
            · exact Or.inl (Or.inr hz)
            · rcases List.mem_cons.1 hb with rfl | hb
              · exact Or.inl (Or.inl r.2.2)
              · exact Or.inr ⟨b, hb, r⟩
        · rw [i3 z]
          constructor
          · rintro (hz | ⟨b, hb, r⟩)
            · exact Or.inl hz
            · exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, r⟩
          · rintro (hz | ⟨b, hb, r⟩)
            · exact Or.inl hz
            · rcases List.mem_cons.1 hb with rfl | hb
              · exact absurd hc r.2.1
              · exact Or.inr ⟨b, hb, r⟩
      · rw [if_neg hc] at e
        obtain ⟨i1, i2, i3⟩ := splitFold_spec f hf0 hf l h _ h' t' e
        refine ⟨fun b hb => ?_, fun z => ?_, fun z => ?_⟩
        · rcases List.mem_cons.1 hb with rfl | hb
          · exact a0
          · exact i1 b hb
        · rw [i2 z]
          constructor
          · rintro (hz | ⟨b, hb, r⟩)
            · exact Or.inl hz
            · exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, r⟩
          · rintro (hz | ⟨b, hb, r⟩)
            · exact Or.inl hz
            · rcases List.mem_cons.1 hb with rfl | hb
              · exact absurd r.2.1 hc
              · exact Or.inr ⟨b, hb, r⟩
        · rw [i3 z, HoonSet.mem_put]
          constructor
          · rintro ((hz | hz) | ⟨b, hb, r⟩)
            · exact Or.inr ⟨a, List.mem_cons_self .., a4, hc, hz⟩
            · exact Or.inl hz
            · exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, r⟩
          · rintro (hz | ⟨b, hb, r⟩)
            · exact Or.inl (Or.inr hz)
            · rcases List.mem_cons.1 hb with rfl | hb
              · exact Or.inl (Or.inl r.2.2)
              · exact Or.inr ⟨b, hb, r⟩

/-- **What `+split-sure` does to the looks.** -/
theorem splitLok_spec {lok lh lt : LS} (h : splitLok lok = some (lh, lt)) :
    (∀ a ∈ HoonSet.toList lok, a ≠ 0) ∧
    (∀ z, z ∈ HoonSet.toList lh ↔ ∃ a ∈ HoonSet.toList lok, 4 ≤ a ∧ cap a = 2 ∧ z = mas a) ∧
    (∀ z, z ∈ HoonSet.toList lt ↔ ∃ a ∈ HoonSet.toList lok, 4 ≤ a ∧ cap a ≠ 2 ∧ z = mas a) := by
  unfold splitLok at h
  obtain ⟨i1, i2, i3⟩ := splitFold_spec _ (fun _ => rfl) (fun _ _ _ => rfl) _ _ _ _ _ h
  refine ⟨i1, fun z => ?_, fun z => ?_⟩
  · rw [i2 z]; simp [HoonSet.mem_empty]
  · rw [i3 z]; simp [HoonSet.mem_empty]

/-- **The looks of the whole are there exactly when those of the halves are.** -/
theorem splitLok_looks {lok lh lt : LS} (h : splitLok lok = some (lh, lt)) (x y : Noun) :
    (HoonSet.toList lok).all (fun a => (slot? a (Noun.cell x y)).isSome) =
      ((HoonSet.toList lh).all (fun a => (slot? a x).isSome) &&
        (HoonSet.toList lt).all (fun a => (slot? a y).isSome)) := by
  obtain ⟨i1, i2, i3⟩ := splitLok_spec h
  have s2 : slot? 2 (Noun.cell x y) = some x := by rw [zslot_two]; rfl
  have s3 : slot? 3 (Noun.cell x y) = some y := by rw [zslot_three]; rfl
  have big : ∀ a, 4 ≤ a → (cap a = 2 → slot? a (Noun.cell x y) = slot? (mas a) x) ∧
      (cap a ≠ 2 → slot? a (Noun.cell x y) = slot? (mas a) y) := by
    intro a ha
    have hs := slot_capmas (by omega : 2 ≤ a) (Noun.cell x y)
    constructor
    · intro hc; rw [hs, hc, s2]; rfl
    · intro hc
      have hc3 : cap a = 3 := by rcases cap_cases a (by omega) with e | e <;> simp_all
      rw [hs, hc3, s3]; rfl
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, List.all_eq_true]
  constructor
  · intro hall
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · obtain ⟨a, ha, a4, hc, rfl⟩ := (i2 z).1 hz
      rw [← (big a a4).1 hc]; exact hall a ha
    · obtain ⟨a, ha, a4, hc, rfl⟩ := (i3 z).1 hz
      rw [← (big a a4).2 hc]; exact hall a ha
  · rintro ⟨hh, ht⟩ a ha
    have a0 := i1 a ha
    by_cases a4 : 4 ≤ a
    · by_cases hc : cap a = 2
      · rw [(big a a4).1 hc]; exact hh _ ((i2 _).2 ⟨a, ha, a4, hc, rfl⟩)
      · rw [(big a a4).2 hc]; exact ht _ ((i3 _).2 ⟨a, ha, a4, hc, rfl⟩)
    · rcases (by omega : a = 1 ∨ a = 2 ∨ a = 3) with rfl | rfl | rfl
      · rw [slot?_one]; rfl
      · rw [s2]; rfl
      · rw [s3]; rfl

/-! ## 4. `+split-need` of the model -/

theorem MustN.mono {N N' : Nat} {h nh : Need} {hr : Nat} (M : MustN N' h hr nh) (hN : N ≤ N') : MustN N h hr nh := by
  cases M with
  | both _ h1 t1 => exact MustN.both _ _ _
  | this _ => exact MustN.this _
  | pair p q _ h1 => exact MustN.pair _ _ _ (Nat.le_trans hN h1)
  | none _ h1 => exact MustN.none _ (Nat.le_trans hN h1)

theorem MustN.reg {N : Nat} {h nh : Need} {hr : Nat} (M : MustN N h hr nh) : hr ∈ flattenNeed nh := by
  cases M <;> simp [flattenNeed]

/-- **`+must-at`** (Hoon line 6491) on a need with no `%lax` is `+must`: `MustN`, with a new register for a
`%pair` and a `%none`. -/
theorem mustAt_spec {h nh : Need} {hr o : Nat} {g g' : Gen TM} (e : mustAt o h g = some ((hr, nh), g'))
    (hnl : noLax h = true) :
    MustN g.re h hr nh ∧ noLax nh = true ∧
      ((flattenNeed nh = flattenNeed h ∧ g' = g) ∨
        (flattenNeed nh = g.re :: flattenNeed h ∧ g' = { g with re := g.re + 1 })) := by
  cases h with
  | both r h1 t1 =>
    have e' : some ((r, Need.both r h1 t1), g) = some ((hr, nh), g') := e
    cases e'
    exact ⟨MustN.both _ _ _, hnl, Or.inl ⟨rfl, rfl⟩⟩
  | this r =>
    have e' : some ((r, Need.this r), g) = some ((hr, nh), g') := e
    cases e'
    exact ⟨MustN.this _, hnl, Or.inl ⟨rfl, rfl⟩⟩
  | pair p q =>
    have e' : some ((g.re, Need.both g.re p q), ({ g with re := g.re + 1 } : Gen TM)) = some ((hr, nh), g') := e
    cases e'
    exact ⟨MustN.pair _ _ _ (Nat.le_refl _), hnl, Or.inr ⟨rfl, rfl⟩⟩
  | none =>
    have e' : some ((g.re, Need.this g.re), ({ g with re := g.re + 1 } : Gen TM)) = some ((hr, nh), g') := e
    cases e'
    exact ⟨MustN.none _ (Nat.le_refl _), rfl, Or.inr ⟨rfl, rfl⟩⟩
  | lax _ _ _ _ => cases hnl

/-- New registers in front of two lists of old ones. -/
theorem nodup_ins {l1 l2 : List Nat} {N a b : Nat} (hl : (l1 ++ l2).Nodup) (h1 : ∀ x ∈ l1 ++ l2, x < N)
    (ha : N ≤ a) (hb : a < b) :
    ((a :: l1) ++ l2).Nodup ∧ (l1 ++ (a :: l2)).Nodup ∧ ((a :: l1) ++ (b :: l2)).Nodup := by
  have na : a ∉ l1 ++ l2 := fun h => by have := h1 a h; omega
  have nb : b ∉ l1 ++ l2 := fun h => by have := h1 b h; omega
  refine ⟨List.nodup_cons.2 ⟨na, hl⟩, List.perm_middle.nodup_iff.2 (List.nodup_cons.2 ⟨na, hl⟩), ?_⟩
  rw [List.cons_append]
  refine List.nodup_cons.2 ⟨fun h => ?_, List.perm_middle.nodup_iff.2 (List.nodup_cons.2 ⟨nb, hl⟩)⟩
  rcases List.mem_append.1 h with h | h
  · exact na (List.mem_append_left _ h)
  · rcases List.mem_cons.1 h with h | h
    · omega
    · exact na (List.mem_append_right _ h)

set_option maxHeartbeats 800000 in
/-- **`+split-need`** (Hoon line 6452) on a need with no `%lax`, in a state that emits code: the halves and the ops
are those of `SplitN`, the ops are in front of the body of the block `o`, the halves name no register twice, each
of their registers is one of the need or new, and they hold no `%lax`. -/
theorem splitNeed_spec {ned nh nt : Need} {o : Nat} {g g' : Gen TM}
    (h : splitNeed ned o g = some ((nh, nt), g')) (hd : g.drop = false) (hnl : noLax ned = true)
    (hnd : (flattenNeed ned).Nodup) (hreg : ∀ r ∈ flattenNeed ned, r < g.re) :
    ∃ K, SplitN g.re ned nh nt K ∧ Prep (fun x => if x = o then K else []) g g' ∧
      (flattenNeed nh ++ flattenNeed nt).Nodup ∧
      (∀ r ∈ flattenNeed nh ++ flattenNeed nt, r < g'.re ∧ (r ∈ flattenNeed ned ∨ g.re ≤ r)) ∧
      (∀ p ∈ K, ∀ x ∈ Opt.poleRegs p, x < g'.re) ∧ noLax nh = true ∧ noLax nt = true := by
  have pnil : Prep (fun x => if x = o then ([] : List Pole) else []) g g :=
    (Prep.refl g).congr (fun y => by split <;> rfl)
  cases ned with
  | pair p q =>
    have h' : some ((p, q), g) = some ((nh, nt), g') := h
    cases h'
    have hl : noLax nh = true ∧ noLax nt = true := by
      have : (noLax nh && noLax nt) = true := hnl
      simpa using this
    exact ⟨[], SplitN.pair _ _, pnil, hnd, fun r hr => ⟨hreg r hr, Or.inl hr⟩, fun _ hp => (by cases hp),
      hl.1, hl.2⟩
  | none =>
    have h' : some ((Need.none, Need.none), g) = some ((nh, nt), g') := h
    cases h'
    exact ⟨[], SplitN.none, pnil, List.nodup_nil, fun r hr => (by cases hr), fun _ hp => (by cases hp), rfl, rfl⟩
  | lax _ _ _ _ => cases hnl
  | this r =>
    obtain ⟨h1, g1, e1, h⟩ := bindC_some h
    have e1' : some (g.re, ({ g with re := g.re + 1 } : Gen TM)) = some (h1, g1) := e1
    cases e1'
    obtain ⟨t1, g2, e2, h⟩ := bindC_some h
    have e2' : some (g.re + 1, ({ g with re := g.re + 1 + 1 } : Gen TM)) = some (t1, g2) := e2
    cases e2'
    obtain ⟨u, g3, e3, h⟩ := bindC_some h
    have h' : some ((Need.this g.re, Need.this (g.re + 1)), g3) = some ((nh, nt), g') := h
    cases h'
    have hr3 : g'.re = g.re + 1 + 1 := addOps_re e3
    have hrN : r < g.re := hreg r (by simp [flattenNeed])
    have P1 : Prep (fun _ => []) g ({ g with re := g.re + 1 + 1 } : Gen TM) := Prep.re g _ (by omega)
    have P2 := prep_addOps ({ g with re := g.re + 1 + 1 } : Gen TM) g' o [Pole.con g.re (g.re + 1) r] hd e3
    refine ⟨[Pole.con g.re (g.re + 1) r], SplitN.this r _ _ (Nat.le_refl _) (by omega) (by omega),
      (P1.trans P2).congr (fun y => by by_cases hy : y = o <;> simp [hy]), by simp [flattenNeed], fun x hx => ?_, fun p hp x hx => ?_,
      rfl, rfl⟩
    · simp only [flattenNeed, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨by omega, Or.inr (Nat.le_refl _)⟩
      · exact ⟨by omega, Or.inr (by omega)⟩
    · rw [List.mem_singleton.1 hp] at hx
      simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> omega
  | both r h0 t0 =>
    obtain ⟨⟨hr, nh0⟩, g1, e1, h⟩ := bindC_some h
    obtain ⟨⟨tr, nt0⟩, g2, e2, h⟩ := bindC_some h
    obtain ⟨u, g3, e3, h⟩ := bindC_some h
    have h' : some ((nh0, nt0), g3) = some ((nh, nt), g') := h
    cases h'
    have hl : noLax h0 = true ∧ noLax t0 = true := by
      have : (noLax h0 && noLax t0) = true := hnl
      simpa using this
    obtain ⟨M1, l1, c1⟩ := mustAt_spec e1 hl.1
    obtain ⟨M2, l2, c2⟩ := mustAt_spec e2 hl.2
    have hr3 : g'.re = g2.re := addOps_re e3
    simp only [flattenNeed] at hnd hreg
    obtain ⟨hrn, hnd0⟩ := List.nodup_cons.1 hnd
    have hold : ∀ x ∈ flattenNeed h0 ++ flattenNeed t0, x < g.re := fun x hx => hreg x (List.mem_cons_of_mem _ hx)
    have hrN : r < g.re := hreg r (List.mem_cons_self ..)
    -- the state before the op: `g` with a greater counter of registers
    have hg1 : g1 = { g with re := g1.re } ∧ g.re ≤ g1.re := by
      rcases c1 with ⟨_, e⟩ | ⟨_, e⟩ <;> subst e
      · exact ⟨rfl, Nat.le_refl _⟩
      · exact ⟨rfl, Nat.le_succ _⟩
    have hg2 : g2 = { g1 with re := g2.re } ∧ g1.re ≤ g2.re := by
      rcases c2 with ⟨_, e⟩ | ⟨_, e⟩ <;> subst e
      · exact ⟨rfl, Nat.le_refl _⟩
      · exact ⟨rfl, Nat.le_succ _⟩
    have hg2' : g2 = { g with re := g2.re } := by rw [hg2.1, hg1.1]
    have hd2 : g2.drop = false := by rw [hg2']; exact hd
    have P1 : Prep (fun _ => []) g g2 := by rw [hg2']; exact Prep.re g _ (Nat.le_trans hg1.2 hg2.2)
    have P2 := prep_addOps g2 g' o [Pole.con hr tr r] hd2 e3
    -- the registers of the halves
    have hregs : (flattenNeed nh ++ flattenNeed nt).Nodup ∧
        ∀ x ∈ flattenNeed nh ++ flattenNeed nt, x < g2.re ∧ (x ∈ flattenNeed h0 ++ flattenNeed t0 ∨ g.re ≤ x) := by
      rcases c1 with ⟨f1, e1'⟩ | ⟨f1, e1'⟩ <;> rcases c2 with ⟨f2, e2'⟩ | ⟨f2, e2'⟩ <;> subst e1' <;> subst e2' <;>
        rw [f1, f2]
      · exact ⟨hnd0, fun x hx => ⟨hold x hx, Or.inl hx⟩⟩
      · refine ⟨(nodup_ins hnd0 hold (Nat.le_refl _) (Nat.lt_succ_self _)).2.1, fun x hx => ?_⟩
        rcases List.mem_append.1 hx with hx | hx
        · exact ⟨Nat.lt_succ_of_lt (hold x (List.mem_append_left _ hx)), Or.inl (List.mem_append_left _ hx)⟩
        · rcases List.mem_cons.1 hx with rfl | hx
          · exact ⟨Nat.lt_succ_self _, Or.inr (Nat.le_refl _)⟩
          · exact ⟨Nat.lt_succ_of_lt (hold x (List.mem_append_right _ hx)), Or.inl (List.mem_append_right _ hx)⟩
      · refine ⟨(nodup_ins hnd0 hold (Nat.le_refl _) (Nat.lt_succ_self _)).1, fun x hx => ?_⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨Nat.lt_succ_self _, Or.inr (Nat.le_refl _)⟩
        · exact ⟨Nat.lt_succ_of_lt (hold x hx), Or.inl hx⟩
      · refine ⟨(nodup_ins hnd0 hold (Nat.le_refl _) (Nat.lt_succ_self _)).2.2, fun x hx => ?_⟩
        show x < g.re + 1 + 1 ∧ _
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨by omega, Or.inr (Nat.le_refl _)⟩
        · rcases List.mem_append.1 hx with hx | hx
          · exact ⟨by have := hold x (List.mem_append_left _ hx); omega, Or.inl (List.mem_append_left _ hx)⟩
          · rcases List.mem_cons.1 hx with rfl | hx
            · exact ⟨Nat.lt_succ_self _, Or.inr (Nat.le_succ _)⟩
            · exact ⟨by have := hold x (List.mem_append_right _ hx); omega,
                Or.inl (List.mem_append_right _ hx)⟩
    refine ⟨[Pole.con hr tr r], SplitN.both r h0 t0 hr tr nh nt M1 (M2.mono hg1.2),
      (P1.trans P2).congr (fun y => by by_cases hy : y = o <;> simp [hy]), hregs.1, fun x hx => ?_, fun p hp x hx => ?_, l1, l2⟩
    · obtain ⟨a, b⟩ := hregs.2 x hx
      refine ⟨by omega, ?_⟩
      rcases b with b | b
      · exact Or.inl (by simp only [flattenNeed]; exact List.mem_cons_of_mem _ b)
      · exact Or.inr b
    · rw [List.mem_singleton.1 hp] at hx
      simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · have := (hregs.2 _ (List.mem_append_left _ M1.reg)).1; omega
      · have := (hregs.2 _ (List.mem_append_right _ M2.reg)).1; omega
      · omega

end Formalization.SkaModel.RunSpec
