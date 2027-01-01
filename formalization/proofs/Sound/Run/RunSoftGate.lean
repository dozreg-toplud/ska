import proofs.Sound.Run.RunSoftSplit
import proofs.Sound.Run.RunZero
import proofs.Sound.Run.RunLerfSoft
import proofs.Sound.Run.RunBorn

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # RUN-S: the gate of `+soft-split`

`+soft-split` takes the entry `e` of a need at a soft label apart: it retires the label, splits
the sure need by `+split-sure` INTO THE BLOCK OF THE BOND of the call, and names each half anew (`+soft-make`,
with the place that `+soft-rel` gives).  This file derives, from `softSplit e s = some ((bh, bt), s')` of the
model (`CollapseSpecSoft.lean`), what `softX_respKS` of `RunSoftSplit.lean` asks.

1. `SplitN`, `MustN`: what `+split-need` and `+must` give for a need with no `%lax`, as a
   relation: the halves and the ops.  `MustN.cut`: the cut against the need that `+must` gives.
2. `splitRel_same`, `HalfG`, `splitCut_need`: **`SplitCut` for every need with no `%lax`** (`%pair` and `%none`: no op, the cut of a cell
   goes into both halves; `%this`: `con h t r`; `%both`: `con` of the registers that `+must`
   gives the halves).
3. `splitLok_looks`: the looks of the whole are there exactly when those of the halves are.
4. `splitNeed_spec`: `+split-need` of the model gives `SplitN`, and puts the ops in front of the body of the block.
5. `softSplit_eq`, `softSplit_gate`: **the gate**: the state after (`mkPiece`), and `SplitCut` for the entry
   against its halves.
6. `softSplit_ok`: the state after is well formed; its labels.
7. `softSplit_law`: **the law of the gate**: `Hook.RespK` at the block of the bond, through `softX_respKS`.
8. `splitCut_perm`: the cut of the same nouns in another order, given that the tries are at different nodes.
9. `splitRel_trans`, `splitRel_perm`, `splitRel_frame`: two steps one after the other, in another order, beside
   other nouns.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. What `+split-need` gives for a need with no `%lax` -/

/-- `+must` for a need with no `%lax`: the register that holds the noun whole, and the need
with it.  A `%both` and a `%this` have one; a `%pair` and a `%none` get a new one, at or above `N`. -/
inductive MustN (N : Nat) : Need → Nat → Need → Prop
  | both (r : Nat) (h t : Need) : MustN N (Need.both r h t) r (Need.both r h t)
  | this (r : Nat) : MustN N (Need.this r) r (Need.this r)
  | pair (p q : Need) (r : Nat) : N ≤ r → MustN N (Need.pair p q) r (Need.both r p q)
  | none (r : Nat) : N ≤ r → MustN N Need.none r (Need.this r)

/-- `+split-need` for a need with no `%lax`: the two halves and the ops.  A pair gives its
halves and no op; a register `r` gives two new registers and `con h t r`; a `%both` gives `con` of the registers
that `+must` gives its halves. -/
inductive SplitN (N : Nat) : Need → Need → Need → List Pole → Prop
  | pair (p q : Need) : SplitN N (Need.pair p q) p q []
  | none : SplitN N Need.none Need.none Need.none []
  | this (r h t : Nat) : N ≤ h → N ≤ t → h ≠ t →
      SplitN N (Need.this r) (Need.this h) (Need.this t) [Pole.con h t r]
  | both (r : Nat) (h t : Need) (hr tr : Nat) (nh nt : Need) : MustN N h hr nh → MustN N t tr nt →
      SplitN N (Need.both r h t) nh nt [Pole.con hr tr r]

/-- The ops of `+split-need` on a need without `%lax` are `%con`s. -/
theorem SplitN.pure {N : Nat} {ned nh nt : Need} {K : List Pole} (h : SplitN N ned nh nt K) :
    ∀ p ∈ K, pureOp p = true := by
  intro p hp
  cases h with
  | pair _ _ => cases hp
  | none => cases hp
  | this r h t _ _ _ => cases List.mem_singleton.1 hp; rfl
  | both r h t hr tr nh nt _ _ => cases List.mem_singleton.1 hp; rfl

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
            some ⟨[], [(node, Noun.atom n, Need.pair p q)]⟩ := by unfold softCut; rw [ite_eq_left hc]
        have e2 : softCut sur k (Need.both hr p q) (Noun.atom n) node pre =
            some ⟨[(hr, Noun.atom n)], [(node, Noun.atom n, Need.pair p q)]⟩ := by unfold softCut; rw [ite_eq_left hc]
        rw [e1]
        exact ⟨_, e2, rfl, List.mem_singleton.2 rfl, Or.inr ⟨rfl, hN⟩⟩
      · have e1 : softCut sur k (Need.pair p q) (Noun.atom n) node pre = Option.none := by
          unfold softCut; rw [ite_eq_right hc]
        have e2 : softCut sur k (Need.both hr p q) (Noun.atom n) node pre = Option.none := by
          unfold softCut; rw [ite_eq_right hc]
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

/-- Immediates, moves and conses are plain ops: none is a call or a `%rtl`. -/
theorem pureOps_plain {K : List Pole} (h : ∀ p ∈ K, pureOp p = true) : PlainOps K := fun p hp => by
  have := h p hp
  cases p <;> first | rfl | cases this

/-- A cut against itself, with no op. -/
theorem splitRel_same {N : Nat} {P : Regs → Prop} (O : Oracle σ) (scry : Noun) (c : Cut)
    (hno : (c.tries.map (·.1)).Nodup) (hnd : (c.own.map (·.1)).Nodup)
    (hap : ∀ o ∈ c.own, ∀ t ∈ c.tries, o.1 ∉ flattenNeed t.2.2) :
    SplitRel O scry N P [] (some c) (some c) :=
  ⟨List.Perm.refl _, hno, hnd, hnd, hap, hap, fun y hy _ => ⟨y, hy, rfl⟩,
    fun _ _ m' hPm hown => ⟨m', A 0, runOps_nil O scry _ _ _, hPm, fun y hy _ => hown y hy, fun _ _ _ => rfl⟩⟩

/-- The nouns of a half: one noun at the place of the half, or none when the half asks nothing (`+soft-make`
gives it no label). -/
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
    simp only [cutAll_nil, cutOne, hall, ite_true, softCut_none]

set_option maxHeartbeats 800000 in
/-- **`SplitCut` for every need with no `%lax`** (`+split-need`, through `+soft-split`, line
5453).  The whole is the noun `[x y]` for the need at the place `np`; the pieces are `x` for the head's need and
`y` for the tail's at the two halves of the place (none for a half that asks nothing); the ops are those of
`SplitN`.  The need names no register twice and its registers are below `N`; the two halves together name no
register twice; the looks of the whole are there exactly when those of the pieces are. -/
theorem splitCut_needW {N : Nat} {P : Regs → Prop} (O : Oracle σ) (scry : Noun) (sur : NeedOrd)
    (k : Sock) {ned nh nt : Need} {K : List Pole} (S : SplitN N ned nh nt K)
    (hnd : (flattenNeed ned).Nodup) (hnd' : (flattenNeed nh ++ flattenNeed nt).Nodup)
    (hreg : ∀ r ∈ flattenNeed ned, r < N)
    (hW : ∀ (m : Regs) (r : Nat) (v : Noun), P m → r ∈ flattenNeed ned → P (HoonMap.put m r (some v)))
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
        simp only [Bool.and_false, Bool.false_eq_true, ite_false, ite_true, Option.map_none]
        cases softCut sur k nh x (descend np 0).1 (descend np 0).2 <;> simp [SplitRel]
      | true =>
        simp only [Bool.and_self, ite_true]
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
    exact splitCut_thisW O scry sur k x y r h t lok lh lt np.1 np.2 _ _ _ _
      (hreg r (by simp [flattenNeed])) hh ht hne hlok (fun m v hm => hW m r v hm (by simp [flattenNeed]))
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
            hW _ r _ hPm (by simp [flattenNeed]), ?_, ?_⟩
          · intro z hz _
            rcases List.mem_cons.1 hz with rfl | hz
            · rw [HoonMap.get_put, ite_eq_left rfl]
            · have hzr : z.1 ≠ r := fun e => hrn (e ▸ okp.mem hz)
              rw [HoonMap.get_put, ite_eq_right hzr]
              rcases List.mem_append.1 hz with hz | hz
              · exact hown z (List.mem_append_left _ (hsubx z hz))
              · exact hown z (List.mem_append_right _ (hsuby z hz))
          · intro z _ hz
            rw [HoonMap.get_put, ite_eq_right (fun e => hz (r, Noun.cell x y) (List.mem_cons_self ..) e.symm)]

/-- `splitCut_needW` for a `P` that every write below `N` keeps.  (`splitCut_needW` asks only that a write into a
register of the need keeps `P`: so its steps can be chained along the way of `+into-need`, where the need of a
step holds registers that the step before made.) -/
theorem splitCut_need {N : Nat} {P : Regs → Prop} (hP : Stable N P) (O : Oracle σ) (scry : Noun) (sur : NeedOrd)
    (k : Sock) {ned nh nt : Need} {K : List Pole} (S : SplitN N ned nh nt K)
    (hnd : (flattenNeed ned).Nodup) (hnd' : (flattenNeed nh ++ flattenNeed nt).Nodup)
    (hreg : ∀ r ∈ flattenNeed ned, r < N)
    (x y : Noun) (lok lh lt : List Nat) (np : Nat × Nat) {Gh Gt : List Taken}
    (hlok : lok.all (fun a => (slot? a (Noun.cell x y)).isSome) =
      (lh.all (fun a => (slot? a x).isSome) && lt.all (fun a => (slot? a y).isSome)))
    (hGh : HalfG Gh x nh lh (descend np 0)) (hGt : HalfG Gt y nt lt (descend np 1)) :
    SplitCut O scry N P sur k K [⟨Noun.cell x y, ned, lok, np.1, np.2⟩] (Gh ++ Gt) :=
  splitCut_needW O scry sur k S hnd hnd' hreg
    (fun m r v hm hr => hP _ _ hm (Above.put N m r _ (hreg r hr))) x y lok lh lt np hlok hGh hGt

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

/-- The fold of `+split-sure` over the looks: no look is 0, and the looks of the head and of the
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
    · rw [ite_eq_left a0, foldl_none_fix f hf0] at e; cases e
    rw [ite_eq_right a0] at e
    by_cases a3 : a = 1 ∨ a = 2 ∨ a = 3
    · rw [ite_eq_left a3] at e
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
    · rw [ite_eq_right a3] at e
      have a4 : 4 ≤ a := by omega
      by_cases hc : cap a = 2
      · rw [ite_eq_left hc] at e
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
      · rw [ite_eq_right hc] at e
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
  simp only [mem_looks] at i1 i2 i3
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

/-- **`+must-at`** on a need with no `%lax` is `+must`: `MustN`, with a new register for a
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
/-- **`+split-need`** on a need with no `%lax`, in a state that emits code: the halves and the ops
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

/-! ## 5. The gate of `+soft-split` -/

theorem zpeg_one_left (b : Nat) : Hoon.pegF 1 b = b := by
  by_cases h : 1 ≤ b
  · exact zpeg_left b h
  · have h0 : b = 0 := by omega
    subst h0; exact zpeg_zero 1

/-- A half of a place whose node is 0 has the prefix 1. -/
theorem descend_zero_one (np : Nat × Nat) (i : Nat) (h : (descend np i).1 = 0) : (descend np i).2 = 1 := by
  obtain ⟨node, pre⟩ := np
  by_cases hn : node = 0
  · subst hn; rw [descend_zero]
  · unfold descend softHalves at h ⊢
    simp only [ite_eq_right hn] at h ⊢
    by_cases h1 : pre = 1
    · simp only [ite_eq_left h1, Option.getD_some] at h ⊢; split <;> rfl
    · simp only [ite_eq_right h1] at h ⊢
      by_cases h0 : pre = 0
      · simp only [ite_eq_left h0, Option.getD_none] at h ⊢; split <;> rfl
      · simp only [ite_eq_right h0] at h ⊢
        by_cases hc : cap pre = 2
        · simp only [ite_eq_left hc, Option.getD_some] at h ⊢
          by_cases hi : i = 0
          · simp only [ite_eq_left hi] at h ⊢; exact absurd h hn
          · simp only [ite_eq_right hi] at h ⊢
        · simp only [ite_eq_right hc, Option.getD_some] at h ⊢
          by_cases hi : i = 0
          · simp only [ite_eq_left hi] at h ⊢
          · simp only [ite_eq_right hi] at h ⊢; exact absurd h hn

/-- The prefix that `+soft-make` records for a half is the prefix of the half of the place. -/
theorem descend_fix (np : Nat × Nat) (i : Nat) :
    (if (descend np i).1 = 0 then 1 else Hoon.pegF 1 (descend np i).2) = (descend np i).2 := by
  rw [zpeg_one_left]
  by_cases h : (descend np i).1 = 0
  · rw [ite_eq_left h, descend_zero_one np i h]
  · rw [ite_eq_right h]

/-- The place that `+soft-rel` gives at the axis 2 or 3 is the half of the place. -/
theorem softRel_half {node pre : Nat} {i : Nat} (hi : i < 2) {np : Nat × Nat}
    (h : softRel node pre (2 + i) = some np) : np = descend (node, pre) i := by
  by_cases hn : node = 0
  · subst hn
    unfold softRel at h; rw [ite_eq_left rfl] at h
    rw [descend_zero]; exact (Option.some.inj h).symm
  · by_cases hp : pre = 0
    · subst hp; rw [softRel_pre0 hn] at h; cases h
    · have h1 : softRel node pre 1 = some (node, pre) := by
        unfold softRel; rw [ite_eq_right hn, gep_one (by omega)]; rfl
      have h2 := softRel_step hn (by omega) (Nat.le_refl 1) hi h1
      rw [show 2 * 1 + i = 2 + i from by omega] at h2
      rw [h2] at h; exact (Option.some.inj h).symm

/-! ### (NODES): the places of the pieces of one label are apart, and inside the place of the label -/

/-- Two axes that hold a common part: one of them holds the other. -/
theorem under_comp {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) : ∀ c, under a c → under b c → under a b ∨ under b a := by
  intro c
  induction c using Nat.strongRecOn with
  | ind c ih =>
    intro h1 h2
    rcases (under_iff ha c).1 h1 with e1 | ⟨c2, u1⟩
    · rcases (under_iff hb c).1 h2 with e2 | ⟨c2, u2⟩
      · rw [← e1, ← e2]; exact Or.inl (under_refl c)
      · right
        have hb2 : 1 ≤ c / 2 := Nat.le_trans hb (under_le u2)
        have hc : under (c / 2) c := by
          have := under_child hb2 (i := c % 2) (by omega)
          rw [show 2 * (c / 2) + c % 2 = c from by omega] at this
          exact this
        rw [← e1]; exact under_trans u2 hc
    · rcases (under_iff hb c).1 h2 with e2 | ⟨_, u2⟩
      · left
        have ha2 : 1 ≤ c / 2 := Nat.le_trans ha (under_le u1)
        have hc : under (c / 2) c := by
          have := under_child ha2 (i := c % 2) (by omega)
          rw [show 2 * (c / 2) + c % 2 = c from by omega] at this
          exact this
        rw [← e2]; exact under_trans u1 hc
      · exact ih (c / 2) (by omega) u1 u2

-- `Sub` (the node is inside the node, or is no node) is defined in `RunHop.lean` since the thirty-fourth run.

theorem Sub.refl (a : Nat) : Sub a a := by
  by_cases h : a = 0
  · exact Or.inl h
  · exact Or.inr ⟨h, under_refl a⟩

theorem Sub.trans {a b c : Nat} (h1 : Sub a b) (h2 : Sub b c) : Sub a c := by
  rcases h2 with h | ⟨hb, h2⟩
  · exact Or.inl h
  · rcases h1 with h | ⟨ha, h1⟩
    · exact absurd h hb
    · exact Or.inr ⟨ha, under_trans h1 h2⟩

/-- A node inside a node that is apart from `b` is apart from `b`. -/
theorem NApart.sub {a b n : Nat} (h : NApart a b) (hn : Sub a n) : NApart n b := by
  rcases hn with hn | ⟨ha, hu⟩
  · exact Or.inl hn
  · rcases h with h | h | ⟨h1, h2⟩
    · exact absurd h ha
    · exact Or.inr (Or.inl h)
    · by_cases hb : b = 0
      · exact Or.inr (Or.inl hb)
      · refine Or.inr (Or.inr ⟨fun hnb => h1 (under_trans hu hnb), fun hbn => ?_⟩)
        rcases under_comp (by omega) (by omega) n hu hbn with h | h
        · exact h1 h
        · exact h2 h

/-- The node of a half of a place is inside the node of the place, or no node. -/
theorem descend_sub (np : Nat × Nat) (i : Nat) : Sub np.1 (descend np i).1 := by
  have key : Sub np.1 (descend np 0).1 ∧ Sub np.1 (descend np 1).1 := by
    rw [(descend_halves np).1, (descend_halves np).2]
    rcases halves_cases np.1 np.2 with ⟨e1, e2⟩ | ⟨hn, e1, e2⟩ | ⟨hn, e1, e2⟩ | ⟨hn, e1, e2⟩
    · exact ⟨Or.inl e1, Or.inl e2⟩
    · rw [e1, e2]
      exact ⟨Or.inr ⟨hn, under_child (by omega) (by omega)⟩, Or.inr ⟨hn, under_child (by omega) (by omega)⟩⟩
    · rw [e1, e2]; exact ⟨Sub.refl _, Or.inl rfl⟩
    · rw [e1, e2]; exact ⟨Or.inl rfl, Sub.refl _⟩
  by_cases hi : i = 0
  · subst hi; exact key.1
  · have e : descend np i = descend np 1 := by unfold descend; rw [ite_eq_right hi, ite_eq_right (by omega)]
    rw [e]; exact key.2

/-- **The two halves of a place are apart**, with everything inside them (`+soft-rel`, at the
axes 2 and 3: the two nodes below a node, or the node on one side and no node on the other). -/
theorem descend_apart (np : Nat × Nat) {n0 n1 : Nat} (h0 : Sub (descend np 0).1 n0)
    (h1 : Sub (descend np 1).1 n1) : NApart n0 n1 := by
  rw [(descend_halves np).1] at h0
  rw [(descend_halves np).2] at h1
  rcases h0 with h0 | ⟨a0, u0⟩
  · exact Or.inl h0
  rcases h1 with h1 | ⟨a1, u1⟩
  · exact Or.inr (Or.inl h1)
  rcases halves_cases np.1 np.2 with ⟨e1, e2⟩ | ⟨hn, e1, e2⟩ | ⟨hn, e1, e2⟩ | ⟨hn, e1, e2⟩
  · exact absurd e1 a0
  · rw [e1] at u0; rw [e2] at u1
    refine Or.inr (Or.inr ⟨fun h => ?_, fun h => ?_⟩)
    · have := under_sib (by omega : 1 ≤ np.1) n1 (by omega : 0 < 2) (by omega : 1 < 2) (under_trans u0 h) u1
      omega
    · have := under_sib (by omega : 1 ≤ np.1) n0 (by omega : 0 < 2) (by omega : 1 < 2) u0 (under_trans u1 h)
      omega
  · exact absurd e2 a1
  · exact absurd e1 a0

/-- What `+soft-make` does for a half: nothing for a half that asks nothing, else an entry at the fresh label
`bo-gen` that names the place `d` of the call `j`. -/
def mkPiece (j : Nat) (d : Nat × Nat) (way : LazyWay) (sur : Sure LS) (s : GenSf TM) :
    List (LazyEnt LS) × GenSf TM :=
  if sureEmpty sur then ([], s)
  else ([⟨s.g.bo, way, sur⟩],
    ⟨{ s.g with bo := s.g.bo + 1 }, s.soft, HoonMap.put s.sofp s.g.bo ⟨j, d.1, d.2⟩⟩)

/-- `+soft-make` at the axis 2 or 3 with the axis 1 in the noun of the half. -/
theorem softMake_half {p : SoftPart} {i : Nat} (hi : i < 2) {way : LazyWay} {sur : Sure LS} {s s' : GenSf TM}
    {b : List (LazyEnt LS)} (h : softMake p (2 + i) 1 way sur s = some (b, s')) :
    (b, s') = mkPiece p.o (descend (p.node, p.pre) i) way sur s := by
  unfold softMake at h
  unfold mkPiece
  by_cases he : sureEmpty sur = true
  · rw [ite_eq_left he] at h ⊢
    have h' : some (([] : List (LazyEnt LS)), s) = some (b, s') := h
    cases h'; rfl
  · rw [ite_eq_right he] at h ⊢
    cases hr : softRel p.node p.pre (2 + i) with
    | none =>
      rw [hr] at h
      have h' : (Option.none : Option (List (LazyEnt LS) × GenSf TM)) = some (b, s') := h
      cases h'
    | some np =>
      have enp := softRel_half hi hr
      obtain ⟨nd, pr⟩ := np
      rw [hr] at h
      obtain ⟨n, s4, h4, hd⟩ := bind_some h
      have h4' : some (s.g.bo, (⟨{ s.g with bo := s.g.bo + 1 }, s.soft,
          HoonMap.put s.sofp s.g.bo ⟨p.o, nd, if nd = 0 then 1 else Hoon.pegF 1 pr⟩⟩ : GenSf TM)) =
          some (n, s4) := h4
      cases h4'
      have hd' : some (([⟨s.g.bo, way, sur⟩] : List (LazyEnt LS)), (⟨{ s.g with bo := s.g.bo + 1 }, s.soft,
          HoonMap.put s.sofp s.g.bo ⟨p.o, nd, if nd = 0 then 1 else Hoon.pegF 1 pr⟩⟩ : GenSf TM)) =
          some (b, s') := hd
      cases hd'
      have fx := descend_fix (p.node, p.pre) i
      rw [← enp] at fx ⊢
      simp only at fx
      rw [fx]

/-- **`+soft-split` of the model, step by step**: the label of the entry has a record `p` and the looks pass
`+soft-look`; `+split-sure` runs at the block of the bond `p.o`; the label is retired; each half that asks
something gets a fresh label at the half of the place. -/
theorem softSplit_eq {e : LazyEnt LS} {s s' : GenSf TM} {bh bt : List (LazyEnt LS)}
    (h : softSplit e s = some ((bh, bt), s')) :
    ∃ p sh st g1, HoonMap.get s.sofp e.o = some p ∧ softLook p e.sure.lok = some true ∧
      splitSure e.sure p.o s.g = some ((sh, st), g1) ∧
      ∃ s3, (bh, s3) = mkPiece p.o (descend (p.node, p.pre) 0) e.way sh ⟨g1, s.soft, HoonMap.del s.sofp e.o⟩ ∧
        (bt, s') = mkPiece p.o (descend (p.node, p.pre) 1) e.way st s3 := by
  unfold softSplit at h
  obtain ⟨p, s0, hp, ha⟩ := bind_some h
  have hp' : HoonMap.get s.sofp e.o = some p ∧ softLook p e.sure.lok = some true ∧ s0 = s := by
    unfold softSaneGot at hp
    cases hg : HoonMap.get s.sofp e.o with
    | none => rw [hg] at hp; cases hp
    | some q =>
      rw [hg] at hp
      simp only [Option.bind_some] at hp
      split at hp
      · rename_i hl; cases hp; exact ⟨rfl, hl, rfl⟩
      · cases hp
  obtain ⟨hg, hl, e0⟩ := hp'
  rw [e0] at ha
  obtain ⟨u, s1, h1, hb⟩ := bind_some ha
  have e1 := softEnd_some h1
  rw [e1] at hb
  obtain ⟨ht, s2, h2, hc⟩ := bind_some hb
  obtain ⟨sh, st⟩ := ht
  obtain ⟨g1, hs, e2⟩ := liftS_some h2
  rw [e2] at hc
  obtain ⟨bh', s3, h3, hd⟩ := bind_some hc
  obtain ⟨bt', s4, h4, he⟩ := bind_some hd
  have h' : some ((bh', bt'), s4) = some ((bh, bt), s') := he
  cases h'
  exact ⟨p, sh, st, g1, hg, hl, hs, s3, softMake_half (i := 0) (by omega) h3,
    softMake_half (i := 1) (by omega) h4⟩

/-- The nouns of a half that `+soft-make` named, read in a state that has the record of its label. -/
theorem mkPiece_half {j : Nat} {d : Nat × Nat} {way : LazyWay} {sur : Sure LS} {s s3 s' : GenSf TM}
    {b : List (LazyEnt LS)} (h : (b, s3) = mkPiece j d way sur s)
    (hs : sureEmpty sur = false → HoonMap.get s'.sofp s.g.bo = HoonMap.get s3.sofp s.g.bo) (v : Noun) :
    HalfG (softG s' j v b) v sur.ned (HoonSet.toList sur.lok) d := by
  unfold mkPiece at h
  by_cases he : sureEmpty sur = true
  · rw [ite_eq_left he] at h
    cases h
    unfold sureEmpty at he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at he
    exact Or.inr ⟨rfl, he.1, (HoonSet.small_iff _).1 he.2⟩
  · have hs' := hs (by simpa using he)
    rw [ite_eq_right he] at h
    cases h
    left
    have hg : HoonMap.get s'.sofp s.g.bo = some ⟨j, d.1, d.2⟩ := by
      rw [hs']; show HoonMap.get (HoonMap.put s.sofp s.g.bo _) s.g.bo = _
      rw [HoonMap.get_put, ite_eq_left rfl]
    rw [softG_cons_some (e := ⟨s.g.bo, way, sur⟩) hg]
    simp [softG]

/-- The registers of the ops of a step of `+split-need` are registers of the need or of its halves. -/
theorem SplitN.opRegs {N : Nat} {ned nh nt : Need} {K : List Pole} (S : SplitN N ned nh nt K) :
    ∀ q ∈ K, ∀ x ∈ Opt.poleRegs q, x ∈ flattenNeed ned ∨ x ∈ flattenNeed nh ++ flattenNeed nt := by
  intro q hq x hx
  cases S with
  | pair _ _ => cases hq
  | none => cases hq
  | this r h t _ _ _ =>
    rw [List.mem_singleton.1 hq] at hx
    simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> simp [flattenNeed]
  | both r h t hr tr nh nt M1 M2 =>
    rw [List.mem_singleton.1 hq] at hx
    simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact Or.inr (List.mem_append_left _ M1.reg)
    · exact Or.inr (List.mem_append_right _ M2.reg)
    · exact Or.inl (by simp [flattenNeed])

/-- **The gate of `+soft-split`**.  From a run of the model on an entry whose need has no `%lax`,
names no register twice and has its registers below `re-gen`: the record `p` of the label, the ops `K` that
`+split-need` puts in front of the body of the block of the bond `p.o`, the state after (`mkPiece` twice on the
state with the label retired), and `SplitCut` for the noun `[x y]` of the entry against `x` for the head's pieces
and `y` for the tail's, read in the state after. -/
theorem softSplit_gate {e : LazyEnt LS} {s s' : GenSf TM} {bh bt : List (LazyEnt LS)}
    (h : softSplit e s = some ((bh, bt), s')) (hd : s.g.drop = false) (hnl : noLax e.sure.ned = true)
    (hnd : (flattenNeed e.sure.ned).Nodup) (hreg : ∀ r ∈ flattenNeed e.sure.ned, r < s.g.re) :
    ∃ p sh st g1 K, HoonMap.get s.sofp e.o = some p ∧ softLook p e.sure.lok = some true ∧
      splitSure e.sure p.o s.g = some ((sh, st), g1) ∧
      (∃ s3, (bh, s3) = mkPiece p.o (descend (p.node, p.pre) 0) e.way sh ⟨g1, s.soft, HoonMap.del s.sofp e.o⟩ ∧
        (bt, s') = mkPiece p.o (descend (p.node, p.pre) 1) e.way st s3) ∧
      SplitN s.g.re e.sure.ned sh.ned st.ned K ∧ Prep (fun x => if x = p.o then K else []) s.g g1 ∧
      (flattenNeed sh.ned ++ flattenNeed st.ned).Nodup ∧
      (∀ r ∈ flattenNeed sh.ned ++ flattenNeed st.ned, r < g1.re ∧ (r ∈ flattenNeed e.sure.ned ∨ s.g.re ≤ r)) ∧
      (∀ q ∈ K, ∀ x ∈ Opt.poleRegs q, x < g1.re) ∧ noLax sh.ned = true ∧ noLax st.ned = true ∧
      ∀ (τ : Type) (O : Oracle τ) (scry : Noun) (P : Regs → Prop), Stable s.g.re P →
        ∀ (sur : NeedOrd) (k : Sock) (x y : Noun),
          SplitCut O scry s.g.re P sur k K
            [⟨Noun.cell x y, e.sure.ned, HoonSet.toList e.sure.lok, p.node, p.pre⟩]
            (softG s' p.o x bh ++ softG s' p.o y bt) := by
  obtain ⟨p, sh, st, g1, hg, hl, hs, s3, e3, e4⟩ := softSplit_eq h
  have hs' := hs
  unfold splitSure at hs'
  cases hk : splitLok e.sure.lok with
  | none => rw [hk] at hs'; cases hs'
  | some ll =>
    obtain ⟨lh, lt⟩ := ll
    rw [hk] at hs'
    simp only [Option.bind_some] at hs'
    cases hn : splitNeed e.sure.ned p.o s.g with
    | none => rw [hn] at hs'; cases hs'
    | some r =>
      obtain ⟨⟨nh, nt⟩, g2⟩ := r
      rw [hn] at hs'
      simp only [Option.map_some] at hs'
      cases hs'
      obtain ⟨K, S, hprep, hnd', hregs, hK, nl1, nl2⟩ := splitNeed_spec hn hd hnl hnd hreg
      refine ⟨p, _, _, _, K, hg, hl, hs, ⟨s3, e3, e4⟩, S, hprep, hnd', hregs, hK, nl1, nl2, ?_⟩
      intro τ O scry P hP sur k x y
      refine splitCut_need hP O scry sur k S hnd hnd' hreg x y _ _ _ (p.node, p.pre) (splitLok_looks hk x y)
        (mkPiece_half e3 ?_ x) (mkPiece_half e4 (fun _ => rfl) y)
      intro hne
      unfold mkPiece at e3 e4
      rw [ite_eq_right (by rw [hne]; simp)] at e3
      cases e3
      by_cases he : sureEmpty (⟨nt, lt⟩ : Sure LS) = true
      · rw [ite_eq_left he] at e4; cases e4; rfl
      · rw [ite_eq_right he] at e4; cases e4
        show HoonMap.get (HoonMap.put _ (_ + 1) _) _ = _
        rw [HoonMap.get_put, ite_eq_right (Nat.succ_ne_self _).symm]

/-! ## 6. The state after `+soft-split` -/

/-- What `mkPiece` does to the state. -/
theorem mkPiece_st {j : Nat} {d : Nat × Nat} {way : LazyWay} {sur : Sure LS} {s s1 : GenSf TM}
    {b : List (LazyEnt LS)} (h : (b, s1) = mkPiece j d way sur s) :
    s1.soft = s.soft ∧ s1.g = { s.g with bo := s1.g.bo } ∧ s.g.bo ≤ s1.g.bo ∧
    (∀ l, l ≠ s.g.bo → HoonMap.get s1.sofp l = HoonMap.get s.sofp l) ∧
    ((b = [] ∧ s1 = s) ∨
      (b = [⟨s.g.bo, way, sur⟩] ∧ s1.g.bo = s.g.bo + 1 ∧
        HoonMap.get s1.sofp s.g.bo = some ⟨j, d.1, d.2⟩)) := by
  unfold mkPiece at h
  by_cases he : sureEmpty sur = true
  · rw [ite_eq_left he] at h
    cases h
    exact ⟨rfl, rfl, Nat.le_refl _, fun _ _ => rfl, Or.inl ⟨rfl, rfl⟩⟩
  · rw [ite_eq_right he] at h
    cases h
    refine ⟨rfl, rfl, Nat.le_succ _, fun l hl => ?_, Or.inr ⟨rfl, rfl, ?_⟩⟩
    · show HoonMap.get (HoonMap.put s.sofp s.g.bo _) l = _
      rw [HoonMap.get_put, ite_eq_right hl]
    · show HoonMap.get (HoonMap.put s.sofp s.g.bo _) s.g.bo = _
      rw [HoonMap.get_put, ite_eq_left rfl]

/-- The labels after `mkPiece`: the old ones, and the label of the piece when it asks something. -/
theorem mkPiece_labs {j : Nat} {d : Nat × Nat} {way : LazyWay} {sur : Sure LS} {s s1 : GenSf TM}
    {b : List (LazyEnt LS)} (h : (b, s1) = mkPiece j d way sur s) {l : Nat} {q : SoftPart}
    (hq : HoonMap.get s1.sofp l = some q) :
    HoonMap.get s.sofp l = some q ∨ (sureEmpty sur = false ∧ q = ⟨j, d.1, d.2⟩) := by
  unfold mkPiece at h
  by_cases he : sureEmpty sur = true
  · rw [ite_eq_left he] at h; cases h; exact Or.inl hq
  · rw [ite_eq_right he] at h; cases h
    have hq' : HoonMap.get (HoonMap.put s.sofp s.g.bo (⟨j, d.1, d.2⟩ : SoftPart)) l = some q := hq
    rw [HoonMap.get_put] at hq'
    by_cases hl : l = s.g.bo
    · rw [ite_eq_left hl] at hq'; cases hq'; exact Or.inr ⟨Bool.eq_false_iff.2 he, rfl⟩
    · rw [ite_eq_right hl] at hq'; exact Or.inl hq'

/-- **(NODES) after `+soft-make`** of a piece whose node is apart from the nodes of the labels
of its call. -/
theorem mkPiece_nodes {j : Nat} {d : Nat × Nat} {way : LazyWay} {sur : Sure LS} {s s1 : GenSf TM}
    {b : List (LazyEnt LS)} (h : (b, s1) = mkPiece j d way sur s) (hN : NodesOK s.sofp)
    (hd : sureEmpty sur = false → ∀ l q, HoonMap.get s.sofp l = some q → q.o = j → NApart d.1 q.node) :
    NodesOK s1.sofp := by
  unfold mkPiece at h
  by_cases he : sureEmpty sur = true
  · rw [ite_eq_left he] at h; cases h; exact hN
  · rw [ite_eq_right he] at h; cases h
    exact hN.put _ _ (fun l q _ hq ho => hd (Bool.eq_false_iff.2 he) l q hq ho)

/-- **The labels behind `+soft-split`** (for (REQ-NODES)): an old label, or a piece at a node inside the node of the
label of the entry, of the same call. -/
theorem softSplit_labSub {e : LazyEnt LS} {s s' : GenSf TM} {bh bt : List (LazyEnt LS)}
    (h : softSplit e s = some ((bh, bt), s')) : LabSub s s' := by
  obtain ⟨p, sh, st, g1, hg, _, _, s3, e3, e4⟩ := softSplit_eq h
  intro l q hl
  have old : HoonMap.get (HoonMap.del s.sofp e.o) l = some q →
      ∃ l0 p0, HoonMap.get s.sofp l0 = some p0 ∧ q.o = p0.o ∧ ∀ m, NApart p0.node m → NApart q.node m := by
    intro h1
    rw [HoonMap.get_del] at h1
    split at h1
    · cases h1
    · exact ⟨l, q, h1, rfl, fun _ hm => hm⟩
  rcases mkPiece_labs e4 hl with h1 | ⟨_, h1⟩
  · rcases mkPiece_labs e3 h1 with h2 | ⟨_, h2⟩
    · exact old h2
    · rw [h2]; exact ⟨e.o, p, hg, rfl, fun m hm => hm.sub (descend_sub (p.node, p.pre) 0)⟩
  · rw [h1]; exact ⟨e.o, p, hg, rfl, fun m hm => hm.sub (descend_sub (p.node, p.pre) 1)⟩

/-- The labels of the call of a label `eo` that stay when it is retired are apart from every node inside its
node. -/
theorem nodes_rest {M : TM SoftPart} (hN : NodesOK M) {eo : Nat} {p : SoftPart} (hg : HoonMap.get M eo = some p)
    {l : Nat} {q : SoftPart} (hq : HoonMap.get (HoonMap.del M eo) l = some q) (ho : q.o = p.o) {n : Nat}
    (hn : Sub p.node n) : NApart n q.node := by
  rw [HoonMap.get_del] at hq
  by_cases hle : l = eo
  · rw [ite_eq_left hle] at hq; cases hq
  · rw [ite_eq_right hle] at hq
    exact (hN eo l p q hg hq (fun e => hle e.symm) ho.symm).sub hn

/-- `mkPiece` keeps a state well formed but for (DOM), when the call is open. -/
theorem mkPiece_w {j : Nat} {d : Nat × Nat} {way : LazyWay} {sur : Sure LS} {s s1 : GenSf TM}
    {b : List (LazyEnt LS)} (h : (b, s1) = mkPiece j d way sur s) (hw : StOKw s)
    (hj : (HoonMap.get s.soft j).isSome = true) : StOKw s1 := by
  unfold mkPiece at h
  by_cases he : sureEmpty sur = true
  · rw [ite_eq_left he] at h; cases h; exact hw
  · rw [ite_eq_right he] at h; cases h
    exact StOK_name hw ⟨j, d.1, d.2⟩ hj

/-- **The state after `+soft-split` is well formed**, and its labels: the label of the entry is retired, every
other old label is as it was, the new labels are those of the pieces and name the call of the entry. -/
theorem softSplit_ok {e : LazyEnt LS} {s s3 s' : GenSf TM} {bh bt : List (LazyEnt LS)} {p : SoftPart}
    {sh st : Sure LS} {g1 : Gen TM} {K : List Pole} {d0 d1 : Nat × Nat}
    (hok : StOK s) (hg : HoonMap.get s.sofp e.o = some p)
    (hprep : Prep (fun x => if x = p.o then K else []) s.g g1)
    (hK : ∀ q ∈ K, ∀ x ∈ Opt.poleRegs q, x < g1.re) (hKp : ∀ q ∈ K, pureOp q = true)
    (e3 : (bh, s3) = mkPiece p.o d0 e.way sh ⟨g1, s.soft, HoonMap.del s.sofp e.o⟩)
    (e4 : (bt, s') = mkPiece p.o d1 e.way st s3)
    (hd0 : Sub p.node d0.1) (hd1 : Sub p.node d1.1) (hd : NApart d0.1 d1.1) :
    StOK s' ∧ s'.soft = s.soft ∧ s'.g = { g1 with bo := s'.g.bo } ∧ s.g.bo ≤ s'.g.bo ∧
    HoonMap.get s'.sofp e.o = none ∧
    (∀ l, l < s.g.bo → l ≠ e.o → HoonMap.get s'.sofp l = HoonMap.get s.sofp l) ∧
    (∀ l q, s.g.bo ≤ l → HoonMap.get s'.sofp l = some q →
      q.o = p.o ∧ l < s'.g.bo ∧ ∃ x ∈ bh ++ bt, x.o = l) ∧
    (∀ x ∈ bh ++ bt, s.g.bo ≤ x.o ∧ x.o < s'.g.bo ∧ x.way = e.way ∧
      ∃ q, HoonMap.get s'.sofp x.o = some q ∧ q.o = p.o) ∧
    ((bh ++ bt).map (·.o)).Nodup := by
  have hbo1 : g1.bo = s.g.bo := by rw [hprep.rest]
  have hA : StOK (⟨g1, s.soft, s.sofp⟩ : GenSf TM) :=
    StOK_prep hok hprep (fun o q hq x hx => by
      by_cases ho : o = p.o
      · rw [ite_eq_left ho] at hq; exact hK q hq x hx
      · rw [ite_eq_right ho] at hq; cases hq)
      (NoPl.of_bond hok (fun x hx => by
        by_cases ho : x = p.o
        · rw [ho]; exact hok.sofp e.o p hg
        · exact absurd (ite_eq_right ho) hx) (fun o _ _ q hq => by
        by_cases ho : o = p.o
        · rw [ite_eq_left ho] at hq; exact hKp q hq
        · rw [ite_eq_right ho] at hq; cases hq))
  have hB : StOK (⟨g1, s.soft, HoonMap.del s.sofp e.o⟩ : GenSf TM) := hA.retire e.o
  have hj : (HoonMap.get s.soft p.o).isSome = true := hok.sofp e.o p hg
  obtain ⟨a1, a2, a3, a4, a5⟩ := mkPiece_st e3
  obtain ⟨b1, b2, b3, b4, b5⟩ := mkPiece_st e4
  have a1' : s3.soft = s.soft := a1
  have a3' : s.g.bo ≤ s3.g.bo := by rw [← hbo1]; exact a3
  have a4' : ∀ l, l ≠ s.g.bo → HoonMap.get s3.sofp l = HoonMap.get (HoonMap.del s.sofp e.o) l := by
    intro l hl; exact a4 l (by rw [← hbo1] at hl; exact hl)
  have hw3 : StOKw s3 := mkPiece_w e3 hB.w hj
  have hw' : StOKw s' := mkPiece_w e4 hw3 (by rw [a1']; exact hj)
  have hsoft : s'.soft = s.soft := by rw [b1, a1']
  have hgg : s'.g = { g1 with bo := s'.g.bo } := by
    rw [b2]
    have a2' : s3.g = { g1 with bo := s3.g.bo } := a2
    rw [a2']
  have hle : s.g.bo ≤ s'.g.bo := Nat.le_trans a3' b3
  have helt : e.o < s.g.bo := (hok.soft.lab e.o p hg).1
  have hold : ∀ l, l < s.g.bo → HoonMap.get s'.sofp l = HoonMap.get (HoonMap.del s.sofp e.o) l := by
    intro l hl
    rw [b4 l (by omega), a4' l (by omega)]
  -- a label of the state after: an old one, or the label of a piece
  have hlab : ∀ l q, HoonMap.get s'.sofp l = some q →
      (l < s.g.bo ∧ l ≠ e.o ∧ HoonMap.get s.sofp l = some q) ∨
      (s.g.bo ≤ l ∧ q.o = p.o ∧ l < s'.g.bo ∧ ∃ x ∈ bh ++ bt, x.o = l) := by
    intro l q hq
    by_cases hl : l < s.g.bo
    · rw [hold l hl, HoonMap.get_del] at hq
      by_cases hle : l = e.o
      · rw [ite_eq_left hle] at hq; cases hq
      · rw [ite_eq_right hle] at hq; exact Or.inl ⟨hl, hle, hq⟩
    · right
      refine ⟨by omega, ?_⟩
      by_cases hl3 : l = s3.g.bo
      · rcases b5 with ⟨_, rfl⟩ | ⟨eb, ebo, hgt⟩
        · -- the tail has no piece: the label is the head's
          by_cases hl0 : l = s.g.bo
          · rcases a5 with ⟨_, e3'⟩ | ⟨ea, eao, hgh⟩
            · rw [e3'] at hq
              have hq' : HoonMap.get (HoonMap.del s.sofp e.o) l = some q := hq
              rw [HoonMap.get_del] at hq'
              by_cases hle : l = e.o
              · omega
              · rw [ite_eq_right hle] at hq'; exact absurd (hok.soft.lab l q hq').1 hl
            · have eao' : _ = g1.bo + 1 := eao
              exfalso; omega
          · rw [a4' l hl0, HoonMap.get_del] at hq
            by_cases hle : l = e.o
            · omega
            · rw [ite_eq_right hle] at hq; exact absurd (hok.soft.lab l q hq).1 hl
        · rw [hl3, hgt] at hq
          cases hq
          exact ⟨rfl, by omega, ⟨_, List.mem_append_right _ (by rw [eb]; exact List.mem_singleton.2 rfl), hl3.symm⟩⟩
      · rw [b4 l hl3] at hq
        by_cases hl0 : l = s.g.bo
        · rcases a5 with ⟨_, e3'⟩ | ⟨ea, eao, hgh⟩
          · rw [e3'] at hq
            have hq' : HoonMap.get (HoonMap.del s.sofp e.o) l = some q := hq
            rw [HoonMap.get_del] at hq'
            by_cases hle : l = e.o
            · omega
            · rw [ite_eq_right hle] at hq'; exact absurd (hok.soft.lab l q hq').1 hl
          · have hgh' : HoonMap.get s3.sofp s.g.bo = some ⟨p.o, d0.1, d0.2⟩ := by rw [← hbo1]; exact hgh
            rw [hl0, hgh'] at hq
            cases hq
            have : s3.g.bo = s.g.bo + 1 := by rw [← hbo1]; exact eao
            exact ⟨rfl, by omega,
              ⟨_, List.mem_append_left _ (by rw [ea]; exact List.mem_singleton.2 rfl), by rw [hl0, ← hbo1]⟩⟩
        · rw [a4' l hl0, HoonMap.get_del] at hq
          by_cases hle : l = e.o
          · omega
          · rw [ite_eq_right hle] at hq; exact absurd (hok.soft.lab l q hq).1 hl
  have hdom : SoftDom s' := by
    refine hA.dom.mono (by show g1.bo ≤ s'.g.bo; omega) (fun x b' hb' => Or.inl ⟨b', ?_, rfl, fun h => ?_⟩)
      (fun o c' hc' => ⟨c', by rw [← hsoft]; exact hc', rfl, rfl, rfl, rfl, rfl, rfl⟩)
      (fun o ho => by rw [hsoft]; exact ho) (fun l q hq => ?_)
      (mkPiece_nodes e4
        (mkPiece_nodes e3 (hok.dom.nodes.del e.o) (fun _ l q hq ho => nodes_rest hok.dom.nodes hg hq ho hd0))
        (fun _ l q hq ho => by
          rcases mkPiece_labs e3 hq with h1 | ⟨_, h1⟩
          · exact nodes_rest hok.dom.nodes hg h1 ho hd1
          · rw [h1]; exact hd.symm))
      (hA.dom.shape.blocks hsoft (fun x b hx => ⟨[], by rw [hgg]; exact hx⟩)
        (fun x b _ hx => by rw [hgg]; exact hx) hA.soft.regs (fun r _ hx => by rw [hgg]; exact hx)
        (fun o c _ b hb => by rw [hgg]; exact hb)
        (fun o c _ b' hb' p hp' => Or.inr ⟨b', by rw [hgg] at hb'; exact hb', hp'⟩)
        (fun o c _ b hb => by rw [hgg]; exact hb))
    · rw [hgg] at hb'; exact hb'
    · rw [hgg] at h; exact h
    · rcases hlab l q hq with ⟨_, _, h1⟩ | ⟨_, h1, _⟩
      · exact ⟨l, q, h1, rfl⟩
      · exact ⟨e.o, p, hg, h1.symm⟩
  refine ⟨hw'.ok hdom, hsoft, hgg, hle, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hold e.o helt, HoonMap.get_del, ite_eq_left rfl]
  · intro l hl hne
    rw [hold l hl, HoonMap.get_del, ite_eq_right hne]
  · intro l q hl hq
    rcases hlab l q hq with ⟨h1, _, _⟩ | ⟨_, h1, h2, h3⟩
    · omega
    · exact ⟨h1, h2, h3⟩
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · rcases a5 with ⟨ea, _⟩ | ⟨ea, eao, hgh⟩
      · rw [ea] at hx; cases hx
      · rw [ea] at hx
        have hx' := List.mem_singleton.1 hx
        subst hx'
        have e30 : s3.g.bo = s.g.bo + 1 := by rw [← hbo1]; exact eao
        refine ⟨by show s.g.bo ≤ g1.bo; omega, by show g1.bo < s'.g.bo; omega, rfl,
          ⟨⟨p.o, d0.1, d0.2⟩, ?_, rfl⟩⟩
        show HoonMap.get s'.sofp g1.bo = some ⟨p.o, d0.1, d0.2⟩
        rw [b4 g1.bo (by omega)]; exact hgh
    · rcases b5 with ⟨eb, _⟩ | ⟨eb, ebo, hgt⟩
      · rw [eb] at hx; cases hx
      · rw [eb] at hx
        have hx' := List.mem_singleton.1 hx
        subst hx'
        exact ⟨a3', by show s3.g.bo < s'.g.bo; omega, rfl, ⟨⟨p.o, d1.1, d1.2⟩, hgt, rfl⟩⟩
  · rcases a5 with ⟨ea, _⟩ | ⟨ea, eao, _⟩
    · rcases b5 with ⟨eb, _⟩ | ⟨eb, _, _⟩ <;> rw [ea, eb] <;> simp
    · rcases b5 with ⟨eb, _⟩ | ⟨eb, _, _⟩
      · rw [ea, eb]; simp
      · rw [ea, eb]
        have : s3.g.bo = g1.bo + 1 := eao
        simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.nodup_cons,
          List.mem_singleton, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true]
        omega

/-! ## 7. The hooks before and after `+soft-split` -/

set_option maxHeartbeats 800000 in
/-- **The law of the gate of `+soft-split`**, for one entry at a soft label.  The state after is
well formed; its code is the code before with the ops `K` in front of the body of the block of the bond `p.o`;
and at that block the hooks of the state before, with the noun `[x y]` requested at the label of the entry in
front of the requests `R`, and the hooks of the state after, with `x` requested at the labels of the head's
pieces and `y` at those of the tail's in its place, do the same (`Hook.RespK`).

Asked of the entry: its need has no `%lax`, names no register twice, its registers are below `re-gen`.  Asked of
the other requests `R`: none is at the label of the entry, their labels are below `bo-gen`, their registers are
below `re-gen` and are no registers of the entry.  Asked of the records of the call: no register of the entry is
in the need of a recorded request.  Asked of `P`: a write into a new register keeps it. -/
theorem softSplit_law {P : Regs → Prop} (O : Oracle σ) (scry : Noun)
    {e : LazyEnt LS} {s s' : GenSf TM} {bh bt : List (LazyEnt LS)}
    (h : softSplit e s = some ((bh, bt), s')) (hok : StOK s) (hnl : noLax e.sure.ned = true)
    (hnd : (flattenNeed e.sure.ned).Nodup) (hreg : ∀ r ∈ flattenNeed e.sure.ned, r < s.g.re)
    (hP : Stable s.g.re P)
    (hPw : ∀ m r v, P m → s.g.re ≤ r → P (HoonMap.put m r (some v)))
    (R : List Req) (hRo : ∀ q ∈ R, q.o ≠ e.o ∧ q.o < s.g.bo)
    (hRr : ∀ q ∈ R, ∀ r ∈ flattenNeed q.sur.ned, r < s.g.re ∧ r ∉ flattenNeed e.sure.ned)
    (x y : Noun) (f fh ft : Form) :
    ∃ p K g1 sh st, HoonMap.get s.sofp e.o = some p ∧
      Prep (fun z => if z = p.o then K else []) s.g g1 ∧ PlainOps K ∧
      (∀ q ∈ K, ∀ z ∈ Opt.poleRegs q, z < g1.re ∧ (z ∈ flattenNeed e.sure.ned ∨ s.g.re ≤ z)) ∧
      StOK s' ∧ s'.soft = s.soft ∧ s'.g = { g1 with bo := s'.g.bo } ∧ s.g.bo ≤ s'.g.bo ∧
      HoonMap.get s'.sofp e.o = none ∧
      (∀ l, l < s.g.bo → l ≠ e.o → HoonMap.get s'.sofp l = HoonMap.get s.sofp l) ∧
      (∀ l q, s.g.bo ≤ l → HoonMap.get s'.sofp l = some q →
        q.o = p.o ∧ l < s'.g.bo ∧ ∃ b ∈ bh ++ bt, b.o = l) ∧
      (∀ b ∈ bh ++ bt, s.g.bo ≤ b.o ∧ b.o < s'.g.bo ∧ b.way = e.way ∧
        ∃ q, HoonMap.get s'.sofp b.o = some q ∧ q.o = p.o) ∧
      ((bh ++ bt).map (·.o)).Nodup ∧
      (∀ b ∈ bh, b.sure = sh) ∧ (∀ b ∈ bt, b.sure = st) ∧
      (flattenNeed sh.ned ++ flattenNeed st.ned).Nodup ∧
      (∀ r ∈ flattenNeed sh.ned ++ flattenNeed st.ned, r < g1.re ∧ (r ∈ flattenNeed e.sure.ned ∨ s.g.re ≤ r)) ∧
      noLax sh.ned = true ∧ noLax st.ned = true ∧
      ∀ c, HoonMap.get s.soft p.o = some c →
        (∀ z ∈ c.req, ∀ r ∈ flattenNeed e.sure.ned, r ∉ flattenNeed z.2.1) →
        ∀ (J : Jmp → Prop), (c.kin ≠ 1 → J (jmp0 c.out)) →
          Hook.RespK O scry s.g.re P J K
            (softX O scry s ((⟨e.o, e.sure, Noun.cell x y, f⟩ : Req) :: R))
            (softX O scry s' (bh.map (fun b => (⟨b.o, b.sure, x, fh⟩ : Req)) ++
              bt.map (fun b => (⟨b.o, b.sure, y, ft⟩ : Req)) ++ R)) p.o := by
  obtain ⟨p, sh, st, g1, K, hg, hl, hs, ⟨s3, e3, e4⟩, S, hprep, hnd', hregs, hK, nl1, nl2, hcut⟩ :=
    softSplit_gate h hok.nodrop hnl hnd hreg
  obtain ⟨hok', hsoft, hgg, hle, hgone, hkeep, hnew, hents, hndl⟩ := softSplit_ok hok hg hprep hK S.pure e3 e4
    (descend_sub (p.node, p.pre) 0) (descend_sub (p.node, p.pre) 1)
    (descend_apart (p.node, p.pre) (Sub.refl _) (Sub.refl _))
  have hsh : ∀ b ∈ bh, b.sure = sh := by
    intro b hb
    rcases (mkPiece_st e3).2.2.2.2 with ⟨ea, _⟩ | ⟨ea, _, _⟩
    · rw [ea] at hb; cases hb
    · rw [ea] at hb; rw [List.mem_singleton.1 hb]
  have hst : ∀ b ∈ bt, b.sure = st := by
    intro b hb
    rcases (mkPiece_st e4).2.2.2.2 with ⟨ea, _⟩ | ⟨ea, _, _⟩
    · rw [ea] at hb; cases hb
    · rw [ea] at hb; rw [List.mem_singleton.1 hb]
  refine ⟨p, K, g1, sh, st, hg, hprep, pureOps_plain S.pure, (fun q hq z hz => ⟨hK q hq z hz,
      (S.opRegs q hq z hz).elim Or.inl (fun h1 => (hregs z h1).2)⟩), hok', hsoft, hgg, hle, hgone, hkeep, hnew, hents, hndl, hsh, hst,
    hnd', hregs, nl1, nl2, ?_⟩
  intro c hc hreq0 J hJ
  have hcond : s'.g.cond = s.g.cond := by
    rw [hgg]; show g1.cond = _; rw [hprep.rest]
  -- the requests at the labels of the call
  have hpR : pend s' R p.o = pend s R p.o :=
    pend_congr_sofp R (fun q hq => hkeep q.o (hRo q hq).2 (hRo q hq).1) p.o
  have hp : pend s ((⟨e.o, e.sure, Noun.cell x y, f⟩ : Req) :: R) p.o = (pend s R p.o).map fun R' =>
      [(⟨Noun.cell x y, e.sure.ned, HoonSet.toList e.sure.lok, p.node, p.pre⟩ : Taken)] ++ R' := by
    have e0 : ((⟨e.o, e.sure, Noun.cell x y, f⟩ : Req) :: R) = [(⟨e.o, e.sure, Noun.cell x y, f⟩ : Req)] ++ R := rfl
    have hq : HoonMap.get s.sofp (⟨e.o, e.sure, Noun.cell x y, f⟩ : Req).o = some p := hg
    rw [e0, pend_append, pend_one, atBond_at hq, takePend_at hq]
    simp only [beq_self_eq_true, ite_true]
    rw [ite_eq_left hnl]
    cases pend s R p.o <;> rfl
  have hp' : pend s' (bh.map (fun b => (⟨b.o, b.sure, x, fh⟩ : Req)) ++
      bt.map (fun b => (⟨b.o, b.sure, y, ft⟩ : Req)) ++ R) p.o = (pend s R p.o).map fun R' =>
      (softG s' p.o x bh ++ softG s' p.o y bt) ++ R' := by
    rw [pend_append, pend_append,
      pend_entries s' p.o x fh bh (fun b hb _ _ => by rw [hsh b hb]; exact nl1),
      pend_entries s' p.o y ft bt (fun b hb _ _ => by rw [hst b hb]; exact nl2), hpR]
    cases pend s R p.o <;> rfl
  -- the registers of the entry and of its pieces
  have hG : ∀ z, TReg [(⟨Noun.cell x y, e.sure.ned, HoonSet.toList e.sure.lok, p.node, p.pre⟩ : Taken)] z →
      z ∈ flattenNeed e.sure.ned := by
    intro z ⟨t, ht, hz⟩
    rw [List.mem_singleton.1 ht] at hz; exact hz
  have hG' : ∀ z, TReg (softG s' p.o x bh ++ softG s' p.o y bt) z →
      z ∈ flattenNeed e.sure.ned ∨ s.g.re ≤ z := by
    intro z ⟨t, ht, hz⟩
    rcases List.mem_append.1 ht with ht | ht
    · obtain ⟨b, hb, _, _, _, hzb⟩ := softG_treg ⟨t, ht, hz⟩
      rw [hsh b hb] at hzb
      exact (hregs z (List.mem_append_left _ hzb)).2
    · obtain ⟨b, hb, _, _, _, hzb⟩ := softG_treg ⟨t, ht, hz⟩
      rw [hst b hb] at hzb
      exact (hregs z (List.mem_append_right _ hzb)).2
  have hGG : ∀ z, TReg [(⟨Noun.cell x y, e.sure.ned, HoonSet.toList e.sure.lok, p.node, p.pre⟩ : Taken)] z ∨
      TReg (softG s' p.o x bh ++ softG s' p.o y bt) z → z ∈ flattenNeed e.sure.ned ∨ s.g.re ≤ z := by
    intro z hz
    rcases hz with hz | hz
    · exact Or.inl (hG z hz)
    · exact hG' z hz
  have hRreg : ∀ R', pend s R p.o = some R' → ∀ t ∈ R', ∃ q ∈ R, t.ned = q.sur.ned := by
    intro R' hR' t ht
    obtain ⟨q, hq, e1⟩ := pend_regs hR' t ht
    exact ⟨q, (List.mem_filter.1 hq).1, e1⟩
  refine softX_respKS hP O scry (pend s R p.o) hc (by rw [hsoft]; exact hc) (fun z _ => by rw [hcond]) hp hp'
    ?_ (hok.soft.regs p.o c hc).1 (fun hk => (hok.soft.pros p.o c hc hk).1) (fun z hz => (hok.soft.req p.o c hc z hz).2)
    ?_ (fun z hz => hreg z (hG z hz)) (hcut σ O scry P hP c.sur c.b.less x y) ?_ ?_ ?_ J hJ
  · intro z hz
    have h1 := (hok.soft.req p.o c hc z hz).1
    unfold unproxy
    cases hcz : HoonMap.get s.g.cond z.1 with
    | none => exact h1
    | some w => exact (hok.cond _ w hcz).2
  · intro R' hR' t ht r hr
    obtain ⟨q, hq, e1⟩ := hRreg R' hR' t ht
    rw [e1] at hr
    exact (hRr q hq r hr).1
  · intro m z v hm hz
    rcases hG' z hz with h1 | h1
    · exact hP _ _ hm (Above.put _ m z (some v) (hreg z h1))
    · exact hPw m z v hm h1
  · intro z hz w hw hzw
    rcases hGG z hz with h1 | h1
    · exact hreq0 w hw z h1 hzw
    · have := (hok.soft.req p.o c hc w hw).2 z hzw
      omega
  · intro R' hR' z hz ⟨t, ht, hzt⟩
    obtain ⟨q, hq, e1⟩ := hRreg R' hR' t ht
    rw [e1] at hzt
    have h2 := hRr q hq z hzt
    rcases hGG z hz with h1 | h1
    · exact h2.2 h1
    · omega

/-! ## 8. The requests at the labels of a call in another order -/

/-- `mapM` into `Option` over a permutation: both fail, or the results are a permutation. -/
theorem mapM_perm_opt {α β : Type} (f : α → Option β) {l l' : List α} (h : l'.Perm l) :
    (l'.mapM f = none ∧ l.mapM f = none) ∨
      ∃ cs cs', l.mapM f = some cs ∧ l'.mapM f = some cs' ∧ cs'.Perm cs := by
  induction h with
  | nil => exact Or.inr ⟨[], [], rfl, rfl, List.Perm.refl _⟩
  | cons a _ ih =>
    rw [List.mapM_cons, List.mapM_cons]
    cases f a with
    | none => exact Or.inl ⟨rfl, rfl⟩
    | some b =>
      rcases ih with ⟨e1, e2⟩ | ⟨cs, cs', e1, e2, hp⟩
      · rw [e1, e2]; exact Or.inl ⟨rfl, rfl⟩
      · rw [e1, e2]; exact Or.inr ⟨b :: cs, b :: cs', rfl, rfl, hp.cons b⟩
  | swap a b l =>
    simp only [List.mapM_cons]
    cases f a <;> cases f b <;> cases l.mapM f <;>
      first
      | exact Or.inl ⟨rfl, rfl⟩
      | exact Or.inr ⟨_, _, rfl, rfl, List.Perm.swap _ _ _⟩
  | trans _ _ ih1 ih2 =>
    rcases ih1 with ⟨e1, e2⟩ | ⟨cs, cs', e1, e2, hp⟩
    · rcases ih2 with ⟨e3, e4⟩ | ⟨ds, ds', e3, e4, hq⟩
      · exact Or.inl ⟨e1, e4⟩
      · rw [e2] at e4; cases e4
    · rcases ih2 with ⟨e3, e4⟩ | ⟨ds, ds', e3, e4, hq⟩
      · rw [e1] at e3; cases e3
      · rw [e1] at e4; cases e4
        exact Or.inr ⟨ds, cs', e3, e2, hp.trans hq⟩

/-- **The cut of the same nouns in another order does what the cut does**, with no op, when the tries of the cut are
at different nodes (the fact (NODES), for the entries of one call), the cut names its registers once and none of them
in a try.  This is what puts the pieces of several entries into the order of the law (the heads' pieces, then the
tails'). -/
theorem splitCut_perm {N : Nat} {P : Regs → Prop} (O : Oracle σ) (scry : Noun) (sur : NeedOrd) (k : Sock)
    {G G' : List Taken} (hp : G'.Perm G)
    (hG : ∀ c, cutAll sur k G = some c → (c.tries.map (·.1)).Nodup ∧ (c.own.map (·.1)).Nodup ∧
      ∀ o ∈ c.own, ∀ t ∈ c.tries, o.1 ∉ flattenNeed t.2.2) :
    SplitCut O scry N P sur k [] G G' := by
  unfold SplitCut
  rcases mapM_perm_opt (cutOne sur k) hp with ⟨e1, e2⟩ | ⟨cs, cs', e1, e2, hpp⟩
  · unfold cutAll; rw [e1, e2]; trivial
  · have hc := hG ⟨cs.flatMap (·.own), cs.flatMap (·.tries)⟩ (by unfold cutAll; rw [e1]; rfl)
    have po : (cs'.flatMap (·.own)).Perm (cs.flatMap (·.own)) := hpp.flatMap_right _
    have pt : (cs'.flatMap (·.tries)).Perm (cs.flatMap (·.tries)) := hpp.flatMap_right _
    unfold cutAll; rw [e1, e2]
    show SplitRel O scry N P [] (some ⟨cs.flatMap (·.own), cs.flatMap (·.tries)⟩)
      (some ⟨cs'.flatMap (·.own), cs'.flatMap (·.tries)⟩)
    refine ⟨pt, hc.1, hc.2.1, ?_, hc.2.2, ?_, ?_, ?_⟩
    · exact ((po.map _).nodup_iff).2 hc.2.1
    · intro o ho; exact hc.2.2 o (po.subset ho)
    · intro y hy _; exact ⟨y, po.subset hy, rfl⟩
    · intro st tr m' hPm hown
      exact ⟨m', A 0, runOps_nil O scry _ _ _, hPm, fun y hy _ => hown y (po.symm.subset hy), fun _ _ _ => rfl⟩

/-! ## 9. Two steps one after the other -/

/-- **`SplitRel` of two steps**: the whole `c` is taken apart into `c'` with the ops `K1` (registers below `N`),
and `c'` into `c''` with the ops `K2` (registers below `N1`, which holds every register of `c'`): then `c` is
taken apart into `c''` with `K2 ++ K1`.  This chains the steps of `+into-need` along the way to
the axis: each step is a step of `+split-need` (`splitCut_needW`), and the ops of a deeper step run first. -/
theorem splitRel_trans {N N1 : Nat} {P : Regs → Prop} (O : Oracle σ) (scry : Noun) {K1 K2 : List Pole}
    {c c' c'' : Option Cut} (h1 : SplitRel O scry N P K1 c c') (h2 : SplitRel O scry N1 P K2 c' c'')
    (hK2 : endsPlain K2 = true) (hN : N ≤ N1) (hc' : ∀ x, c' = some x → ∀ y ∈ x.own, y.1 < N1) :
    SplitRel O scry N P (K2 ++ K1) c c'' := by
  cases c with
  | none =>
    cases c' with
    | none =>
      cases c'' with
      | none => trivial
      | some _ => exact h2.elim
    | some _ => exact h1.elim
  | some a =>
    cases c' with
    | none => exact h1.elim
    | some b =>
      cases c'' with
      | none => exact h2.elim
      | some d =>
        obtain ⟨p1, n1, o1, o1', a1, a1', l1, s1⟩ := h1
        obtain ⟨p2, n2, o2, o2', a2, a2', l2, s2⟩ := h2
        have hb := hc' b rfl
        refine ⟨p2.trans p1, n1, o1, o2', a1, ?_, ?_, ?_⟩
        · intro o ho t ht
          exact a2' o ho t (p1.symm.subset ht)
        · intro y hy hyN
          obtain ⟨z, hz, ez⟩ := l2 y hy (by omega)
          obtain ⟨w, hw, ew⟩ := l1 z hz (by omega)
          exact ⟨w, hw, by omega⟩
        · intro st tr m' hPm hown
          obtain ⟨m2, u2, r2, hP2, f2, k2⟩ := s2 st tr m' hPm hown
          obtain ⟨m3, u3, r3, hP3, f3, k3⟩ := s1 st tr m2 hP2 (fun y hy => f2 y hy (hb y hy))
          refine ⟨m3, u3, ?_, hP3, f3, ?_⟩
          · rw [runOps_append_end O scry K2 hK2, r2]; exact r3
          · intro x hx hxa
            rw [k3 x hx hxa]
            refine k2 x (by omega) (fun y hy e => ?_)
            obtain ⟨w, hw, ew⟩ := l1 y hy (by omega)
            exact hxa w hw (by omega)

/-- `SplitRel` reads the registers and the tries of the two cuts as sets: each cut may be put in another
order. -/
theorem splitRel_perm {N : Nat} {P : Regs → Prop} (O : Oracle σ) (scry : Noun) {K : List Pole}
    {c c' d d' : Cut} (h : SplitRel O scry N P K (some c) (some c'))
    (po : d.own.Perm c.own) (pt : d.tries.Perm c.tries) (po' : d'.own.Perm c'.own)
    (pt' : d'.tries.Perm c'.tries) : SplitRel O scry N P K (some d) (some d') := by
  obtain ⟨p1, n1, o1, o1', a1, a1', l1, s1⟩ := h
  refine ⟨pt'.trans (p1.trans pt.symm), ((pt.map _).nodup_iff).2 n1, ((po.map _).nodup_iff).2 o1,
    ((po'.map _).nodup_iff).2 o1', ?_, ?_, ?_, ?_⟩
  · intro o ho t ht; exact a1 o (po.subset ho) t (pt.subset ht)
  · intro o ho t ht; exact a1' o (po'.subset ho) t (pt.subset ht)
  · intro y hy hyN
    obtain ⟨z, hz, ez⟩ := l1 y (po'.subset hy) hyN
    exact ⟨z, po.symm.subset hz, ez⟩
  · intro st tr m' hPm hown
    obtain ⟨m3, u, r, hP3, f3, k3⟩ := s1 st tr m' hPm (fun y hy => hown y (po'.symm.subset hy))
    exact ⟨m3, u, r, hP3, fun y hy => f3 y (po.subset hy),
      fun x hx hxa => k3 x hx (fun y hy => hxa y (po.symm.subset hy))⟩

/-- Two cuts one after the other, as `cutAll` of two lists of nouns gives them (`cutAll_append`). -/
def cutApp (a b : Option Cut) : Option Cut :=
  a.bind fun x => b.map fun y => ⟨x.own ++ y.own, x.tries ++ y.tries⟩

/-- **`SplitRel` beside other nouns**: the whole `c` is taken apart into `c'` while the cut `f` of other nouns
stays, when the cuts of `c` and `f` together have their tries at different nodes, name their registers once and
none in a try, and the registers of `f` and of the needs of its tries are below `N`. -/
theorem splitRel_frame {N : Nat} {P : Regs → Prop} (O : Oracle σ) (scry : Noun) {K : List Pole}
    {c c' f : Option Cut} (h : SplitRel O scry N P K c c')
    (hF : ∀ x y, c = some x → f = some y →
      ((x.tries ++ y.tries).map (·.1)).Nodup ∧ ((x.own ++ y.own).map (·.1)).Nodup ∧
      (∀ o ∈ x.own ++ y.own, ∀ t ∈ x.tries ++ y.tries, o.1 ∉ flattenNeed t.2.2) ∧
      (∀ z ∈ y.own, z.1 < N) ∧ (∀ t ∈ y.tries, ∀ r ∈ flattenNeed t.2.2, r < N)) :
    SplitRel O scry N P K (cutApp c f) (cutApp c' f) := by
  cases c with
  | none =>
    cases c' with
    | none => trivial
    | some _ => exact h.elim
  | some a =>
    cases c' with
    | none => exact h.elim
    | some b =>
      cases f with
      | none => trivial
      | some y =>
        obtain ⟨p1, n1, o1, o1', a1, a1', l1, s1⟩ := h
        obtain ⟨g1, g2, g3, g4, g5⟩ := hF a y rfl rfl
        rw [List.map_append] at g2
        obtain ⟨g2a, g2b, g2c⟩ := List.nodup_append.1 g2
        have hdis : ∀ o ∈ b.own, ∀ z ∈ y.own, o.1 ≠ z.1 := by
          intro o ho z hz e
          obtain ⟨w, hw, ew⟩ := l1 o ho (by rw [e]; exact g4 z hz)
          exact g2c w.1 (List.mem_map.2 ⟨w, hw, rfl⟩) z.1 (List.mem_map.2 ⟨z, hz, rfl⟩) (by omega)
        show SplitRel O scry N P K (some ⟨a.own ++ y.own, a.tries ++ y.tries⟩)
          (some ⟨b.own ++ y.own, b.tries ++ y.tries⟩)
        refine ⟨p1.append_right _, g1, by rw [List.map_append]; exact g2, ?_, g3, ?_, ?_, ?_⟩
        · rw [List.map_append]
          refine List.nodup_append.2 ⟨o1', g2b, ?_⟩
          intro u hu v hv e
          obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hu
          obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hv
          exact hdis o ho z hz e
        · intro o ho t ht hot
          rcases List.mem_append.1 ho with ho | ho
          · rcases List.mem_append.1 ht with ht | ht
            · exact a1' o ho t ht hot
            · obtain ⟨w, hw, ew⟩ := l1 o ho (g5 t ht _ hot)
              exact g3 w (List.mem_append_left _ hw) t (List.mem_append_right _ ht) (by rw [ew]; exact hot)
          · exact g3 o (List.mem_append_right _ ho) t ht hot
        · intro z hz hzN
          rcases List.mem_append.1 hz with hz | hz
          · obtain ⟨w, hw, ew⟩ := l1 z hz hzN
            exact ⟨w, List.mem_append_left _ hw, ew⟩
          · exact ⟨z, List.mem_append_right _ hz, rfl⟩
        · intro st tr m' hPm hown
          obtain ⟨m3, u, r, hP3, f3, k3⟩ :=
            s1 st tr m' hPm (fun z hz => hown z (List.mem_append_left _ hz))
          refine ⟨m3, u, r, hP3, ?_, ?_⟩
          · intro z hz hzN
            rcases List.mem_append.1 hz with hz | hz
            · exact f3 z hz hzN
            · rw [k3 z.1 hzN (fun w hw e =>
                g2c w.1 (List.mem_map.2 ⟨w, hw, rfl⟩) z.1 (List.mem_map.2 ⟨z, hz, rfl⟩) e)]
              exact hown z (List.mem_append_right _ hz)
          · intro x hx hxa
            exact k3 x hx (fun w hw => hxa w (List.mem_append_left _ hw))

end Formalization.SkaModel.RunSpec
