import proofs.Total.ColFix
import proofs.Total.HeldKept
import proofs.Total.RetBody

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # `+collapse-shape` returns

`collapseShapeS` (`proofs/Model/Ska/Member.lean`; Hoon `++  collapse-shape`) has three crash sites: an argument
left at the `next` (closed by `RunPost.th`), `+shape-collapse`, and `+need-ord-alloc-regs`.

`+shape-collapse` (`shapeColT`):

* `+lazy-to-inter1` (`l2i`): the model's fuel (`waysFuel`: the longest way and one) is enough: each level of the
  tree takes one step off every way (`waysToI1_ok`); the shape of every node is in normal form and no look of a
  node is the axis 0, when that holds of the entries (`allN`);
* `+inter1-to-inter2` (`i12`): its crash site is `+axe-in-less-cape` / `+cap` on the axis 0: (LOOK0) (`i12_ok`);
* `+inter2-collapse`: `inter2Collapse_ret` of `ColFix.lean`, at the model's fuel (`hB_eq_wB`: the model's bound of
  the rank is the bound of `ColRank.lean`);
* `+lax-out`: its product has no `%lax`, no pair and no `%both` of two `%none` (`AllocB`, `laxOut_alloc`), for
  every argument.

`+need-ord-alloc-regs` returns on a shape with `AllocB` (`allocRegsB_ret`; `allocRegsLax_ret` of `RetLerf.lean` is
for the shapes of `+lax-ord`, which have no `%both`).

`collapseShapeS_ret`: from (LOOK0) and (NORM) of the lazy need, and no argument at the `next`.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)

section Ways
variable {S : Type} [HoonSet S]

theorem le_foldl_max : ∀ (l : List Nat) (a x : Nat), (x ∈ l ∨ x ≤ a) → x ≤ l.foldl max a
  | [], a, x, h => by
    rcases h with h | h
    · cases h
    · exact h
  | c :: r, a, x, h => by
    rw [List.foldl_cons]
    apply le_foldl_max r (max a c) x
    rcases h with h | h
    · rcases List.mem_cons.1 h with rfl | h
      · exact Or.inr (Nat.le_max_right _ _)
      · exact Or.inl h
    · exact Or.inr (Nat.le_trans h (Nat.le_max_left _ _))

/-- An entry of `+ways-to-inter1` with a way shorter than `B`, a shape in normal form and no look at the axis 0. -/
def EntP (B : Nat) (e : WayEnt S) : Prop := e.1.length < B ∧ NormO e.2.1 ∧ 0 ∉ HoonSet.toList e.2.2

/-- Every entry of the map `kid`. -/
def KidP (B : Nat) (kid : WayKid S) : Prop := ∀ x ∈ kid, (∀ e ∈ x.2.1, EntP B e) ∧ (∀ e ∈ x.2.2, EntP B e)

theorem kidGut_ok {B : Nat} {kid : WayKid S} (hk : KidP B kid) (f : Nat) :
    (∀ e ∈ (kidGut kid f).1, EntP B e) ∧ (∀ e ∈ (kidGut kid f).2, EntP B e) := by
  unfold kidGut
  split
  · rename_i x hx; exact hk x (List.mem_of_find?_eq_some hx)
  · exact ⟨fun e h => absurd h List.not_mem_nil, fun e h => absurd h List.not_mem_nil⟩

theorem kidPut_ok {B : Nat} {kid : WayKid S} {f : Nat} {v : List (WayEnt S) × List (WayEnt S)} (hk : KidP B kid)
    (hv : (∀ e ∈ v.1, EntP B e) ∧ (∀ e ∈ v.2, EntP B e)) : KidP B (kidPut kid f v) := by
  unfold kidPut
  split
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    split
    · exact hv
    · exact hk y hy
  · intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hv
    · exact hk x hx

/-- The trap of `+ways-to-inter1` keeps the normal form of the shape, (LOOK0) of the looks, and hands each fork
entries whose way is one step shorter. -/
theorem waysScan_ok (B : Nat) : ∀ (ents : List (WayEnt S)) (ned : NeedOrd) (lok : S) (ord : List Nat)
    (kid : WayKid S), (∀ e ∈ ents, EntP (B + 1) e) → NormO ned → 0 ∉ HoonSet.toList lok → KidP B kid →
    NormO (waysScan ents ned lok ord kid).1 ∧ 0 ∉ HoonSet.toList (waysScan ents ned lok ord kid).2.1 ∧
    KidP B (waysScan ents ned lok ord kid).2.2.2
  | [], ned, lok, ord, kid, _, hn, hl, hk => ⟨hn, hl, hk⟩
  | (way, eNed, eLok) :: rest, ned, lok, ord, kid, he, hn, hl, hk => by
    have h1 := he _ List.mem_cons_self
    have hr : ∀ e ∈ rest, EntP (B + 1) e := fun e h => he e (List.mem_cons_of_mem _ h)
    cases way with
    | nil =>
      exact waysScan_ok B rest _ _ ord kid hr (normO_uni h1.2.1 hn) (fun h => by
        rcases (HoonSet.mem_uni _ _ _).1 h with h | h
        · exact hl h
        · exact h1.2.2 h) hk
    | cons fy tw =>
      obtain ⟨f, y⟩ := fy
      have hk' := kidGut_ok hk f
      have hnew : EntP B ((tw, eNed, eLok) : WayEnt S) := ⟨Nat.lt_of_succ_lt_succ h1.1, h1.2.1, h1.2.2⟩
      have hc1 : ∀ e ∈ ((tw, eNed, eLok) : WayEnt S) :: (kidGut kid f).1, EntP B e := fun e he' => by
        rcases List.mem_cons.1 he' with rfl | he'
        · exact hnew
        · exact hk'.1 e he'
      have hc2 : ∀ e ∈ ((tw, eNed, eLok) : WayEnt S) :: (kidGut kid f).2, EntP B e := fun e he' => by
        rcases List.mem_cons.1 he' with rfl | he'
        · exact hnew
        · exact hk'.2 e he'
      cases y
      · exact waysScan_ok B rest _ _ _ _ hr hn hl (kidPut_ok hk ⟨hk'.1, hc2⟩)
      · exact waysScan_ok B rest _ _ _ _ hr hn hl (kidPut_ok hk ⟨hc1, hk'.2⟩)

/-- With no way left in any entry the trap finds no fork. -/
theorem waysScan_nil : ∀ (ents : List (WayEnt S)) (ned : NeedOrd) (lok : S) (ord : List Nat) (kid : WayKid S),
    (∀ e ∈ ents, e.1 = []) → (waysScan ents ned lok ord kid).2.2.1 = ord
  | [], _, _, _, _, _ => rfl
  | (way, eNed, eLok) :: rest, ned, lok, ord, kid, h => by
    have hw : way = [] := h _ List.mem_cons_self
    subst hw
    exact waysScan_nil rest _ _ ord kid (fun e he => h e (List.mem_cons_of_mem _ he))

mutual
/-- Every node of a `need-inter1`: the shape in normal form, no look at the axis 0. -/
def allN : I1 S → Prop
  | I1.mk ned lok fk => NormO ned ∧ 0 ∉ HoonSet.toList lok ∧ allNF fk
def allNF : List (I1 S × I1 S) → Prop
  | [] => True
  | (y, n) :: r => allN y ∧ allN n ∧ allNF r
end

theorem allNF_of : ∀ (l : List (I1 S × I1 S)), (∀ p ∈ l, allN p.1 ∧ allN p.2) → allNF l
  | [], _ => by rw [allNF]; trivial
  | (y, n) :: r, h => by
    rw [allNF]
    exact ⟨(h _ List.mem_cons_self).1, (h _ List.mem_cons_self).2,
      allNF_of r (fun p hp => h p (List.mem_cons_of_mem _ hp))⟩

theorem mapM_some {α β : Type} (g : α → Option β) (Q : β → Prop) : ∀ l : List α,
    (∀ x ∈ l, ∃ y, g x = some y ∧ Q y) → ∃ ys, l.mapM g = some ys ∧ ∀ y ∈ ys, Q y
  | [], _ => ⟨[], by rw [List.mapM_nil]; rfl, fun y h => by cases h⟩
  | x :: r, h => by
    obtain ⟨y, hy, qy⟩ := h x List.mem_cons_self
    obtain ⟨ys, hys, qys⟩ := mapM_some g Q r (fun x hx => h x (List.mem_cons_of_mem _ hx))
    refine ⟨y :: ys, by rw [List.mapM_cons, hy, hys]; rfl, fun z hz => ?_⟩
    rcases List.mem_cons.1 hz with rfl | hz
    · exact qy
    · exact qys z hz

/-- The two sides of one fork of `+ways-to-inter1`. -/
def wayKid (fuel : Nat) (kid : WayKid S) (f : Nat) : Option (I1 S × I1 S) :=
  (waysToI1 fuel NeedOrd.none HoonSet.empty (kidGut kid f).1.reverse).bind fun y =>
    (waysToI1 fuel NeedOrd.none HoonSet.empty (kidGut kid f).2.reverse).map fun n => (y, n)

theorem waysToI1_succ (fuel : Nat) (ned : NeedOrd) (lok : S) (ents : List (WayEnt S)) :
    waysToI1 (fuel + 1) ned lok ents =
      ((waysScan ents ned lok [] []).2.2.1.reverse.mapM (wayKid fuel (waysScan ents ned lok [] []).2.2.2)).map
        fun fk => I1.mk (waysScan ents ned lok [] []).1 (waysScan ents ned lok [] []).2.1 fk := by
  rw [waysToI1]; rfl

/-- **`+ways-to-inter1` returns at a fuel above the longest way.** -/
theorem waysToI1_ok : ∀ (B : Nat) (ned : NeedOrd) (lok : S) (ents : List (WayEnt S)),
    (∀ e ∈ ents, EntP (B + 1) e) → NormO ned → 0 ∉ HoonSet.toList lok →
    ∃ t, waysToI1 (B + 1) ned lok ents = some t ∧ allN t
  | 0, ned, lok, ents, he, hn, hl => by
    have h0 := waysScan_ok 0 ents ned lok [] [] he hn hl (fun x hx => by cases hx)
    have hnil : (waysScan ents ned lok [] []).2.2.1 = [] :=
      waysScan_nil ents ned lok [] [] (fun e h => List.length_eq_zero_iff.1 (Nat.lt_one_iff.1 (he e h).1))
    rw [waysToI1_succ, hnil, List.reverse_nil, List.mapM_nil]
    exact ⟨_, rfl, by rw [allN, allNF]; exact ⟨h0.1, h0.2.1, trivial⟩⟩
  | B + 1, ned, lok, ents, he, hn, hl => by
    have h0 := waysScan_ok (B + 1) ents ned lok [] [] he hn hl (fun x hx => by cases hx)
    obtain ⟨fk, hfk, qfk⟩ := mapM_some (wayKid (B + 1) (waysScan ents ned lok [] []).2.2.2)
      (fun p => allN p.1 ∧ allN p.2) (waysScan ents ned lok [] []).2.2.1.reverse (fun f _ => by
        have hk := kidGut_ok h0.2.2 f
        obtain ⟨y, hy, ay⟩ := waysToI1_ok B NeedOrd.none HoonSet.empty
          (kidGut (waysScan ents ned lok [] []).2.2.2 f).1.reverse
          (fun e h => hk.1 e (List.mem_reverse.1 h)) trivial (HoonSet.mem_empty 0)
        obtain ⟨n, hn', an⟩ := waysToI1_ok B NeedOrd.none HoonSet.empty
          (kidGut (waysScan ents ned lok [] []).2.2.2 f).2.reverse
          (fun e h => hk.2 e (List.mem_reverse.1 h)) trivial (HoonSet.mem_empty 0)
        exact ⟨(y, n), by unfold wayKid; rw [hy, hn']; rfl, ay, an⟩)
    rw [waysToI1_succ, hfk]
    exact ⟨_, rfl, by rw [allN]; exact ⟨h0.1, h0.2.1, allNF_of fk qfk⟩⟩

/-- **`+lazy-to-inter1` returns**, from (NORM) and (LOOK0) of the lazy need. -/
theorem l2i_ok {laz : Lazy S} (hn : NormO (needToOrd laz.sure.ned)) (hl : 0 ∉ HoonSet.toList laz.sure.lok)
    (he : ∀ e ∈ laz.ents, NormO (needToOrd e.sure.ned) ∧ 0 ∉ HoonSet.toList e.sure.lok) :
    ∃ t, l2i laz = some t ∧ allN t := by
  unfold l2i waysFuel
  refine waysToI1_ok _ _ _ _ (fun e h => ?_) hn hl
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
  exact ⟨Nat.lt_succ_of_le (le_foldl_max _ 0 _ (Or.inl (List.mem_map.2 ⟨_, h, rfl⟩))), (he x hx).1, (he x hx).2⟩

/-! ## `+inter1-to-inter2` -/

/-- The gate of the fold of `lokLess`. -/
def lokStep (less : Cape) (acc : Option S) (axe : Nat) : Option S :=
  acc.bind fun s => (axeInLessCape axe less).map fun inLess => if inLess then s else HoonSet.put s axe

theorem lokLess_eq (lok : S) (less : Cape) :
    lokLess lok less = (HoonSet.toList lok).foldl (lokStep less) (some HoonSet.empty) := rfl

theorem lokStep_some (less : Cape) (acc : S) {a : Nat} (ha : a ≠ 0) :
    lokStep less (some acc) a = some (if axeInCape a less then acc else HoonSet.put acc a) := by
  unfold lokStep axeInLessCape
  rw [ite_eq_right ha]; rfl

theorem lokFold_some (less : Cape) : ∀ (l : List Nat) (acc : S), 0 ∉ l →
    ∃ s, l.foldl (lokStep less) (some acc) = some s ∧
      ∀ y ∈ HoonSet.toList s, y ∈ HoonSet.toList acc ∨ y ∈ l
  | [], acc, _ => by exact ⟨acc, rfl, fun y h => Or.inl h⟩
  | a :: r, acc, h => by
    have ha : a ≠ 0 := fun e => h (e ▸ List.mem_cons_self)
    rw [List.foldl_cons, lokStep_some less acc ha]
    obtain ⟨s, hs, hm⟩ := lokFold_some less r (if axeInCape a less then acc else HoonSet.put acc a)
      (fun h' => h (List.mem_cons_of_mem _ h'))
    refine ⟨s, hs, fun y hy => ?_⟩
    rcases hm y hy with h1 | h1
    · by_cases c : axeInCape a less = true
      · rw [ite_eq_left c] at h1; exact Or.inl h1
      · rw [ite_eq_right c] at h1
        rcases (HoonSet.mem_put _ _ _).1 h1 with rfl | h1
        · exact Or.inr List.mem_cons_self
        · exact Or.inl h1
    · exact Or.inr (List.mem_cons_of_mem _ h1)

/-- The looks that the cape does not know: defined under (LOOK0), and (LOOK0) again. -/
theorem lokLess_some (less : Cape) (lok : S) (h : 0 ∉ HoonSet.toList lok) :
    ∃ l, lokLess lok less = some l ∧ 0 ∉ HoonSet.toList l := by
  obtain ⟨s, hs, hm⟩ := lokFold_some less (HoonSet.toList lok) (HoonSet.empty : S) h
  refine ⟨s, by rw [lokLess_eq]; exact hs, fun h0 => ?_⟩
  rcases hm 0 h0 with h1 | h1
  · exact HoonSet.mem_empty 0 h1
  · exact h h1

theorem lookFold_some : ∀ (l : List Nat) (ned : NeedOrd), 0 ∉ l → ∃ w, l.foldlM Comp.lookStep ned = some w
  | [], ned, _ => ⟨ned, by rw [List.foldlM_nil]; rfl⟩
  | a :: r, ned, h => by
    have ha : a ≠ 0 := fun e => h (e ▸ List.mem_cons_self)
    have hv : ∃ v, Comp.lookStep ned a = some v := by
      unfold Comp.lookStep
      rw [ite_eq_right ha]
      split <;> exact ⟨_, rfl⟩
    obtain ⟨v, hv⟩ := hv
    obtain ⟨w, hw⟩ := lookFold_some r v (fun h' => h (List.mem_cons_of_mem _ h'))
    exact ⟨w, by rw [List.foldlM_cons, hv]; exact hw⟩

mutual
/-- **`+inter1-to-inter2` returns** under (LOOK0) of every node, and keeps the normal form. -/
theorem i12_ok (less : Cape) : ∀ t : I1 S, allN t → ∃ t', i12 less t = some t' ∧ allI NormO t'
  | I1.mk ned lok fk, h => by
    rw [allN] at h
    obtain ⟨l, hl, hm⟩ := lokLess_some less lok h.2.1
    obtain ⟨s, hs⟩ := lookFold_some (looks l) ned (fun e => hm ((mem_looks _ _).1 e))
    obtain ⟨f, hf, af⟩ := i12Forks_ok less fk h.2.2
    refine ⟨I2.mk s f, ?_, ?_⟩
    · rw [i12, hl]
      simp only [Option.bind_some]
      rw [show lookOrd ned l = some s from hs]
      simp only [Option.bind_some, hf, Option.map_some]
    · rw [allI]; exact ⟨normO_lookFold _ ned s hs h.1, af⟩
theorem i12Forks_ok (less : Cape) : ∀ fk : List (I1 S × I1 S), allNF fk →
    ∃ f, i12Forks less fk = some f ∧ allF NormO f
  | [], _ => ⟨[], by rw [i12Forks], by rw [allF]; trivial⟩
  | (y, n) :: r, h => by
    rw [allNF] at h
    obtain ⟨y', hy, ay⟩ := i12_ok less y h.1
    obtain ⟨n', hn, an⟩ := i12_ok less n h.2.1
    obtain ⟨r', hr, ar⟩ := i12Forks_ok less r h.2.2
    exact ⟨(y', n') :: r', by rw [i12Forks, hy, hn, hr]; rfl, by rw [allF]; exact ⟨ay, an, ar⟩⟩
end

/-! ## `+lax-out` and `+shape-collapse` -/

/-- A shape that `+need-ord-alloc-regs` takes with no crash: no `%lax`, no pair and no `%both` of two `%none`. -/
def AllocB : NeedOrd → Prop
  | NeedOrd.pair p q => ¬(p = NeedOrd.none ∧ q = NeedOrd.none) ∧ AllocB p ∧ AllocB q
  | NeedOrd.both p q => ¬(p = NeedOrd.none ∧ q = NeedOrd.none) ∧ AllocB p ∧ AllocB q
  | NeedOrd.lax _ _ => False
  | _ => True

theorem allocB_cons {x y : NeedOrd} (hx : AllocB x) (hy : AllocB y) : AllocB (consOrd x y) := by
  unfold consOrd
  split
  · trivial
  · rename_i h; exact ⟨h, hx, hy⟩

theorem allocB_uniBoth {x y : NeedOrd} (hx : AllocB x) (hy : AllocB y) : AllocB (uniBoth x y) := by
  have h := allocB_cons hx hy
  unfold uniBoth
  split
  · rename_i p q e
    rw [e] at h
    simp only [AllocB] at h ⊢
    exact h
  · trivial

/-- **The product of `+lax-out` allocates**, whatever its argument. -/
theorem laxOut_alloc (w : Bool) : ∀ x : NeedOrd, AllocB (laxOut w x)
  | NeedOrd.none => trivial
  | NeedOrd.this => trivial
  | NeedOrd.lax _ _ => by simp only [laxOut]; split <;> trivial
  | NeedOrd.pair p q => by simp only [laxOut]; exact allocB_cons (laxOut_alloc w p) (laxOut_alloc w q)
  | NeedOrd.both p q => by simp only [laxOut]; exact allocB_uniBoth (laxOut_alloc w p) (laxOut_alloc w q)

/-- The model's bound of the rank (`wB`, `ShapeCollapse.lean`) is the proven one. -/
theorem hB_eq_wB : ∀ d : Nat, hB d = wB d
  | 0 => rfl
  | d + 1 => by simp only [hB, wB, hB_eq_wB d]

/-- **`+shape-collapse` returns**, to its fixed point within the model's fuel, with a shape that allocates. -/
theorem shapeColT_ret {laz : Lazy S} (less : Lore) (hn : NormO (needToOrd laz.sure.ned))
    (hl : 0 ∉ HoonSet.toList laz.sure.lok)
    (he : ∀ e ∈ laz.ents, NormO (needToOrd e.sure.ned) ∧ 0 ∉ HoonSet.toList e.sure.lok) :
    ∃ o, shapeColT laz less = some o ∧ AllocB o := by
  obtain ⟨t1, h1, a1⟩ := l2i_ok hn hl he
  obtain ⟨t2, h2, a2⟩ := i12_ok less.les t1 a1
  obtain ⟨o, ho⟩ := inter2Collapse_ret less t2 a2 (k := fixFuel t2)
    (by unfold fixFuel; rw [hB_eq_wB]; exact Nat.le_refl _)
  refine ⟨laxOut true o, ?_, laxOut_alloc _ _⟩
  unfold shapeColT shapeCol
  rw [h1]
  simp only [Option.bind_some, h2, colFuel, ho, Option.map_some]

end Ways

/-! ## `+need-ord-alloc-regs` and `+collapse-shape` -/

/-- **`+need-ord-alloc-regs` returns** on a shape with `AllocB` (the product of `+shape-collapse`). -/
theorem allocRegsB_ret : ∀ (ord : NeedOrd) (g : Gen TM), AllocB ord →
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
  | both p q ihp ihq =>
    intro g hsh
    obtain ⟨hnn, hp, hq⟩ := hsh
    simp only [needOrdAllocRegs]
    refine Ret.bind (re_retR g) fun r g0 h => ?_
    obtain ⟨rfl, rfl⟩ := h
    refine Ret.bind (ihp _ hp) fun h g1 h1 => ?_
    obtain ⟨o1, n1, r1, p1, e1⟩ := h1
    refine Ret.bind (ihq g1 hq) fun t g2 h2 => ?_
    obtain ⟨o2, n2, r2, p2, e2⟩ := h2
    have hne : ¬(h = Need.none ∧ t = Need.none) :=
      fun hh => hnn ⟨by rw [← e1, hh.1]; rfl, by rw [← e2, hh.2]; rfl⟩
    rw [ite_eq_right hne]
    have le1 := o1.le
    have le2 := o2.le
    have le1' : g.re + 1 ≤ g1.re := le1
    have r1' : ∀ x ∈ flattenNeed h, g.re + 1 ≤ x ∧ x < g1.re := r1
    refine Ret.pure ⟨((OnlyRe.step g).trans o1).trans o2, ?_, ?_, ⟨p1, p2⟩, by simp [needToOrd, e1, e2]⟩
    · show (g.re :: (flattenNeed h ++ flattenNeed t)).Nodup
      refine List.nodup_cons.2 ⟨fun hm => ?_, List.nodup_append.2 ⟨n1, n2, fun a ha b hb => ?_⟩⟩
      · rcases List.mem_append.1 hm with hx | hx
        · have := r1' _ hx; omega
        · have := r2 _ hx; omega
      · have := (r1' a ha).2; have := (r2 b hb).1; omega
    · intro x hx
      have hx' : x ∈ g.re :: (flattenNeed h ++ flattenNeed t) := hx
      simp only [List.mem_cons, List.mem_append] at hx'
      rcases hx' with hx' | hx' | hx'
      · omega
      · have := r1' x hx'; omega
      · have := r2 x hx'; omega
  | lax p q _ _ => intro g hsh; exact hsh.elim

/-- "Allocates" is "strictly normal" (`SNormO`, `ShapeNorm.lean`). -/
theorem allocB_iff_snormO : ∀ n : NeedOrd, AllocB n ↔ SNormO n := by
  intro n
  induction n with
  | none => simp [AllocB, SNormO]
  | this => simp [AllocB, SNormO]
  | lax a b _ _ => simp [AllocB, SNormO]
  | pair p q ihp ihq => simp only [AllocB, SNormO, ihp, ihq]
  | both p q ihp ihq => simp only [AllocB, SNormO, ihp, ihq]

/-- **`+held-out` returns** on a shape that allocates, with a shape that allocates, for every `fre`. -/
theorem heldOut_alloc (n : NeedOrd) (f : Cape) (h : AllocB n) : ∃ m, heldOut n f = some m ∧ AllocB m :=
  let ⟨m, e, sm⟩ := heldOut_snormE n f ((allocB_iff_snormO n).1 h)
  ⟨m, e, (allocB_iff_snormO m).2 sm⟩

/-- **The arm `+shape-collapse` returns**, with `+held-out` at its end, for every lore and every `fre`. -/
theorem shapeColH_ret {laz : Lazy LS} (less : Lore) (fre : Cape) (hn : NormO (needToOrd laz.sure.ned))
    (hl : 0 ∉ HoonSet.toList laz.sure.lok)
    (he : ∀ e ∈ laz.ents, NormO (needToOrd e.sure.ned) ∧ 0 ∉ HoonSet.toList e.sure.lok) :
    ∃ o, shapeColH laz less fre = some o ∧ AllocB o := by
  obtain ⟨o, ho, ao⟩ := shapeColT_ret less hn hl he
  obtain ⟨m, hm, am⟩ := heldOut_alloc o fre ao
  exact ⟨m, by unfold shapeColH; rw [ho]; exact hm, am⟩

/-- **`+collapse-shape` returns**: from no argument at the `next`, (NORM) and (LOOK0) of its lazy need.  The need
handed back is of new registers, all different, of a shape that allocates. -/
theorem collapseShapeS_ret {nex : NextL LS} (cape : Lore) (fre : Cape) (g : Gen TM) (ha : nex.th.args = [])
    (hn : NormO (needToOrd nex.laz.sure.ned)) (hl : 0 ∉ HoonSet.toList nex.laz.sure.lok)
    (he : ∀ e ∈ nex.laz.ents, NormO (needToOrd e.sure.ned) ∧ 0 ∉ HoonSet.toList e.sure.lok) :
    ∃ nedF g', collapseShapeS nex cape fre g = some ((nedF, nex.laz, nex.th.there), g') ∧ OnlyRe g g' ∧
      (flattenNeed nedF).Nodup ∧ (∀ x ∈ flattenNeed nedF, g.re ≤ x ∧ x < g'.re) ∧ NoPNN nedF ∧
      AllocB (needToOrd nedF) := by
  obtain ⟨o, ho, ao⟩ := shapeColH_ret cape fre hn hl he
  obtain ⟨nedF, g', e, p⟩ := allocRegsB_ret o g ao
  refine ⟨nedF, g', ?_, p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2 ▸ ao⟩
  unfold collapseShapeS
  rw [ite_eq_right (by rw [ha]; exact fun h => h rfl), ho]
  simp only [Option.bind_some, e, Option.map_some]

end Formalization.SkaModel.Total
