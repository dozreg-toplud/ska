import lemmas.RunS.RunBondPos
import lemmas.RunS.RunSoftInto
import lemmas.RunS.RunShapeMede
import lemmas.RunS.RunFitsHalf
import lemmas.RunS.LaxOpen

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # (ENT-SHAPE) along `+coerce-sure` at a soft label (track RN1, fortieth run, Fable 5.2, 2026-12-22)

What the checked walk of `+coerce-lazy` needs of the need of an entry at a soft label, for fact (C) of each
ask (`shape_reqCov`):

* `laxOpen_shape`: `+lax-open` on a need with no `%lax` keeps (ENT-SHAPE), the looks not strictly inside the
  node (`+lax-open` then only makes `[%none %none]` a `%none` on the way of a look, `+cons-need`);
* `SubSh`: the part of the need at the axis `x` of the noun is of (ENT-SHAPE) at the place that `+soft-rel`
  gives for `x`; `SubSh.halves`: the halves of a cell have it at `2x` and `2x + 1` (`softRel_step`,
  `ShapeE.halves`).
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

/-- `%none` where the way along the prefix went on: of (ENT-SHAPE) when the half on the way is. -/
theorem ShapeE.none_up {cn : Need} {node : Nat} {pre : Nat} (hp2 : 2 ≤ pre)
    (h : ShapeE cn node Need.none (mas pre)) : ShapeE cn node Need.none pre := by
  rw [ShapeE] at h ⊢
  rcases h with h | h | h
  · exact Or.inl h
  · have := mas_pos pre hp2; omega
  · exact Or.inr (Or.inr h)

/-- `+cons-need` of a new head and the old tail. -/
theorem ShapeE.cons_head {cn : Need} {node : Nat} {tp tq x : Need} {pre : Nat}
    (hs : ShapeE cn node (Need.pair tp tq) pre) (h1 : pre ≠ 1)
    (hx : cap pre = 2 → ShapeE cn node tp (mas pre) → ShapeE cn node x (mas pre)) :
    ShapeE cn node (consNeed x tq) pre := by
  by_cases hc : x = Need.none ∧ tq = Need.none
  · obtain ⟨rfl, rfl⟩ := hc
    have e : consNeed Need.none Need.none = Need.none := by simp [consNeed]
    rw [e]
    by_cases hn0 : node = 0
    · subst hn0; exact ShapeE.zero _ _ _
    by_cases hp0 : pre = 0
    · subst hp0; exact ShapeE.pre0 _ _ _
    have hp2 : 2 ≤ pre := by omega
    rw [ShapeE] at hs
    rcases hs with h | h | ⟨h, _⟩ | ⟨_, ⟨hc2, h⟩ | ⟨hc2, h⟩⟩
    · exact absurd h hn0
    · exact absurd h hp0
    · exact absurd h h1
    · exact ShapeE.none_up hp2 (hx hc2 h)
    · exact ShapeE.none_up hp2 h
  · have e : consNeed x tq = Need.pair x tq := by unfold consNeed; rw [if_neg hc]
    rw [e]
    exact ShapeE.wrap_head (n := Need.pair tp tq) rfl hs h1 hx

/-- `+cons-need` of the old head and a new tail. -/
theorem ShapeE.cons_tail {cn : Need} {node : Nat} {tp tq x : Need} {pre : Nat}
    (hs : ShapeE cn node (Need.pair tp tq) pre) (h1 : pre ≠ 1)
    (hx : cap pre ≠ 2 → ShapeE cn node tq (mas pre) → ShapeE cn node x (mas pre)) :
    ShapeE cn node (consNeed tp x) pre := by
  by_cases hc : tp = Need.none ∧ x = Need.none
  · obtain ⟨rfl, rfl⟩ := hc
    have e : consNeed Need.none Need.none = Need.none := by simp [consNeed]
    rw [e]
    by_cases hn0 : node = 0
    · subst hn0; exact ShapeE.zero _ _ _
    by_cases hp0 : pre = 0
    · subst hp0; exact ShapeE.pre0 _ _ _
    have hp2 : 2 ≤ pre := by omega
    rw [ShapeE] at hs
    rcases hs with h | h | ⟨h, _⟩ | ⟨_, ⟨hc2, h⟩ | ⟨hc2, h⟩⟩
    · exact absurd h hn0
    · exact absurd h hp0
    · exact absurd h h1
    · exact ShapeE.none_up hp2 h
    · exact ShapeE.none_up hp2 (hx hc2 h)
  · have e : consNeed tp x = Need.pair tp x := by unfold consNeed; rw [if_neg hc]
    rw [e]
    exact ShapeE.wrap_tail (n := Need.pair tp tq) rfl hs h1 hx

/-- **One look of `+lax-open` on a need with no `%lax` keeps (ENT-SHAPE)**, the look not strictly under the
prefix. -/
theorem laxOpenPath_shape (cn : Need) (node : Nat) (ned tgt : Need) (axe : Nat) (lop : List Pole)
    (hn : noLax tgt = true) :
    ∀ pre, ¬ Under pre axe → ShapeE cn node tgt pre → ShapeE cn node (laxOpenPath ned tgt axe lop).1 pre := by
  fun_induction laxOpenPath ned tgt axe lop with
  | case1 => intro pre _ hs; exact hs
  | case2 => simp [noLax] at hn
  | case3 => simp [noLax] at hn
  | case4 => intro pre _ hs; exact hs
  | case5 p q tp tq axe lop h1 hc kl ih =>
    intro pre hnu hs
    simp only [noLax, Bool.and_eq_true] at hn
    have h2 : 2 ≤ axe := by omega
    have hp1 : pre ≠ 1 := fun e => hnu (by rw [e]; exact under_one h2)
    by_cases hp0 : pre = 0
    · subst hp0; exact ShapeE.pre0 _ _ _
    have hp2 : 2 ≤ pre := by omega
    show ShapeE cn node (consNeed kl.1 tq) pre
    exact ShapeE.cons_head hs hp1 (fun hcp hsh =>
      ih hn.1 (mas pre) (fun hu => hnu (under_mas hp2 h2 (hcp.trans hc.symm) hu)) hsh)
  | case6 p q tp tq axe lop h1 hc kl ih =>
    intro pre hnu hs
    simp only [noLax, Bool.and_eq_true] at hn
    have h2 : 2 ≤ axe := by omega
    have hp1 : pre ≠ 1 := fun e => hnu (by rw [e]; exact under_one h2)
    by_cases hp0 : pre = 0
    · subst hp0; exact ShapeE.pre0 _ _ _
    have hp2 : 2 ≤ pre := by omega
    show ShapeE cn node (consNeed tp kl.1) pre
    refine ShapeE.cons_tail hs hp1 (fun hcp hsh =>
      ih hn.2 (mas pre) (fun hu => hnu (under_mas hp2 h2 ?_ hu)) hsh)
    rcases cap_23 pre hp2 with e | e
    · exact absurd e hcp
    · rcases cap_23 axe h2 with e' | e'
      · exact absurd e' hc
      · rw [e, e']
  | case7 => intro pre _ hs; exact hs

theorem laxOpenFold_shape (cn : Need) (node pre : Nat) (ned : Need) : ∀ (lok : List Nat)
    (acc : Need × List Pole), noLax acc.1 = true → (∀ a ∈ lok, LookOK node pre a) → ShapeE cn node acc.1 pre →
    ShapeE cn node (lok.foldl (fun acc axe => laxOpenPath ned acc.1 axe acc.2) acc).1 pre
  | [], _, _, _, hs => hs
  | a :: l, acc, hn, hl, hs => by
    rw [List.foldl_cons]
    refine laxOpenFold_shape cn node pre ned l _ (laxOpenPath_noLax ned acc.1 a acc.2 hn).1
      (fun a' ha' => hl a' (List.mem_cons_of_mem _ ha')) ?_
    rcases hl a List.mem_cons_self with h0 | hu
    · subst h0; exact ShapeE.zero _ _ _
    · exact laxOpenPath_shape cn node ned acc.1 a acc.2 hn pre hu hs

/-- **`+lax-open` on a need with no `%lax` keeps (ENT-SHAPE)**, no look strictly inside the node. -/
theorem laxOpen_shape (cn : Need) (node pre : Nat) (ned tgt : Need) (lok : List Nat) (hn : noLax tgt = true)
    (hl : ∀ a ∈ lok, LookOK node pre a) (hs : ShapeE cn node tgt pre) :
    ShapeE cn node (laxOpen ned tgt lok).1 pre :=
  laxOpenFold_shape cn node pre ned lok (tgt, []) hn hl hs

/-! ## The part of the need at an axis of the noun -/

/-! ### `+lax-open` keeps what `+soft-fits` accepts (run 43, 2026-12-23) -/

theorem softFits_consNeed {axs : List (Nat × Nat)} {nd pr : Nat} {a b : Need} {x : Nat}
    (ha : softFits axs nd pr a (Hoon.pegF x 2) = some true)
    (hb : softFits axs nd pr b (Hoon.pegF x 3) = some true) :
    softFits axs nd pr (consNeed a b) x = some true := by
  unfold consNeed
  split
  · rfl
  · rw [softFits]; exact andB_tt ha hb

theorem laxOpenPath_softFits (axs : List (Nat × Nat)) (nd pr : Nat) (ned tgt : Need) (axe : Nat)
    (lop : List Pole) : ∀ x, softFits axs nd pr tgt x = some true →
      softFits axs nd pr (laxOpenPath ned tgt axe lop).1 x = some true := by
  fun_induction laxOpenPath ned tgt axe lop with
  | case1 => exact fun x h => h
  | case2 => intro x h; simp [softFits] at h
  | case3 => intro x h; simp [softFits] at h
  | case4 => exact fun x h => h
  | case5 p q tp tq axe lop _ _ kl ih =>
    intro x h
    rw [softFits] at h
    obtain ⟨h1, h2⟩ := andB_true h
    exact softFits_consNeed (ih _ h1) h2
  | case6 p q tp tq axe lop _ _ kl ih =>
    intro x h
    rw [softFits] at h
    obtain ⟨h1, h2⟩ := andB_true h
    exact softFits_consNeed h1 (ih _ h2)
  | case7 => exact fun x h => h

theorem laxOpenFold_softFits (axs : List (Nat × Nat)) (nd pr : Nat) (ned : Need) (x : Nat) :
    ∀ (lok : List Nat) (acc : Need × List Pole), softFits axs nd pr acc.1 x = some true →
    softFits axs nd pr (lok.foldl (fun acc axe => laxOpenPath ned acc.1 axe acc.2) acc).1 x = some true
  | [], _, h => h
  | a :: l, acc, h => by
    rw [List.foldl_cons]
    exact laxOpenFold_softFits axs nd pr ned x l _ (laxOpenPath_softFits axs nd pr ned acc.1 a acc.2 x h)

/-- **`+lax-open` keeps what `+soft-fits` accepts**: the registers of the need stay at their axes. -/
theorem laxOpen_softFits (axs : List (Nat × Nat)) (nd pr : Nat) (ned tgt : Need) (lok : List Nat) (x : Nat)
    (h : softFits axs nd pr tgt x = some true) : softFits axs nd pr (laxOpen ned tgt lok).1 x = some true :=
  laxOpenFold_softFits axs nd pr ned x lok (tgt, []) h

/-- **The need `T` of the part at the axis `x` of the noun of a soft label is of (ENT-SHAPE)** at the place that
`+soft-rel` gives for `x`, **and fits there** (since run 43, 2026-12-23: `+soft-fits` accepts it against the
axes of the callee's need): what `+soft-ask` records there. -/
def SubSh (cn : Need) (p : SoftPart) (x : Nat) (T : Need) : Prop :=
  ∀ n' p', softRel p.node p.pre x = some (n', p') → ShapeE cn n' T p' ∧
    ∀ axs, softAxes cn 1 [] = some axs → softFits axs n' p' T 1 = some true

/-- At the axis 1 it is (ENT-SHAPE) of the label, and the fit at the label. -/
theorem SubSh.one {cn : Need} {p : SoftPart} {T : Need} (hs : ShapeE cn p.node T p.pre)
    (hf : ∀ axs, softAxes cn 1 [] = some axs → softFits axs p.node p.pre T 1 = some true) :
    SubSh cn p 1 T := by
  intro n' p' hr
  rcases softRel_one hr with ⟨e0, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
  · exact ⟨ShapeE.zero _ _ _, fun axs hax => by
      have := hf axs hax
      rw [e0] at this
      exact softFits_zero axs 1 T 1 this⟩
  · exact ⟨hs, hf⟩

/-- **The halves of a cell** have it at the axes `2x` and `2x + 1`. -/
theorem SubSh.halves {cn : Need} {p : SoftPart} {x : Nat} {e h t : Need} (hx : 1 ≤ x) (hs : SubSh cn p x e)
    (he : e = Need.pair h t ∨ ∃ r, e = Need.both r h t) :
    SubSh cn p (2 * x) h ∧ SubSh cn p (2 * x + 1) t := by
  have key : ∀ i, i < 2 → ∀ n' p', softRel p.node p.pre (2 * x + i) = some (n', p') →
      ∃ np, softRel p.node p.pre x = some np ∧ (n', p') = descend np i := by
    intro i hi n' p' hr
    by_cases hn : p.node = 0
    · refine ⟨(0, 1), by unfold softRel; rw [if_pos hn], ?_⟩
      rw [descend_zero]
      unfold softRel at hr; rw [if_pos hn] at hr
      exact (Option.some.inj hr).symm
    · obtain ⟨hp1, _⟩ := softRel_pos hn hr
      obtain ⟨np, hnp⟩ := softRel_total hn hp1 hx
      have h2 := softRel_step hn hp1 hx hi hnp
      rw [h2] at hr
      exact ⟨np, hnp, (Option.some.inj hr).symm⟩
  refine ⟨fun n' p' hr => ?_, fun n' p' hr => ?_⟩
  · obtain ⟨np, hnp, e⟩ := key 0 (by omega) n' p' hr
    have H := (ShapeE.halves (hs np.1 np.2 hnp).1 he).1
    have e1 : n' = (descend np 0).1 := congrArg Prod.fst e
    have e2 : p' = (descend np 0).2 := congrArg Prod.snd e
    rw [e1, e2]
    exact ⟨H, fun axs hax => (halvesClosed_fits axs np.1 np.2 h t _ he ((hs np.1 np.2 hnp).2 axs hax)).1⟩
  · obtain ⟨np, hnp, e⟩ := key 1 (by omega) n' p' hr
    have H := (ShapeE.halves (hs np.1 np.2 hnp).1 he).2
    have e1 : n' = (descend np 1).1 := congrArg Prod.fst e
    have e2 : p' = (descend np 1).2 := congrArg Prod.snd e
    rw [e1, e2]
    exact ⟨H, fun axs hax => (halvesClosed_fits axs np.1 np.2 h t _ he ((hs np.1 np.2 hnp).2 axs hax)).2⟩

#print axioms laxOpen_shape
#print axioms SubSh.halves

end Formalization.SkaModel.RunSpec
