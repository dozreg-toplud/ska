import lemmas.RunS.RunSoftCut
import lemmas.RunS.RunShapeDef

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # (ENT-SHAPE) and `+sure-require-look` (track RN1, thirty-third run, Fable 5.2, 2026-12-21)

The gates of `+kern`, `+mede` and `+collapse-lazy-atom` record at a soft label the need that
`+sure-require-look` makes of the need of the entry: a register at every looked-at axis that the need does not
reach.  The gates assert `+soft-look` first: no look is strictly under the prefix of the label.  So a look
changes the need beside the way along the prefix, or decorates the part at the prefix (`%none` becomes
`%this`), and the need stays of (ENT-SHAPE):

* `lookPath_shape`: one look that is not strictly under the prefix;
* `lookFold_shape`, `sureRequireLook_shape`: the fold, from `LookOK` of every look (`softLook_ok`). -/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

theorem cap_23 (a : Nat) (h : 2 ≤ a) : cap a = 2 ∨ cap a = 3 := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    rcases (by omega : a = 2 ∨ a = 3 ∨ 4 ≤ a) with rfl | rfl | h4
    · simp [cap]
    · simp [cap]
    · rw [cap_four a h4]; exact ih (a / 2) (by omega) (by omega)

/-- The need where the callee needs nothing is of (ENT-SHAPE) at every prefix. -/
theorem ShapeE.none_of {cn : Need} {node : Nat} (hs : ShapeAt cn 1 node Need.none) (pre : Nat) :
    ShapeE cn node Need.none pre := by
  rw [ShapeE]; exact Or.inr (Or.inr hs)

/-- The need of a look into the head: the head of the need replaced, the rest kept.  The new head is of
(ENT-SHAPE) at the rest of the prefix when the old one is, where the prefix goes into the head. -/
theorem ShapeE.wrap_head {cn : Need} {node : Nat} {n x : Need} {pre : Nat} (hn : n.isLax = false)
    (hs : ShapeE cn node n pre) (h1 : pre ≠ 1)
    (hx : cap pre = 2 → ShapeE cn node (split3 n).2.1 (mas pre) → ShapeE cn node x (mas pre)) :
    ShapeE cn node (wrapN (split3 n).1 (Need.pair x (split3 n).2.2)) pre := by
  by_cases hn0 : node = 0
  · subst hn0; exact ShapeE.zero _ _ _
  by_cases hp0 : pre = 0
  · subst hp0; exact ShapeE.pre0 _ _ _
  cases n with
  | lax g r h t => simp [Need.isLax] at hn
  | none =>
    have hat : ShapeAt cn 1 node Need.none := by
      rw [ShapeE] at hs
      rcases hs with h0 | h0 | hs
      · exact absurd h0 hn0
      · exact absurd h0 hp0
      · exact hs
    show ShapeE cn node (Need.pair x Need.none) pre
    rw [ShapeE]
    refine Or.inr (Or.inr (Or.inr ⟨h1, ?_⟩))
    by_cases hc : cap pre = 2
    · exact Or.inl ⟨hc, hx hc (ShapeE.none_of hat _)⟩
    · exact Or.inr ⟨hc, ShapeE.none_of hat _⟩
  | this r =>
    have hat : ShapeAt cn 1 node Need.none := by
      rw [ShapeE] at hs
      rcases hs with h0 | h0 | ⟨h0, _⟩ | ⟨_, hs⟩
      · exact absurd h0 hn0
      · exact absurd h0 hp0
      · exact absurd h0 h1
      · exact hs
    show ShapeE cn node (Need.both r x Need.none) pre
    rw [ShapeE]
    refine Or.inr (Or.inr (Or.inr ⟨h1, ?_⟩))
    by_cases hc : cap pre = 2
    · exact Or.inl ⟨hc, hx hc (ShapeE.none_of hat _)⟩
    · exact Or.inr ⟨hc, ShapeE.none_of hat _⟩
  | pair h t =>
    show ShapeE cn node (Need.pair x t) pre
    rw [ShapeE] at hs
    rw [ShapeE]
    rcases hs with h0 | h0 | ⟨h0, _⟩ | ⟨_, ⟨hc, hs⟩ | ⟨hc, hs⟩⟩
    · exact absurd h0 hn0
    · exact absurd h0 hp0
    · exact absurd h0 h1
    · exact Or.inr (Or.inr (Or.inr ⟨h1, Or.inl ⟨hc, hx hc hs⟩⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h1, Or.inr ⟨hc, hs⟩⟩))
  | both r h t =>
    show ShapeE cn node (Need.both r x t) pre
    rw [ShapeE] at hs
    rw [ShapeE]
    rcases hs with h0 | h0 | ⟨h0, _⟩ | ⟨_, ⟨hc, hs⟩ | ⟨hc, hs⟩⟩
    · exact absurd h0 hn0
    · exact absurd h0 hp0
    · exact absurd h0 h1
    · exact Or.inr (Or.inr (Or.inr ⟨h1, Or.inl ⟨hc, hx hc hs⟩⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h1, Or.inr ⟨hc, hs⟩⟩))

/-- The need of a look into the tail. -/
theorem ShapeE.wrap_tail {cn : Need} {node : Nat} {n x : Need} {pre : Nat} (hn : n.isLax = false)
    (hs : ShapeE cn node n pre) (h1 : pre ≠ 1)
    (hx : cap pre ≠ 2 → ShapeE cn node (split3 n).2.2 (mas pre) → ShapeE cn node x (mas pre)) :
    ShapeE cn node (wrapN (split3 n).1 (Need.pair (split3 n).2.1 x)) pre := by
  by_cases hn0 : node = 0
  · subst hn0; exact ShapeE.zero _ _ _
  by_cases hp0 : pre = 0
  · subst hp0; exact ShapeE.pre0 _ _ _
  cases n with
  | lax g r h t => simp [Need.isLax] at hn
  | none =>
    have hat : ShapeAt cn 1 node Need.none := by
      rw [ShapeE] at hs
      rcases hs with h0 | h0 | hs
      · exact absurd h0 hn0
      · exact absurd h0 hp0
      · exact hs
    show ShapeE cn node (Need.pair Need.none x) pre
    rw [ShapeE]
    refine Or.inr (Or.inr (Or.inr ⟨h1, ?_⟩))
    by_cases hc : cap pre = 2
    · exact Or.inl ⟨hc, ShapeE.none_of hat _⟩
    · exact Or.inr ⟨hc, hx hc (ShapeE.none_of hat _)⟩
  | this r =>
    have hat : ShapeAt cn 1 node Need.none := by
      rw [ShapeE] at hs
      rcases hs with h0 | h0 | ⟨h0, _⟩ | ⟨_, hs⟩
      · exact absurd h0 hn0
      · exact absurd h0 hp0
      · exact absurd h0 h1
      · exact hs
    show ShapeE cn node (Need.both r Need.none x) pre
    rw [ShapeE]
    refine Or.inr (Or.inr (Or.inr ⟨h1, ?_⟩))
    by_cases hc : cap pre = 2
    · exact Or.inl ⟨hc, ShapeE.none_of hat _⟩
    · exact Or.inr ⟨hc, hx hc (ShapeE.none_of hat _)⟩
  | pair h t =>
    show ShapeE cn node (Need.pair h x) pre
    rw [ShapeE] at hs
    rw [ShapeE]
    rcases hs with h0 | h0 | ⟨h0, _⟩ | ⟨_, ⟨hc, hs⟩ | ⟨hc, hs⟩⟩
    · exact absurd h0 hn0
    · exact absurd h0 hp0
    · exact absurd h0 h1
    · exact Or.inr (Or.inr (Or.inr ⟨h1, Or.inl ⟨hc, hs⟩⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h1, Or.inr ⟨hc, hx hc hs⟩⟩))
  | both r h t =>
    show ShapeE cn node (Need.both r h x) pre
    rw [ShapeE] at hs
    rw [ShapeE]
    rcases hs with h0 | h0 | ⟨h0, _⟩ | ⟨_, ⟨hc, hs⟩ | ⟨hc, hs⟩⟩
    · exact absurd h0 hn0
    · exact absurd h0 hp0
    · exact absurd h0 h1
    · exact Or.inr (Or.inr (Or.inr ⟨h1, Or.inl ⟨hc, hs⟩⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h1, Or.inr ⟨hc, hx hc hs⟩⟩))

/-- **One look that adds no op and is not strictly under the prefix keeps (ENT-SHAPE).** -/
theorem lookPath_shape (cn : Need) (node : Nat) : ∀ (axe : Nat), 1 ≤ axe → ∀ (n : Need) (lop : List Pole)
    (g g' : Gen TM) (n' : Need), lookPath n axe lop g = some ((n', lop), g') →
    ∀ pre, ¬ Under pre axe → ShapeE cn node n pre → ShapeE cn node n' pre := by
  intro axe
  induction axe using Nat.strongRecOn with
  | ind axe ih =>
    intro hax n lop g g' n' h pre hnu hs
    by_cases h1 : axe ≤ 1
    · have e1 : axe = 1 := by omega
      subst e1
      rw [lookPath.eq_def] at h
      simp only [Nat.le_refl, dite_true] at h
      cases n with
      | none =>
        simp only [re, bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨⟨rfl, _⟩, rfl⟩ := h
        exact hs.root (Or.inr (Or.inl ⟨rfl, _, rfl⟩))
      | this r => cases h; exact hs
      | pair p q => cases h; exact hs
      | both r p q => cases h; exact hs
      | lax g0 r p q => cases h; exact hs
    · have h2 : 2 ≤ axe := by omega
      have hm := mas_pos axe h2
      have hml := mas_lt axe h2
      have hp1 : pre ≠ 1 := fun e => hnu (by rw [e]; exact under_one h2)
      by_cases hl : n.isLax = true
      · obtain ⟨g0, r, hh, t, rfl⟩ : ∃ g0 r hh t, n = Need.lax g0 r hh t := by
          cases n <;> simp [Need.isLax] at hl
          exact ⟨_, _, _, _, rfl⟩
        rw [lookPath.eq_def] at h
        simp only [h1, dite_false] at h
        have h' : lookPath (Need.this g.re) axe (laxWholeOps g.re g0 r hh t ++ lop) { g with re := g.re + 1 } =
            some ((n', lop), g') := h
        obtain ⟨⟨K, hK⟩, _, _⟩ := lookPath_ops axe hax (Need.this g.re) _ _ g' n' lop h'
        have hlen := congrArg List.length hK
        simp only [List.length_append] at hlen
        have : (laxWholeOps g.re g0 r hh t).length = 0 := by omega
        exact absurd (List.length_eq_zero_iff.1 this) (laxWholeOps_ne _ _ _ _ _)
      · have hnl : n.isLax = false := by simpa using hl
        rw [lookPath_step n hnl axe h1] at h
        by_cases hp0 : pre = 0
        · subst hp0; exact ShapeE.pre0 _ _ _
        have hp2 : 2 ≤ pre := by omega
        by_cases hc : cap axe = 2
        · simp only [hc, if_true] at h
          obtain ⟨⟨x, lop1⟩, g1, hx, h⟩ := bindC_some h
          have h'' : some ((wrapN (split3 n).1 (consNeed x (split3 n).2.2), lop1), g1) = some ((n', lop), g') := h
          simp only [Option.some.injEq, Prod.mk.injEq] at h''
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h''
          have hne := (lookPath_fits (mas axe) hm _ lop1 g g1 x lop1 hx).1
          have hcons : consNeed x (split3 n).2.2 = Need.pair x (split3 n).2.2 := by simp [consNeed, hne]
          rw [hcons]
          exact ShapeE.wrap_head hnl hs hp1 (fun hcp hsh =>
            ih (mas axe) hml hm _ lop1 g g1 x hx (mas pre)
              (fun hu => hnu (under_mas hp2 h2 (hcp.trans hc.symm) hu)) hsh)
        · simp only [hc, if_false] at h
          obtain ⟨⟨x, lop1⟩, g1, hx, h⟩ := bindC_some h
          have h'' : some ((wrapN (split3 n).1 (consNeed (split3 n).2.1 x), lop1), g1) = some ((n', lop), g') := h
          simp only [Option.some.injEq, Prod.mk.injEq] at h''
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h''
          have hne := (lookPath_fits (mas axe) hm _ lop1 g g1 x lop1 hx).1
          have hcons : consNeed (split3 n).2.1 x = Need.pair (split3 n).2.1 x := by simp [consNeed, hne]
          rw [hcons]
          refine ShapeE.wrap_tail hnl hs hp1 (fun hcp hsh =>
            ih (mas axe) hml hm _ lop1 g g1 x hx (mas pre) (fun hu => hnu (under_mas hp2 h2 ?_ hu)) hsh)
          rcases cap_23 pre hp2 with e | e
          · exact absurd e hcp
          · rcases cap_23 axe h2 with e' | e'
            · exact absurd e' hc
            · rw [e, e']

/-- **The fold of `+sure-require-look` with no op keeps (ENT-SHAPE)**, the looks not strictly inside the
node. -/
theorem lookFold_shape (cn : Need) (node pre : Nat) : ∀ (l : List Nat) (n : Need) (lop : List Pole)
    (g g' : Gen TM) (n' : Need), lookFold l (n, lop) g = some ((n', lop), g') → (∀ a ∈ l, LookOK node pre a) →
    ShapeE cn node n pre → ShapeE cn node n' pre ∧ noLax n' = noLax n
  | [], n, lop, g, g', n', h, _, hs => by cases h; exact ⟨hs, rfl⟩
  | a :: l, n, lop, g, g', n', h, hlk, hs => by
    simp only [lookFold] at h
    obtain ⟨⟨n1, lop1⟩, g1, hst, h⟩ := bindC_some h
    obtain ⟨⟨K2, hK2⟩, _, _⟩ := lookFold_ops l n1 lop1 g1 g' n' lop h
    have step : lop1 = lop ∧ ShapeE cn node n1 pre ∧ noLax n1 = noLax n := by
      unfold lookStep at hst
      by_cases ha1 : a = 1
      · subst ha1
        simp only [if_true, pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at hst
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hst
        exact ⟨rfl, hs, rfl⟩
      · by_cases ha0 : a = 0
        · simp [ha0] at hst
        · simp only [ha1, ha0, if_false] at hst
          obtain ⟨⟨K1, hK1⟩, _, _⟩ := lookPath_ops a (by omega) n lop g g1 n1 lop1 hst
          have e : lop1 = lop := by
            rw [hK1] at hK2
            have hlen := congrArg List.length hK2
            simp only [List.length_append] at hlen
            have : K1.length = 0 := by omega
            rw [List.length_eq_zero_iff.1 this] at hK1
            exact hK1
          subst e
          refine ⟨rfl, ?_, lookPath_noLax a (by omega) n lop1 g g1 n1 hst⟩
          rcases hlk a List.mem_cons_self with h0 | hu
          · subst h0; exact ShapeE.zero _ _ _
          · exact lookPath_shape cn node a (by omega) n lop1 g g1 n1 hst pre hu hs
    obtain ⟨rfl, hs1, hn1⟩ := step
    obtain ⟨hs2, hn2⟩ := lookFold_shape cn node pre l n1 lop1 g1 g' n' h
      (fun a' ha' => hlk a' (List.mem_cons_of_mem _ ha')) hs1
    exact ⟨hs2, hn2.trans hn1⟩

/-- **The record of a gate at a soft label, asked for whole**: the need that `+sure-require-look` makes, at the
place that `+soft-rel` gives for the axis 1, is of (ENT-SHAPE) and holds no `%lax` when the need of the entry
is and does. -/
theorem look_rec_shape (cn : Need) (su : Sure LS) (g g' : Gen TM) (ned' : Need)
    (h : sureRequireLook su g = some ((ned', []), g')) (p : SoftPart) (hl : softLook p su.lok = some true)
    {node' pre' : Nat} (hrel : softRel p.node p.pre 1 = some (node', pre'))
    (hs : ShapeE cn p.node su.ned p.pre ∧ noLax su.ned = true) :
    ShapeE cn node' ned' pre' ∧ noLax ned' = true := by
  rw [sureRequireLook_eq] at h
  obtain ⟨h1, h2⟩ := lookFold_shape cn p.node p.pre _ _ _ g g' ned' h (fun a ha => softLook_ok hl a ((mem_looks a _).1 ha)) hs.1
  refine ⟨?_, h2.trans hs.2⟩
  rcases softRel_one hrel with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
  · exact ShapeE.zero _ _ _
  · exact h1

/-- **`+sure-require-look` with no op, behind `+soft-look`, keeps (ENT-SHAPE)**: what the gates of `+kern`,
`+mede` and `+collapse-lazy-atom` record at a soft label is of the shape when the need of the entry is. -/
theorem sureRequireLook_shape (cn : Need) (su : Sure LS) (g g' : Gen TM) (ned' : Need)
    (h : sureRequireLook su g = some ((ned', []), g')) (p : SoftPart) (hl : softLook p su.lok = some true)
    (hs : ShapeE cn p.node su.ned p.pre) : ShapeE cn p.node ned' p.pre ∧ noLax ned' = noLax su.ned := by
  rw [sureRequireLook_eq] at h
  exact lookFold_shape cn p.node p.pre _ _ _ g g' ned' h (fun a ha => softLook_ok hl a ((mem_looks a _).1 ha)) hs

end Formalization.SkaModel.RunSpec
