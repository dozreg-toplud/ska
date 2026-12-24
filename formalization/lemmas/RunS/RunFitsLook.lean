import lemmas.RunS.RunShapeLook

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # `+soft-fits` through the looks of a gate (track RN1, run forty-three, 2026-12-23)

For (FITS) of a recorded request (`RetPre.fits`, `lemmas/RunS/RunSoftRet.lean`): the need of a record is made from the
need of an entry at a soft label by `+sure-require-look` (the gates of `+kern`, `+mede`,
`+collapse-lazy-atom`), and by the halves that the loop of `+mede` goes down.  The clauses of an entry (`EntR`)
are NOT kept by a look (a look beside the way makes a `%both` on the way, which (ENT-PATH) does not allow);
what `+soft-fits` asks IS kept:

* `lookPath_softFits`, `lookFold_softFits`, `sureRequireLook_softFits`: a look keeps the registers of the need
  at their axes and adds registers that are new, which the axes of the callee's need do not know;
* `look_rec_fits`: the record of a gate asked for whole, at the place that `+soft-rel` gives for the axis 1;
* the halves that the loop of `+mede` goes down are in `RunFitsHalf.lean` (`halvesClosed_fits`);
* `softFits_zero`: at the node 0 the prefix and the axis do not matter.

`andB_true` and `softFits_noLax` are here from `RunSoftRet.lean`. -/

set_option linter.unusedVariables false

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

theorem andB_true {a b : Option Bool} (h : andB a b = some true) : a = some true ∧ b = some true := by
  cases a with
  | none => cases h
  | some x => cases x with
    | false => cases h
    | true => exact ⟨rfl, h⟩

theorem andB_tt {a b : Option Bool} (ha : a = some true) (hb : b = some true) : andB a b = some true := by
  rw [ha, hb]; rfl

/-- A need that `+soft-fits` accepts holds no `%lax`. -/
theorem softFits_noLax (axs : List (Nat × Nat)) (node pre : Nat) : ∀ (ned : Need) (x : Nat),
    softFits axs node pre ned x = some true → noLax ned = true
  | Need.none, _, _ => rfl
  | Need.this _, _, _ => rfl
  | Need.lax _ _ _ _, _, h => by simp [softFits] at h
  | Need.pair h t, x, hf => by
    rw [softFits] at hf
    obtain ⟨h1, h2⟩ := andB_true hf
    simp [noLax, softFits_noLax axs node pre h _ h1, softFits_noLax axs node pre t _ h2]
  | Need.both r h t, x, hf => by
    rw [softFits] at hf
    obtain ⟨_, h0⟩ := andB_true hf
    obtain ⟨h1, h2⟩ := andB_true h0
    simp [noLax, softFits_noLax axs node pre h _ h1, softFits_noLax axs node pre t _ h2]

/-! ## 1. The gate `ok` at the node 0 -/

/-- At the node 0 the gate `ok` says "the register is none of the callee's": the prefix and the axis do not
matter. -/
theorem softOk_zero {axs : List (Nat × Nat)} {pre x r : Nat} (pre' x' : Nat)
    (h : softOk axs 0 pre x r = some true) : softOk axs 0 pre' x' r = some true := by
  cases hl : axs.lookup r with
  | none => simp [softOk, hl]
  | some a => simp [softOk, hl] at h

/-! ## 2. `+soft-fits` along a relation of the axes -/

/-- `+soft-fits` at two places and two axes, when the gate `ok` goes over along a relation of the axes that the
halves keep. -/
theorem softFits_trans (axs : List (Nat × Nat)) {nd pr nd' pr' : Nat} (T : Nat → Nat → Prop)
    (hT : ∀ x x', T x x' → T (Hoon.pegF x 2) (Hoon.pegF x' 2) ∧ T (Hoon.pegF x 3) (Hoon.pegF x' 3))
    (hok : ∀ x x' r, T x x' → softOk axs nd pr x r = some true → softOk axs nd' pr' x' r = some true) :
    ∀ (n : Need) (x x' : Nat), T x x' → softFits axs nd pr n x = some true →
      softFits axs nd' pr' n x' = some true
  | Need.none, _, _, _, _ => rfl
  | Need.this r, x, x', ht, h => by
    rw [softFits] at h ⊢
    exact hok x x' r ht h
  | Need.lax _ _ _ _, _, _, _, h => by simp [softFits] at h
  | Need.pair a b, x, x', ht, h => by
    rw [softFits] at h ⊢
    obtain ⟨h1, h2⟩ := andB_true h
    exact andB_tt (softFits_trans axs T hT hok a _ _ (hT x x' ht).1 h1)
      (softFits_trans axs T hT hok b _ _ (hT x x' ht).2 h2)
  | Need.both r a b, x, x', ht, h => by
    rw [softFits] at h ⊢
    obtain ⟨h0, h12⟩ := andB_true h
    obtain ⟨h1, h2⟩ := andB_true h12
    exact andB_tt (hok x x' r ht h0) (andB_tt (softFits_trans axs T hT hok a _ _ (hT x x' ht).1 h1)
      (softFits_trans axs T hT hok b _ _ (hT x x' ht).2 h2))

/-- **At the node 0** the prefix and the axis do not matter. -/
theorem softFits_zero (axs : List (Nat × Nat)) {pre : Nat} (pre' : Nat) (n : Need) {x : Nat} (x' : Nat)
    (h : softFits axs 0 pre n x = some true) : softFits axs 0 pre' n x' = some true :=
  softFits_trans axs (fun _ _ => True) (fun _ _ _ => ⟨trivial, trivial⟩)
    (fun x x' r _ h => softOk_zero pre' x' h) n x x' trivial h

/-! ## 3. The looks -/

theorem softFits_split3 {axs : List (Nat × Nat)} {nd pr : Nat} {n : Need} {x : Nat}
    (h : softFits axs nd pr n x = some true) :
    (∀ r, (split3 n).1 = some r → softOk axs nd pr x r = some true) ∧
    softFits axs nd pr (split3 n).2.1 (Hoon.pegF x 2) = some true ∧
    softFits axs nd pr (split3 n).2.2 (Hoon.pegF x 3) = some true := by
  cases n with
  | none => exact ⟨fun r hr => by simp [split3] at hr, rfl, rfl⟩
  | this r0 =>
    refine ⟨fun r hr => ?_, rfl, rfl⟩
    simp only [split3, Option.some.injEq] at hr
    subst hr
    rw [softFits] at h
    exact h
  | pair a b =>
    rw [softFits] at h
    exact ⟨fun r hr => by simp [split3] at hr, andB_true h⟩
  | both r0 a b =>
    rw [softFits] at h
    obtain ⟨h0, h1⟩ := andB_true h
    refine ⟨fun r hr => ?_, andB_true h1⟩
    simp only [split3, Option.some.injEq] at hr
    subst hr
    exact h0
  | lax _ _ _ _ => simp [softFits] at h

theorem softFits_wrap {axs : List (Nat × Nat)} {nd pr : Nat} {o : Option Nat} {a b : Need} {x : Nat}
    (ho : ∀ r, o = some r → softOk axs nd pr x r = some true)
    (ha : softFits axs nd pr a (Hoon.pegF x 2) = some true)
    (hb : softFits axs nd pr b (Hoon.pegF x 3) = some true) :
    softFits axs nd pr (wrapN o (Need.pair a b)) x = some true := by
  cases o with
  | none => simp only [wrapN]; rw [softFits]; exact andB_tt ha hb
  | some r => simp only [wrapN]; rw [softFits]; exact andB_tt (ho r rfl) (andB_tt ha hb)

/-- **One look keeps what `+soft-fits` accepts**: the registers of the need stay at their axes, and a register
that the look adds is new, so the axes of the callee's need do not know it. -/
theorem lookPath_softFits (axs : List (Nat × Nat)) (nd pr : Nat) : ∀ (axe : Nat), 1 ≤ axe → ∀ (n : Need)
    (lop : List Pole) (g g' : Gen TM) (n' : Need) (lop' : List Pole) (x : Nat),
    lookPath n axe lop g = some ((n', lop'), g') → (∀ r, g.re ≤ r → axs.lookup r = none) →
    softFits axs nd pr n x = some true → softFits axs nd pr n' x = some true := by
  intro axe
  induction axe using Nat.strongRecOn with
  | ind axe ih =>
    intro hax n lop g g' n' lop' x h hnew hs
    by_cases h1 : axe ≤ 1
    · have e1 : axe = 1 := by omega
      subst e1
      rw [lookPath.eq_def] at h
      simp only [Nat.le_refl, dite_true] at h
      cases n with
      | none =>
        simp only [re, bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨⟨rfl, _⟩, _⟩ := h
        rw [softFits]
        simp [softOk, hnew g.re (Nat.le_refl _)]
      | this r => cases h; exact hs
      | pair p q => cases h; exact hs
      | both r p q => cases h; exact hs
      | lax g0 r p q => cases h; exact hs
    · have h2 : 2 ≤ axe := by omega
      have hm := mas_pos axe h2
      have hml := mas_lt axe h2
      have hnl : n.isLax = false := by
        cases n <;> first | rfl | (simp [softFits] at hs)
      rw [lookPath_step n hnl axe h1] at h
      obtain ⟨ho, ha, hb⟩ := softFits_split3 hs
      by_cases hc : cap axe = 2
      · simp only [hc, if_true] at h
        obtain ⟨⟨y, lop1⟩, g1, hy, h⟩ := bindC_some h
        have h'' : some ((wrapN (split3 n).1 (consNeed y (split3 n).2.2), lop1), g1) = some ((n', lop'), g') := h
        simp only [Option.some.injEq, Prod.mk.injEq] at h''
        obtain ⟨⟨rfl, _⟩, _⟩ := h''
        have hne := (lookPath_fits (mas axe) hm _ lop g g1 y lop1 hy).1
        have hcons : consNeed y (split3 n).2.2 = Need.pair y (split3 n).2.2 := by simp [consNeed, hne]
        rw [hcons]
        exact softFits_wrap ho (ih (mas axe) hml hm _ lop g g1 y lop1 _ hy hnew ha) hb
      · simp only [hc, if_false] at h
        obtain ⟨⟨y, lop1⟩, g1, hy, h⟩ := bindC_some h
        have h'' : some ((wrapN (split3 n).1 (consNeed (split3 n).2.1 y), lop1), g1) = some ((n', lop'), g') := h
        simp only [Option.some.injEq, Prod.mk.injEq] at h''
        obtain ⟨⟨rfl, _⟩, _⟩ := h''
        have hne := (lookPath_fits (mas axe) hm _ lop g g1 y lop1 hy).1
        have hcons : consNeed (split3 n).2.1 y = Need.pair (split3 n).2.1 y := by simp [consNeed, hne]
        rw [hcons]
        exact softFits_wrap ho ha (ih (mas axe) hml hm _ lop g g1 y lop1 _ hy hnew hb)

/-- **The fold of `+sure-require-look` keeps what `+soft-fits` accepts.** -/
theorem lookFold_softFits (axs : List (Nat × Nat)) (nd pr : Nat) : ∀ (l : List Nat) (n : Need) (lop : List Pole)
    (g g' : Gen TM) (n' : Need) (lop' : List Pole) (x : Nat), lookFold l (n, lop) g = some ((n', lop'), g') →
    (∀ r, g.re ≤ r → axs.lookup r = none) → softFits axs nd pr n x = some true →
    softFits axs nd pr n' x = some true
  | [], n, lop, g, g', n', lop', x, h, _, hs => by cases h; exact hs
  | a :: l, n, lop, g, g', n', lop', x, h, hnew, hs => by
    simp only [lookFold] at h
    obtain ⟨⟨n1, lop1⟩, g1, hst, h⟩ := bindC_some h
    have step : softFits axs nd pr n1 x = some true ∧ g.re ≤ g1.re := by
      unfold lookStep at hst
      by_cases ha1 : a = 1
      · subst ha1
        simp only [if_true, pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at hst
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hst
        exact ⟨hs, Nat.le_refl _⟩
      · by_cases ha0 : a = 0
        · simp [ha0] at hst
        · simp only [ha1, ha0, if_false] at hst
          exact ⟨lookPath_softFits axs nd pr a (by omega) n lop g g1 n1 lop1 x hst hnew hs,
            (lookPath_ops a (by omega) n lop g g1 n1 lop1 hst).2.2⟩
    exact lookFold_softFits axs nd pr l n1 lop1 g1 g' n' lop' x h (fun r hr => hnew r (by omega)) step.1

/-- **`+sure-require-look` keeps what `+soft-fits` accepts**, against axes that know no register at or above
`re-gen`. -/
theorem sureRequireLook_softFits (axs : List (Nat × Nat)) (nd pr : Nat) (su : Sure LS) (g g' : Gen TM)
    (ned' : Need) (lop' : List Pole) (h : sureRequireLook su g = some ((ned', lop'), g'))
    (hnew : ∀ r, g.re ≤ r → axs.lookup r = none) (hs : softFits axs nd pr su.ned 1 = some true) :
    softFits axs nd pr ned' 1 = some true := by
  rw [sureRequireLook_eq] at h
  exact lookFold_softFits axs nd pr _ _ _ g g' ned' lop' 1 h hnew hs

/-- **The record of a gate at a soft label, asked for whole, fits**: the need that `+sure-require-look` makes,
at the place that `+soft-rel` gives for the axis 1, when the need of the entry fits at the place of the
label. -/
theorem look_rec_fits (axs : List (Nat × Nat)) (su : Sure LS) (g g' : Gen TM) (ned' : Need) (lop' : List Pole)
    (h : sureRequireLook su g = some ((ned', lop'), g')) (p : SoftPart) {node' pre' : Nat}
    (hrel : softRel p.node p.pre 1 = some (node', pre')) (hnew : ∀ r, g.re ≤ r → axs.lookup r = none)
    (hs : softFits axs p.node p.pre su.ned 1 = some true) : softFits axs node' pre' ned' 1 = some true := by
  have h1 := sureRequireLook_softFits axs p.node p.pre su g g' ned' lop' h hnew hs
  rcases softRel_one hrel with ⟨e0, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
  · rw [e0] at h1
    exact softFits_zero axs 1 ned' 1 h1
  · exact h1

end Formalization.SkaModel.RunSpec

#print axioms Formalization.SkaModel.RunSpec.softFits_zero
#print axioms Formalization.SkaModel.RunSpec.lookPath_softFits
#print axioms Formalization.SkaModel.RunSpec.look_rec_fits
