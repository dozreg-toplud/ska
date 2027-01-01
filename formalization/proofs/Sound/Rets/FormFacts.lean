import proofs.Model.Ska.Rets
import proofs.Sound.Analysis.SockFacts

/-!
# A noun fits a form, and the law of each form arm

`FFits f v`: the noun `v` fits the form `f` of `+rets-scc`.  `%top` fits nothing (no value: a crash, a callee that
has not returned yet), `%one` every noun, `%a` an atom, `[%k n]` the noun `n`, and `[%c h t]` and `[%n h t]` a cell
whose halves fit: whether the function made the pair or found it is a matter of cost, not of truth.

Each arm that reads or builds a form is true in this reading:

* `formKnow_sound`: a noun that was fetched from at an axis fits what `+form-know` makes of its form;
* `formSlot_sound`: the part at an axis fits `+form-slot`;
* `formEdit_sound`: the product of an edit that returned fits `+form-edit`;
* `formMeet_sound`: a noun that fits one of two forms fits their meet;
* `formCap_sound`, `ffits_formRets`, `retsTrim_sound`: the cap, the shape of a form and the trim only forget pairs;
* `rfits_iff`: a noun fits the form of a shape exactly when `+eval-parts` takes it apart by the shape.
-/

namespace Formalization
namespace SkaModel

open Nock

/-- The noun fits the form. -/
def FFits : ProdForm → Noun → Prop
  | ProdForm.top, _ => False
  | ProdForm.one, _ => True
  | ProdForm.a, Noun.atom _ => True
  | ProdForm.a, Noun.cell _ _ => False
  | ProdForm.k x, y => y = x
  | ProdForm.c h t, Noun.cell p q => FFits h p ∧ FFits t q
  | ProdForm.c _ _, Noun.atom _ => False
  | ProdForm.n h t, Noun.cell p q => FFits h p ∧ FFits t q
  | ProdForm.n _ _, Noun.atom _ => False

theorem ffits_one (y : Noun) : FFits ProdForm.one y := by
  unfold FFits; trivial

theorem ffits_top {y : Noun} (h : FFits ProdForm.top y) : False := by
  unfold FFits at h; exact h

theorem ffits_k (x : Noun) : FFits (ProdForm.k x) x := by
  unfold FFits; rfl

theorem ffits_k_eq {x y : Noun} (h : FFits (ProdForm.k x) y) : y = x := by
  unfold FFits at h; exact h

theorem ffits_a_atom (n : Nat) : FFits ProdForm.a (Noun.atom n) := by
  unfold FFits; trivial

theorem ffits_a {y : Noun} (h : FFits ProdForm.a y) : ∃ n, y = Noun.atom n := by
  cases y with
  | atom n => exact ⟨n, rfl⟩
  | cell p q => unfold FFits at h; exact h.elim

theorem ffits_c {h t : ProdForm} {y : Noun} :
    FFits (ProdForm.c h t) y ↔ ∃ p q, y = Noun.cell p q ∧ FFits h p ∧ FFits t q := by
  cases y with
  | atom n => constructor
              · intro hf; unfold FFits at hf; exact hf.elim
              · rintro ⟨p, q, e, _⟩; cases e
  | cell p q => constructor
                · intro hf; unfold FFits at hf; exact ⟨p, q, rfl, hf⟩
                · rintro ⟨p', q', e, hf⟩; cases e; unfold FFits; exact hf

theorem ffits_n {h t : ProdForm} {y : Noun} :
    FFits (ProdForm.n h t) y ↔ ∃ p q, y = Noun.cell p q ∧ FFits h p ∧ FFits t q := by
  cases y with
  | atom n => constructor
              · intro hf; unfold FFits at hf; exact hf.elim
              · rintro ⟨p, q, e, _⟩; cases e
  | cell p q => constructor
                · intro hf; unfold FFits at hf; exact ⟨p, q, rfl, hf⟩
                · rintro ⟨p', q', e, hf⟩; cases e; unfold FFits; exact hf

theorem ffits_formPair {made : Bool} {h t : ProdForm} {y : Noun} :
    FFits (formPair made h t) y ↔ ∃ p q, y = Noun.cell p q ∧ FFits h p ∧ FFits t q := by
  unfold formPair
  cases made
  · simp only [Bool.false_eq_true, ite_false]; exact ffits_n
  · simp only [ite_true]; exact ffits_c

theorem ffits_pair_cell {made : Bool} {h t : ProdForm} {p q : Noun} (hp : FFits h p) (hq : FFits t q) :
    FFits (formPair made h t) (Noun.cell p q) :=
  ffits_formPair.mpr ⟨p, q, rfl, hp, hq⟩

/-- A noun that fits a form with halves is a cell whose halves fit them. -/
theorem ffits_half {f : ProdForm} {h : ProdForm × ProdForm} {y : Noun} (hh : formHalf f = some h)
    (hf : FFits f y) : ∃ p q, y = Noun.cell p q ∧ FFits h.1 p ∧ FFits h.2 q := by
  cases f with
  | top => cases hh
  | one => cases hh
  | a => cases hh
  | k x =>
    cases x with
    | atom n => cases hh
    | cell x1 x2 =>
      cases hh
      exact ⟨x1, x2, ffits_k_eq hf, ffits_k x1, ffits_k x2⟩
  | c h' t' => cases hh; exact ffits_c.mp hf
  | n h' t' => cases hh; exact ffits_n.mp hf

/-- A noun that fits a form with no halves, other than `%one`, is an atom. -/
theorem ffits_half_none {f : ProdForm} {y : Noun} (hh : formHalf f = none) (h1 : f ≠ ProdForm.one)
    (hf : FFits f y) : ∃ n, y = Noun.atom n := by
  cases f with
  | top => exact (ffits_top hf).elim
  | one => exact absurd rfl h1
  | a => exact ffits_a hf
  | k x =>
    cases x with
    | atom n => exact ⟨n, ffits_k_eq hf⟩
    | cell x1 x2 => cases hh
  | c h' t' => cases hh
  | n h' t' => cases hh

theorem ffits_atom {f : ProdForm} {y : Noun} (ha : formAtom f = true) (hf : FFits f y) :
    ∃ n, y = Noun.atom n := by
  cases f with
  | a => exact ffits_a hf
  | k x =>
    cases x with
    | atom n => exact ⟨n, ffits_k_eq hf⟩
    | cell x1 x2 => simp [formAtom] at ha
  | _ => simp [formAtom] at ha

/-! ## The meet -/

/-- **`+form-meet`**: a noun that fits one of the two forms fits the meet. -/
theorem formMeet_sound : ∀ (d : Nat) (fa fb : ProdForm) (y : Noun), (FFits fa y ∨ FFits fb y) →
    FFits (formMeet fa fb d) y := by
  intro d
  induction d with
  | zero =>
    intro fa fb y h
    unfold formMeet
    by_cases h1 : fa = ProdForm.top
    · subst h1; rw [ite_eq_left rfl]; exact h.resolve_left ffits_top
    rw [ite_eq_right h1]
    by_cases h2 : fb = ProdForm.top
    · subst h2; rw [ite_eq_left rfl]; exact h.resolve_right ffits_top
    rw [ite_eq_right h2]
    by_cases h3 : fa = fb
    · subst h3; rw [ite_eq_left rfl]; exact h.elim id id
    rw [ite_eq_right h3]
    by_cases h4 : (formAtom fa && formAtom fb) = true
    · rw [ite_eq_left h4]
      simp only [Bool.and_eq_true] at h4
      rcases h with h | h
      · obtain ⟨n, rfl⟩ := ffits_atom h4.1 h; exact ffits_a_atom n
      · obtain ⟨n, rfl⟩ := ffits_atom h4.2 h; exact ffits_a_atom n
    rw [ite_eq_right h4]
    by_cases h5 : (formAtom fa || formAtom fb) = true
    · rw [ite_eq_left h5]; exact ffits_one y
    rw [ite_eq_right h5]
    by_cases h6 : fa = ProdForm.one ∨ fb = ProdForm.one
    · rw [ite_eq_left h6]; exact ffits_one y
    rw [ite_eq_right h6]
    exact ffits_one y
  | succ d ih =>
    intro fa fb y h
    unfold formMeet
    by_cases h1 : fa = ProdForm.top
    · subst h1; rw [ite_eq_left rfl]; exact h.resolve_left ffits_top
    rw [ite_eq_right h1]
    by_cases h2 : fb = ProdForm.top
    · subst h2; rw [ite_eq_left rfl]; exact h.resolve_right ffits_top
    rw [ite_eq_right h2]
    by_cases h3 : fa = fb
    · subst h3; rw [ite_eq_left rfl]; exact h.elim id id
    rw [ite_eq_right h3]
    by_cases h4 : (formAtom fa && formAtom fb) = true
    · rw [ite_eq_left h4]
      simp only [Bool.and_eq_true] at h4
      rcases h with h | h
      · obtain ⟨n, rfl⟩ := ffits_atom h4.1 h; exact ffits_a_atom n
      · obtain ⟨n, rfl⟩ := ffits_atom h4.2 h; exact ffits_a_atom n
    rw [ite_eq_right h4]
    by_cases h5 : (formAtom fa || formAtom fb) = true
    · rw [ite_eq_left h5]; exact ffits_one y
    rw [ite_eq_right h5]
    by_cases h6 : fa = ProdForm.one ∨ fb = ProdForm.one
    · rw [ite_eq_left h6]; exact ffits_one y
    rw [ite_eq_right h6]
    cases ha : formHalf fa with
    | none => exact ffits_one y
    | some pa =>
      cases hb : formHalf fb with
      | none => exact ffits_one y
      | some pb =>
        show FFits (formPair _ (formMeet pa.1 pb.1 d) (formMeet pa.2 pb.2 d)) y
        rcases h with h | h
        · obtain ⟨p, q, rfl, hp, hq⟩ := ffits_half ha h
          exact ffits_pair_cell (ih _ _ _ (Or.inl hp)) (ih _ _ _ (Or.inl hq))
        · obtain ⟨p, q, rfl, hp, hq⟩ := ffits_half hb h
          exact ffits_pair_cell (ih _ _ _ (Or.inr hp)) (ih _ _ _ (Or.inr hq))

/-! ## The walks along an axis -/

theorem slot?_atom_none {axe n : Nat} (h1 : axe ≠ 1) : slot? axe (Noun.atom n) = none := by
  by_cases h0 : axe = 0
  · subst h0; rfl
  · rw [slot?_cap (by omega)]

theorem edit?_atom_none {axe n : Nat} (v : Noun) (h1 : axe ≠ 1) : edit? axe v (Noun.atom n) = none := by
  by_cases h0 : axe = 0
  · subst h0; rfl
  · rw [edit?_cap (by omega)]

/-- **`+form-know`**: a noun that fits the form and has a part at the axis (a cell, where `cel` is set) fits the
form that the fetch makes of it. -/
theorem formKnow_sound : ∀ (axe : Nat) (f : ProdForm) (cel : Bool) (s v : Noun) (x : ProdForm),
    formKnow axe f cel = some x → FFits f s → slot? axe s = some v →
    (cel = true → ∃ p q, v = Noun.cell p q) → FFits x s := by
  intro axe
  induction axe using Nat.strongRecOn with
  | _ axe ih =>
  intro f cel s v x hk hf hs hc
  -- the three forms that are walked into: `%one`, `%c`, `%n`
  have walk : ∀ (made : Bool) (fh ft : ProdForm),
      (∀ p q, s = Noun.cell p q → FFits fh p ∧ FFits ft q) →
      (axe = 1 → FFits x s) →
      (axe ≠ 1 → (if h0 : axe = 0 then Option.none else
        if cap axe = 2 then (formKnow (mas axe) fh cel).map fun x => formPair made x ft
        else (formKnow (mas axe) ft cel).map fun x => formPair made fh x) = some x) → FFits x s := by
    intro made fh ft hparts hone hstep
    by_cases h1 : axe = 1
    · exact hone h1
    have hk' := hstep h1
    by_cases h0 : axe = 0
    · rw [dite_eq_left h0] at hk'; cases hk'
    rw [dite_eq_right h0] at hk'
    have h2 : 2 ≤ axe := by omega
    have hlt := mas_lt axe h2
    rw [slot?_cap h2] at hs
    cases s with
    | atom n => cases hs
    | cell sh st =>
      obtain ⟨hfh, hft⟩ := hparts sh st rfl
      simp only at hs
      by_cases hcap : cap axe = 2
      · rw [ite_eq_left hcap] at hk' hs
        obtain ⟨x', hx', rfl⟩ := Option.map_eq_some_iff.mp hk'
        exact ffits_pair_cell (ih _ hlt _ _ _ _ _ hx' hfh hs hc) hft
      · rw [ite_eq_right hcap] at hk' hs
        obtain ⟨x', hx', rfl⟩ := Option.map_eq_some_iff.mp hk'
        exact ffits_pair_cell hfh (ih _ hlt _ _ _ _ _ hx' hft hs hc)
  rw [formKnow.eq_def] at hk
  cases f with
  | top => exact (ffits_top hf).elim
  | a =>
    simp only at hk
    obtain ⟨n, rfl⟩ := ffits_a hf
    by_cases h1 : axe = 1
    · subst h1
      rw [slot?_one] at hs
      cases hs
      cases cel with
      | true => obtain ⟨p, q, e⟩ := hc rfl; cases e
      | false => simp at hk; subst hk; exact ffits_a_atom n
    · rw [slot?_atom_none h1] at hs; cases hs
  | k y => simp only at hk; cases hk; exact hf
  | one =>
    simp only at hk
    refine walk false ProdForm.one ProdForm.one (fun p q _ => ⟨ffits_one p, ffits_one q⟩) ?_ ?_
    · intro h1
      subst h1
      rw [dite_eq_left rfl] at hk
      rw [slot?_one] at hs
      cases hs
      cases cel with
      | true =>
        obtain ⟨p, q, rfl⟩ := hc rfl
        simp at hk; subst hk
        exact ffits_n.mpr ⟨p, q, rfl, ffits_one p, ffits_one q⟩
      | false => simp at hk; subst hk; exact hf
    · intro h1
      rw [dite_eq_right h1] at hk
      exact hk
  | c fh ft =>
    simp only at hk
    refine walk true fh ft (fun p q e => ?_) ?_ ?_
    · subst e; obtain ⟨p', q', e, h⟩ := ffits_c.mp hf; cases e; exact h
    · intro h1
      subst h1
      rw [dite_eq_left rfl] at hk
      cases cel <;> simp at hk <;> subst hk <;> exact hf
    · intro h1
      rw [dite_eq_right h1] at hk
      exact hk
  | n fh ft =>
    simp only at hk
    refine walk false fh ft (fun p q e => ?_) ?_ ?_
    · subst e; obtain ⟨p', q', e, h⟩ := ffits_n.mp hf; cases e; exact h
    · intro h1
      subst h1
      rw [dite_eq_left rfl] at hk
      cases cel <;> simp at hk <;> subst hk <;> exact hf
    · intro h1
      rw [dite_eq_right h1] at hk
      exact hk

/-- A fetch of the whole subject, no cell asked, leaves the form as it was. -/
theorem formKnow_one_false (f : ProdForm) : formKnow 1 f false = some f := by
  rw [formKnow.eq_def]
  cases f <;> simp

/-- `+form-know` returns at an axis other than `0`. -/
theorem formKnow_isSome : ∀ (axe : Nat) (f : ProdForm) (cel : Bool), axe ≠ 0 →
    (formKnow axe f cel).isSome = true := by
  intro axe
  induction axe using Nat.strongRecOn with
  | _ axe ih =>
  intro f cel h0
  rw [formKnow.eq_def]
  by_cases h1 : axe = 1
  · subst h1; cases f <;> simp
  · have h2 : 2 ≤ axe := by omega
    have hlt := mas_lt axe h2
    have hpos : mas axe ≠ 0 := by have := mas_pos axe h2; omega
    cases f <;> simp only [Option.isSome_some, dite_eq_right h1, dite_eq_right h0] <;>
      split <;> simp only [Option.isSome_map] <;> exact ih _ hlt _ _ hpos

/-- **`+form-slot`**: the part of a noun at an axis fits the form of that part. -/
theorem formSlot_sound : ∀ (axe : Nat) (f : ProdForm) (s v : Noun) (x : ProdForm),
    formSlot axe f = some x → FFits f s → slot? axe s = some v → FFits x v := by
  intro axe
  induction axe using Nat.strongRecOn with
  | _ axe ih =>
  intro f s v x hk hf hs
  rw [formSlot.eq_def] at hk
  by_cases h1 : axe = 1
  · subst h1
    rw [dite_eq_left rfl] at hk
    rw [slot?_one] at hs
    cases hk; cases hs
    exact hf
  rw [dite_eq_right h1] at hk
  -- a form with halves
  have walk : ∀ (h : ProdForm × ProdForm), formHalf f = some h →
      (if h0 : axe = 0 then Option.none else
        if cap axe = 2 then formSlot (mas axe) h.1 else formSlot (mas axe) h.2) = some x → FFits x v := by
    intro h hh hk'
    by_cases h0 : axe = 0
    · rw [dite_eq_left h0] at hk'; cases hk'
    rw [dite_eq_right h0] at hk'
    have h2 : 2 ≤ axe := by omega
    have hlt := mas_lt axe h2
    obtain ⟨p, q, rfl, hp, hq⟩ := ffits_half hh hf
    rw [slot?_cap h2] at hs
    simp only at hs
    by_cases hcap : cap axe = 2
    · rw [ite_eq_left hcap] at hk' hs
      exact ih _ hlt _ _ _ _ hk' hp hs
    · rw [ite_eq_right hcap] at hk' hs
      exact ih _ hlt _ _ _ _ hk' hq hs
  cases f with
  | top => exact (ffits_top hf).elim
  | one => simp only at hk; cases hk; exact ffits_one v
  | a =>
    obtain ⟨n, rfl⟩ := ffits_a hf
    rw [slot?_atom_none h1] at hs; cases hs
  | k y =>
    cases y with
    | atom n =>
      obtain rfl := ffits_k_eq hf
      rw [slot?_atom_none h1] at hs; cases hs
    | cell y1 y2 =>
      simp only [formHalf] at hk
      exact walk _ rfl hk
  | c fh ft =>
    simp only [formHalf] at hk
    exact walk _ rfl hk
  | n fh ft =>
    simp only [formHalf] at hk
    exact walk _ rfl hk

/-- `+form-slot` returns at an axis other than `0`. -/
theorem formSlot_isSome : ∀ (axe : Nat) (f : ProdForm), axe ≠ 0 → (formSlot axe f).isSome = true := by
  intro axe
  induction axe using Nat.strongRecOn with
  | _ axe ih =>
  intro f h0
  rw [formSlot.eq_def]
  by_cases h1 : axe = 1
  · rw [dite_eq_left h1]; rfl
  · rw [dite_eq_right h1]
    have h2 : 2 ≤ axe := by omega
    have hlt := mas_lt axe h2
    have hpos : mas axe ≠ 0 := by have := mas_pos axe h2; omega
    split
    · rfl
    · rfl
    · rfl
    · split
      · rfl
      · rw [dite_eq_right h0]
        split <;> exact ih _ hlt _ hpos

/-- **`+form-edit`**: the product of an edit that returned fits the form of the edit. -/
theorem formEdit_sound : ∀ (axe : Nat) (don rec : ProdForm) (dv s r : Noun) (x : ProdForm),
    formEdit axe don rec = some x → FFits don dv → FFits rec s → edit? axe dv s = some r → FFits x r := by
  intro axe
  induction axe using Nat.strongRecOn with
  | _ axe ih =>
  intro don rec dv s r x hk hd hf he
  rw [formEdit.eq_def] at hk
  by_cases h1 : axe = 1
  · subst h1
    rw [dite_eq_left rfl] at hk
    rw [edit?_one] at he
    cases hk; cases he
    exact hd
  rw [dite_eq_right h1] at hk
  -- a noun with halves `h`
  have walk : ∀ (h : ProdForm × ProdForm), (∀ p q, s = Noun.cell p q → FFits h.1 p ∧ FFits h.2 q) →
      (if h0 : axe = 0 then Option.none else
        if cap axe = 2 then (formEdit (mas axe) don h.1).map fun x => ProdForm.c x h.2
        else (formEdit (mas axe) don h.2).map fun x => ProdForm.c h.1 x) = some x → FFits x r := by
    intro h hparts hk'
    by_cases h0 : axe = 0
    · rw [dite_eq_left h0] at hk'; cases hk'
    rw [dite_eq_right h0] at hk'
    have h2 : 2 ≤ axe := by omega
    have hlt := mas_lt axe h2
    rw [edit?_cap h2] at he
    cases s with
    | atom n => cases he
    | cell sh st =>
      obtain ⟨hfh, hft⟩ := hparts sh st rfl
      simp only at he
      by_cases hcap : cap axe = 2
      · rw [ite_eq_left hcap] at hk' he
        obtain ⟨x', hx', rfl⟩ := Option.map_eq_some_iff.mp hk'
        obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.mp he
        exact ffits_c.mpr ⟨r', st, rfl, ih _ hlt _ _ _ _ _ _ hx' hd hfh hr', hft⟩
      · rw [ite_eq_right hcap] at hk' he
        obtain ⟨x', hx', rfl⟩ := Option.map_eq_some_iff.mp hk'
        obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.mp he
        exact ffits_c.mpr ⟨sh, r', rfl, hfh, ih _ hlt _ _ _ _ _ _ hx' hd hft hr'⟩
  cases rec with
  | top => exact (ffits_top hf).elim
  | a =>
    obtain ⟨n, rfl⟩ := ffits_a hf
    rw [edit?_atom_none dv h1] at he; cases he
  | one =>
    simp only [ite_true] at hk
    exact walk (ProdForm.one, ProdForm.one) (fun p q _ => ⟨ffits_one p, ffits_one q⟩) hk
  | k y =>
    cases y with
    | atom n =>
      obtain rfl := ffits_k_eq hf
      rw [edit?_atom_none dv h1] at he; cases he
    | cell y1 y2 =>
      simp only [formHalf, reduceCtorEq, ite_false] at hk
      obtain rfl := ffits_k_eq hf
      exact walk (ProdForm.k y1, ProdForm.k y2) (fun p q e => by cases e; exact ⟨ffits_k _, ffits_k _⟩) hk
  | c fh ft =>
    simp only [formHalf, reduceCtorEq, ite_false] at hk
    exact walk (fh, ft) (fun p q e => by subst e; obtain ⟨p', q', e, h⟩ := ffits_c.mp hf; cases e; exact h) hk
  | n fh ft =>
    simp only [formHalf, reduceCtorEq, ite_false] at hk
    exact walk (fh, ft) (fun p q e => by subst e; obtain ⟨p', q', e, h⟩ := ffits_n.mp hf; cases e; exact h) hk

/-- `+form-edit` returns at an axis other than `0`. -/
theorem formEdit_isSome : ∀ (axe : Nat) (don rec : ProdForm), axe ≠ 0 →
    (formEdit axe don rec).isSome = true := by
  intro axe
  induction axe using Nat.strongRecOn with
  | _ axe ih =>
  intro don rec h0
  rw [formEdit.eq_def]
  by_cases h1 : axe = 1
  · rw [dite_eq_left h1]; rfl
  · rw [dite_eq_right h1]
    have h2 : 2 ≤ axe := by omega
    have hlt := mas_lt axe h2
    have hpos : mas axe ≠ 0 := by have := mas_pos axe h2; omega
    split
    · rfl
    · rfl
    · split
      · rfl
      · rw [dite_eq_right h0]
        split <;> simp only [Option.isSome_map] <;> exact ih _ hlt _ _ hpos

/-! ## The cap, the shape of a form, the trim -/

/-- **`+form-cap`** only forgets. -/
theorem formCap_sound : ∀ (f : ProdForm) (d : Nat) (y : Noun), FFits f y → FFits (formCap f d) y := by
  intro f
  induction f with
  | top => intro d y h; exact (ffits_top h).elim
  | one => intro d y _; cases d <;> exact ffits_one y
  | a => intro d y h; cases d <;> exact h
  | k x => intro d y h; cases d <;> exact h
  | c fh ft ih1 ih2 =>
    intro d y h
    cases d with
    | zero => exact ffits_one y
    | succ d =>
      obtain ⟨p, q, rfl, hp, hq⟩ := ffits_c.mp h
      exact ffits_c.mpr ⟨p, q, rfl, ih1 d p hp, ih2 d q hq⟩
  | n fh ft ih1 ih2 =>
    intro d y h
    cases d with
    | zero => exact ffits_one y
    | succ d =>
      obtain ⟨p, q, rfl, hp, hq⟩ := ffits_n.mp h
      exact ffits_n.mpr ⟨p, q, rfl, ih1 d p hp, ih2 d q hq⟩

/-- A noun that fits a form fits the form of its shape (`+form-rets` keeps the made pairs only). -/
theorem ffits_formRets : ∀ (f : ProdForm) (y : Noun), FFits f y → FFits (retsForm (formRets f)) y := by
  intro f
  induction f with
  | c fh ft ih1 ih2 =>
    intro y h
    obtain ⟨p, q, rfl, hp, hq⟩ := ffits_c.mp h
    exact ffits_c.mpr ⟨p, q, rfl, ih1 p hp, ih2 q hq⟩
  | _ => intro y _; exact ffits_one y

/-- **`+rets-trim`** only forgets. -/
theorem retsTrim_sound : ∀ (r : Rets) (n : Nat) (y : Noun), FFits (retsForm r) y →
    FFits (retsForm (retsTrim r n)) y := by
  intro r
  induction r with
  | one => intro n y _; exact ffits_one y
  | pair p q ih1 ih2 =>
    intro n y h
    unfold retsTrim
    by_cases hn : n < 2
    · rw [ite_eq_left hn]; exact ffits_one y
    · rw [ite_eq_right hn]
      obtain ⟨a, b, rfl, ha, hb⟩ := ffits_c.mp h
      exact ffits_c.mpr ⟨a, b, rfl, ih1 _ a ha, ih2 _ b hb⟩

/-- The trim has `n` registers at most (one, where `n` is `0`): the Hoon's `(sub n (rets-size h))` does not
underflow. -/
theorem retsTrim_size_le : ∀ (r : Rets) (n : Nat), (retsTrim r n).size ≤ max 1 n := by
  intro r
  induction r with
  | one => intro n; simp [retsTrim, Rets.size]; omega
  | pair p q ih1 ih2 =>
    intro n
    unfold retsTrim
    by_cases hn : n < 2
    · rw [ite_eq_left hn]; simp [Rets.size]; omega
    · rw [ite_eq_right hn]
      have h1 := ih1 (n - 1)
      have h2 := ih2 (n - (retsTrim p (n - 1)).size)
      simp only [Rets.size]
      omega

/-- **A noun fits the form of a shape exactly when `+eval-parts` takes it apart by the shape.** -/
theorem rfits_iff : ∀ (r : Rets) (y : Noun), (r.parts y).isSome = true ↔ FFits (retsForm r) y := by
  intro r
  induction r with
  | one => intro y; simp [Rets.parts, retsForm, ffits_one]
  | pair p q ih1 ih2 =>
    intro y
    cases y with
    | atom n =>
      simp only [Rets.parts, retsForm]
      constructor
      · intro h; cases h
      · intro h; obtain ⟨_, _, e, _⟩ := ffits_c.mp h; cases e
    | cell a b =>
      simp only [Rets.parts, retsForm]
      rw [ffits_c]
      constructor
      · intro h
        cases ha : p.parts a with
        | none => rw [ha] at h; cases h
        | some la =>
          cases hb : q.parts b with
          | none => rw [ha, hb] at h; cases h
          | some lb => exact ⟨a, b, rfl, (ih1 a).mp (by rw [ha]; rfl), (ih2 b).mp (by rw [hb]; rfl)⟩
      · rintro ⟨a', b', e, ha, hb⟩
        cases e
        have h1 := (ih1 _).mpr ha
        have h2 := (ih2 _).mpr hb
        obtain ⟨la, hla⟩ := Option.isSome_iff_exists.mp h1
        obtain ⟨lb, hlb⟩ := Option.isSome_iff_exists.mp h2
        rw [hla, hlb]; rfl

end SkaModel
end Formalization
