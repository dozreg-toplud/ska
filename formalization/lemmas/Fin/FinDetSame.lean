import lemmas.Fin.FinShapeLaw
import lemmas.Total.ShapeRun
import lemmas.Total.ColLook

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# Two nouns that agree at a need (track FIN, run sixteen, task 1: (NEED-DET))

`NeedDet` (`FinProg.lean`) says: the reference interpreter, run on two subjects of a bell that are the same at
the need of its straight, gives the same outcome at the same fuel.  The route (accepted by the coordinator): a
simulation of the two runs on `+run-shape`.  This file is the algebra under it; no nomm and no semantics here.

* `agO ned x y`: the two nouns AGREE at the shape `ned`: nothing is asked at `%none`; they are equal at `%this`
  and at `%both`; at a cell and at a `%lax` they are equal, or both are cells and their halves agree.  It is the
  `Prop` reading of `sameOn` (`Run/Run.lean`), and `sameOn ned x y = true → agO ned x y` (`agO_of_sameOn`); it
  differs from `sameOn` at `%lax` alone, where it asks less.
* `agA a x y`: the two nouns agree at the LOOK `a`: down the path of the axis `a` both are cells, step by step,
  or both are atoms at the same step (and nothing is asked below).  So `[0 a]` returns on both or crashes on
  both (`agA_slot`).
* `AgrS s x y`, `AgrL l x y`: the two nouns agree at a sure need (its shape and every look of it), at a `laze`
  (its sure need and the sure need of every entry).

Then, arm by arm of `+run-shape`, in the direction the simulation reads them:
* `agO_uni`: agreeing at `+uni-need-ord` of two NORMAL shapes is agreeing at both (false without the normal
  form: `[none none]` united with itself);
* `lazeSplit_agr`: nouns whose heads agree at the head half and whose tails agree at the tail half agree at the
  whole (`+laze-split`);
* `lazeFrom_agr`: nouns that agree at `+laze-from` at `axe` both lack the axis, or both have it and the parts
  agree at the need;
* `lazeInto_agr`: donors that agree at the donor's half and recipients that agree at the recipient's half give
  edited nouns that agree at the whole (`+laze-into`); `lazeInto_axis`: the recipients both have the axis or
  both lack it;
* `lookOrd_agr`, `laxOrd_agr`, `lazeLerf_agr`: `+look-ord`, `+lax-ord`, `+laze-lerf`;
* `lazeCopy_agr`: agreeing at `+laze-copy` of two `laze`s is agreeing at both, where the entries of the second
  that are not soft have ONE entry for an identifier (`KeyFn`);
* `lazeSect_agr`, `lazePast_agr`, `lazePastIf_agr`, `lazeBound_agr`: the arms that move sure needs into entries
  keep every piece.

Every statement here was executed first on the recorded compiles, as the invariant of the row E16
(`scratch-2026-12-10/track-rn1/fin/r16/E16Tail.lean.txt`: `sameOB`, `lookB`, `agrL`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.RunSpec
namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Total

variable {S : Type} [HoonSet S]

/-! ## 1. Agreeing at a shape -/

/-- Two nouns agree at a shape. -/
def agO : NeedOrd → Noun → Noun → Prop
  | NeedOrd.none, _, _ => True
  | NeedOrd.this, x, y => x = y
  | NeedOrd.both _ _, x, y => x = y
  | NeedOrd.pair p q, x, y =>
    x = y ∨ ∃ a b c d, x = Noun.cell a b ∧ y = Noun.cell c d ∧ agO p a c ∧ agO q b d
  | NeedOrd.lax p q, x, y =>
    x = y ∨ ∃ a b c d, x = Noun.cell a b ∧ y = Noun.cell c d ∧ agO p a c ∧ agO q b d

theorem agO_refl : ∀ (n : NeedOrd) (x : Noun), agO n x x
  | NeedOrd.none, _ => trivial
  | NeedOrd.this, _ => rfl
  | NeedOrd.both _ _, _ => rfl
  | NeedOrd.pair _ _, _ => Or.inl rfl
  | NeedOrd.lax _ _, _ => Or.inl rfl

theorem agO_eq {n : NeedOrd} {x y : Noun} (h : x = y) : agO n x y := h ▸ agO_refl n x

theorem agO_pair {p q : NeedOrd} {a b c d : Noun} (h1 : agO p a c) (h2 : agO q b d) :
    agO (NeedOrd.pair p q) (Noun.cell a b) (Noun.cell c d) := Or.inr ⟨a, b, c, d, rfl, rfl, h1, h2⟩

theorem agO_lax {p q : NeedOrd} {a b c d : Noun} (h1 : agO p a c) (h2 : agO q b d) :
    agO (NeedOrd.lax p q) (Noun.cell a b) (Noun.cell c d) := Or.inr ⟨a, b, c, d, rfl, rfl, h1, h2⟩

/-- `sameOn` is agreeing. -/
theorem agO_of_sameOn : ∀ (n : NeedOrd) (x y : Noun), sameOn n x y = true → agO n x y := by
  intro n
  induction n with
  | none => intro _ _ _; trivial
  | this => intro x y h; exact (by simpa [sameOn] using h : x = y)
  | both _ _ _ _ => intro x y h; exact (by simpa [sameOn] using h : x = y)
  | lax _ _ _ _ => intro x y h; exact Or.inl (by simpa [sameOn] using h)
  | pair p q ihp ihq =>
    intro x y h
    cases x with
    | atom a => exact Or.inl (by simpa [sameOn] using h)
    | cell a b =>
      cases y with
      | atom c => exact Or.inl (by simpa [sameOn] using h)
      | cell c d =>
        simp only [sameOn, Bool.and_eq_true] at h
        exact agO_pair (ihp a c h.1) (ihq b d h.2)

/-- Agreeing at `+cons-need` of two shapes, on cells. -/
theorem agO_cons {a b : NeedOrd} {x1 x2 y1 y2 : Noun} (h1 : agO a x1 y1) (h2 : agO b x2 y2) :
    agO (consOrd a b) (Noun.cell x1 x2) (Noun.cell y1 y2) := by
  unfold consOrd
  split
  · trivial
  · exact agO_pair h1 h2

theorem agO_cons_inv {a b : NeedOrd} {x1 x2 y1 y2 : Noun}
    (h : agO (consOrd a b) (Noun.cell x1 x2) (Noun.cell y1 y2)) : agO a x1 y1 ∧ agO b x2 y2 := by
  unfold consOrd at h
  split at h
  · rename_i hn
    rw [hn.1, hn.2]; exact ⟨trivial, trivial⟩
  · rcases h with h | ⟨a', b', c', d', e1, e2, k1, k2⟩
    · cases h; exact ⟨agO_refl _ _, agO_refl _ _⟩
    · cases e1; cases e2; exact ⟨k1, k2⟩

/-- Agreeing at a `+cons-need` that is not `%none`, on any two nouns. -/
theorem agO_consN {a b : NeedOrd} {x y : Noun} (hn : ¬(a = NeedOrd.none ∧ b = NeedOrd.none))
    (h : agO (consOrd a b) x y) :
    x = y ∨ ∃ x1 x2 y1 y2, x = Noun.cell x1 x2 ∧ y = Noun.cell y1 y2 ∧ agO a x1 y1 ∧ agO b x2 y2 := by
  unfold consOrd at h
  rw [if_neg hn] at h
  exact h

theorem agO_uniBoth {a b : NeedOrd} {x y : Noun} (h : agO (uniBoth a b) x y) : x = y := by
  unfold uniBoth at h
  split at h <;> exact h

theorem agO_must {n : NeedOrd} {x y : Noun} (h : agO (lazeMust n) x y) : x = y := by
  cases n <;> exact h

theorem agO_whole {n : NeedOrd} {x y : Noun} (hw : IsWhole n) (h : agO n x y) : x = y := by
  rcases hw with rfl | ⟨a, b, rfl⟩ <;> exact h

/-! ## 2. `+uni-need-ord` -/

theorem agO_uni_aux : ∀ (n : Nat) (a b : NeedOrd), a.size + b.size ≤ n → NormO a → NormO b → ∀ x y,
    agO (uniOrd a b) x y → agO a x y ∧ agO b x y := by
  intro n
  induction n with
  | zero => intro a b h; cases a <;> simp [NeedOrd.size] at h
  | succ n ih =>
    intro a b hs na nb x y h
    by_cases hxy : x = y
    · exact ⟨agO_eq hxy, agO_eq hxy⟩
    rw [uniOrd.eq_def] at h
    split at h
    · rename_i hab
      exact ⟨h, hab ▸ h⟩
    · cases a with
      | none => exact ⟨trivial, h⟩
      | this =>
        cases b with
        | none => exact ⟨h, trivial⟩
        | this => exact absurd h hxy
        | lax _ _ => exact absurd h hxy
        | both _ _ => exact absurd h hxy
        | pair p q => exact absurd h hxy
      | both h1 t1 =>
        cases b with
        | none => exact ⟨h, trivial⟩
        | this => exact absurd h hxy
        | lax _ _ => exact absurd h hxy
        | pair p q => exact absurd (agO_uniBoth h) hxy
        | both h' t' => exact absurd (agO_uniBoth h) hxy
      | pair p q =>
        cases b with
        | none => exact ⟨h, trivial⟩
        | this => exact absurd h hxy
        | both h' t' => exact absurd (agO_uniBoth h) hxy
        | lax h' t' =>
          simp only [NeedOrd.size] at hs
          have hne : ¬(uniOrd h' p = NeedOrd.none ∧ uniOrd t' q = NeedOrd.none) := by
            rintro ⟨e1, e2⟩
            have k1 := (leO_uni h' p nb.1 na.2.1).1.2.1
            have k2 := (leO_uni t' q nb.2 na.2.2).1.2.1
            rw [e1] at k1; rw [e2] at k2
            exact na.1 ⟨leO_of_none k1, leO_of_none k2⟩
          rcases agO_consN hne h with e | ⟨x1, x2, y1, y2, rfl, rfl, k1, k2⟩
          · exact absurd e hxy
          · obtain ⟨u1, u2⟩ := ih _ _ (by omega) nb.1 na.2.1 x1 y1 k1
            obtain ⟨v1, v2⟩ := ih _ _ (by omega) nb.2 na.2.2 x2 y2 k2
            exact ⟨agO_pair u2 v2, agO_lax u1 v1⟩
        | pair p' q' =>
          simp only [NeedOrd.size] at hs
          have hne : ¬(uniOrd p p' = NeedOrd.none ∧ uniOrd q q' = NeedOrd.none) := by
            rintro ⟨e1, e2⟩
            have k1 := (leO_uni p p' na.2.1 nb.2.1).1.1
            have k2 := (leO_uni q q' na.2.2 nb.2.2).1.1
            rw [e1] at k1; rw [e2] at k2
            exact na.1 ⟨leO_of_none k1, leO_of_none k2⟩
          rcases agO_consN hne h with e | ⟨x1, x2, y1, y2, rfl, rfl, k1, k2⟩
          · exact absurd e hxy
          · obtain ⟨u1, u2⟩ := ih _ _ (by omega) na.2.1 nb.2.1 x1 y1 k1
            obtain ⟨v1, v2⟩ := ih _ _ (by omega) na.2.2 nb.2.2 x2 y2 k2
            exact ⟨agO_pair u1 v1, agO_pair u2 v2⟩
      | lax h1 t1 =>
        cases b with
        | none => exact ⟨h, trivial⟩
        | this => exact absurd h hxy
        | both _ _ => exact absurd h hxy
        | pair p q =>
          simp only [NeedOrd.size] at hs
          have hne : ¬(uniOrd h1 p = NeedOrd.none ∧ uniOrd t1 q = NeedOrd.none) := by
            rintro ⟨e1, e2⟩
            have k1 := (leO_uni h1 p na.1 nb.2.1).1.2.1
            have k2 := (leO_uni t1 q na.2 nb.2.2).1.2.1
            rw [e1] at k1; rw [e2] at k2
            exact nb.1 ⟨leO_of_none k1, leO_of_none k2⟩
          rcases agO_consN hne h with e | ⟨x1, x2, y1, y2, rfl, rfl, k1, k2⟩
          · exact absurd e hxy
          · obtain ⟨u1, u2⟩ := ih _ _ (by omega) na.1 nb.2.1 x1 y1 k1
            obtain ⟨v1, v2⟩ := ih _ _ (by omega) na.2 nb.2.2 x2 y2 k2
            exact ⟨agO_lax u1 v1, agO_pair u2 v2⟩
        | lax h' t' =>
          simp only [NeedOrd.size] at hs
          rcases h with e | ⟨x1, x2, y1, y2, rfl, rfl, k1, k2⟩
          · exact absurd e hxy
          · obtain ⟨u1, u2⟩ := ih _ _ (by omega) na.1 nb.1 x1 y1 k1
            obtain ⟨v1, v2⟩ := ih _ _ (by omega) na.2 nb.2 x2 y2 k2
            exact ⟨agO_lax u1 v1, agO_lax u2 v2⟩

/-- **Agreeing at `+uni-need-ord` of two normal shapes is agreeing at both.** -/
theorem agO_uni {a b : NeedOrd} {x y : Noun} (na : NormO a) (nb : NormO b) (h : agO (uniOrd a b) x y) :
    agO a x y ∧ agO b x y :=
  agO_uni_aux _ a b (Nat.le_refl _) na nb x y h

/-! ## 3. Agreeing at a look -/

/-- Down a path both nouns are cells, step by step, or both are atoms at the same step. -/
def lookP : List Bool → Noun → Noun → Prop
  | [], _, _ => True
  | false :: p, Noun.cell a _, Noun.cell c _ => lookP p a c
  | true :: p, Noun.cell _ b, Noun.cell _ d => lookP p b d
  | _ :: _, Noun.atom _, Noun.atom _ => True
  | _ :: _, _, _ => False

/-- Two nouns agree at the look `a`. -/
def agA (a : Nat) (x y : Noun) : Prop :=
  match axisPath a with
  | Option.none => True
  | some p => lookP p x y

theorem lookP_refl : ∀ (p : List Bool) (x : Noun), lookP p x x
  | [], _ => trivial
  | _ :: _, Noun.atom _ => by simp [lookP]
  | false :: p, Noun.cell a _ => by simp only [lookP]; exact lookP_refl p a
  | true :: p, Noun.cell _ b => by simp only [lookP]; exact lookP_refl p b

theorem agA_refl (a : Nat) (x : Noun) : agA a x x := by
  unfold agA
  cases axisPath a with
  | none => trivial
  | some p => exact lookP_refl p x

theorem agA_eq {a : Nat} {x y : Noun} (h : x = y) : agA a x y := h ▸ agA_refl a x

theorem agA_le_one {a : Nat} (h : a ≤ 1) (x y : Noun) : agA a x y := by
  unfold agA
  rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
  · rw [axisPath_zero]; trivial
  · rw [axisPath_one]; trivial

/-- The first step of a look is `+cap`, the rest is `+mas`. -/
theorem agA_cap {a : Nat} (ha : 2 ≤ a) (x y : Noun) :
    agA a x y ↔ match x, y with
      | Noun.cell h t, Noun.cell h' t' => agA (mas a) (if cap a = 2 then h else t) (if cap a = 2 then h' else t')
      | Noun.atom _, Noun.atom _ => True
      | _, _ => False := by
  unfold agA
  rw [axisPath_cap a ha]
  obtain ⟨pm, hpm⟩ := IntoLook.axisPath_some (mas a) (mas_pos a ha)
  rw [hpm]
  rcases cap_cases a ha with hc | hc <;> cases x <;> cases y <;> simp [hc, lookP]

theorem slotAtPath_nil (x : Noun) : slotAtPath x [] = some x := by cases x <;> rfl

theorem lookP_app : ∀ (pa pl : List Bool) (x y : Noun), lookP (pa ++ pl) x y →
    (slotAtPath x pa = Option.none ∧ slotAtPath y pa = Option.none) ∨
      ∃ v v', slotAtPath x pa = some v ∧ slotAtPath y pa = some v' ∧ lookP pl v v'
  | [], pl, x, y, h => Or.inr ⟨x, y, slotAtPath_nil x, slotAtPath_nil y, h⟩
  | _ :: _, _, Noun.atom _, Noun.atom _, _ => Or.inl ⟨rfl, rfl⟩
  | b :: pa, pl, Noun.atom _, Noun.cell _ _, h => by cases b <;> simp [lookP] at h
  | b :: pa, pl, Noun.cell _ _, Noun.atom _, h => by cases b <;> simp [lookP] at h
  | false :: pa, pl, Noun.cell a _, Noun.cell c _, h => by
    simp only [List.cons_append, lookP] at h
    simpa [slotAtPath] using lookP_app pa pl a c h
  | true :: pa, pl, Noun.cell _ b, Noun.cell _ d, h => by
    simp only [List.cons_append, lookP] at h
    simpa [slotAtPath] using lookP_app pa pl b d h

/-- **What a look says of `[0 a]`**: both nouns lack the axis or both have it. -/
theorem agA_slot {a : Nat} {x y : Noun} (h : agA a x y) :
    (slot? a x = Option.none ∧ slot? a y = Option.none) ∨ ∃ v v', slot? a x = some v ∧ slot? a y = some v' := by
  unfold agA at h
  unfold slot?
  cases e : axisPath a with
  | none => exact Or.inl ⟨rfl, rfl⟩
  | some p =>
    rw [e] at h
    rcases lookP_app p [] x y (by simpa using h) with k | ⟨v, v', k1, k2, -⟩
    · exact Or.inl k
    · exact Or.inr ⟨v, v', k1, k2⟩

theorem lookP_of_slots : ∀ (p : List Bool) (x y : Noun), (slotAtPath x p).isSome → (slotAtPath y p).isSome →
    lookP p x y
  | [], _, _, _, _ => trivial
  | _ :: _, Noun.atom _, _, h, _ => by simp [slotAtPath] at h
  | _ :: _, Noun.cell _ _, Noun.atom _, _, h => by simp [slotAtPath] at h
  | false :: p, Noun.cell a _, Noun.cell c _, h1, h2 => by
    simp only [slotAtPath] at h1 h2; simp only [lookP]; exact lookP_of_slots p a c h1 h2
  | true :: p, Noun.cell _ b, Noun.cell _ d, h1, h2 => by
    simp only [slotAtPath] at h1 h2; simp only [lookP]; exact lookP_of_slots p b d h1 h2

/-- Two nouns that have the axis agree at the look. -/
theorem agA_of_slots {a : Nat} {x y : Noun} (h1 : (slot? a x).isSome) (h2 : (slot? a y).isSome) : agA a x y := by
  unfold agA
  unfold slot? at h1 h2
  cases e : axisPath a with
  | none => trivial
  | some p => rw [e] at h1 h2; exact lookP_of_slots p x y h1 h2

/-- **A look under an axis**: nouns that agree at the look `(peg a l)` both lack the axis `a`, or both have it
and the parts agree at the look `l`. -/
theorem agA_peg : ∀ (a : Nat), 1 ≤ a → ∀ (l : Nat), 1 ≤ l → ∀ (x y : Noun), agA (Hoon.pegF a l) x y →
    (slot? a x = Option.none ∧ slot? a y = Option.none) ∨
      ∃ v v', slot? a x = some v ∧ slot? a y = some v' ∧ agA l v v' := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro ha l hl x y h
    by_cases h1 : a = 1
    · subst h1
      rw [zpeg_left l hl] at h
      exact Or.inr ⟨x, y, slot?_one x, slot?_one y, h⟩
    · have h2 : 2 ≤ a := by omega
      have hp : 2 ≤ Hoon.pegF a l := Nat.le_trans h2 (zpeg_ge a l hl)
      obtain ⟨c1, c2⟩ := capmas_zpeg a h2 l hl
      rw [agA_cap hp, c1, c2] at h
      rw [slot?_cap h2 x, slot?_cap h2 y]
      cases x with
      | atom _ => exact Or.inl ⟨rfl, by cases y <;> simp_all⟩
      | cell xa xb =>
        cases y with
        | atom _ => exact absurd h (by simp)
        | cell ya yb => exact ih _ (mas_lt a h2) (mas_pos a h2) l hl _ _ h

/-- A look under the edited axis: the edited nouns agree at `(peg a u)` where the donors agree at `u`. -/
theorem agA_edit_on : ∀ (a : Nat), 1 ≤ a → ∀ (u : Nat), 1 ≤ u → ∀ (xv xv' t t' e e' : Noun),
    edit? a xv t = some e → edit? a xv' t' = some e' → agA u xv xv' → agA (Hoon.pegF a u) e e' := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro ha u hu xv xv' t t' e e' he he' h
    by_cases h1 : a = 1
    · subst h1
      rw [edit?_one] at he he'
      cases he; cases he'
      rw [zpeg_left u hu]; exact h
    · have h2 : 2 ≤ a := by omega
      have hp : 2 ≤ Hoon.pegF a u := Nat.le_trans h2 (zpeg_ge a u hu)
      obtain ⟨c1, c2⟩ := capmas_zpeg a h2 u hu
      rw [edit?_cap h2] at he he'
      cases t with
      | atom _ => cases he
      | cell th tt =>
        cases t' with
        | atom _ => cases he'
        | cell th' tt' =>
          by_cases hc : cap a = 2
          · simp only [if_pos hc] at he he'
            obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 he
            obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.1 he'
            rw [agA_cap hp, c1, c2]
            simp only [C, if_pos hc]
            exact ih _ (mas_lt a h2) (mas_pos a h2) u hu _ _ _ _ _ _ hr hr' h
          · simp only [if_neg hc] at he he'
            obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 he
            obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.1 he'
            rw [agA_cap hp, c1, c2]
            simp only [C, if_neg hc]
            exact ih _ (mas_lt a h2) (mas_pos a h2) u hu _ _ _ _ _ _ hr hr' h

theorem lookP_edit_off : ∀ (pa pl : List Bool) (xv xv' t t' e e' : Noun), editAtPath pa xv t = some e →
    editAtPath pa xv' t' = some e' → (¬ ∃ ρ, pl = pa ++ ρ) → lookP pl t t' → lookP pl e e'
  | [], pl, _, _, _, _, _, _, _, _, hn, _ => absurd ⟨pl, rfl⟩ hn
  | _ :: _, [], _, _, _, _, _, _, _, _, _, _ => trivial
  | _ :: _, _ :: _, _, _, Noun.atom _, _, _, _, h, _, _, _ => by simp [editAtPath] at h
  | _ :: _, _ :: _, _, _, Noun.cell _ _, Noun.atom _, _, _, _, h, _, _ => by simp [editAtPath] at h
  | false :: pa, c :: pl, xv, xv', Noun.cell th tt, Noun.cell th' tt', e, e', h, h', hn, hl => by
    simp only [editAtPath] at h h'
    cases k : editAtPath pa xv th with
    | none => rw [k] at h; cases h
    | some r =>
      cases k' : editAtPath pa xv' th' with
      | none => rw [k'] at h'; cases h'
      | some r' =>
        rw [k] at h; rw [k'] at h'
        simp only [Option.some.injEq] at h h'
        subst h; subst h'
        cases c with
        | true => simpa [lookP, C] using hl
        | false =>
          simp only [lookP, C] at hl ⊢
          exact lookP_edit_off pa pl xv xv' th th' r r' k k' (fun ⟨ρ, hρ⟩ => hn ⟨ρ, by simp [hρ]⟩) hl
  | true :: pa, c :: pl, xv, xv', Noun.cell th tt, Noun.cell th' tt', e, e', h, h', hn, hl => by
    simp only [editAtPath] at h h'
    cases k : editAtPath pa xv tt with
    | none => rw [k] at h; cases h
    | some r =>
      cases k' : editAtPath pa xv' tt' with
      | none => rw [k'] at h'; cases h'
      | some r' =>
        rw [k] at h; rw [k'] at h'
        simp only [Option.some.injEq] at h h'
        subst h; subst h'
        cases c with
        | false => simpa [lookP, C] using hl
        | true =>
          simp only [lookP, C] at hl ⊢
          exact lookP_edit_off pa pl xv xv' tt tt' r r' k k' (fun ⟨ρ, hρ⟩ => hn ⟨ρ, by simp [hρ]⟩) hl

/-- A look that is not under the edited axis: the edited nouns agree at it where the recipients do. -/
theorem agA_edit_off {a l : Nat} {xv xv' t t' e e' : Noun} (he : edit? a xv t = some e)
    (he' : edit? a xv' t' = some e') (hu : ∀ k, l / 2 ^ k ≠ a) (h : agA l t t') : agA l e e' := by
  unfold agA at h ⊢
  unfold edit? at he he'
  cases ea : axisPath a with
  | none => rw [ea] at he; cases he
  | some pa =>
    rw [ea] at he he'
    cases el : axisPath l with
    | none => trivial
    | some pl =>
      rw [el] at h
      exact lookP_edit_off pa pl xv xv' t t' e e' he he'
        (fun ⟨ρ, hρ⟩ => hu ρ.length (IntoLook.under_of_path l a pa ρ ea (hρ ▸ el))) h

/-! ## 4. Sure needs and `laze`s -/

/-- Two nouns agree at a sure need: at its shape and at every look. -/
def AgrS (s : SureO S) (x y : Noun) : Prop :=
  agO s.ned x y ∧ ∀ a ∈ HoonSet.toList s.lok, agA a x y

/-- Two nouns agree at a `laze`: at its sure need and at the sure need of every entry. -/
def AgrL (l : Laze S) (x y : Noun) : Prop :=
  AgrS l.sure x y ∧ ∀ e ∈ l.ents, AgrS e.sure x y

theorem agrS_refl (s : SureO S) (x : Noun) : AgrS s x x := ⟨agO_refl _ _, fun a _ => agA_refl a x⟩

theorem agrL_refl (l : Laze S) (x : Noun) : AgrL l x x := ⟨agrS_refl _ _, fun e _ => agrS_refl _ _⟩

theorem agrL_eq {l : Laze S} {x y : Noun} (h : x = y) : AgrL l x y := h ▸ agrL_refl l x

theorem agrS_bunt (x y : Noun) : AgrS (SureO.bunt : SureO S) x y :=
  ⟨trivial, fun a ha => absurd ha (HoonSet.mem_empty a)⟩

/-- A sure need that `+sure-empty` calls empty asks nothing. -/
theorem agrS_empty {s : SureO S} (h : sureEmptyO s = true) (x y : Noun) : AgrS s x y := by
  simp only [sureEmptyO, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨by rw [h.1]; trivial, fun a ha => ?_⟩
  rw [(HoonSet.small_iff s.lok).1 h.2 a ha]
  exact agA_le_one (Nat.le_refl 1) x y

theorem agrL_none (x y : Noun) : AgrL (noneL : Laze S) x y := ⟨agrS_bunt x y, fun e he => nomatch he⟩

theorem agrL_ned {ned : NeedOrd} {x y : Noun} : AgrL (nedL ned : Laze S) x y ↔ agO ned x y :=
  ⟨fun h => h.1.1, fun h => ⟨⟨h, fun a ha => absurd ha (HoonSet.mem_empty a)⟩, fun e he => nomatch he⟩⟩

theorem agrL_this {x y : Noun} : AgrL (thisL : Laze S) x y ↔ x = y := agrL_ned

/-- A `laze` that `+laze-none-equivalent` calls empty asks nothing. -/
theorem agrL_noneEq {l : Laze S} (h : noneEq l = true) (x y : Noun) : AgrL l x y := by
  simp only [noneEq, Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨agrS_empty h.1 x y, fun e he => agrS_empty (h.2 e he) x y⟩

theorem agrS_entIf {o : Nat} {w : LazeWay} {s : SureO S} {x y : Noun}
    (h : ∀ e ∈ lazeEntIf o w s, AgrS e.sure x y) : AgrS s x y := by
  unfold lazeEntIf at h
  by_cases he : sureEmptyO s = true
  · exact agrS_empty he x y
  · rw [if_neg he] at h
    exact h ⟨o, w, s⟩ List.mem_cons_self

/-- What a fold whose accumulator may crash did with each member of its list. -/
theorem foldl_mem {α β : Type} (f : Option β → α → Option β) (hf : ∀ a, f Option.none a = Option.none)
    (R : α → β → Prop) (hmono : ∀ a x b r, R a b → f (some b) x = some r → R a r)
    (hstep : ∀ x b r, f (some b) x = some r → R x r) :
    ∀ (l : List α) (acc r : β), l.foldl f (some acc) = some r → ∀ a ∈ l, R a r
  | [], _, _, _, a, ha => nomatch ha
  | x :: l, acc, r, h, a, ha => by
    rw [List.foldl_cons] at h
    cases hfa : f (some acc) x with
    | none => rw [hfa, foldl_none f hf] at h; cases h
    | some b =>
      rw [hfa] at h
      rcases List.mem_cons.1 ha with rfl | ha
      · exact foldl_inv f hf (R a) l b r (hstep a acc b hfa) (fun a' _ b' r' hi hr => hmono a a' b' r' hi hr) h
      · exact foldl_mem f hf R hmono hstep l b r h a ha

/-! ## 5. `+laze-split` -/

theorem splitNed_agr : ∀ (n : NeedOrd) (a b a' b' : Noun), agO (splitNed n).1 a a' → agO (splitNed n).2 b b' →
    agO n (Noun.cell a b) (Noun.cell a' b')
  | NeedOrd.none, _, _, _, _, _, _ => trivial
  | NeedOrd.this, a, b, a', b', h1, h2 => by
    have e1 : a = a' := h1
    have e2 : b = b' := h2
    rw [e1, e2]; exact rfl
  | NeedOrd.pair _ _, _, _, _, _, h1, h2 => agO_pair h1 h2
  | NeedOrd.lax _ _, _, _, _, _, h1, h2 => agO_lax h1 h2
  | NeedOrd.both _ _, a, b, a', b', h1, h2 => by
    have e1 : a = a' := agO_must h1
    have e2 : b = b' := agO_must h2
    rw [e1, e2]; exact rfl

theorem splitLokS_agr {lok h t : S} {a b a' b' : Noun} (e : splitLokS lok = some (h, t))
    (hh : ∀ m ∈ HoonSet.toList h, agA m a a') (ht : ∀ m ∈ HoonSet.toList t, agA m b b') :
    ∀ m ∈ HoonSet.toList lok, agA m (Noun.cell a b) (Noun.cell a' b') := by
  unfold splitLokS at e
  have key := foldl_mem _ (fun _ => rfl)
    (fun (m : Nat) (p : S × S) => m ≤ 3 ∨ (cap m = 2 ∧ mas m ∈ HoonSet.toList p.1) ∨
      (cap m ≠ 2 ∧ mas m ∈ HoonSet.toList p.2)) (by
      rintro m x ⟨h1, t1⟩ r hR hr
      simp only [Option.bind_some] at hr
      split at hr
      · cases hr
      · split at hr
        · cases hr; exact hR
        · split at hr
          · cases hr
            rcases hR with k | ⟨k1, k2⟩ | ⟨k1, k2⟩
            · exact Or.inl k
            · exact Or.inr (Or.inl ⟨k1, (HoonSet.mem_put _ _ _).2 (Or.inr k2)⟩)
            · exact Or.inr (Or.inr ⟨k1, k2⟩)
          · cases hr
            rcases hR with k | ⟨k1, k2⟩ | ⟨k1, k2⟩
            · exact Or.inl k
            · exact Or.inr (Or.inl ⟨k1, k2⟩)
            · exact Or.inr (Or.inr ⟨k1, (HoonSet.mem_put _ _ _).2 (Or.inr k2)⟩)) (by
      rintro x ⟨h1, t1⟩ r hr
      simp only [Option.bind_some] at hr
      split at hr
      · cases hr
      · split at hr
        · rename_i h123
          exact Or.inl (by omega)
        · split at hr
          · rename_i hc
            cases hr
            exact Or.inr (Or.inl ⟨hc, (HoonSet.mem_put _ _ _).2 (Or.inl rfl)⟩)
          · rename_i hc
            cases hr
            exact Or.inr (Or.inr ⟨hc, (HoonSet.mem_put _ _ _).2 (Or.inl rfl)⟩)) _ _ _ e
  intro m hm
  by_cases h1 : m ≤ 1
  · exact agA_le_one h1 _ _
  have h2 : 2 ≤ m := by omega
  rw [agA_cap h2]
  rcases key m ((mem_looks _ _).2 hm) with k | ⟨k1, k2⟩ | ⟨k1, k2⟩
  · have hm1 : mas m ≤ 1 := by
      rcases (show m = 2 ∨ m = 3 by omega) with rfl | rfl <;> simp [mas]
    exact agA_le_one hm1 _ _
  · simp only [if_pos k1]; exact hh _ k2
  · simp only [if_neg k1]; exact ht _ k2

/-- **`+laze-split-sure`**: heads that agree at the head half and tails that agree at the tail half make
cells that agree at the whole. -/
theorem lazeSplitSure_agr {s h t : SureO S} {a b a' b' : Noun} (e : lazeSplitSure s = some (h, t))
    (hh : AgrS h a a') (ht : AgrS t b b') : AgrS s (Noun.cell a b) (Noun.cell a' b') := by
  unfold lazeSplitSure at e
  obtain ⟨⟨lh, lt⟩, hl, e⟩ := Option.map_eq_some_iff.1 e
  cases e
  exact ⟨splitNed_agr s.ned a b a' b' hh.1 ht.1, splitLokS_agr hl hh.2 ht.2⟩

/-- **`+laze-split`.** -/
theorem lazeSplit_agr {laz hed tel : Laze S} {a b a' b' : Noun} (e : lazeSplit laz = some (hed, tel))
    (hh : AgrL hed a a') (ht : AgrL tel b b') : AgrL laz (Noun.cell a b) (Noun.cell a' b') := by
  unfold lazeSplit at e
  cases hs : lazeSplitSure laz.sure with
  | none => rw [hs] at e; cases e
  | some p =>
    obtain ⟨h, t⟩ := p
    rw [hs] at e
    simp only [Option.bind_some] at e
    split at e
    · rename_i hem
      cases e
      refine ⟨lazeSplitSure_agr hs hh.1 ht.1, fun en hen => ?_⟩
      rw [List.isEmpty_iff.1 hem] at hen
      cases hen
    · obtain ⟨halves, hm, e⟩ := Option.map_eq_some_iff.1 e
      cases e
      refine ⟨lazeSplitSure_agr hs hh.1 ht.1, fun en hen => ?_⟩
      obtain ⟨pr, hpr, hf⟩ := Formalization.SkaModel.Total.mapM_mem _ _ _ hm en hen
      obtain ⟨⟨eh, et⟩, hse, rfl⟩ := Option.map_eq_some_iff.1 hf
      refine lazeSplitSure_agr hse (agrS_entIf (o := en.o) (w := en.way) fun e' he' => hh.2 e' ?_) (agrS_entIf (o := en.o) (w := en.way) fun e' he' => ht.2 e' ?_)
      · exact List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨_, hpr, rfl⟩, he'⟩
      · exact List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨_, hpr, rfl⟩, he'⟩

/-! ## 6. `+laze-from` -/

theorem fromOrd_agr : ∀ (ax : Nat) (ned n : NeedOrd) (x y : Noun), fromOrd ax ned = some n → agO n x y →
    (slot? ax x = Option.none ∧ slot? ax y = Option.none) ∨
      ∃ v v', slot? ax x = some v ∧ slot? ax y = some v' ∧ agO ned v v' := by
  intro ax
  induction ax using Nat.strongRecOn with
  | ind ax ih =>
    intro ned n x y hf h
    rw [fromOrd] at hf
    by_cases h1 : ax = 1
    · subst h1
      simp only [if_true] at hf
      cases hf
      exact Or.inr ⟨x, y, slot?_one x, slot?_one y, h⟩
    · rw [if_neg h1] at hf
      by_cases h0 : ax = 0
      · rw [if_pos h0] at hf; cases hf
      · rw [if_neg h0] at hf
        have h2 : 2 ≤ ax := by omega
        rw [slot?_cap h2 x, slot?_cap h2 y]
        by_cases hc : cap ax = 2
        · simp only [if_pos hc] at hf ⊢
          obtain ⟨n', hn', rfl⟩ := Option.map_eq_some_iff.1 hf
          rcases h with rfl | ⟨a, b, c, d, rfl, rfl, k1, -⟩
          · cases x with
            | atom _ => exact Or.inl ⟨rfl, rfl⟩
            | cell xa xb => exact ih _ (mas_lt ax h2) ned n' xa xa hn' (agO_refl _ _)
          · exact ih _ (mas_lt ax h2) ned n' a c hn' k1
        · simp only [if_neg hc] at hf ⊢
          obtain ⟨n', hn', rfl⟩ := Option.map_eq_some_iff.1 hf
          rcases h with rfl | ⟨a, b, c, d, rfl, rfl, -, k2⟩
          · cases x with
            | atom _ => exact Or.inl ⟨rfl, rfl⟩
            | cell xa xb => exact ih _ (mas_lt ax h2) ned n' xb xb hn' (agO_refl _ _)
          · exact ih _ (mas_lt ax h2) ned n' b d hn' k2

/-- **`+laze-from-sure`**: nouns that agree at the need of the noun both lack the axis, or both have it and the
parts agree at the need of the part. -/
theorem fromSureS_agr {ax : Nat} {s s' : SureO S} {x y : Noun} (e : fromSureS ax s = some s')
    (h0 : 0 ∉ HoonSet.toList s.lok) (h : AgrS s' x y) :
    (slot? ax x = Option.none ∧ slot? ax y = Option.none) ∨
      ∃ v v', slot? ax x = some v ∧ slot? ax y = some v' ∧ AgrS s v v' := by
  unfold fromSureS at e
  by_cases hax : ax = 0
  · rw [if_pos hax] at e; cases e
  rw [if_neg hax, if_neg h0] at e
  have ha1 : 1 ≤ ax := by omega
  have hpeg : (∀ m ∈ HoonSet.toList (setRun (Hoon.pegF ax) s.lok), agA m x y) → ∀ v v', slot? ax x = some v →
      slot? ax y = some v' → ∀ a ∈ HoonSet.toList s.lok, agA a v v' := by
    intro hl v v' e1 e2 a ha
    have hal : 1 ≤ a := by
      rcases Nat.eq_zero_or_pos a with z | z
      · subst z; exact absurd ha h0
      · exact z
    rcases agA_peg ax ha1 a hal x y (hl _ ((mem_setRunS _ _ _).2 ⟨a, ha, rfl⟩)) with ⟨k, -⟩ | ⟨w, w', k1, k2, k⟩
    · rw [k] at e1; cases e1
    · rw [k1] at e1; rw [k2] at e2; cases e1; cases e2; exact k
  by_cases hn : s.ned = NeedOrd.none
  · rw [if_pos hn] at e
    by_cases h1 : ax = 1
    · rw [if_pos h1] at e; cases e
    · rw [if_neg h1] at e
      cases e
      have hl : ∀ a ∈ HoonSet.toList (if HoonSet.isEmpty s.lok then setOne ax else setRun (Hoon.pegF ax) s.lok),
          agA a x y := h.2
      by_cases hem : HoonSet.isEmpty s.lok = true
      · rw [if_pos hem] at hl
        rcases agA_slot (hl ax ((mem_setOneS _ _).2 rfl)) with k | ⟨v, v', k1, k2⟩
        · exact Or.inl k
        · refine Or.inr ⟨v, v', k1, k2, by rw [hn]; trivial, fun a ha => ?_⟩
          rw [(HoonSet.isEmpty_iff s.lok).1 hem] at ha
          cases ha
      · rw [if_neg hem] at hl
        have hne : HoonSet.toList s.lok ≠ [] := fun c => hem ((HoonSet.isEmpty_iff s.lok).2 c)
        obtain ⟨a0, ha0⟩ := List.exists_mem_of_ne_nil _ hne
        have hal : 1 ≤ a0 := by
          rcases Nat.eq_zero_or_pos a0 with z | z
          · subst z; exact absurd ha0 h0
          · exact z
        rcases agA_peg ax ha1 a0 hal x y (hl _ ((mem_setRunS _ _ _).2 ⟨a0, ha0, rfl⟩)) with k | ⟨v, v', k1, k2, -⟩
        · exact Or.inl k
        · exact Or.inr ⟨v, v', k1, k2, by rw [hn]; trivial, hpeg hl v v' k1 k2⟩
  · rw [if_neg hn] at e
    obtain ⟨n, hn', rfl⟩ := Option.map_eq_some_iff.1 e
    rcases fromOrd_agr ax s.ned n x y hn' h.1 with k | ⟨v, v', k1, k2, k⟩
    · exact Or.inl k
    · exact Or.inr ⟨v, v', k1, k2, k, hpeg h.2 v v' k1 k2⟩

/-- **`+laze-from`.** -/
theorem lazeFrom_agr {ax : Nat} {laz l : Laze S} {x y : Noun} (e : lazeFrom ax laz = some l)
    (h0 : 0 ∉ HoonSet.toList laz.sure.lok) (h0e : ∀ en ∈ laz.ents, 0 ∉ HoonSet.toList en.sure.lok)
    (h : AgrL l x y) :
    (slot? ax x = Option.none ∧ slot? ax y = Option.none) ∨
      ∃ v v', slot? ax x = some v ∧ slot? ax y = some v' ∧ AgrL laz v v' := by
  unfold lazeFrom at e
  cases hs : fromSureS ax laz.sure with
  | none => rw [hs] at e; cases e
  | some sur =>
    rw [hs] at e
    simp only [Option.bind_some] at e
    obtain ⟨ents, hm, e⟩ := Option.map_eq_some_iff.1 e
    cases e
    rcases fromSureS_agr hs h0 h.1 with k | ⟨v, v', k1, k2, k⟩
    · exact Or.inl k
    · refine Or.inr ⟨v, v', k1, k2, k, fun en hen => ?_⟩
      obtain ⟨en', hen', hf⟩ := Formalization.SkaModel.Total.mapM_mem _ _ _ hm en hen
      cases hse : fromSureS ax en.sure with
      | none => rw [hse] at hf; cases hf
      | some es =>
        rw [hse] at hf
        simp only [Option.bind_some, lazeEntNe] at hf
        split at hf
        · cases hf
        · cases hf
          rcases fromSureS_agr hse (h0e en hen) (h.2 _ hen') with ⟨c, -⟩ | ⟨w, w', c1, c2, c⟩
          · rw [c] at k1; cases k1
          · rw [c1] at k1; rw [c2] at k2; cases k1; cases k2; exact c

/-! ## 7. `+laze-into` -/

/-- A noun put back under the siblings of a stack. -/
def plug : List (Bool × Noun) → Noun → Noun
  | [], s => s
  | (true, o) :: r, s => plug r (Noun.cell s o)
  | (false, o) :: r, s => plug r (Noun.cell o s)

theorem tack_unwrap : ∀ (tk : List (Bool × NeedOrd × Noun × Noun)) (acc : NeedOrd) (sub sub' : Noun),
    agO ((tk.map fun e => (e.1, e.2.1)).foldl
        (fun acc (e : Bool × NeedOrd) => if e.1 then consOrd acc e.2 else consOrd e.2 acc) acc)
      (plug (tk.map fun e => (e.1, e.2.2.1)) sub) (plug (tk.map fun e => (e.1, e.2.2.2)) sub') →
    agO acc sub sub' ∧ ∀ e ∈ tk, agO e.2.1 e.2.2.1 e.2.2.2
  | [], _, _, _, h => ⟨h, fun e he => nomatch he⟩
  | (true, sib, o, o') :: tk, acc, sub, sub', h => by
    obtain ⟨k, ks⟩ := tack_unwrap tk (consOrd acc sib) (Noun.cell sub o) (Noun.cell sub' o') h
    obtain ⟨k1, k2⟩ := agO_cons_inv k
    refine ⟨k1, fun e he => ?_⟩
    rcases List.mem_cons.1 he with rfl | he
    · exact k2
    · exact ks e he
  | (false, sib, o, o') :: tk, acc, sub, sub', h => by
    obtain ⟨k, ks⟩ := tack_unwrap tk (consOrd sib acc) (Noun.cell o sub) (Noun.cell o' sub') h
    obtain ⟨k1, k2⟩ := agO_cons_inv k
    refine ⟨k2, fun e he => ?_⟩
    rcases List.mem_cons.1 he with rfl | he
    · exact k1
    · exact ks e he

theorem cell_eq {a b a' b' : Noun} (h1 : a = a') (h2 : b = b') : Noun.cell a b = Noun.cell a' b' := by
  rw [h1, h2]

theorem intoGo_agr : ∀ (a : Nat) (ned : NeedOrd) (tk : List (Bool × NeedOrd × Noun × Noun)) (nd nr : NeedOrd)
    (xv xv' tq tq' r r' : Noun), intoGo a ned (tk.map fun e => (e.1, e.2.1)) = some (nd, nr) →
    edit? a xv tq = some r → edit? a xv' tq' = some r' → agO nd xv xv' →
    agO nr (plug (tk.map fun e => (e.1, e.2.2.1)) tq) (plug (tk.map fun e => (e.1, e.2.2.2)) tq') →
    agO ned r r' ∧ ∀ e ∈ tk, agO e.2.1 e.2.2.1 e.2.2.2 := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro ned tk nd nr xv xv' tq tq' r r' hg he he' hd hr
    rw [intoGo] at hg
    by_cases h1 : a = 1
    · subst h1
      simp only [if_true, Option.some.injEq, Prod.mk.injEq] at hg
      obtain ⟨rfl, rfl⟩ := hg
      rw [edit?_one] at he he'
      cases he; cases he'
      exact ⟨hd, (tack_unwrap tk _ tq tq' hr).2⟩
    · rw [if_neg h1] at hg
      by_cases h0 : a = 0
      · rw [if_pos h0] at hg; cases hg
      · rw [if_neg h0] at hg
        have h2 : 2 ≤ a := by omega
        have hm := mas_lt a h2
        rw [edit?_cap h2] at he he'
        cases tq with
        | atom _ => cases he
        | cell th tt =>
          cases tq' with
          | atom _ => cases he'
          | cell th' tt' =>
            by_cases hc : cap a = 2
            · simp only [if_pos hc] at he he'
              obtain ⟨rh, hrh, rfl⟩ := Option.map_eq_some_iff.1 he
              obtain ⟨rh', hrh', rfl⟩ := Option.map_eq_some_iff.1 he'
              simp only [hc, decide_true, if_true] at hg
              cases ned with
              | none =>
                obtain ⟨k, ks⟩ := ih _ hm _ ((true, NeedOrd.none, tt, tt') :: tk) nd nr xv xv' th th' rh rh'
                  hg hrh hrh' hd hr
                exact ⟨trivial, fun e he => ks e (List.mem_cons_of_mem _ he)⟩
              | this =>
                obtain ⟨k, ks⟩ := ih _ hm _ ((true, NeedOrd.this, tt, tt') :: tk) nd nr xv xv' th th' rh rh'
                  hg hrh hrh' hd hr
                exact ⟨cell_eq k (ks _ List.mem_cons_self), fun e he => ks e (List.mem_cons_of_mem _ he)⟩
              | pair p q =>
                obtain ⟨k, ks⟩ := ih _ hm _ ((true, q, tt, tt') :: tk) nd nr xv xv' th th' rh rh'
                  hg hrh hrh' hd hr
                exact ⟨agO_pair k (ks _ List.mem_cons_self), fun e he => ks e (List.mem_cons_of_mem _ he)⟩
              | lax p q =>
                obtain ⟨k, ks⟩ := ih _ hm _ ((true, q, tt, tt') :: tk) nd nr xv xv' th th' rh rh'
                  hg hrh hrh' hd hr
                exact ⟨agO_lax k (ks _ List.mem_cons_self), fun e he => ks e (List.mem_cons_of_mem _ he)⟩
              | both l r1 =>
                obtain ⟨k, ks⟩ := ih _ hm _ ((true, lazeMust r1, tt, tt') :: tk) nd nr xv xv' th th' rh rh'
                  hg hrh hrh' hd hr
                exact ⟨cell_eq (agO_must k) (agO_must (ks _ List.mem_cons_self)),
                  fun e he => ks e (List.mem_cons_of_mem _ he)⟩
            · simp only [if_neg hc] at he he'
              obtain ⟨rt, hrt, rfl⟩ := Option.map_eq_some_iff.1 he
              obtain ⟨rt', hrt', rfl⟩ := Option.map_eq_some_iff.1 he'
              simp only [hc, decide_false, Bool.false_eq_true, if_false] at hg
              cases ned with
              | none =>
                obtain ⟨k, ks⟩ := ih _ hm _ ((false, NeedOrd.none, th, th') :: tk) nd nr xv xv' tt tt' rt rt'
                  hg hrt hrt' hd hr
                exact ⟨trivial, fun e he => ks e (List.mem_cons_of_mem _ he)⟩
              | this =>
                obtain ⟨k, ks⟩ := ih _ hm _ ((false, NeedOrd.this, th, th') :: tk) nd nr xv xv' tt tt' rt rt'
                  hg hrt hrt' hd hr
                exact ⟨cell_eq (ks _ List.mem_cons_self) k, fun e he => ks e (List.mem_cons_of_mem _ he)⟩
              | pair p q =>
                obtain ⟨k, ks⟩ := ih _ hm _ ((false, p, th, th') :: tk) nd nr xv xv' tt tt' rt rt'
                  hg hrt hrt' hd hr
                exact ⟨agO_pair (ks _ List.mem_cons_self) k, fun e he => ks e (List.mem_cons_of_mem _ he)⟩
              | lax p q =>
                obtain ⟨k, ks⟩ := ih _ hm _ ((false, p, th, th') :: tk) nd nr xv xv' tt tt' rt rt'
                  hg hrt hrt' hd hr
                exact ⟨agO_lax (ks _ List.mem_cons_self) k, fun e he => ks e (List.mem_cons_of_mem _ he)⟩
              | both l r1 =>
                obtain ⟨k, ks⟩ := ih _ hm _ ((false, lazeMust l, th, th') :: tk) nd nr xv xv' tt tt' rt rt'
                  hg hrt hrt' hd hr
                exact ⟨cell_eq (agO_must (ks _ List.mem_cons_self)) (agO_must k),
                  fun e he => ks e (List.mem_cons_of_mem _ he)⟩

theorem intoLokS_agr {a : Nat} {lok d rl : S} {xv xv' t t' e1 e1' : Noun} (e : intoLokS a lok = some (d, rl))
    (he : edit? a xv t = some e1) (he' : edit? a xv' t' = some e1')
    (hd : ∀ m ∈ HoonSet.toList d, agA m xv xv') (hr : ∀ m ∈ HoonSet.toList rl, agA m t t') :
    ∀ m ∈ HoonSet.toList lok, agA m e1 e1' := by
  unfold intoLokS at e
  obtain ⟨⟨d0, r0⟩, hf, e2⟩ := Option.map_eq_some_iff.1 e
  have key := foldl_mem _ (fun _ => rfl)
    (fun (m : Nat) (p : S × S) => (gep a m = some Option.none ∧ m ∈ HoonSet.toList p.2) ∨
      ∃ u, gep a m = some (some u) ∧ (u = 1 ∨ u ∈ HoonSet.toList p.1)) (by
      rintro m x ⟨d1, r1⟩ res hR hres
      simp only [Option.bind_some] at hres
      obtain ⟨rest, hg, rfl⟩ := Option.map_eq_some_iff.1 hres
      cases rest with
      | none =>
        rcases hR with ⟨k1, k2⟩ | ⟨u, k1, k2⟩
        · exact Or.inl ⟨k1, (HoonSet.mem_put _ _ _).2 (Or.inr k2)⟩
        · exact Or.inr ⟨u, k1, k2⟩
      | some w =>
        by_cases hw : w = 1
        · simp only [if_pos hw]; exact hR
        · simp only [if_neg hw]
          rcases hR with ⟨k1, k2⟩ | ⟨u, k1, k2 | k2⟩
          · exact Or.inl ⟨k1, k2⟩
          · exact Or.inr ⟨u, k1, Or.inl k2⟩
          · exact Or.inr ⟨u, k1, Or.inr ((HoonSet.mem_put _ _ _).2 (Or.inr k2))⟩) (by
      rintro x ⟨d1, r1⟩ res hres
      simp only [Option.bind_some] at hres
      obtain ⟨rest, hg, rfl⟩ := Option.map_eq_some_iff.1 hres
      cases rest with
      | none => exact Or.inl ⟨hg, (HoonSet.mem_put _ _ _).2 (Or.inl rfl)⟩
      | some w =>
        by_cases hw : w = 1
        · simp only [if_pos hw]; exact Or.inr ⟨w, hg, Or.inl hw⟩
        · simp only [if_neg hw]; exact Or.inr ⟨w, hg, Or.inr ((HoonSet.mem_put _ _ _).2 (Or.inl rfl))⟩) _ _ _ hf
  cases e2
  intro m hm
  rcases key m ((mem_looks _ _).2 hm) with ⟨k1, k2⟩ | ⟨u, k1, k2⟩
  · refine agA_edit_off he he' (gep_none' k1) (hr m ?_)
    show m ∈ HoonSet.toList (if a = 1 then r0 else HoonSet.put r0 a)
    split
    · exact k2
    · exact (HoonSet.mem_put _ _ _).2 (Or.inr k2)
  · obtain ⟨ha1, hu1, hpe, hu⟩ := gep_some' k1
    rcases k2 with k2 | k2
    · rw [hu k2]
      have s1 := (IntoLook.slot_edit he).1
      have s2 := (IntoLook.slot_edit he').1
      exact agA_of_slots (by rw [s1]; rfl) (by rw [s2]; rfl)
    · rw [hpe]
      exact agA_edit_on a ha1 u hu1 xv xv' t t' e1 e1' he he' (hd u k2)

/-- **`+laze-into-sure`**: donors that agree at the donor's need and recipients that agree at the recipient's
need give edited nouns that agree at the need. -/
theorem lazeIntoSure_agr {a : Nat} {s don rec : SureO S} {xv xv' t t' e1 e1' : Noun}
    (e : lazeIntoSure a s = some (don, rec)) (he : edit? a xv t = some e1) (he' : edit? a xv' t' = some e1')
    (hd : AgrS don xv xv') (hr : AgrS rec t t') : AgrS s e1 e1' := by
  unfold lazeIntoSure at e
  by_cases h0 : a = 0
  · rw [if_pos h0] at e; cases e
  · rw [if_neg h0] at e
    cases hl : intoLokS a s.lok with
    | none => rw [hl] at e; cases e
    | some p =>
      obtain ⟨ld, lr⟩ := p
      rw [hl] at e
      simp only [Option.bind_some] at e
      obtain ⟨⟨nd, nr⟩, hn, e⟩ := Option.map_eq_some_iff.1 e
      cases e
      refine ⟨?_, intoLokS_agr hl he he' hd.2 hr.2⟩
      unfold intoNed at hn
      by_cases h1 : a = 1
      · rw [if_pos h1] at hn
        cases hn
        subst h1
        rw [edit?_one] at he he'
        cases he; cases he'
        exact hd.1
      · rw [if_neg h1] at hn
        exact (intoGo_agr a s.ned [] nd nr xv xv' t t' e1 e1' hn he he' hd.1 hr.1).1

/-- The recipients of `+laze-into-sure` both have the edited axis or both lack it: the axis is a look of the
recipient's need. -/
theorem lazeIntoSure_slot {a : Nat} {s don rec : SureO S} {t t' : Noun}
    (e : lazeIntoSure a s = some (don, rec)) (hr : AgrS rec t t') :
    (slot? a t = Option.none ∧ slot? a t' = Option.none) ∨ ∃ v v', slot? a t = some v ∧ slot? a t' = some v' := by
  by_cases h1 : a = 1
  · subst h1; exact Or.inr ⟨t, t', slot?_one t, slot?_one t'⟩
  unfold lazeIntoSure at e
  by_cases h0 : a = 0
  · rw [if_pos h0] at e; cases e
  · rw [if_neg h0] at e
    cases hl : intoLokS a s.lok with
    | none => rw [hl] at e; cases e
    | some p =>
      obtain ⟨ld, lr⟩ := p
      rw [hl] at e
      simp only [Option.bind_some] at e
      obtain ⟨⟨nd, nr⟩, hn, e⟩ := Option.map_eq_some_iff.1 e
      cases e
      unfold intoLokS at hl
      obtain ⟨⟨d0, r0⟩, hf, e2⟩ := Option.map_eq_some_iff.1 hl
      cases e2
      refine agA_slot (hr.2 a ?_)
      show a ∈ HoonSet.toList (if a = 1 then r0 else HoonSet.put r0 a)
      rw [if_neg h1]
      exact (HoonSet.mem_put _ _ _).2 (Or.inl rfl)

/-- **`+laze-into`.** -/
theorem lazeInto_agr {a : Nat} {laz don rec : Laze S} {xv xv' t t' e1 e1' : Noun}
    (e : lazeInto a laz = some (don, rec)) (he : edit? a xv t = some e1) (he' : edit? a xv' t' = some e1')
    (hd : AgrL don xv xv') (hr : AgrL rec t t') : AgrL laz e1 e1' := by
  unfold lazeInto at e
  cases hs : lazeIntoSure a laz.sure with
  | none => rw [hs] at e; cases e
  | some p =>
    obtain ⟨d, r⟩ := p
    rw [hs] at e
    simp only [Option.bind_some] at e
    split at e
    · rename_i hem
      cases e
      refine ⟨lazeIntoSure_agr hs he he' hd.1 hr.1, fun en hen => ?_⟩
      rw [List.isEmpty_iff.1 hem] at hen
      cases hen
    · obtain ⟨halves, hm, e⟩ := Option.map_eq_some_iff.1 e
      cases e
      refine ⟨lazeIntoSure_agr hs he he' hd.1 hr.1, fun en hen => ?_⟩
      obtain ⟨pr, hpr, hf⟩ := Formalization.SkaModel.Total.mapM_mem _ _ _ hm en hen
      obtain ⟨⟨ed, er⟩, hse, rfl⟩ := Option.map_eq_some_iff.1 hf
      refine lazeIntoSure_agr hse he he' (agrS_entIf (o := en.o) (w := en.way) fun e' he'' => hd.2 e' ?_)
        (agrS_entIf (o := en.o) (w := en.way) fun e' he'' => hr.2 e' ?_)
      · exact List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨_, hpr, rfl⟩, he''⟩
      · exact List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨_, hpr, rfl⟩, he''⟩

theorem lazeInto_slot {a : Nat} {laz don rec : Laze S} {t t' : Noun}
    (e : lazeInto a laz = some (don, rec)) (hr : AgrL rec t t') :
    (slot? a t = Option.none ∧ slot? a t' = Option.none) ∨ ∃ v v', slot? a t = some v ∧ slot? a t' = some v' :=
  lazeIntoSure_slot (lazeInto_sure e) hr.1

/-! ## 8. `+look-ord`, `+lax-ord`, `+laze-lerf` -/

/-- The trap of `+look-ord`: nouns that agree at the shape with the look made sure agree at the shape and at
the look. -/
theorem sureLook_agr : ∀ (axe : Nat) (new : NeedOrd) (x y : Noun), agO (sureLook axe new) x y →
    agO new x y ∧ agA axe x y := by
  intro axe
  induction axe using Nat.strongRecOn with
  | ind axe ih =>
    intro new x y h
    rw [sureLook] at h
    by_cases h1 : axe ≤ 1
    · rw [dif_pos h1] at h
      refine ⟨?_, agA_le_one h1 x y⟩
      split at h
      · rename_i hn; rw [hn]; trivial
      · exact h
    · rw [dif_neg h1] at h
      have h2 : 2 ≤ axe := by omega
      by_cases hxy : x = y
      · exact ⟨agO_eq hxy, agA_eq hxy⟩
      have hm := mas_lt axe h2
      have step : ∀ (p q : NeedOrd), agO (if cap axe = 2 then consOrd (sureLook (mas axe) p) q
          else consOrd p (sureLook (mas axe) q)) x y →
          ∃ a b c d, x = Noun.cell a b ∧ y = Noun.cell c d ∧ agO p a c ∧ agO q b d ∧
            agA (mas axe) (if cap axe = 2 then a else b) (if cap axe = 2 then c else d) := by
        intro p q hh
        by_cases hc : cap axe = 2
        · rw [if_pos hc] at hh
          rcases agO_consN (fun c => sureLook_ne_none _ _ c.1) hh with e | ⟨a, b, c, d, rfl, rfl, k1, k2⟩
          · exact absurd e hxy
          · obtain ⟨u1, u2⟩ := ih _ hm p a c k1
            exact ⟨a, b, c, d, rfl, rfl, u1, k2, by simpa only [if_pos hc] using u2⟩
        · rw [if_neg hc] at hh
          rcases agO_consN (fun c => sureLook_ne_none _ _ c.2) hh with e | ⟨a, b, c, d, rfl, rfl, k1, k2⟩
          · exact absurd e hxy
          · obtain ⟨u1, u2⟩ := ih _ hm q b d k2
            exact ⟨a, b, c, d, rfl, rfl, k1, u1, by simpa only [if_neg hc] using u2⟩
      cases new with
      | none =>
        simp only [ordRebuild, ordHalves] at h
        obtain ⟨a, b, c, d, rfl, rfl, -, -, k⟩ := step _ _ h
        exact ⟨trivial, (agA_cap h2 _ _).2 k⟩
      | pair p q =>
        simp only [ordRebuild, ordHalves] at h
        obtain ⟨a, b, c, d, rfl, rfl, k1, k2, k⟩ := step _ _ h
        exact ⟨agO_pair k1 k2, (agA_cap h2 _ _).2 k⟩
      | this =>
        simp only [ordRebuild] at h
        split at h <;> exact absurd h hxy
      | both _ _ =>
        simp only [ordRebuild] at h
        split at h <;> exact absurd h hxy
      | lax _ _ =>
        simp only [ordRebuild] at h
        split at h <;> exact absurd h hxy

theorem lookFold_agr {x y : Noun} : ∀ (l : List Nat) (ned w : NeedOrd), l.foldlM Comp.lookStep ned = some w →
    agO w x y → agO ned x y ∧ ∀ a ∈ l, agA a x y
  | [], ned, w, e, h => by
    have e' : some ned = some w := e
    cases e'
    exact ⟨h, fun a ha => nomatch ha⟩
  | a :: l, ned, w, e, h => by
    rw [List.foldlM_cons] at e
    cases hst : Comp.lookStep ned a with
    | none => rw [hst] at e; cases e
    | some n1 =>
      rw [hst] at e
      have e' : List.foldlM Comp.lookStep n1 l = some w := e
      obtain ⟨k, ks⟩ := lookFold_agr l n1 w e' h
      have key : agO ned x y ∧ agA a x y := by
        unfold Comp.lookStep at hst
        split at hst
        · rename_i h1
          cases hst
          exact ⟨k, agA_le_one (by omega) x y⟩
        · split at hst
          · cases hst
          · cases hst; exact sureLook_agr a ned x y k
      refine ⟨key.1, fun b hb => ?_⟩
      rcases List.mem_cons.1 hb with rfl | hb
      · exact key.2
      · exact ks b hb

/-- **`+look-ord`**: nouns that agree at the shape with its looks made sure agree at the sure need. -/
theorem lookOrd_agr {ned w : NeedOrd} {lok : S} {x y : Noun} (e : lookOrd ned lok = some w) (h : agO w x y) :
    AgrS (⟨ned, lok⟩ : SureO S) x y := by
  unfold lookOrd at e
  obtain ⟨k, ks⟩ := lookFold_agr (looks lok) ned w e h
  exact ⟨k, fun a ha => ks a ((mem_looks _ _).2 ha)⟩

/-- The parts `sh` and `st` of `+lax-ord`: heads that agree at the one and tails that agree at the other make
cells that agree at the shape. -/
theorem laxParts_agr {s : NeedOrd} {a b c d : Noun} (h1 : agO (laxSh s) a c) (h2 : agO (laxSt s) b d) :
    agO s (Noun.cell a b) (Noun.cell c d) := by
  cases s with
  | none => trivial
  | pair p q => exact agO_pair h1 h2
  | lax p q => exact agO_lax h1 h2
  | this =>
    exact cell_eq (agO_whole (laxSh_whole (Or.inl rfl)) h1) (agO_whole (laxSt_whole (Or.inl rfl)) h2)
  | both p q =>
    exact cell_eq (agO_whole (laxSh_whole (Or.inr ⟨p, q, rfl⟩)) h1) (agO_whole (laxSt_whole (Or.inr ⟨p, q, rfl⟩)) h2)

/-- **`+lax-ord`**: nouns that agree at the need of the product of a fork agree at what the blocks past it may
want. -/
theorem laxOrd_agr : ∀ (n : Nat) (s : NeedOrd) (a b : Lay) (x y : Noun), s.size ≤ n → agO (laxOrd s a b) x y →
    agO s x y
  | 0, s, _, _, _, _, hn, _ => by have := size_pos s; omega
  | n + 1, s, a, b, x, y, hn, h => by
    by_cases hxy : x = y
    · exact agO_eq hxy
    rcases laxOrd_cases s a b with e | e | ⟨ha, ta, hb, tb, -, -, z1, z2, e⟩ | ⟨a', b', -, -, -, -, z1, z2, e⟩
    · by_cases hs : s = NeedOrd.none
      · rw [hs]; trivial
      · exact absurd e (laxOrd_ne_none a b hs)
    · rw [e] at h; exact absurd h hxy
    · rw [e] at h
      rcases h with h | ⟨x1, x2, y1, y2, rfl, rfl, k1, k2⟩
      · exact absurd h hxy
      · exact laxParts_agr (laxOrd_agr n _ _ _ _ _ (by omega) k1) (laxOrd_agr n _ _ _ _ _ (by omega) k2)
    · rw [e] at h
      rcases h with h | ⟨x1, x2, y1, y2, rfl, rfl, k1, k2⟩
      · exact absurd h hxy
      · exact laxParts_agr (laxOrd_agr n _ _ _ _ _ (by omega) k1) (laxOrd_agr n _ _ _ _ _ (by omega) k2)

theorem lazeWantEnts_agr {x y : Noun} : ∀ (es : List (LazeEnt S)) (acc w : NeedOrd),
    (∀ e ∈ es, NormO e.sure.ned) → NormO acc → lazeWantEnts es acc = some w → agO w x y →
    agO acc x y ∧ ∀ e ∈ es, AgrS e.sure x y
  | [], acc, w, _, _, e, h => by
    simp only [lazeWantEnts, Option.some.injEq] at e
    subst e
    exact ⟨h, fun e he => nomatch he⟩
  | en :: rest, acc, w, hn, ha, e, h => by
    simp only [lazeWantEnts] at e
    cases hl : lookOrd en.sure.ned en.sure.lok with
    | none => rw [hl] at e; cases e
    | some we =>
      rw [hl] at e
      simp only [Option.bind_some] at e
      have nwe := normO_lookOrd hl (hn en List.mem_cons_self)
      obtain ⟨k, ks⟩ := lazeWantEnts_agr rest (uniOrd acc we) w (fun e he => hn e (List.mem_cons_of_mem _ he))
        (normO_uni ha nwe) e h
      obtain ⟨k1, k2⟩ := agO_uni ha nwe k
      refine ⟨k1, fun e he => ?_⟩
      rcases List.mem_cons.1 he with rfl | he
      · exact lookOrd_agr hl k2
      · exact ks e he

/-- **`+laze-lerf`**: nouns that agree at the need it gives for the product of a fork agree at the goal of the
fork: at its sure need and at every entry. -/
theorem lazeLerf_agr {sofs : S} {laz l : Laze S} {q r : Nomm} {x y : Noun}
    (e : lazeLerf sofs laz q r = some (some l)) (hn : NormO laz.sure.ned)
    (hne : ∀ en ∈ laz.ents, NormO en.sure.ned) (h : AgrL l x y) : AgrL laz x y := by
  unfold lazeLerf at e
  simp only at e
  cases hw : lazeWant (⟨SureO.bunt, laz.ents⟩ : Laze S) with
  | none => rw [hw] at e; cases e
  | some w =>
    rw [hw] at e
    simp only [Option.bind_some] at e
    cases ha : layOf q Lay.p with
    | none => rw [ha] at e; cases e
    | some a =>
      rw [ha] at e
      simp only [Option.bind_some] at e
      cases hb : layOf r Lay.p with
      | none => rw [hb] at e; cases e
      | some b =>
        rw [hb] at e
        simp only [Option.bind_some] at e
        obtain ⟨ok, -, e⟩ := Option.map_eq_some_iff.1 e
        split at e
        · cases e
        · simp only [Option.some.injEq] at e
          subst e
          have nlo : NormO (laxOrd w a b) := normO_of_allocO _ (laxOrd_alloc _ w a b (Nat.le_refl _))
          obtain ⟨k1, k2⟩ := agO_uni hn nlo h.1.1
          have kw := laxOrd_agr _ w a b x y (Nat.le_refl _) k2
          refine ⟨⟨k1, h.1.2⟩, ?_⟩
          unfold lazeWant at hw
          cases h0 : lookOrd (SureO.bunt : SureO S).ned (SureO.bunt : SureO S).lok with
          | none => rw [h0] at hw; cases hw
          | some acc =>
            rw [h0] at hw
            simp only [Option.bind_some] at hw
            exact (lazeWantEnts_agr laz.ents acc w hne (normO_lookOrd h0 (by simp [SureO.bunt, NormO])) hw kw).2

/-! ## 9. `+laze-copy` -/

/-- The entries that are not soft have one sure need for an identifier. -/
def KeyFn (sofs : S) (es : List (LazeEnt S)) : Prop :=
  ∀ e1 ∈ es, ∀ e2 ∈ es, e1.o = e2.o → sofsHas sofs e1.o = false → e1.sure = e2.sure

theorem lastE_some {sec : List (LazeEnt S)} {e2 : LazeEnt S} (h : e2 ∈ sec) :
    ∃ m, lastE sec e2.o = some m ∧ m ∈ sec ∧ m.o = e2.o := by
  unfold lastE
  have hne : sec.filter (fun e => e.o == e2.o) ≠ [] := by
    intro c
    have : e2 ∈ sec.filter (fun e => e.o == e2.o) := List.mem_filter.2 ⟨h, by simp⟩
    rw [c] at this; cases this
  cases hg : (sec.filter fun e => e.o == e2.o).getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.1 hg) hne
  | some m =>
    have hm := List.mem_filter.1 (mem_of_getLast _ _ hg)
    exact ⟨m, rfl, hm.1, by simpa using hm.2⟩

theorem lastE_mem {sec : List (LazeEnt S)} {o : Nat} {m : LazeEnt S} (h : lastE sec o = some m) : m ∈ sec :=
  (List.mem_filter.1 (mem_of_getLast _ _ h)).1

theorem agrS_uni {a b : SureO S} {x y : Noun} (na : NormO a.ned) (nb : NormO b.ned)
    (h : AgrS (⟨uniOrd a.ned b.ned, HoonSet.uni a.lok b.lok⟩ : SureO S) x y) : AgrS a x y ∧ AgrS b x y := by
  obtain ⟨k1, k2⟩ := agO_uni na nb h.1
  exact ⟨⟨k1, fun m hm => h.2 m ((HoonSet.mem_uni _ _ _).2 (Or.inl hm))⟩,
    ⟨k2, fun m hm => h.2 m ((HoonSet.mem_uni _ _ _).2 (Or.inr hm))⟩⟩

/-- **`+laze-copy`**: nouns that agree at the union of two `laze`s agree at both, where the shapes are normal
and the entries of the second that are not soft have one sure need for an identifier. -/
theorem lazeCopy_agr {sofs : S} {l1 l2 l : Laze S} {x y : Noun} (e : lazeCopy sofs l1 l2 = some l)
    (n1 : NormO l1.sure.ned) (n2 : NormO l2.sure.ned) (ne1 : ∀ en ∈ l1.ents, NormO en.sure.ned)
    (ne2 : ∀ en ∈ l2.ents, NormO en.sure.ned) (hk : KeyFn sofs l2.ents) (h : AgrL l x y) :
    AgrL l1 x y ∧ AgrL l2 x y := by
  unfold lazeCopy at e
  simp only at e
  split at e
  · rename_i hem
    cases e
    obtain ⟨k1, k2⟩ := agrS_uni n1 n2 h.1
    refine ⟨⟨k1, h.2⟩, ⟨k2, fun en hen => ?_⟩⟩
    rw [List.isEmpty_iff.1 hem] at hen; cases hen
  · split at e
    · rename_i hem
      cases e
      obtain ⟨k1, k2⟩ := agrS_uni n1 n2 h.1
      refine ⟨⟨k1, fun en hen => ?_⟩, ⟨k2, h.2⟩⟩
      rw [List.isEmpty_iff.1 hem] at hen; cases hen
    · obtain ⟨merged, hm, e⟩ := Option.map_eq_some_iff.1 e
      cases e
      obtain ⟨k1, k2⟩ := agrS_uni n1 n2 h.1
      have hfirst : ∀ en ∈ l1.ents, AgrS en.sure x y ∧
          (sofsHas sofs en.o = false → ∀ m, lastE l2.ents en.o = some m → AgrS m.sure x y) := by
        intro en hen
        obtain ⟨e', he', hme⟩ := Formalization.SkaModel.Total.mapM_mem _ _ _ hm en hen
        have hag := h.2 e' (List.mem_append_left _ he')
        unfold lazeMergeEnt at hme
        split at hme
        · rename_i hsf
          cases hme
          exact ⟨hag, fun c => by rw [hsf] at c; cases c⟩
        · split at hme
          · rename_i hl
            cases hme
            exact ⟨hag, fun _ m hm' => by rw [hl] at hm'; cases hm'⟩
          · rename_i m hl
            split at hme
            · cases hme
            · simp only [lazeEntNe] at hme
              split at hme
              · cases hme
              · cases hme
                obtain ⟨u1, u2⟩ := agrS_uni (ne1 en hen) (ne2 m (lastE_mem hl)) hag
                exact ⟨u1, fun _ m' hm' => by rw [hl] at hm'; cases hm'; exact u2⟩
      refine ⟨⟨k1, fun en hen => (hfirst en hen).1⟩, ⟨k2, fun e2 he2 => ?_⟩⟩
      by_cases hkeep : (!((l1.ents.any fun x => x.o == e2.o) && !sofsHas sofs e2.o)) = true
      · exact h.2 e2 (List.mem_append_right _ (List.mem_filter.2 ⟨he2, hkeep⟩))
      · simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, List.any_eq_true, beq_iff_eq,
          Bool.not_eq_true'] at hkeep
        obtain ⟨⟨en, hen, heo⟩, hsf⟩ := hkeep
        obtain ⟨m, hl, hmm, hmo⟩ := lastE_some he2
        have hs : m.sure = e2.sure := hk m hmm e2 he2 hmo (by rw [hmo]; exact hsf)
        rw [← hs]
        exact (hfirst en hen).2 (by rw [heo]; exact hsf) m (by rw [heo]; exact hl)

/-! ## 10. The arms that move sure needs into entries -/

/-- Opening a bind of the monad of `+run-shape`. -/
theorem smInv {α β : Type} {m : SM S α} {f : α → SM S β} {st : Comp.RSt S} {r : β × Comp.RSt S}
    (h : (m >>= f) st = some r) : ∃ a st1, m st = some (a, st1) ∧ f a st1 = some r := by
  have h' : (m st).bind (fun p => f p.1 p.2) = some r := h
  cases hx : m st with
  | none => rw [hx] at h'; cases h'
  | some p => rw [hx] at h'; exact ⟨p.1, p.2, rfl, h'⟩

theorem lazeSide_agr {f : Nat} {yy : Bool} {o : Nat} {laz : Laze S} {x y : Noun}
    (h : ∀ e ∈ lazeSide f yy o laz, AgrS e.sure x y) : AgrL laz x y := by
  unfold lazeSide at h
  refine ⟨agrS_entIf (o := o) (w := [(f, yy)]) fun e he => h e (List.mem_append_left _ he), fun e he => ?_⟩
  exact h { e with way := (f, yy) :: e.way } (List.mem_append_right _ (List.mem_map.2 ⟨e, he, rfl⟩))

/-- **`+laze-sect`** keeps every piece of both sides. -/
theorem lazeSect_agr {l0 l1 l : Laze S} {st st' : Comp.RSt S} {x y : Noun} (e : lazeSect l0 l1 st = some (l, st'))
    (h : AgrL l x y) : AgrL l0 x y ∧ AgrL l1 x y := by
  have e' : some ((⟨SureO.bunt, lazeSide st.idg true st.idg l0 ++ lazeSide st.idg false (st.idg + 1) l1⟩ : Laze S),
      ({ idg := st.idg + 1 + 1, sofs := st.sofs } : Comp.RSt S)) = some (l, st') := e
  cases e'
  exact ⟨lazeSide_agr fun e he => h.2 e (List.mem_append_left _ he),
    lazeSide_agr fun e he => h.2 e (List.mem_append_right _ he)⟩

/-- **`+laze-past`** keeps every piece. -/
theorem lazePast_agr {env : ShapeEnv} {laz l : Laze S} {nom : Nomm} {st st' : Comp.RSt S} {x y : Noun}
    (e : lazePast env laz nom st = some (l, st')) (h : AgrL l x y) : AgrL laz x y := by
  unfold lazePast at e
  split at e
  · cases e; exact h
  · obtain ⟨hh, st1, -, e⟩ := smInv e
    split at e
    · cases e; exact h
    · have e' : some ((⟨SureO.bunt, ⟨st1.idg, [], laz.sure⟩ :: laz.ents⟩ : Laze S),
          ({ st1 with idg := st1.idg + 1 } : Comp.RSt S)) = some (l, st') := e
      cases e'
      exact ⟨h.2 _ List.mem_cons_self, fun en hen => h.2 en (List.mem_cons_of_mem _ hen)⟩

/-- **`+laze-past-if`** keeps every piece. -/
theorem lazePastIf_agr {env : ShapeEnv} {laz l : Laze S} {nom : Nomm} {st st' : Comp.RSt S} {x y : Noun}
    (e : lazePastIf env laz nom st = some (l, st')) (h : AgrL l x y) : AgrL laz x y := by
  unfold lazePastIf at e
  obtain ⟨keep, st1, -, e⟩ := smInv e
  split at e
  · cases e; exact h
  · obtain ⟨i, st2, -, e⟩ := smInv e
    obtain ⟨en, st3, he, e⟩ := smInv e
    cases e
    simp only [shLiftS, lazeEntNe] at he
    split at he
    · cases he
    · cases he
      exact ⟨h.2 _ List.mem_cons_self, fun en hen => h.2 en (List.mem_cons_of_mem _ hen)⟩

/-- **`+laze-bound`** keeps every piece. -/
theorem lazeBound_agr {i : Nat} {laz : Laze S} {x y : Noun} (h : AgrL (lazeBound i laz) x y) : AgrL laz x y :=
  ⟨agrS_entIf (o := i) (w := []) fun e he => h.2 e (List.mem_append_left _ he),
    fun e he => h.2 e (List.mem_append_right _ he)⟩

theorem lazeCopyM_eq {l1 l2 l : Laze S} {st st' : Comp.RSt S} (e : lazeCopyM l1 l2 st = some (l, st')) :
    lazeCopy st.sofs l1 l2 = some l ∧ st' = st := by
  have e' : (lazeCopy st.sofs l1 l2).map (·, st) = some (l, st') := e
  obtain ⟨l', hl, e2⟩ := Option.map_eq_some_iff.1 e'
  cases e2
  exact ⟨hl, rfl⟩

#print axioms agO_uni
#print axioms lazeSplit_agr
#print axioms lazeFrom_agr
#print axioms lazeInto_agr
#print axioms lazeLerf_agr
#print axioms lazeCopy_agr
#print axioms lazeSect_agr
#print axioms lazePast_agr
#print axioms lazePastIf_agr

end Drv
end Formalization.SkaModel.RunSpec
