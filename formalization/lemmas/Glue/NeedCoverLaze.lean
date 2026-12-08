import lemmas.Glue.NeedCover
import lemmas.Ska.SockFacts
import lemmas.Ska.CompTopOK
import lemmas.Ska.ShapeColAlgFix

/-! # What a laze says of two subjects, and the may need at the top (track SR5, README Gaps 38)

The induction over `runShape` (track SR3 7.2) needs a meaning of a laze at an inner nomm, where the
looks are not yet resolved against the sock.  **`LzHolds l x y`**: two nouns `x`, `y` differ only where
the laze `l` reads nothing, at every node (the sure need by `Diff`, each look `a` by **`LookHolds`**:
down the path to `a` one noun or two cells), every side of every fork and every bond.

* `diff_uniOrd`: the union reads at least each side (no normality needed); `diff_sureLook`: a look made
  sure by `+sure-of` keeps the need and gives the look.
* **`lzHolds_of_may`** (the top bridge): at two subjects of the sock, `Diff` at the may need
  (`lazeMay l (sockCape k)`) gives `LzHolds l`.  A look inside the sock's cape holds by the sock.
-/

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Comp Compiler

/-! ## 1. `Diff` facts -/

theorem diff_of_eq {n : NeedOrd} {x y : Noun} (h : x = y) : Diff n x y := by
  subst h; exact diff_refl n x

/-- A whole need (`%this`, `%both`) asks the same noun. -/
theorem eq_of_diff_whole {n : NeedOrd} {x y : Noun} (hw : ∀ p q, n ≠ NeedOrd.pair p q)
    (hn : n ≠ NeedOrd.none) (h : Diff n x y) : x = y := by
  cases n with
  | pair p q => exact absurd rfl (hw p q)
  | both _ _ => exact h
  | this => exact h
  | none => exact absurd rfl hn

theorem uniBoth_whole' (a b : NeedOrd) : (∀ p q, uniBoth a b ≠ NeedOrd.pair p q) ∧ uniBoth a b ≠ NeedOrd.none := by
  unfold uniBoth
  cases consOrd a b <;> simp

theorem consOrd_eq_none {a b : NeedOrd} (h : consOrd a b = NeedOrd.none) : a = NeedOrd.none ∧ b = NeedOrd.none := by
  unfold consOrd at h
  by_cases e : a = NeedOrd.none ∧ b = NeedOrd.none
  · exact e
  · rw [if_neg e] at h; cases h

theorem uniOrd_eq_none : ∀ {a b : NeedOrd}, uniOrd a b = NeedOrd.none → a = NeedOrd.none ∧ b = NeedOrd.none
  | a, b, h => by
    by_cases e : a = b
    · subst e; unfold uniOrd at h; rw [if_pos rfl] at h; exact ⟨h, h⟩
    · unfold uniOrd at h
      rw [if_neg e] at h
      cases a <;> cases b <;> (try dsimp only at h) <;>
        first | exact absurd rfl e | cases h | exact absurd h (uniBoth_whole' _ _).2 | skip
      · rename_i p q p' q'
        obtain ⟨h1, h2⟩ := consOrd_eq_none h
        obtain ⟨rfl, rfl⟩ := uniOrd_eq_none h1
        obtain ⟨rfl, rfl⟩ := uniOrd_eq_none h2
        exact absurd rfl e

/-- **The union reads at least each side.** -/
theorem diff_uniOrd : ∀ (a b : NeedOrd) {x y : Noun}, Diff (uniOrd a b) x y → Diff a x y ∧ Diff b x y
  | a, b, x, y, h => by
    by_cases e : a = b
    · subst e; unfold uniOrd at h; rw [if_pos rfl] at h; exact ⟨h, h⟩
    · unfold uniOrd at h
      rw [if_neg e] at h
      have hb : ∀ u v, Diff (uniBoth u v) x y → x = y := fun u v hd =>
        eq_of_diff_whole (uniBoth_whole' u v).1 (uniBoth_whole' u v).2 hd
      cases a with
      | none => exact ⟨trivial, by cases b <;> exact h⟩
      | this =>
        cases b with
        | none => exact ⟨h, trivial⟩
        | this => exact absurd rfl e
        | both _ _ => have := (h : x = y); exact ⟨this, diff_of_eq this⟩
        | pair _ _ => have := (h : x = y); exact ⟨this, diff_of_eq this⟩
      | both h1 t1 =>
        cases b with
        | none => exact ⟨h, trivial⟩
        | this => have := (h : x = y); exact ⟨this, diff_of_eq this⟩
        | both _ _ => have := hb _ _ h; exact ⟨this, diff_of_eq this⟩
        | pair _ _ => have := hb _ _ h; exact ⟨this, diff_of_eq this⟩
      | pair p q =>
        cases b with
        | none => exact ⟨h, trivial⟩
        | this => have := (h : x = y); exact ⟨diff_of_eq this, this⟩
        | both _ _ => have := hb _ _ h; exact ⟨diff_of_eq this, diff_of_eq this⟩
        | pair p' q' =>
          by_cases ec : uniOrd p p' = NeedOrd.none ∧ uniOrd q q' = NeedOrd.none
          · obtain ⟨h1, h2⟩ := ec
            obtain ⟨rfl, rfl⟩ := uniOrd_eq_none h1
            obtain ⟨rfl, rfl⟩ := uniOrd_eq_none h2
            exact absurd rfl e
          · simp only [consOrd, if_neg ec] at h
            rcases h with h | ⟨x1, x2, y1, y2, rfl, rfl, d1, d2⟩
            · exact ⟨diff_of_eq h, diff_of_eq h⟩
            · obtain ⟨a1, b1⟩ := diff_uniOrd p p' d1
              obtain ⟨a2, b2⟩ := diff_uniOrd q q' d2
              exact ⟨Or.inr ⟨_, _, _, _, rfl, rfl, a1, a2⟩, Or.inr ⟨_, _, _, _, rfl, rfl, b1, b2⟩⟩

/-! ## 2. Looks -/

/-- The need of a look at `a`: cells (or one noun) down the path to `a`, nothing at `a`. -/
def pathNeed (a : Nat) : NeedOrd :=
  if a ≤ 1 then NeedOrd.none
  else if cap a = 2 then NeedOrd.pair (pathNeed (mas a)) NeedOrd.none
  else NeedOrd.pair NeedOrd.none (pathNeed (mas a))
termination_by a
decreasing_by all_goals exact mas_lt a (by omega)

/-- **A look at `a` holds**: down the path to `a` the two nouns are one noun or two cells (so every axis
on the path, `a` included, is in both or in neither). -/
def LookHolds (a : Nat) (x y : Noun) : Prop := Diff (pathNeed a) x y

theorem lookHolds_of_eq {a : Nat} {x y : Noun} (h : x = y) : LookHolds a x y := diff_of_eq h

theorem pathNeed_le_one {a : Nat} (ha : a ≤ 1) : pathNeed a = NeedOrd.none := by
  rw [pathNeed, if_pos ha]

theorem pathNeed_two {a : Nat} (ha : 2 ≤ a) : pathNeed a =
    if cap a = 2 then NeedOrd.pair (pathNeed (mas a)) NeedOrd.none
    else NeedOrd.pair NeedOrd.none (pathNeed (mas a)) := by
  rw [pathNeed, if_neg (by omega)]

/-- A look at `a ≥ 2` of two cells is the look at `mas a` of the halves `cap a` picks. -/
theorem lookHolds_cell {a : Nat} (ha : 2 ≤ a) {x1 x2 y1 y2 : Noun}
    (h : LookHolds (mas a) (if cap a = 2 then x1 else x2) (if cap a = 2 then y1 else y2)) :
    LookHolds a (C x1 x2) (C y1 y2) := by
  unfold LookHolds
  rw [pathNeed_two ha]
  by_cases hc : cap a = 2
  · rw [if_pos hc]; rw [if_pos hc, if_pos hc] at h
    exact Or.inr ⟨_, _, _, _, rfl, rfl, h, trivial⟩
  · rw [if_neg hc]; rw [if_neg hc, if_neg hc] at h
    exact Or.inr ⟨_, _, _, _, rfl, rfl, trivial, h⟩

/-- And back. -/
theorem lookHolds_halves {a : Nat} (ha : 2 ≤ a) {x y : Noun} (h : LookHolds a x y) :
    x = y ∨ ∃ x1 x2 y1 y2, x = C x1 x2 ∧ y = C y1 y2 ∧
      LookHolds (mas a) (if cap a = 2 then x1 else x2) (if cap a = 2 then y1 else y2) := by
  unfold LookHolds at h
  rw [pathNeed_two ha] at h
  by_cases hc : cap a = 2
  · rw [if_pos hc] at h
    rcases h with h | ⟨x1, x2, y1, y2, rfl, rfl, d1, _⟩
    · exact Or.inl h
    · exact Or.inr ⟨x1, x2, y1, y2, rfl, rfl, by rw [if_pos hc, if_pos hc]; exact d1⟩
  · rw [if_neg hc] at h
    rcases h with h | ⟨x1, x2, y1, y2, rfl, rfl, _, d2⟩
    · exact Or.inl h
    · exact Or.inr ⟨x1, x2, y1, y2, rfl, rfl, by rw [if_neg hc, if_neg hc]; exact d2⟩

/-- `+sure-of`'s trap never gives `%none` (on any need: `sureLook_ne_none` of `Ska/CollapseCover.lean`
without its normality). -/
theorem sureLook_nonempty : ∀ (a : Nat) (n : NeedOrd), sureLook a n ≠ NeedOrd.none
  | a, n => by
    by_cases ha : a ≤ 1
    · rw [sureLook, dif_pos ha]
      by_cases e : n = NeedOrd.none
      · simp [e]
      · simp [e]
    · rw [sureLook, dif_neg ha]
      have ih := sureLook_nonempty (mas a)
      have hc : ∀ X, X ≠ NeedOrd.none → ordRebuild n X ≠ NeedOrd.none := by
        intro X hX
        cases n <;> simp only [ordRebuild] <;> first | exact hX | (cases X <;> simp)
      apply hc
      by_cases c : cap a = 2
      · simp only [c, if_true, consOrd, ih, false_and, if_false]; simp
      · simp only [c, if_false, consOrd, ih, and_false, if_false]; simp
termination_by a => a
decreasing_by all_goals exact mas_lt a (by omega)

/-- **A look made sure keeps the need and holds** (`+sure-of`'s trap). -/
theorem diff_sureLook : ∀ (a : Nat) (new : NeedOrd) {x y : Noun}, Diff (sureLook a new) x y →
    Diff new x y ∧ LookHolds a x y
  | a, new, x, y, h => by
    by_cases ha : a ≤ 1
    · rw [sureLook, dif_pos ha] at h
      refine ⟨?_, by unfold LookHolds; rw [pathNeed_le_one ha]; trivial⟩
      by_cases e : new = NeedOrd.none
      · rw [e]; trivial
      · rw [if_neg e] at h; exact h
    · have h2 : 2 ≤ a := by omega
      rw [sureLook, dif_neg ha] at h
      have whole : ∀ X, (new = NeedOrd.this ∨ ∃ p q, new = NeedOrd.both p q) →
          Diff (ordRebuild new X) x y → x = y := by
        intro X hw hd
        rcases hw with rfl | ⟨p, q, rfl⟩ <;>
        · simp only [ordRebuild] at hd
          cases X <;> exact hd
      cases new with
      | this =>
        have := whole _ (Or.inl rfl) h
        exact ⟨diff_of_eq this, lookHolds_of_eq this⟩
      | both p q =>
        have := whole _ (Or.inr ⟨p, q, rfl⟩) h
        exact ⟨diff_of_eq this, lookHolds_of_eq this⟩
      | none =>
        simp only [ordRebuild, ordHalves] at h
        refine ⟨trivial, ?_⟩
        by_cases hc : cap a = 2
        · rw [if_pos hc] at h
          simp only [consOrd, sureLook_nonempty, false_and, if_false] at h
          rcases h with h | ⟨x1, x2, y1, y2, rfl, rfl, d1, _⟩
          · exact lookHolds_of_eq h
          · exact lookHolds_cell h2 (by rw [if_pos hc, if_pos hc]; exact (diff_sureLook (mas a) _ d1).2)
        · rw [if_neg hc] at h
          simp only [consOrd, sureLook_nonempty, and_false, if_false] at h
          rcases h with h | ⟨x1, x2, y1, y2, rfl, rfl, _, d2⟩
          · exact lookHolds_of_eq h
          · exact lookHolds_cell h2 (by rw [if_neg hc, if_neg hc]; exact (diff_sureLook (mas a) _ d2).2)
      | pair p q =>
        simp only [ordRebuild, ordHalves] at h
        by_cases hc : cap a = 2
        · rw [if_pos hc] at h
          simp only [consOrd, sureLook_nonempty, false_and, if_false] at h
          rcases h with h | ⟨x1, x2, y1, y2, rfl, rfl, d1, d2⟩
          · exact ⟨diff_of_eq h, lookHolds_of_eq h⟩
          · obtain ⟨e1, l1⟩ := diff_sureLook (mas a) p d1
            exact ⟨Or.inr ⟨_, _, _, _, rfl, rfl, e1, d2⟩,
              lookHolds_cell h2 (by rw [if_pos hc, if_pos hc]; exact l1)⟩
        · rw [if_neg hc] at h
          simp only [consOrd, sureLook_nonempty, and_false, if_false] at h
          rcases h with h | ⟨x1, x2, y1, y2, rfl, rfl, d1, d2⟩
          · exact ⟨diff_of_eq h, lookHolds_of_eq h⟩
          · obtain ⟨e2, l2⟩ := diff_sureLook (mas a) q d2
            exact ⟨Or.inr ⟨_, _, _, _, rfl, rfl, d1, e2⟩,
              lookHolds_cell h2 (by rw [if_neg hc, if_neg hc]; exact l2)⟩
termination_by a => a
decreasing_by all_goals exact mas_lt a (by omega)

/-- A look at `1` holds of any two nouns. -/
theorem lookHolds_one (x y : Noun) : LookHolds 1 x y := by
  unfold LookHolds; rw [pathNeed_le_one (Nat.le_refl 1)]; trivial

/-- **A look inside a normal cape holds of two nouns that fit it.** -/
theorem lookHolds_of_cape : ∀ (a : Nat) {c : Cape} {d x y : Noun}, CapeNorm c →
    FitsCape c d x → FitsCape c d y → axeInCape a c = true → LookHolds a x y
  | a, c, d, x, y, hn, hx, hy, hc => by
    by_cases ha : a ≤ 1
    · unfold LookHolds; rw [pathNeed_le_one ha]; trivial
    · have h2 : 2 ≤ a := by omega
      cases c with
      | yes => rw [axeInCape_yes h2] at hc; cases hc
      | no => rw [axeInCape_no h2] at hc; cases hc
      | cell h t =>
        rw [axeInCape_cell h2] at hc
        obtain ⟨hnn, hnh, hnt⟩ := hn
        rcases hx with hx | ⟨dh, dt, xh, xt, rfl, rfl, fxh, fxt⟩
        · rw [hnn] at hx; cases hx
        rcases hy with hy | ⟨dh', dt', yh, yt, ed, rfl, fyh, fyt⟩
        · rw [hnn] at hy; cases hy
        cases ed
        apply lookHolds_cell h2
        by_cases hk : cap a = 2
        · rw [if_pos hk] at hc ⊢; rw [if_pos hk]
          exact lookHolds_of_cape (mas a) hnh fxh fyh hc
        · rw [if_neg hk] at hc ⊢; rw [if_neg hk]
          exact lookHolds_of_cape (mas a) hnt fxt fyt hc
termination_by a => a
decreasing_by all_goals exact mas_lt a (by omega)

/-- **`+sure-of` keeps the need and every look** (outside the cape by `diff_sureLook`, inside by the
cape). -/
theorem diff_sureFold {less : Cape} {d x y : Noun} (hn : CapeNorm less) (hx : FitsCape less d x)
    (hy : FitsCape less d y) : ∀ (l : List Nat) (ned s : NeedOrd),
    l.foldlM (fun new axe => sureStepS less new axe) ned = some s → Diff s x y →
    Diff ned x y ∧ ∀ a ∈ l, LookHolds a x y
  | [], ned, s, h, hd => by
    simp only [List.foldlM_nil] at h
    cases h
    exact ⟨hd, fun a ha => by cases ha⟩
  | a :: r, ned, s, h, hd => by
    simp only [List.foldlM_cons] at h
    cases e : sureStepS less ned a with
    | none => rw [e] at h; cases h
    | some n' =>
      rw [e] at h
      obtain ⟨d', hr⟩ := diff_sureFold hn hx hy r n' s h hd
      have hstep : Diff ned x y ∧ LookHolds a x y := by
        unfold sureStepS at e
        by_cases h1 : a = 1
        · rw [if_pos h1] at e
          cases e
          subst h1
          exact ⟨d', lookHolds_one x y⟩
        · rw [if_neg h1] at e
          unfold axeInLessCape at e
          by_cases h0 : a = 0
          · rw [if_pos h0] at e; cases e
          · rw [if_neg h0] at e
            simp only [Option.map_some, Option.some.injEq] at e
            by_cases hin : axeInCape a less = true
            · rw [if_pos hin] at e
              subst e
              exact ⟨d', lookHolds_of_cape a hn hx hy hin⟩
            · rw [if_neg hin] at e
              subst e
              exact diff_sureLook a ned d'
      refine ⟨hstep.1, fun b hb => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hstep.2
      · exact hr b hb

/-! ## 3. A laze holds of two nouns -/

section
variable {S : Type} [HoonSet S]

/-- **A sure need with its looks holds of two nouns.** -/
def SureHolds (s : SureO S) (x y : Noun) : Prop :=
  Diff s.ned x y ∧ ∀ a ∈ HoonSet.toList s.lok, LookHolds a x y

mutual
/-- **A laze holds of two nouns**: every node, every side of every fork, every bond. -/
def LzHolds : Laze S → Noun → Noun → Prop
  | Laze.mk s f b, x, y => SureHolds s x y ∧ LzHoldsF f x y ∧ LzHoldsB b x y
def LzHoldsF : List ((Nat × Laze S) × (Nat × Laze S)) → Noun → Noun → Prop
  | [], _, _ => True
  | ((_, a), (_, c)) :: r, x, y => LzHolds a x y ∧ LzHolds c x y ∧ LzHoldsF r x y
def LzHoldsB : List (Nat × Laze S) → Noun → Noun → Prop
  | [], _, _ => True
  | (_, a) :: r, x, y => LzHolds a x y ∧ LzHoldsB r x y
end

mutual
/-- The same on a `need-inter1`. -/
def I1Holds : I1 S → Noun → Noun → Prop
  | I1.mk ned lok fk, x, y => Diff ned x y ∧ (∀ a ∈ HoonSet.toList lok, LookHolds a x y) ∧ I1HoldsF fk x y
def I1HoldsF : List (I1 S × I1 S) → Noun → Noun → Prop
  | [], _, _ => True
  | (a, c) :: r, x, y => I1Holds a x y ∧ I1Holds c x y ∧ I1HoldsF r x y
end

theorem i1HoldsF_append {x y : Noun} : ∀ (f g : List (I1 S × I1 S)),
    I1HoldsF (f ++ g) x y → I1HoldsF f x y ∧ I1HoldsF g x y
  | [], g, h => ⟨trivial, h⟩
  | (a, c) :: r, g, h => by
    simp only [List.cons_append, I1HoldsF] at h ⊢
    exact ⟨⟨h.1, h.2.1, (i1HoldsF_append r g h.2.2).1⟩, (i1HoldsF_append r g h.2.2).2⟩

mutual
/-- **The may need covers every sure need of the tree.** -/
theorem diff_mayGo {x y : Noun} : ∀ (t : I2), Diff (mayGo t) x y → I2.All (fun s => Diff s x y) t
  | I2.mk s f, h => diff_mayF f s h
theorem diff_mayF {x y : Noun} : ∀ (f : List (I2 × I2)) (acc : NeedOrd), Diff (mayF f acc) x y →
    Diff acc x y ∧ I2.AllF (fun s => Diff s x y) f
  | [], acc, h => ⟨h, trivial⟩
  | (a, c) :: r, acc, h => by
    simp only [mayF] at h
    obtain ⟨h1, hr⟩ := diff_mayF r _ h
    obtain ⟨h2, hc⟩ := diff_uniOrd _ _ h1
    obtain ⟨h3, ha⟩ := diff_uniOrd _ _ h2
    exact ⟨h3, diff_mayGo a ha, diff_mayGo c hc, hr⟩
end

mutual
/-- **`+inter1-to-inter2` keeps what an `I1` says** at two nouns of a normal cape. -/
theorem i1Holds_of_i12 {less : Cape} {d x y : Noun} (hn : CapeNorm less) (hx : FitsCape less d x)
    (hy : FitsCape less d y) : ∀ (i : I1 S) (t : I2), i12 less i = some t →
    I2.All (fun s => Diff s x y) t → I1Holds i x y
  | I1.mk ned lok fk, t, h, hA => by
    simp only [i12] at h
    cases e : sureOfS ned lok less with
    | none => rw [e] at h; cases h
    | some s =>
      rw [e] at h
      cases ef : i12Forks less fk with
      | none => simp [ef] at h
      | some f =>
        simp only [ef, Option.bind_some, Option.map_some, Option.some.injEq] at h
        subst h
        obtain ⟨hs, hf⟩ := hA
        obtain ⟨d1, l1⟩ := diff_sureFold hn hx hy _ ned s e hs
        exact ⟨d1, l1, i1HoldsF_of_i12 hn hx hy fk f ef hf⟩
theorem i1HoldsF_of_i12 {less : Cape} {d x y : Noun} (hn : CapeNorm less) (hx : FitsCape less d x)
    (hy : FitsCape less d y) : ∀ (fk : List (I1 S × I1 S)) (f : List (I2 × I2)), i12Forks less fk = some f →
    I2.AllF (fun s => Diff s x y) f → I1HoldsF fk x y
  | [], _, _, _ => trivial
  | (a, c) :: r, f, h, hA => by
    simp only [i12Forks] at h
    cases ea : i12 less a with
    | none => rw [ea] at h; cases h
    | some a' =>
      rw [ea] at h
      cases ec : i12 less c with
      | none => simp [ec] at h
      | some c' =>
        cases er : i12Forks less r with
        | none => simp [ec, er] at h
        | some r' =>
          simp only [ec, er, Option.bind_some, Option.map_some, Option.some.injEq] at h
          subst h
          obtain ⟨ha, hc, hr⟩ := hA
          exact ⟨i1Holds_of_i12 hn hx hy a a' ea ha, i1Holds_of_i12 hn hx hy c c' ec hc,
            i1HoldsF_of_i12 hn hx hy r r' er hr⟩
end

/-- What `+laze-to-inter1`'s roll over the bonds keeps. -/
theorem i1Holds_bonds {x y : Noun} : ∀ (b : List (Nat × Laze S)) (ned : NeedOrd) (lok : S)
    (fk : List (I1 S × I1 S)), I1Holds (lazeToI1B b ned lok fk) x y →
    (Diff ned x y ∧ (∀ a ∈ HoonSet.toList lok, LookHolds a x y) ∧ I1HoldsF fk x y) ∧
      ∀ e ∈ b, I1Holds (lazeToI1 e.2) x y
  | [], ned, lok, fk, h => by
    simp only [lazeToI1B, I1Holds] at h
    exact ⟨h, fun e he => by cases he⟩
  | (o, i) :: r, ned, lok, fk, h => by
    simp only [lazeToI1B] at h
    obtain ⟨⟨hd, hl, hf⟩, hr⟩ := i1Holds_bonds r _ _ _ h
    obtain ⟨di, dn⟩ := diff_uniOrd _ _ hd
    obtain ⟨fi, ff⟩ := i1HoldsF_append _ _ hf
    have hi : I1Holds (lazeToI1 i) x y := by
      cases ei : lazeToI1 i with
      | mk n l f =>
        rw [ei] at di fi hl
        exact ⟨di, fun a ha => hl a ((HoonSet.mem_uni _ _ a).mpr (Or.inr ha)), fi⟩
    refine ⟨⟨dn, fun a ha => hl a ((HoonSet.mem_uni _ _ a).mpr (Or.inl ha)), ff⟩, fun e he => ?_⟩
    rcases List.mem_cons.mp he with rfl | he
    · exact hi
    · exact hr e he

mutual
/-- **A laze holds where its `need-inter1` holds.** -/
theorem lzHolds_of_i1 {x y : Noun} : ∀ (l : Laze S), I1Holds (lazeToI1 l) x y → LzHolds l x y
  | Laze.mk s f b, h => by
    simp only [lazeToI1] at h
    obtain ⟨⟨hd, hl, hf⟩, hb⟩ := i1Holds_bonds b s.ned s.lok _ h
    exact ⟨⟨hd, hl⟩, lzHoldsF_of_i1 f hf, lzHoldsB_of_i1 b hb⟩
theorem lzHoldsF_of_i1 {x y : Noun} : ∀ (f : List ((Nat × Laze S) × (Nat × Laze S))),
    I1HoldsF (lazeToI1F f) x y → LzHoldsF f x y
  | [], _ => trivial
  | ((_, a), (_, c)) :: r, h => by
    simp only [lazeToI1F, I1HoldsF] at h
    exact ⟨lzHolds_of_i1 a h.1, lzHolds_of_i1 c h.2.1, lzHoldsF_of_i1 r h.2.2⟩
theorem lzHoldsB_of_i1 {x y : Noun} : ∀ (b : List (Nat × Laze S)),
    (∀ e ∈ b, I1Holds (lazeToI1 e.2) x y) → LzHoldsB b x y
  | [], _ => trivial
  | (o, a) :: r, h =>
    ⟨lzHolds_of_i1 a (h (o, a) (List.mem_cons_self ..)),
      lzHoldsB_of_i1 r (fun e he => h e (List.mem_cons_of_mem _ he))⟩
end

/-- **THE TOP BRIDGE**: at two subjects of a sock with a normal cape, `Diff` at the may need gives
`LzHolds`. -/
theorem lzHolds_of_may {l : Laze S} {k : Sock} {m : NeedOrd} {x y : Noun} (hn : CapeNorm (sockCape k))
    (hm : lazeMay l (sockCape k) = some m) (hd : Diff m x y) (hx : Fits k x) (hy : Fits k y) :
    LzHolds l x y := by
  cases k with
  | void => exact absurd hx id
  | mk c dk =>
    simp only [lazeMay, sockCape] at hm hn
    cases e : i12 c (lazeToI1 l) with
    | none => simp [e] at hm
    | some t =>
      simp only [e, Option.map_some, Option.some.injEq] at hm
      subst hm
      exact lzHolds_of_i1 l (i1Holds_of_i12 hn hx hy _ t e (diff_mayGo t hd))

/-! ## 4. The laze operations: what the result says, the inputs say -/

theorem lzHoldsF_iff {x y : Noun} : ∀ (f : List ((Nat × Laze S) × (Nat × Laze S))),
    LzHoldsF f x y ↔ ∀ e ∈ f, LzHolds e.1.2 x y ∧ LzHolds e.2.2 x y
  | [] => by simp [LzHoldsF]
  | ((_, a), (_, c)) :: r => by
    simp only [LzHoldsF, List.mem_cons, forall_eq_or_imp, lzHoldsF_iff r, and_assoc]

theorem lzHoldsB_iff {x y : Noun} : ∀ (b : List (Nat × Laze S)),
    LzHoldsB b x y ↔ ∀ e ∈ b, LzHolds e.2 x y
  | [] => by simp [LzHoldsB]
  | (_, a) :: r => by
    simp only [LzHoldsB, List.mem_cons, forall_eq_or_imp, lzHoldsB_iff r]

theorem sureHolds_bunt (x y : Noun) : SureHolds (SureO.bunt : SureO S) x y :=
  ⟨trivial, fun a ha => absurd ha (HoonSet.mem_empty a)⟩

theorem lzHolds_noneL (x y : Noun) : LzHolds (noneL : Laze S) x y :=
  ⟨sureHolds_bunt x y, trivial, trivial⟩

theorem lzHolds_nedL {n : NeedOrd} {x y : Noun} : LzHolds (nedL n : Laze S) x y ↔ Diff n x y := by
  simp only [nedL, LzHolds, SureHolds, LzHoldsF, LzHoldsB, and_true]
  exact ⟨fun h => h.1, fun h => ⟨h, fun a ha => absurd ha (HoonSet.mem_empty a)⟩⟩

theorem lzHolds_thisL {x y : Noun} : LzHolds (thisL : Laze S) x y ↔ x = y :=
  lzHolds_nedL (n := NeedOrd.this)

/-- **`+laze-past`**: the laze, or its sure need and forks moved into a new bond. -/
theorem lzHolds_past {env : ShapeEnv} {laz r : Laze S} {nom : Nomm} {st st1 : RSt S} {x y : Noun}
    (e : lazePast env laz nom st = some (r, st1)) (h : LzHolds r x y) : LzHolds laz x y := by
  unfold lazePast at e
  split at e
  · simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at e
    rw [← e.1] at h; exact h
  · simp only [bind, StateT.bind, shLiftS] at e
    cases e1 : hinted env.pure nom with
    | none => rw [e1] at e; cases e
    | some b =>
      rw [e1] at e
      cases b
      · simp only [Option.map_some, Option.bind_some, Bool.not_false, if_true, pure, StateT.pure,
          Option.some.injEq, Prod.mk.injEq] at e
        rw [← e.1] at h; exact h
      · obtain ⟨s, f, bd⟩ := laz
        simp [Option.map_some, Option.bind_some, Bool.not_true, idS, pure, StateT.pure, StateT.bind,
          Laze.sure, Laze.fork, Laze.bond] at e
        rw [← e.1] at h
        obtain ⟨-, -, ⟨⟨hs, hf, -⟩, hb⟩⟩ := h
        exact ⟨hs, hf, hb⟩

/-- **`+laze-past-if`**: the laze, or its sure need moved into a new bond. -/
theorem lzHolds_pastIf {env : ShapeEnv} {laz r : Laze S} {nom : Nomm} {st st1 : RSt S} {x y : Noun}
    (e : lazePastIf env laz nom st = some (r, st1)) (h : LzHolds r x y) : LzHolds laz x y := by
  unfold lazePastIf at e
  simp only [bind, StateT.bind] at e
  cases ek : (if HoonSet.small laz.sure.lok then shLiftS (soundS env nom laz.sure.ned) else pure false :
      SM S Bool) st with
  | none => rw [ek] at e; cases e
  | some p =>
    obtain ⟨keep, st'⟩ := p
    rw [ek] at e
    simp only [Option.bind_some] at e
    cases keep
    · obtain ⟨s, f, bd⟩ := laz
      simp [idS, pure, StateT.pure, StateT.bind, Laze.sure, Laze.fork, Laze.bond] at e
      rw [← e.1] at h
      obtain ⟨-, hf, ⟨⟨hs, -, -⟩, hb⟩⟩ := h
      exact ⟨hs, hf, hb⟩
    · simp [pure, StateT.pure] at e
      rw [← e.1] at h; exact h

/-- **`+laze-past-fork`**: each side of each fork moved into a bond of its own. -/
theorem lzHolds_pastFork {env : ShapeEnv} {laz r : Laze S} {nom : Nomm} {x y : Noun}
    (e : lazePastFork env laz nom = some r) (h : LzHolds r x y) : LzHolds laz x y := by
  unfold lazePastFork at e
  obtain ⟨s, f, bd⟩ := laz
  cases eh : hinted env.pure nom with
  | none => simp [eh] at e
  | some b =>
    cases b
    · simp [eh] at e; subst e; exact h
    · simp [eh, Laze.sure, Laze.fork, Laze.bond] at e
      subst e
      obtain ⟨hs, hf, hb⟩ := h
      refine ⟨hs, ?_, hb⟩
      rw [lzHoldsF_iff] at hf ⊢
      intro q hq
      have := hf _ (List.mem_map_of_mem hq)
      exact ⟨this.1.2.2.1, this.2.2.2.1⟩

/-- **`+laze-sect`**: a fork of the two. -/
theorem lzHolds_sect {l0 l1 r : Laze S} {st st1 : RSt S} {x y : Noun}
    (e : lazeSect l0 l1 st = some (r, st1)) (h : LzHolds r x y) : LzHolds l0 x y ∧ LzHolds l1 x y := by
  simp [lazeSect, idS, bind, StateT.bind, pure, StateT.pure] at e
  obtain ⟨hr, -⟩ := e
  subst hr
  exact ⟨h.2.1.1, h.2.1.2.1⟩

/-! ### `+laze-copy`, where the keys of the second laze are unique -/

mutual
/-- **The keys of every fork list and every bond list are unique**, at every node.  (Every key of
`+run-shape` comes from `id-gen`; `+laze-copy`'s `malt` keeps the last entry of a key.) -/
def KeysNodup : Laze S → Prop
  | Laze.mk _ f b => (f.map (·.1.1)).Nodup ∧ (b.map (·.1)).Nodup ∧ KeysNodupF f ∧ KeysNodupB b
def KeysNodupF : List ((Nat × Laze S) × (Nat × Laze S)) → Prop
  | [] => True
  | ((_, a), (_, c)) :: r => KeysNodup a ∧ KeysNodup c ∧ KeysNodupF r
def KeysNodupB : List (Nat × Laze S) → Prop
  | [] => True
  | (_, a) :: r => KeysNodup a ∧ KeysNodupB r
end

theorem keysNodupF_mem : ∀ {f : List ((Nat × Laze S) × (Nat × Laze S))}, KeysNodupF f →
    ∀ e ∈ f, KeysNodup e.1.2 ∧ KeysNodup e.2.2
  | [], _, e, he => by cases he
  | ((_, a), (_, c)) :: r, ⟨ha, hc, hr⟩, e, he => by
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨ha, hc⟩
    · exact keysNodupF_mem hr e he

theorem keysNodupB_mem : ∀ {b : List (Nat × Laze S)}, KeysNodupB b → ∀ e ∈ b, KeysNodup e.2
  | [], _, e, he => by cases he
  | (_, a) :: r, ⟨ha, hr⟩, e, he => by
    rcases List.mem_cons.mp he with rfl | he
    · exact ha
    · exact keysNodupB_mem hr e he

theorem lastF_of_nodup : ∀ {f : List ((Nat × Laze S) × (Nat × Laze S))}, (f.map (·.1.1)).Nodup →
    ∀ e ∈ f, lastF f e.1.1 = some e
  | [], _, e, he => by cases he
  | a :: r, hn, e, he => by
    rw [List.map_cons, List.nodup_cons] at hn
    unfold lastF at *
    rcases List.mem_cons.mp he with rfl | he
    · have : r.filter (fun x => x.1.1 == e.1.1) = [] := by
        rw [List.filter_eq_nil_iff]
        intro q hq hk
        exact hn.1 (by rw [beq_iff_eq] at hk; rw [← hk]; exact List.mem_map_of_mem hq)
      simp [List.filter_cons, this]
    · have hne : (a.1.1 == e.1.1) = false := by
        rw [beq_eq_false_iff_ne]
        intro hk
        exact hn.1 (by rw [hk]; exact List.mem_map_of_mem he)
      have ih := lastF_of_nodup hn.2 e he
      unfold lastF at ih
      simp only [List.filter_cons, hne]
      exact ih

theorem lastB_of_nodup : ∀ {b : List (Nat × Laze S)}, (b.map (·.1)).Nodup → ∀ e ∈ b, lastB b e.1 = some e
  | [], _, e, he => by cases he
  | a :: r, hn, e, he => by
    rw [List.map_cons, List.nodup_cons] at hn
    unfold lastB at *
    rcases List.mem_cons.mp he with rfl | he
    · have : r.filter (fun x => x.1 == e.1) = [] := by
        rw [List.filter_eq_nil_iff]
        intro q hq hk
        exact hn.1 (by rw [beq_iff_eq] at hk; rw [← hk]; exact List.mem_map_of_mem hq)
      simp [List.filter_cons, this]
    · have hne : (a.1 == e.1) = false := by
        rw [beq_eq_false_iff_ne]
        intro hk
        exact hn.1 (by rw [hk]; exact List.mem_map_of_mem he)
      have ih := lastB_of_nodup hn.2 e he
      unfold lastB at ih
      simp only [List.filter_cons, hne]
      exact ih

mutual
/-- **`+laze-copy`**: the copy holds, so do both lazes (the keys of the second unique). -/
theorem lzHolds_copy {x y : Noun} : ∀ (a b c : Laze S), lazeCopy a b = some c → KeysNodup b →
    LzHolds c x y → LzHolds a x y ∧ LzHolds b x y
  | Laze.mk s f b, Laze.mk s2 f2 b2, c, e, hk, h => by
    obtain ⟨nf, nb, kf, kb⟩ := hk
    simp only [lazeCopy] at e
    cases ef : ((if f2.isEmpty then some f else if f.isEmpty then some f2 else
      (copyF f f2).map fun m => m ++ f2.filter fun e => !(f.any fun x => x.1.1 == e.1.1)) :
        Option (List ((Nat × Laze S) × (Nat × Laze S)))) with
    | none => rw [ef] at e; cases e
    | some fk =>
      rw [ef] at e
      cases eb : ((if b2.isEmpty then some b else if b.isEmpty then some b2 else
        (copyB b b2).map fun m => m ++ b2.filter fun e => !(b.any fun x => x.1 == e.1)) :
          Option (List (Nat × Laze S))) with
      | none => rw [eb] at e; cases e
      | some bd =>
        rw [eb] at e
        simp only [Option.bind_some, Option.map_some, Option.some.injEq] at e
        subst e
        obtain ⟨⟨hd, hl⟩, hf, hb⟩ := h
        obtain ⟨d1, d2⟩ := diff_uniOrd _ _ hd
        have hs : SureHolds s x y ∧ SureHolds s2 x y :=
          ⟨⟨d1, fun a ha => hl a ((HoonSet.mem_uni _ _ a).mpr (Or.inl ha))⟩,
           ⟨d2, fun a ha => hl a ((HoonSet.mem_uni _ _ a).mpr (Or.inr ha))⟩⟩
        rw [lzHoldsF_iff] at hf
        rw [lzHoldsB_iff] at hb
        have HF : LzHoldsF f x y ∧ LzHoldsF f2 x y := by
          rw [lzHoldsF_iff, lzHoldsF_iff]
          by_cases e2 : f2.isEmpty = true
          · simp only [e2, if_true, Option.some.injEq] at ef
            subst ef
            rw [List.isEmpty_iff] at e2; subst e2
            exact ⟨hf, fun q hq => (by cases hq)⟩
          · simp only [e2, if_false, Bool.false_eq_true] at ef
            by_cases e1 : f.isEmpty = true
            · simp only [e1, if_true, Option.some.injEq] at ef
              subst ef
              rw [List.isEmpty_iff] at e1; subst e1
              exact ⟨fun q hq => (by cases hq), hf⟩
            · simp only [e1, if_false, Bool.false_eq_true] at ef
              cases ec : copyF f f2 with
              | none => rw [ec] at ef; cases ef
              | some m =>
                rw [ec] at ef
                simp only [Option.map_some, Option.some.injEq] at ef
                subst ef
                have hm : ∀ q ∈ m, LzHolds q.1.2 x y ∧ LzHolds q.2.2 x y :=
                  fun q hq => hf q (List.mem_append_left _ hq)
                obtain ⟨h1, h2⟩ := lzHolds_copyF f f2 m ec (keysNodupF_mem kf) hm
                refine ⟨h1, fun q hq => ?_⟩
                by_cases hin : (f.any fun z => z.1.1 == q.1.1) = true
                · exact h2 q hq hin (lastF_of_nodup nf q hq)
                · exact hf q (List.mem_append_right _ (List.mem_filter.mpr ⟨hq, by rw [Bool.not_eq_true] at hin; simp only [hin, Bool.not_false]⟩))
        have HB : LzHoldsB b x y ∧ LzHoldsB b2 x y := by
          rw [lzHoldsB_iff, lzHoldsB_iff]
          by_cases e2 : b2.isEmpty = true
          · simp only [e2, if_true, Option.some.injEq] at eb
            subst eb
            rw [List.isEmpty_iff] at e2; subst e2
            exact ⟨hb, fun q hq => (by cases hq)⟩
          · simp only [e2, if_false, Bool.false_eq_true] at eb
            by_cases e1 : b.isEmpty = true
            · simp only [e1, if_true, Option.some.injEq] at eb
              subst eb
              rw [List.isEmpty_iff] at e1; subst e1
              exact ⟨fun q hq => (by cases hq), hb⟩
            · simp only [e1, if_false, Bool.false_eq_true] at eb
              cases ec : copyB b b2 with
              | none => rw [ec] at eb; cases eb
              | some m =>
                rw [ec] at eb
                simp only [Option.map_some, Option.some.injEq] at eb
                subst eb
                have hm : ∀ q ∈ m, LzHolds q.2 x y := fun q hq => hb q (List.mem_append_left _ hq)
                obtain ⟨h1, h2⟩ := lzHolds_copyB b b2 m ec (keysNodupB_mem kb) hm
                refine ⟨h1, fun q hq => ?_⟩
                by_cases hin : (b.any fun z => z.1 == q.1) = true
                · exact h2 q hq hin (lastB_of_nodup nb q hq)
                · exact hb q (List.mem_append_right _ (List.mem_filter.mpr ⟨hq, by rw [Bool.not_eq_true] at hin; simp only [hin, Bool.not_false]⟩))
        exact ⟨⟨hs.1, HF.1, HB.1⟩, ⟨hs.2, HF.2, HB.2⟩⟩
theorem lzHolds_copyF {x y : Noun} : ∀ (f sec m : List ((Nat × Laze S) × (Nat × Laze S))),
    copyF f sec = some m → (∀ e ∈ sec, KeysNodup e.1.2 ∧ KeysNodup e.2.2) →
    (∀ q ∈ m, LzHolds q.1.2 x y ∧ LzHolds q.2.2 x y) →
    (∀ q ∈ f, LzHolds q.1.2 x y ∧ LzHolds q.2.2 x y) ∧
    ∀ q ∈ sec, (f.any fun z => z.1.1 == q.1.1) = true → lastF sec q.1.1 = some q →
      LzHolds q.1.2 x y ∧ LzHolds q.2.2 x y
  | [], sec, m, _, _, _ => ⟨fun q hq => (by cases hq), fun q _ hin _ => (by simp at hin)⟩
  | ((oy, ly), (on, ln)) :: rest, sec, m, e, hk, hm => by
    simp only [copyF] at e
    cases el : lastF sec oy with
    | none =>
      rw [el] at e
      cases er : copyF rest sec with
      | none => rw [er] at e; cases e
      | some r =>
        rw [er] at e
        simp only [Option.map_some, Option.some.injEq] at e
        subst e
        obtain ⟨i1, i2⟩ := lzHolds_copyF rest sec r er hk (fun q hq => hm q (List.mem_cons_of_mem _ hq))
        refine ⟨fun q hq => ?_, fun q hq hin hl => ?_⟩
        · rcases List.mem_cons.mp hq with rfl | hq
          · exact hm _ (List.mem_cons_self ..)
          · exact i1 q hq
        · simp only [List.any_cons, Bool.or_eq_true, beq_iff_eq] at hin
          rcases hin with hin | hin
          · rw [← hin, el] at hl; cases hl
          · exact i2 q hq hin hl
    | some w =>
      obtain ⟨⟨o1, my⟩, ⟨mon, mn⟩⟩ := w
      rw [el] at e
      simp only at e
      by_cases hon : on ≠ mon
      · rw [if_pos hon] at e; cases e
      · rw [if_neg hon] at e
        cases ey : lazeCopy ly my with
        | none => rw [ey] at e; cases e
        | some yy =>
          rw [ey] at e
          cases en : lazeCopy ln mn with
          | none => simp [en] at e
          | some nn =>
            cases er : copyF rest sec with
            | none => simp [en, er] at e
            | some r =>
              simp only [en, er, Option.bind_some, Option.map_some, Option.some.injEq] at e
              subst e
              have hw : ((o1, my), (mon, mn)) ∈ sec := by
                unfold lastF at el
                exact (List.mem_filter.mp (List.mem_of_getLast? el)).1
              have hy := hm _ (List.mem_cons_self ..)
              obtain ⟨cy1, cy2⟩ := lzHolds_copy ly my yy ey (hk _ hw).1 hy.1
              obtain ⟨cn1, cn2⟩ := lzHolds_copy ln mn nn en (hk _ hw).2 hy.2
              obtain ⟨i1, i2⟩ := lzHolds_copyF rest sec r er hk (fun q hq => hm q (List.mem_cons_of_mem _ hq))
              refine ⟨fun q hq => ?_, fun q hq hin hl => ?_⟩
              · rcases List.mem_cons.mp hq with rfl | hq
                · exact ⟨cy1, cn1⟩
                · exact i1 q hq
              · simp only [List.any_cons, Bool.or_eq_true, beq_iff_eq] at hin
                rcases hin with hin | hin
                · rw [← hin, el] at hl
                  cases hl
                  exact ⟨cy2, cn2⟩
                · exact i2 q hq hin hl
theorem lzHolds_copyB {x y : Noun} : ∀ (b sec m : List (Nat × Laze S)),
    copyB b sec = some m → (∀ e ∈ sec, KeysNodup e.2) → (∀ q ∈ m, LzHolds q.2 x y) →
    (∀ q ∈ b, LzHolds q.2 x y) ∧
    ∀ q ∈ sec, (b.any fun z => z.1 == q.1) = true → lastB sec q.1 = some q → LzHolds q.2 x y
  | [], sec, m, _, _, _ => ⟨fun q hq => (by cases hq), fun q _ hin _ => (by simp at hin)⟩
  | (o, l) :: rest, sec, m, e, hk, hm => by
    simp only [copyB] at e
    cases el : lastB sec o with
    | none =>
      rw [el] at e
      cases er : copyB rest sec with
      | none => rw [er] at e; cases e
      | some r =>
        rw [er] at e
        simp only [Option.map_some, Option.some.injEq] at e
        subst e
        obtain ⟨i1, i2⟩ := lzHolds_copyB rest sec r er hk (fun q hq => hm q (List.mem_cons_of_mem _ hq))
        refine ⟨fun q hq => ?_, fun q hq hin hl => ?_⟩
        · rcases List.mem_cons.mp hq with rfl | hq
          · exact hm _ (List.mem_cons_self ..)
          · exact i1 q hq
        · simp only [List.any_cons, Bool.or_eq_true, beq_iff_eq] at hin
          rcases hin with hin | hin
          · rw [← hin, el] at hl; cases hl
          · exact i2 q hq hin hl
    | some w =>
      obtain ⟨o1, mm⟩ := w
      rw [el] at e
      simp only at e
      cases ec : lazeCopy l mm with
      | none => rw [ec] at e; cases e
      | some cc =>
        cases er : copyB rest sec with
        | none => simp [ec, er] at e
        | some r =>
          simp only [ec, er, Option.bind_some, Option.map_some, Option.some.injEq] at e
          subst e
          have hw : (o1, mm) ∈ sec := by
            unfold lastB at el
            exact (List.mem_filter.mp (List.mem_of_getLast? el)).1
          obtain ⟨c1, c2⟩ := lzHolds_copy l mm cc ec (hk _ hw) (hm _ (List.mem_cons_self ..))
          obtain ⟨i1, i2⟩ := lzHolds_copyB rest sec r er hk (fun q hq => hm q (List.mem_cons_of_mem _ hq))
          refine ⟨fun q hq => ?_, fun q hq hin hl => ?_⟩
          · rcases List.mem_cons.mp hq with rfl | hq
            · exact c1
            · exact i1 q hq
          · simp only [List.any_cons, Bool.or_eq_true, beq_iff_eq] at hin
            rcases hin with hin | hin
            · rw [← hin, el] at hl
              cases hl
              exact c2
            · exact i2 q hq hin hl
end

/-! ### `+laze-prune`, `+laze-split` (a cell from its halves), `+laze-branch` (a goal from a branch's) -/

/-- **An empty laze holds of any two nouns.** -/
theorem lzHolds_of_empty {l : Laze S} (h : lazeEmpty l = true) (x y : Noun) : LzHolds l x y := by
  obtain ⟨s, f, b⟩ := l
  simp only [lazeEmpty, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff, Laze.sure, Laze.fork,
    Laze.bond] at h
  obtain ⟨⟨⟨hn, hs⟩, rfl⟩, rfl⟩ := h
  refine ⟨⟨by rw [of_decide_eq_true hn]; trivial, fun a ha => ?_⟩, trivial, trivial⟩
  rw [(HoonSet.small_iff _).mp hs a ha]
  exact lookHolds_one x y

/-- **`+laze-prune` drops only empty lazes.** -/
theorem lzHolds_prune {l : Laze S} {x y : Noun} (h : LzHolds (lazePrune l) x y) : LzHolds l x y := by
  obtain ⟨s, f, b⟩ := l
  obtain ⟨hs, hf, hb⟩ := h
  refine ⟨hs, ?_, ?_⟩
  · rw [lzHoldsF_iff] at hf ⊢
    intro e he
    by_cases k : (lazeEmpty e.1.2 && lazeEmpty e.2.2) = true
    · simp only [Bool.and_eq_true] at k
      exact ⟨lzHolds_of_empty k.1 x y, lzHolds_of_empty k.2 x y⟩
    · exact hf e (List.mem_filter.mpr ⟨he, by rw [Bool.not_eq_true] at k; simp [k]⟩)
  · rw [lzHoldsB_iff] at hb ⊢
    intro e he
    by_cases k : lazeEmpty e.2 = true
    · exact lzHolds_of_empty k x y
    · exact hb e (List.mem_filter.mpr ⟨he, by rw [Bool.not_eq_true] at k; simp [k]⟩)

/-- The halves of the sure need: a cell holds where its halves do. -/
theorem diff_splitNed {n : NeedOrd} {a1 a2 b1 b2 : Noun} (h1 : Diff (splitNed n).1 a1 a2)
    (h2 : Diff (splitNed n).2 b1 b2) : Diff n (C a1 b1) (C a2 b2) := by
  have must : ∀ m : NeedOrd, (∀ p q, lazeMust m ≠ NeedOrd.pair p q) ∧ lazeMust m ≠ NeedOrd.none := by
    intro m; cases m <;> simp [lazeMust]
  cases n with
  | pair p q => exact Or.inr ⟨_, _, _, _, rfl, rfl, h1, h2⟩
  | none => trivial
  | this =>
    have e1 : a1 = a2 := h1
    have e2 : b1 = b2 := h2
    show C a1 b1 = C a2 b2
    rw [e1, e2]
  | both p q =>
    have e1 := eq_of_diff_whole (must p).1 (must p).2 h1
    have e2 := eq_of_diff_whole (must q).1 (must q).2 h2
    show C a1 b1 = C a2 b2
    rw [e1, e2]

/-- The looks of `+laze-split`: each look of the cell is a look of a half, or at `1`, `2`, `3`. -/
theorem splitLok_mem : ∀ (L : List Nat) (h0 t0 lh lt : S),
    L.foldl (fun acc axe => acc.bind fun (h, t) =>
      if axe = 0 then Option.none else
      if axe = 1 ∨ axe = 2 ∨ axe = 3 then some (h, t) else
      if cap axe = 2 then some (HoonSet.put h (mas axe), t) else some (h, HoonSet.put t (mas axe)))
      (some (h0, t0)) = some (lh, lt) →
    (∀ a ∈ HoonSet.toList h0, a ∈ HoonSet.toList lh) ∧ (∀ a ∈ HoonSet.toList t0, a ∈ HoonSet.toList lt) ∧
    ∀ a ∈ L, a ≠ 0 ∧ (a ≤ 3 ∨ (cap a = 2 ∧ mas a ∈ HoonSet.toList lh) ∨
      (cap a ≠ 2 ∧ mas a ∈ HoonSet.toList lt))
  | [], h0, t0, lh, lt, e => by
    simp only [List.foldl_nil, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨fun a h => h, fun a h => h, fun a ha => by cases ha⟩
  | a :: r, h0, t0, lh, lt, e => by
    have none_stays : ∀ L' : List Nat, L'.foldl (fun acc axe => acc.bind fun (h, t) =>
        if axe = 0 then Option.none else
        if axe = 1 ∨ axe = 2 ∨ axe = 3 then some (h, t) else
        if cap axe = 2 then some (HoonSet.put h (mas axe), t) else some (h, HoonSet.put t (mas axe)))
        (Option.none : Option (S × S)) = Option.none := by
      intro L'; induction L' with
      | nil => rfl
      | cons _ _ ih => simpa using ih
    simp only [List.foldl_cons, Option.bind_some] at e
    by_cases a0 : a = 0
    · rw [if_pos a0, none_stays] at e; cases e
    rw [if_neg a0] at e
    by_cases a3 : a = 1 ∨ a = 2 ∨ a = 3
    · rw [if_pos a3] at e
      obtain ⟨i1, i2, i3⟩ := splitLok_mem r h0 t0 lh lt e
      refine ⟨i1, i2, fun b hb => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨a0, Or.inl (by omega)⟩
      · exact i3 b hb
    rw [if_neg a3] at e
    by_cases hc : cap a = 2
    · rw [if_pos hc] at e
      obtain ⟨i1, i2, i3⟩ := splitLok_mem r _ t0 lh lt e
      refine ⟨fun b hb => i1 b ((HoonSet.mem_put _ _ _).mpr (Or.inr hb)), i2, fun b hb => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨a0, Or.inr (Or.inl ⟨hc, i1 _ ((HoonSet.mem_put _ _ _).mpr (Or.inl rfl))⟩)⟩
      · exact i3 b hb
    · rw [if_neg hc] at e
      obtain ⟨i1, i2, i3⟩ := splitLok_mem r h0 _ lh lt e
      refine ⟨i1, fun b hb => i2 b ((HoonSet.mem_put _ _ _).mpr (Or.inr hb)), fun b hb => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨a0, Or.inr (Or.inr ⟨hc, i2 _ ((HoonSet.mem_put _ _ _).mpr (Or.inl rfl))⟩)⟩
      · exact i3 b hb

/-- A look of the cell from the looks of the halves. -/
theorem lookHolds_split {lok lh lt : S} (e : splitLokS lok = some (lh, lt)) {a1 a2 b1 b2 : Noun}
    (hh : ∀ a ∈ HoonSet.toList lh, LookHolds a a1 a2) (ht : ∀ a ∈ HoonSet.toList lt, LookHolds a b1 b2) :
    ∀ a ∈ HoonSet.toList lok, LookHolds a (C a1 b1) (C a2 b2) := by
  intro a ha
  obtain ⟨-, -, i3⟩ := splitLok_mem _ _ _ lh lt e
  obtain ⟨a0, hk⟩ := i3 a ha
  by_cases a1' : a = 1
  · subst a1'; exact lookHolds_one _ _
  have h2 : 2 ≤ a := by omega
  apply lookHolds_cell h2
  rcases hk with hk | ⟨hc, hm⟩ | ⟨hc, hm⟩
  · have hm1 : mas a = 1 := by
      rcases (show a = 2 ∨ a = 3 by omega) with rfl | rfl <;> simp [mas]
    rw [hm1]; exact lookHolds_one _ _
  · rw [if_pos hc, if_pos hc]; exact hh _ hm
  · rw [if_neg hc, if_neg hc]; exact ht _ hm

mutual
/-- **`+laze-split`**: a cell holds where its head holds of the heads and its tail of the tails. -/
theorem lzHolds_split {a1 a2 b1 b2 : Noun} : ∀ (l hd tl : Laze S), lazeSplit l = some (hd, tl) →
    LzHolds hd a1 a2 → LzHolds tl b1 b2 → LzHolds l (C a1 b1) (C a2 b2)
  | Laze.mk s f b, hd, tl, e, h1, h2 => by
    simp only [lazeSplit] at e
    cases el : splitLokS s.lok with
    | none => rw [el] at e; cases e
    | some p =>
      obtain ⟨lh, lt⟩ := p
      rw [el] at e
      simp only [Option.bind_some] at e
      by_cases ee : (f.isEmpty && b.isEmpty) = true
      · rw [if_pos ee] at e
        simp only [Option.some.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        simp only [Bool.and_eq_true, List.isEmpty_iff] at ee
        obtain ⟨rfl, rfl⟩ := ee
        exact ⟨⟨diff_splitNed h1.1.1 h2.1.1, lookHolds_split el h1.1.2 h2.1.2⟩, trivial, trivial⟩
      · rw [if_neg ee] at e
        cases ef : splitF f with
        | none => rw [ef] at e; cases e
        | some fs =>
          cases eb : splitB b with
          | none => simp [ef, eb] at e
          | some bs =>
            simp only [ef, eb, Option.bind_some, Option.map_some, Option.some.injEq, Prod.mk.injEq] at e
            obtain ⟨rfl, rfl⟩ := e
            obtain ⟨⟨d1, k1⟩, f1, g1⟩ := lzHolds_prune h1
            obtain ⟨⟨d2, k2⟩, f2, g2⟩ := lzHolds_prune h2
            exact ⟨⟨diff_splitNed d1 d2, lookHolds_split el k1 k2⟩, lzHolds_splitF f fs ef f1 f2,
              lzHolds_splitB b bs eb g1 g2⟩
theorem lzHolds_splitF {a1 a2 b1 b2 : Noun} : ∀ (f : List ((Nat × Laze S) × (Nat × Laze S))) fs,
    splitF f = some fs → LzHoldsF (fs.map Prod.fst) a1 a2 → LzHoldsF (fs.map Prod.snd) b1 b2 →
    LzHoldsF f (C a1 b1) (C a2 b2)
  | [], _, _, _, _ => trivial
  | ((oy, y), (on, n)) :: rest, fs, e, h1, h2 => by
    simp only [splitF] at e
    cases ey : lazeSplit y with
    | none => rw [ey] at e; cases e
    | some py =>
      obtain ⟨yh, yt⟩ := py
      rw [ey] at e
      cases en : lazeSplit n with
      | none => simp [en] at e
      | some pn =>
        obtain ⟨nh, nt⟩ := pn
        cases er : splitF rest with
        | none => simp [en, er] at e
        | some r =>
          simp only [en, er, Option.bind_some, Option.map_some, Option.some.injEq] at e
          subst e
          simp only [List.map_cons, LzHoldsF] at h1 h2
          exact ⟨lzHolds_split y yh yt ey h1.1 h2.1, lzHolds_split n nh nt en h1.2.1 h2.2.1,
            lzHolds_splitF rest r er h1.2.2 h2.2.2⟩
theorem lzHolds_splitB {a1 a2 b1 b2 : Noun} : ∀ (b : List (Nat × Laze S)) bs,
    splitB b = some bs → LzHoldsB (bs.map Prod.fst) a1 a2 → LzHoldsB (bs.map Prod.snd) b1 b2 →
    LzHoldsB b (C a1 b1) (C a2 b2)
  | [], _, _, _, _ => trivial
  | (o, l) :: rest, bs, e, h1, h2 => by
    simp only [splitB] at e
    cases el : lazeSplit l with
    | none => rw [el] at e; cases e
    | some pl =>
      obtain ⟨lh, lt⟩ := pl
      rw [el] at e
      cases er : splitB rest with
      | none => simp [er] at e
      | some r =>
        simp only [er, Option.bind_some, Option.map_some, Option.some.injEq] at e
        subst e
        simp only [List.map_cons, LzHoldsB] at h1 h2
        exact ⟨lzHolds_split l lh lt el h1.1 h2.1, lzHolds_splitB rest r er h1.2 h2.2⟩
end

mutual
/-- **`+laze-branch`**: each half keeps every sure need of the laze (only the keys are new), so a
goal that holds at a branch's half holds at the laze. -/
theorem lzHolds_branch {p q : Noun} : ∀ (laz : Laze S) (st : RSt S) (g : Laze S × Laze S) (st1 : RSt S),
    lazeBranch laz st = some (g, st1) → (LzHolds g.1 p q → LzHolds laz p q) ∧ (LzHolds g.2 p q → LzHolds laz p q)
  | Laze.mk s f b, st, g, st1, e => by
    simp only [lazeBranch, bind, StateT.bind] at e
    cases eF : branchF f st with
    | none => simp [eF] at e
    | some pf =>
      obtain ⟨fs, s1⟩ := pf
      cases eB : branchB b s1 with
      | none => simp [eF, eB] at e
      | some pb =>
        obtain ⟨bs, s2⟩ := pb
        simp [eF, eB, pure, StateT.pure] at e
        obtain ⟨rfl, -⟩ := e
        obtain ⟨f1, f2⟩ := lzHolds_branchF f st fs s1 eF
        obtain ⟨b1, b2⟩ := lzHolds_branchB b s1 bs s2 eB
        exact ⟨fun h => ⟨h.1, f1 h.2.1, b1 h.2.2⟩, fun h => ⟨h.1, f2 h.2.1, b2 h.2.2⟩⟩
theorem lzHolds_branchF {p q : Noun} : ∀ (f : List ((Nat × Laze S) × (Nat × Laze S))) (st : RSt S)
    (fs : List (((Nat × Laze S) × (Nat × Laze S)) × ((Nat × Laze S) × (Nat × Laze S)))) (st1 : RSt S),
    branchF f st = some (fs, st1) →
    (LzHoldsF (fs.map Prod.fst) p q → LzHoldsF f p q) ∧ (LzHoldsF (fs.map Prod.snd) p q → LzHoldsF f p q)
  | [], st, fs, st1, e => by
    simp only [branchF, pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at e
    exact ⟨fun _ => trivial, fun _ => trivial⟩
  | ((oy, y), (on, n)) :: rest, st, fs, st1, e => by
    simp only [branchF, bind, StateT.bind, idS] at e
    cases ey : lazeBranch y { idg := st.idg + 1 + 1 + 1 + 1, sofs := st.sofs } with
    | none => simp [ey] at e
    | some ry =>
      obtain ⟨⟨y0, y1⟩, sy⟩ := ry
      cases en : lazeBranch n sy with
      | none => simp [ey, en] at e
      | some rn =>
        obtain ⟨⟨n0, n1⟩, sn⟩ := rn
        cases er : branchF rest sn with
        | none => simp [ey, en, er] at e
        | some rr =>
          obtain ⟨xs, s2⟩ := rr
          simp [ey, en, er, pure, StateT.pure] at e
          obtain ⟨rfl, -⟩ := e
          obtain ⟨hy1, hy2⟩ := lzHolds_branch y _ (y0, y1) sy ey
          obtain ⟨hn1, hn2⟩ := lzHolds_branch n sy (n0, n1) sn en
          obtain ⟨hr1, hr2⟩ := lzHolds_branchF rest sn xs s2 er
          refine ⟨fun h => ?_, fun h => ?_⟩
          · simp only [List.map_cons, LzHoldsF] at h
            exact ⟨hy1 h.1, hn1 h.2.1, hr1 h.2.2⟩
          · simp only [List.map_cons, LzHoldsF] at h
            exact ⟨hy2 h.1, hn2 h.2.1, hr2 h.2.2⟩
theorem lzHolds_branchB {p q : Noun} : ∀ (b : List (Nat × Laze S)) (st : RSt S)
    (bs : List ((Nat × Laze S) × (Nat × Laze S))) (st1 : RSt S), branchB b st = some (bs, st1) →
    (LzHoldsB (bs.map Prod.fst) p q → LzHoldsB b p q) ∧ (LzHoldsB (bs.map Prod.snd) p q → LzHoldsB b p q)
  | [], st, bs, st1, e => by
    simp only [branchB, pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at e
    exact ⟨fun _ => trivial, fun _ => trivial⟩
  | (o, l) :: rest, st, bs, st1, e => by
    simp only [branchB, bind, StateT.bind, idS] at e
    cases el : lazeBranch l { idg := st.idg + 1 + 1, sofs := st.sofs } with
    | none => simp [el] at e
    | some rl =>
      obtain ⟨⟨l0, l1⟩, sl⟩ := rl
      cases er : branchB rest sl with
      | none => simp [el, er] at e
      | some rr =>
        obtain ⟨xs, s2⟩ := rr
        simp [el, er, pure, StateT.pure] at e
        obtain ⟨rfl, -⟩ := e
        obtain ⟨hl1, hl2⟩ := lzHolds_branch l _ (l0, l1) sl el
        obtain ⟨hr1, hr2⟩ := lzHolds_branchB rest sl xs s2 er
        refine ⟨fun h => ?_, fun h => ?_⟩
        · simp only [List.map_cons, LzHoldsB] at h
          exact ⟨hl1 h.1, hr1 h.2⟩
        · simp only [List.map_cons, LzHoldsB] at h
          exact ⟨hl2 h.1, hr2 h.2⟩
end

end

#check @lzHolds_split
#check @lzHolds_branch
#check @lzHolds_prune
#print axioms lzHolds_split
#print axioms lzHolds_branch

#check @lzHolds_past
#check @lzHolds_pastIf
#check @lzHolds_pastFork
#check @lzHolds_sect
#check @lzHolds_copy
#print axioms lzHolds_copy

#check @diff_uniOrd
#check @diff_sureLook
#check @diff_sureFold
#check @lzHolds_of_may
#print axioms lzHolds_of_may

end Glue
end SkaModel
end Formalization
