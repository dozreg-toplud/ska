import proofs.Link.Library.All
import proofs.Link.Support.SecondFactBase

/-!
# The look set `(set @)` at `LS`, what the scripts need beyond `proofs/Link/Library/LSet.lean`

* `ls_cases`, `ls_tests`: the noun of a look set by the test `?=(?(~ [%1 ~ ~]) lok)` of `+sure-empty` (`HoonSet.small`);
* `arm_of_fits`, `slot_of_fits`: the formula of an arm at an axis of a context of which the bell's knowledge is given.
The links of the arms of `in` and of `+silt` on a look set are in `proofs/Link/Library/SetOps.lean`.
-/

namespace Formalization
namespace Link

open Nock Pill Hoon SkaModel SkaModel.Comp Compiler

/-- **The noun of a look set by the test of `+sure-empty`**: `~`, `[1 ~ ~]`, or a node that is neither. -/
theorem ls_cases (s : LS) :
    (HoonSet.small s = true ∧ HoonSet.toNoun s = A 0) ∨
    (HoonSet.small s = true ∧ HoonSet.toNoun s = C (A 1) (C (A 0) (A 0))) ∨
    (HoonSet.small s = false ∧ ∃ x l r, HoonSet.toNoun s = C (A x) (C l r) ∧ ¬ (x = 1 ∧ l = A 0 ∧ r = A 0)) := by
  have h := ls_small_noun s
  cases hs : HoonSet.small s with
  | true =>
    rcases h.1 hs with e | e
    · exact Or.inl ⟨rfl, e⟩
    · exact Or.inr (Or.inl ⟨rfl, e⟩)
  | false =>
    refine Or.inr (Or.inr ⟨rfl, ?_⟩)
    have hn : ¬ (HoonSet.toNoun s = A 0 ∨ HoonSet.toNoun s = C (A 1) (C (A 0) (A 0))) := by
      intro e; rw [h.2 e] at hs; exact absurd hs (by simp)
    rw [ls_toNoun] at hn ⊢
    cases ht : s.t.1 with
    | nil => rw [ht] at hn; exact absurd (Or.inl rfl) hn
    | node k v l r =>
      refine ⟨k, TSet.nodeNoun l, TSet.nodeNoun r, rfl, ?_⟩
      rintro ⟨rfl, hl, hr⟩
      apply hn
      right
      rw [ht]
      show C (A 1) (C (TSet.nodeNoun l) (TSet.nodeNoun r)) = _
      rw [hl, hr]

/-- `ls_cases` with the third case split in the order of the tests of the Nock (`=(1 n)`, `=(~ l)`, `=(~ r)`), each
part that the test reads written out: the form a script runs on. -/
theorem ls_tests (s : LS) :
    (HoonSet.small s = true ∧ HoonSet.toNoun s = A 0) ∨
    (HoonSet.small s = true ∧ HoonSet.toNoun s = C (A 1) (C (A 0) (A 0))) ∨
    (HoonSet.small s = false ∧ ∃ x l r, HoonSet.toNoun s = C (A x) (C l r) ∧ ¬ 1 = x) ∨
    (HoonSet.small s = false ∧ ∃ l r, HoonSet.toNoun s = C (A 1) (C l r) ∧ ¬ A 0 = l) ∨
    (HoonSet.small s = false ∧ ∃ r, HoonSet.toNoun s = C (A 1) (C (A 0) r) ∧ ¬ A 0 = r) := by
  rcases ls_cases s with h | h | ⟨hs, x, l, r, hn, hx⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · by_cases h1 : 1 = x
    · subst h1
      by_cases h2 : A 0 = l
      · subst h2
        by_cases h3 : A 0 = r
        · subst h3; exact absurd ⟨rfl, rfl, rfl⟩ hx
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hs, r, hn, h3⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hs, l, r, hn, h2⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨hs, x, l, r, hn, h1⟩))

/-! ## A gate handed to a library arm

A gate that an arm hands to `+levy`, `+skip`, `+turn` has no row in the table (the library arm is one jetted formula):
its run is a run of its Nock on a context of which the bell of the ARM knows the cores.  `arm_of_fits` names the core
and the formula that the gate pulls from it. -/

/-- The noun that a knowledge fixes. -/
def Knowledge.val (st : Store) : Knowledge → Option Noun
  | .atom n => some (A n)
  | .lit i => some (st.env i)
  | .cell a b => (Knowledge.val st a).bind fun x => (Knowledge.val st b).map fun y => C x y
  | _ => none

theorem fits_val {st : Store} : ∀ {k : Knowledge} {y F : Noun}, fits st k y → Knowledge.val st k = some F → y = F
  | .atom n, y, F, h, e => by simp only [Knowledge.val, Option.some.injEq] at e; exact h.trans e
  | .lit i, y, F, h, e => by simp only [Knowledge.val, Option.some.injEq] at e; exact h.trans e
  | .cell a b, y, F, h, e => by
    simp only [Knowledge.val, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
    obtain ⟨x, hx, z, hz, rfl⟩ := e
    obtain ⟨p, q, rfl, hp, hq⟩ := h
    rw [fits_val hp hx, fits_val hq hz]
  | .any, _, _, _, e => by simp [Knowledge.val] at e
  | .void, _, _, _, e => by simp [Knowledge.val] at e
  | .when _ _, _, _, _, e => by simp [Knowledge.val] at e

/-- **A core of the context and the formula at an axis of it**: the core stands at `m`, its arm at `n`. -/
theorem arm_of_fits {st : Store} (hS : st.OK) {k : Knowledge} {x : Noun} (hx : fits st k x) (m n : Nat) (F : Noun)
    {p q : List Bool} (hp : axisPath m = some p) (hq : axisPath n = some q)
    (e : ((Knowledge.slotD st p k).bind fun k1 => (Knowledge.slotD st q k1).bind (Knowledge.val st)) = some F) :
    ∃ y, slot? m x = some y ∧ slot? n y = some F := by
  simp only [Option.bind_eq_some_iff] at e
  obtain ⟨k1, h1, k2, h2, h3⟩ := e
  obtain ⟨y, hy, hd⟩ := slotD_slot hS hp h1 hx
  obtain ⟨z, hz, hd2⟩ := slotD_slot hS hq h2 hd
  exact ⟨y, hy, by rw [hz, fits_val hd2 h3]⟩

/-- A part of the noun, where it is known; below a noun that the store keeps whole, the part of that noun. -/
def Knowledge.slotN (st : Store) : List Bool → Knowledge → Option Noun
  | [], k => Knowledge.val st k
  | b :: rest, k =>
      match k.split st with
      | some p => Knowledge.slotN st rest (bif b then p.2 else p.1)
      | none => (Knowledge.val st k).bind fun y => slotAtPath y (b :: rest)

theorem slotN_sound {st : Store} (hS : st.OK) : ∀ (p : List Bool) (k : Knowledge) (x F : Noun),
    Knowledge.slotN st p k = some F → fits st k x → slotAtPath x p = some F := by
  intro p
  induction p with
  | nil => intro k x F e hx; rw [fits_val hx e]; cases F <;> rfl
  | cons b rest ih =>
    intro k x F e hx
    simp only [Knowledge.slotN] at e
    cases es : k.split st with
    | none =>
      rw [es] at e
      simp only [Option.bind_eq_some_iff] at e
      obtain ⟨y, hy, e⟩ := e
      rw [fits_val hx hy]; exact e
    | some q =>
      obtain ⟨a, c⟩ := q
      rw [es] at e
      obtain ⟨h, t, rfl, ha, hc⟩ := split_sound hS es hx
      cases b with
      | false => exact ih _ h F e ha
      | true => exact ih _ t F e hc

/-- `arm_of_fits` for an arm that has no row of its own: the store may keep it inside a noun that it does not cut. -/
theorem slot_of_fits {st : Store} (hS : st.OK) {k : Knowledge} {x : Noun} (hx : fits st k x) (n : Nat) (F : Noun)
    {q : List Bool} (hq : axisPath n = some q) (e : Knowledge.slotN st q k = some F) : slot? n x = some F := by
  have h := slotN_sound hS q k x F e hx
  unfold slot?; rw [hq]; exact h

end Link
end Formalization
