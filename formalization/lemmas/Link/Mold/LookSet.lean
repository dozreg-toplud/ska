import lemmas.Link.Lib.All
import lemmas.Link.L2Base

/-!
# The look set `(set @)` at `LS`, what the scripts need beyond `lemmas/Link/Lib/LSet.lean` (helper k2)

* `ls_cases`, `ls_tests`: the noun of a look set by the test `?=(?(~ [%1 ~ ~]) lok)` of `+sure-empty` (`HoonSet.small`);
* `ls_silt_l2`: `+silt` of a list of atoms, at `LS` (`silt_l2` is at `CSet`);
* `ls_putIn_l2`, `ls_hasIn_l2`: `+put:in`, `+has:in` over `minkR` (`ls_putIn`, `ls_hasIn` speak of the functions
  `putInF`, `hasInF`, not of a run of the pill's formula).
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

/-- **`+silt`** on a list of atoms, at the look set of the model. -/
theorem ls_silt_l2 (lib : Lib) (l : List Nat) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C silt.battery (C (listNoun A l) layer2)) silt.battery
      = some (Tone.zero (HoonSet.toNoun (l.foldl HoonSet.put (HoonSet.empty : LS)))) := by
  rw [silt_l2]
  congr 2
  refine (ls_toNoun_cs _ _ ?_).symm
  intro x
  rw [mem_foldl_putS, mem_foldl_putS]
  have h1 := HoonSet.mem_empty (S := LS) x
  have h2 := HoonSet.mem_empty (S := CSet) x
  simp [h1, h2]

/-- The product of `+silt` as `silt_l2` states it (at `CSet`), at the look set of the model: a simp lemma for a script
that has both. -/
theorem cs_silt_ls (l : List Nat) :
    HoonSet.toNoun (l.foldl HoonSet.put (HoonSet.empty : CSet)) = HoonSet.toNoun (l.foldl HoonSet.put (HoonSet.empty : LS)) := by
  refine (ls_toNoun_cs _ _ ?_).symm
  intro x
  rw [mem_foldl_putS, mem_foldl_putS]
  have h1 := HoonSet.mem_empty (S := LS) x
  have h2 := HoonSet.mem_empty (S := CSet) x
  simp [h1, h2]

/-- **`+put:in`** on the noun of a look set. -/
theorem ls_putIn_l2 (lib : Lib) (s : LS) (x : Nat) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C in.put.battery (C (A x) (C in.battery (C (HoonSet.toNoun s) layer2)))) in.put.battery
      = some (Tone.zero (HoonSet.toNoun (HoonSet.put s x))) :=
  minkR_of_nock lib gul tr (put_in_gate layer2 gorIn_morIn_layer2 _ _ _ (ls_putIn s x))

/-- **`+has:in`** on the noun of a look set. -/
theorem ls_hasIn_l2 (lib : Lib) (s : LS) (x : Nat) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C in.has.battery (C (A x) (C in.battery (C (HoonSet.toNoun s) layer2)))) in.has.battery
      = some (Tone.zero (flag (decide (x ∈ HoonSet.toList s)))) := by
  have h := has_in_gate layer2 gorIn_morIn_layer2.1 _ _ _ (ls_hasIn s x)
  have e : ∀ b : Bool, loob b = flag b := by intro b; cases b <;> rfl
  rw [e] at h
  exact minkR_of_nock lib gul tr h

/-! ## A gate handed to a library arm

A gate that an arm hands to `+levy`, `+skip`, `+turn` has no row in the table (the library arm is one jetted formula):
its run is a run of its Nock on a context of which the bell of the ARM knows the cores.  `arm_of_den` names the core
and the formula that the gate pulls from it. -/

/-- The noun that a knowledge fixes. -/
def K.val (st : Store) : K → Option Noun
  | .atom n => some (A n)
  | .lit i => some (st.env i)
  | .cell a b => (K.val st a).bind fun x => (K.val st b).map fun y => C x y
  | _ => none

theorem den_val {st : Store} : ∀ {k : K} {y F : Noun}, den st k y → K.val st k = some F → y = F
  | .atom n, y, F, h, e => by simp only [K.val, Option.some.injEq] at e; exact h.trans e
  | .lit i, y, F, h, e => by simp only [K.val, Option.some.injEq] at e; exact h.trans e
  | .cell a b, y, F, h, e => by
    simp only [K.val, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
    obtain ⟨x, hx, z, hz, rfl⟩ := e
    obtain ⟨p, q, rfl, hp, hq⟩ := h
    rw [den_val hp hx, den_val hq hz]
  | .any, _, _, _, e => by simp [K.val] at e
  | .void, _, _, _, e => by simp [K.val] at e
  | .when _ _, _, _, _, e => by simp [K.val] at e

/-- **A core of the context and the formula at an axis of it**: the core stands at `m`, its arm at `n`. -/
theorem arm_of_den {st : Store} (hS : st.OK) {k : K} {x : Noun} (hx : den st k x) (m n : Nat) (F : Noun)
    {p q : List Bool} (hp : axisPath m = some p) (hq : axisPath n = some q)
    (e : ((K.slotD st p k).bind fun k1 => (K.slotD st q k1).bind (K.val st)) = some F) :
    ∃ y, slot? m x = some y ∧ slot? n y = some F := by
  simp only [Option.bind_eq_some_iff] at e
  obtain ⟨k1, h1, k2, h2, h3⟩ := e
  obtain ⟨y, hy, hd⟩ := slotD_slot hS hp h1 hx
  obtain ⟨z, hz, hd2⟩ := slotD_slot hS hq h2 hd
  exact ⟨y, hy, by rw [hz, den_val hd2 h3]⟩

/-- A part of the noun, where it is known; below a noun that the store keeps whole, the part of that noun. -/
def K.slotN (st : Store) : List Bool → K → Option Noun
  | [], k => K.val st k
  | b :: rest, k =>
      match k.split st with
      | some p => K.slotN st rest (bif b then p.2 else p.1)
      | none => (K.val st k).bind fun y => slotAtPath y (b :: rest)

theorem slotN_sound {st : Store} (hS : st.OK) : ∀ (p : List Bool) (k : K) (x F : Noun),
    K.slotN st p k = some F → den st k x → slotAtPath x p = some F := by
  intro p
  induction p with
  | nil => intro k x F e hx; rw [den_val hx e]; cases F <;> rfl
  | cons b rest ih =>
    intro k x F e hx
    simp only [K.slotN] at e
    cases es : k.split st with
    | none =>
      rw [es] at e
      simp only [Option.bind_eq_some_iff] at e
      obtain ⟨y, hy, e⟩ := e
      rw [den_val hx hy]; exact e
    | some q =>
      obtain ⟨a, c⟩ := q
      rw [es] at e
      obtain ⟨h, t, rfl, ha, hc⟩ := split_sound hS es hx
      cases b with
      | false => exact ih _ h F e ha
      | true => exact ih _ t F e hc

/-- `arm_of_den` for an arm that has no row of its own: the store may keep it inside a noun that it does not cut. -/
theorem slot_of_den {st : Store} (hS : st.OK) {k : K} {x : Noun} (hx : den st k x) (n : Nat) (F : Noun)
    {q : List Bool} (hq : axisPath n = some q) (e : K.slotN st q k = some F) : slot? n x = some F := by
  have h := slotN_sound hS q k x F e hx
  unfold slot?; rw [hq]; exact h

end Link
end Formalization

#print axioms Formalization.Link.ls_cases
#print axioms Formalization.Link.ls_silt_l2
#print axioms Formalization.Link.ls_putIn_l2
#print axioms Formalization.Link.ls_hasIn_l2
#print axioms Formalization.Link.ls_tests
#print axioms Formalization.Link.arm_of_den
