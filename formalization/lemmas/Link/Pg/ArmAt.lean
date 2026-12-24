import lemmas.Link.Mold.LookSet

/-!
# The formula of an arm at an axis of a known context, where the store keeps the battery whole (track PG, run five)

`arm_of_den` (lemmas/Link/Mold/LookSet.lean) reads the arm through the parts of the bell's knowledge (`K.slotD`).
That needs the store of the table to hold the parts of the battery down to the arm.  A store holds them only where a
row of the table reads them: in a table that has the mold `pole` without the rows of `+alias`, the battery of the core
of `sock` and `cape` is one leaf of the store (a named noun of the pill), and `K.slotD` stops there.

`K.slotV` goes by the parts while the store has them and, at a leaf, on into the noun the leaf stands for.
`arm_of_denV` is `arm_of_den` over it: the same conclusion, in a table of either kind.
-/

set_option autoImplicit false

namespace Formalization
namespace Link

open Nock Pill Hoon SkaModel SkaModel.Comp Compiler

/-- The noun at a path of a knowledge: by the parts of the knowledge while the store has them, then inside the noun
of what is left. -/
def K.slotV (st : Store) : List Bool → K → Option Noun
  | [], k => K.val st k
  | b :: rest, k =>
      match k.split st with
      | some p => K.slotV st rest (bif b then p.2 else p.1)
      | none => (K.val st k).bind fun z => slotAtPath z (b :: rest)

theorem slotV_sound {st : Store} (hS : st.OK) : ∀ (p : List Bool) (k : K) (x F : Noun),
    den st k x → K.slotV st p k = some F → slotAtPath x p = some F := by
  intro p
  induction p with
  | nil =>
    intro k x F hx e
    simp only [K.slotV] at e
    obtain rfl := den_val hx e
    cases x <;> rfl
  | cons b rest ih =>
    intro k x F hx e
    simp only [K.slotV] at e
    cases es : k.split st with
    | none =>
      rw [es] at e
      simp only [Option.bind_eq_some_iff] at e
      obtain ⟨z, hz, hF⟩ := e
      obtain rfl := den_val hx hz
      exact hF
    | some q =>
      obtain ⟨a, c⟩ := q
      rw [es] at e
      obtain ⟨h, t, rfl, ha, hc⟩ := split_sound hS es hx
      cases b with
      | false => exact ih _ h F ha e
      | true => exact ih _ t F hc e

/-- **`arm_of_den` where the battery may be a leaf of the store**: the core `y` at the axis `m` of a context of
which the knowledge `k` is given, and the formula `F` at the axis `n` of the core. -/
theorem arm_of_denV {st : Store} (hS : st.OK) {k : K} {x : Noun} (hx : den st k x) (m n : Nat) (F : Noun)
    {p q : List Bool} (hp : axisPath m = some p) (hq : axisPath n = some q)
    (e : ((K.slotD st p k).bind fun k1 => K.slotV st q k1) = some F) :
    ∃ y, slot? m x = some y ∧ slot? n y = some F := by
  simp only [Option.bind_eq_some_iff] at e
  obtain ⟨k1, h1, h2⟩ := e
  obtain ⟨y, hy, hd⟩ := slotD_slot hS hp h1 hx
  refine ⟨y, hy, ?_⟩
  unfold slot?
  rw [hq]
  exact slotV_sound hS q k1 y F hd h2

end Link
end Formalization

#print axioms Formalization.Link.arm_of_denV
