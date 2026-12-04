import lemmas.Ska.SofModel

/-! # The shape of the soft class, as a function (track K28)

`softShape dn n` is the DECIDABLE part of the class `Compiler.SoftChainOk2 .. dn msup n`
(`Compiler/CompRunSoftChain2.lean`): what the class asks of the nomm alone, clause by clause, with
no environment and no pill noun.  It is used twice: `Ska/SccLoopHintCheck.lean` evaluates it on the
dumped nomms of the corpus (the 20 soft one-bell compiles of the class), and
`Compiler.softChainOk2_of_shape` (`Compiler/CompSccOfSoftCall.lean`) takes it as the static premise
of the recursion that builds the class.  A new clause of the class is a new line here.

* `softShape`: the shape.  The flag `dn` is the class's: `true` where the nomm runs under `%done`
  only (the soft tail call `[%2 [%0 1] [%1 f] [~ b ~]]` is allowed), `false` under any goal.
* `softShape_sf`: a nomm of the shape at `dn = false` has no `%10` at axis `0` and no callee on
  its product path, so `+sound-far` returns on it on any code table (`sfClosed_softShape`).
-/

namespace Formalization
namespace SkaModel
namespace Comp

open Nock

/-- **The shape of the soft class** (`SoftChainOk2`, clause by clause). -/
def softShape : Bool → Nomm → Bool
  | dn, Nomm.n2 (Nomm.n0 1) (Nomm.n1 _) (some (_, Option.none)) => dn
  | dn, Nomm.n7 p q => softShape dn q && softShape false p
  | dn, Nomm.n11s tag q _ => !hintStatic tag && softShape dn q
  | dn, Nomm.n11d tag h q _ => !hintDynamic tag && safeNomm h && softShape dn q
  | _, Nomm.cons p q => softShape false p && softShape false q
  | _, Nomm.n10 a v q => a != 0 && softShape false v && softShape false q
  | _, Nomm.n0 _ => true
  | _, Nomm.n1 _ => true
  | _, _ => false

/-- **The only `%2` of the shape is the soft tail call**, and only under `%done`. -/
theorem softShape_n2 {dn : Bool} {p q : Nomm} {info : Option (Bell × Option Noun)}
    (h : softShape dn (Nomm.n2 p q info) = true) :
    dn = true ∧ p = Nomm.n0 1 ∧ ∃ f b, q = Nomm.n1 f ∧ info = some (b, Option.none) := by
  unfold softShape at h
  split at h <;> simp_all

/-- A nomm of the shape under any goal (`dn = false`) has no `%10` at axis `0` on its product
path and no callee there. -/
theorem softShape_sf : ∀ n : Nomm, softShape false n = true → SfNoAx0 n ∧ sfBells n = []
  | Nomm.n7 p q, h => by
    simp only [softShape, Bool.and_eq_true] at h
    exact softShape_sf q h.1
  | Nomm.n11s tag q _, h => by
    simp only [softShape, Bool.and_eq_true] at h
    exact softShape_sf q h.2
  | Nomm.n11d tag hh q _, h => by
    simp only [softShape, Bool.and_eq_true] at h
    exact softShape_sf q h.2
  | Nomm.cons p q, h => by
    simp only [softShape, Bool.and_eq_true] at h
    obtain ⟨hp1, hp2⟩ := softShape_sf p h.1
    obtain ⟨hq1, hq2⟩ := softShape_sf q h.2
    exact ⟨⟨hp1, hq1⟩, by simp only [sfBells, hp2, hq2, List.append_nil]⟩
  | Nomm.n10 a v q, h => by
    simp only [softShape, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    obtain ⟨hv1, hv2⟩ := softShape_sf v h.1.2
    obtain ⟨hq1, hq2⟩ := softShape_sf q h.2
    exact ⟨⟨Nat.pos_of_ne_zero h.1.1, hv1, hq1⟩, by simp only [sfBells, hv2, hq2, List.append_nil]⟩
  | Nomm.n0 _, _ => ⟨trivial, rfl⟩
  | Nomm.n1 _, _ => ⟨trivial, rfl⟩
  | Nomm.n2 p q info, h => by cases (softShape_n2 h).1
  | Nomm.n3 _, h => by simp [softShape] at h
  | Nomm.n4 _, h => by simp [softShape] at h
  | Nomm.n5 _ _, h => by simp [softShape] at h
  | Nomm.n6 _ _ _, h => by simp [softShape] at h
  | Nomm.n12 _ _, h => by simp [softShape] at h
  | Nomm.mean _ _ _ _ _, h => by simp [softShape] at h

/-- **`+sound-far` is closed on a nomm of the shape at `dn = false`**, at every depth and on every
code table: nothing is looked up. -/
theorem sfClosed_softShape (cod : Bell → Option Nomm) {n : Nomm} (h : softShape false n = true) :
    ∀ d, SfClosed cod d n
  | 0 => (softShape_sf n h).1
  | d + 1 => ⟨(softShape_sf n h).1, fun b hb => by rw [(softShape_sf n h).2] at hb; cases hb⟩

end Comp
end SkaModel
end Formalization
