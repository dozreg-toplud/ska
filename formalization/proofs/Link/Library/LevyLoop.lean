module

public import proofs.Link.Hoon.Lists
import all proofs.generated.Pill.Arm.Levy

/-!
# `+levy` with a gate that may crash

`+levy` stops at the first item whose test says no: a gate that crashes on a LATER item does not crash the arm.
`allOpt g l` is that fold for a partial test `g`: `none` where the gate crashes on an item that is reached.  The
loop lemma is `levy_loop` of `proofs/Link/Hoon/Lists.lean` with the gate's link asked only where the test returns.
-/

@[expose] public section

namespace Formalization
namespace Hoon

open Nock Pill

/-- The `+levy` of a test that may fail: items in order up to the first `false`. -/
def allOpt {α : Type} (g : α → Option Bool) : List α → Option Bool
  | [] => some true
  | x :: xs => (g x).bind fun b => if b then allOpt g xs else some false

theorem levyM_loop (c bp bs bc : Noun) (g : Noun → Option Bool) : ∀ (l : List Noun) (r : Bool),
    allOpt g l = some r →
    (∀ x ∈ l, ∀ y, g x = some y → nock (C bp (C x bc)) bp = some (loob y)) →
    nock (C levy.loop (C levy.battery (C (C (listN l) (C bp (C bs bc))) c))) levy.loop
      = some (loob r) := by
  intro l
  induction l with
  | nil =>
    intro r hr _
    simp only [allOpt, Option.some.injEq] at hr
    subst hr
    nock_open levy.loop
    simp [nock_exec]
  | cons x xs ih =>
    intro r hr hf
    simp only [allOpt, Option.bind_eq_some_iff] at hr
    obtain ⟨b, hb, hr⟩ := hr
    have hx := hf x (by simp) b hb
    nock_open levy.loop
    cases b with
    | true =>
      simp only [ite_true] at hr
      have hxs := ih r hr (fun y hy => hf y (by simp [hy]))
      simp [nock_exec, hx, hxs]
    | false =>
      simp only [Bool.false_eq_true, ite_false, Option.some.injEq] at hr
      subst hr
      simp [nock_exec, hx]

/-- Slamming the `+levy` gate on a list and a gate whose test `g` may fail, where the fold returns. -/
theorem levyM_gate (c bp bs bc : Noun) (g : Noun → Option Bool) (l : List Noun) (r : Bool)
    (hr : allOpt g l = some r)
    (hf : ∀ x ∈ l, ∀ y, g x = some y → nock (C bp (C x bc)) bp = some (loob y)) :
    nock (C levy.battery (C (C (listN l) (C bp (C bs bc))) c)) levy.battery = some (loob r) := by
  nock_open levy.battery
  simp only [nock_exec, levyM_loop c bp bs bc g l r hr hf]

end Hoon
end Formalization
