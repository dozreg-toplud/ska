import proofs.Model.Ska.InputLay
import proofs.Model.Ska.BakeNeed

/-!
# Local input shape

A value is a tree of input axes. Zero denotes a value with no known
alias. The three sets record opens, whole uses and edits. Only membership
is observed, so insertions are represented by cons.
-/
namespace Formalization.SkaModel.Nary
open Nock

structure Usage where
  opened : List Nat := []
  whole : List Nat := []
  edited : List Nat := []

def useVal : Noun → Usage → Usage
  | .atom 0, u => u
  | .atom a, u => { u with whole := a :: u.whole }
  | .cell a b, u => useVal b (useVal a u)

def openVal (edit : Bool) : Noun → Usage → (Noun × Noun) × Usage
  | .cell a b, u => ((a,b),u)
  | .atom 0, u => ((A 0,A 0),u)
  | .atom a, u => ((A (2*a), A (2*a+1)), {u with opened := a :: u.opened, edited := if edit then a :: u.edited else u.edited})

def joinVal (l r : Noun) (u : Usage) : Noun × Usage :=
  if l = r then (l,u) else
  match l,r with
  | .cell a b, .cell c d =>
    let (x,u) := joinVal a c u
    let (y,u) := joinVal b d u
    (C x y,u)
  | _,_ => (A 0, useVal l (useVal r u))

def editVal (x : Noun) : List Bool → Noun → Usage → Noun × Usage
  | [], _, u => (x,u)
  | dir :: ds, v, u =>
    let ((h,t),u) := openVal true v u
    if dir then
      let (y,u) := editVal x ds t u
      (C h y,u)
    else
      let (y,u) := editVal x ds h u
      (C y t,u)

def slotVal : List Bool → Noun → Usage → Noun × Usage
  | [], v, u => (v,u)
  | dir :: ds, v, u =>
    let ((h,t),u) := openVal false v u
    slotVal ds (if dir then t else h) u

def useNomm : Nomm → Noun → Usage → Option (Noun × Usage)
  | .cons p q, v, u => do
    let (a,u) ← useNomm p v u
    let (b,u) ← useNomm q v u
    return (C a b,u)
  | .n0 0, _, u => some (A 0,u)
  | .n0 ax, v, u => do return slotVal (← axisPath ax) v u
  | .n1 _, _, u => some (A 0,u)
  | .n3 p, v, u | .n4 p, v, u => do
    let (a,u) ← useNomm p v u
    return (A 0,useVal a u)
  | .n2 p q _, v, u | .n5 p q, v, u | .n12 p q, v, u => do
    let (a,u) ← useNomm p v u
    let (b,u) ← useNomm q v u
    return (A 0,useVal a (useVal b u))
  | .n6 p q r, v, u => do
    let (a,u) ← useNomm p v u
    let (b,u) ← useNomm q v u
    let (c,u) ← useNomm r v u
    return joinVal b c (useVal a u)
  | .n7 p q, v, u => do
    let (a,u) ← useNomm p v u
    useNomm q a u
  | .n10 ax p q, v, u => do
    let (a,u) ← useNomm p v u
    let (b,u) ← useNomm q v u
    return editVal a (← axisPath ax) b u
  | .n11s _ q _, v, u => useNomm q v u
  | .n11d _ p q _, v, u => do
    let (a,u) ← useNomm p v u
    useNomm q v (useVal a u)
  | .mean p _ q _ _, v, u => do
    let (a,u) ← useNomm p v u
    useNomm q v (useVal v (useVal a u))

def stopAt (u : Usage) (a sib : Nat) : Prop :=
  a ≠ 1 ∧ (a ∈ u.whole ∨ (a ∉ u.edited ∧ (sib ∈ u.whole ∨ sib ∈ u.opened)))

instance (u : Usage) (a sib : Nat) : Decidable (stopAt u a sib) := by unfold stopAt; infer_instance

theorem axis_le {xs : List Nat} {a : Nat} (h : a ∈ xs) : a ≤ xs.sum := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h
      omega

/-- Recursion visits strictly larger axes, stopping at unopened nodes. -/
def shapeAt (u : Usage) (a sib : Nat) (pos : 0 < a) : NeedOrd :=
  if h : a ∈ u.opened then
    if stopAt u a sib then .this else
      .pair (shapeAt u (2*a) (2*a+1) (by omega)) (shapeAt u (2*a+1) (2*a) (by omega))
  else .this
termination_by u.opened.sum + 1 - a
decreasing_by
  all_goals
    have := axis_le h
    omega

def inputShape (n : Nomm) : Option NeedOrd := do
  let (v,u) ← useNomm n (A 1) {}
  return shapeAt (useVal v u) 1 0 (by decide)

end Formalization.SkaModel.Nary
