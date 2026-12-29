import proofs.Model.Ska.ToStraight
import proofs.Model.Ska.Contract
import proofs.Model.Ska.CompTop

namespace Formalization.SkaModel.Worker
open Comp Formalization.Compiler

/-- The inner loop of `actuals`. Indices count all pre-trim operands. -/
def select (use : Nat → Bool) : Nat → List α → List α
  | _, [] => []
  | i, x :: xs =>
    let tail := select use (i+1) xs
    if use i then x :: tail else tail

/-- `+kept-by` filters an edge on its destination's parameter numbers.
An absent argument is an operand too, and must retain its position. -/
def keptBy (use : Nat → Bool) : List (Option Nat) → List Nat → Option (List (Option Nat))
  | [], [] => some []
  | x :: xs, p :: ps => (keptBy use xs ps).map fun rest => if use p then x :: rest else rest
  | _, _ => none

/-- The tree and original input cursor of `+cut-input`. The old keys
written to the renaming map are listed in order of increasing new index.
Only `%none`, `%this` and pairs occur in the baked worker layout. -/
structure Cut where
  need : NeedOrd
  next : Nat
  keys : List Nat

def cutInput (use : Nat → Bool) : NeedOrd → Nat → Option Cut
  | .none, i => some ⟨.none, i, []⟩
  | .this, i =>
    if use i then some ⟨.this, i+1, [i]⟩ else some ⟨.none, i+1, []⟩
  | .pair a b, i => do
    let x ← cutInput use a i
    let y ← cutInput use b x.next
    return ⟨consOrd x.need y.need, y.next, x.keys ++ y.keys⟩
  | _, _ => none

end Formalization.SkaModel.Worker
