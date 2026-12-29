import proofs.Model.Ska.WorkerMask

namespace Formalization.SkaModel.Worker
open Formalization.Compiler

variable {Map : Type → Type} [HoonMap Map]

/-- The result of the trap of `+cut-input`, including both cursors and the renaming. -/
abbrev CutState (Map : Type → Type) := NeedOrd × Nat × Nat × Map Nat

def cutLoop (use : Nat → Bool) : NeedOrd → Nat → Nat → Map Nat → Option (CutState Map)
  | .none, r, w, ren => some (.none, r, w, ren)
  | .this, r, w, ren =>
    if use r then some (.this, r+1, w+1, HoonMap.put ren r w)
    else some (.none, r+1, w, ren)
  | .pair a b, r, w, ren => do
    let (x, i, j, m) ← cutLoop use a r w ren
    let (y, k, l, m') ← cutLoop use b i j m
    return (consOrd x y, k, l, m')
  | _, _, _, _ => none

def number : List Nat → Nat → Map Nat → Map Nat
  | [], _, m => m
  | x :: xs, w, m => number xs (w+1) (HoonMap.put m x w)

end Formalization.SkaModel.Worker
