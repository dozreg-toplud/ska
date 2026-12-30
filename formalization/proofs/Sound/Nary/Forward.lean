import proofs.Model.Ska.InputShape

namespace Formalization.SkaModel.Nary
open Nock

private def selfBell : Bell := ⟨.void, C (A 0) (A 1)⟩

-- One recursive edge forwards the tail intact. The other edits its head.
private def loop (info : Option (Bell × Option Noun × Sock)) : Nomm :=
  .n6 (.n1 (A 0))
    (.n2 (.n10 6 (.n1 (A 7)) (.n0 1)) (.n1 (A 0)) info)
    (.n2 (.n10 2 (.n1 (A 7)) (.n0 1)) (.n1 (A 0)) info)

example : inputShape selfBell (loop (some (selfBell, none, .void))) =
    some (.pair .this (.pair .this .this)) := by decide +kernel

example : inputShape selfBell (loop none) =
    some (.pair .this .this) := by decide +kernel

example : inputShape selfBell (loop (some (selfBell, some (A 0), .void))) =
    some (.pair .this .this) := by decide +kernel

example : inputShape selfBell (loop (some (⟨.void, A 0⟩, none, .void))) =
    some (.pair .this .this) := by decide +kernel

example : (forwardVal (A 3) 3 {}).whole = [3] := by decide +kernel

-- Swapped fields still count as whole uses. Existing uses survive forwarding.
example : (forwardVal (C (A 3) (A 2)) 1 {edited := [2, 3]}).whole = [2, 3] := by decide +kernel
example : (forwardVal (C (A 2) (A 3)) 1 {whole := [3], edited := [2, 3]}).whole = [3] := by decide +kernel

end Formalization.SkaModel.Nary
