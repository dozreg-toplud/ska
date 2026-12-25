module

public import core.Nock
public import proofs.Model.Spec

/-! Definitions only: the declarations that the statements of `proofs/Sound/Run` depend on, with no proof
about them.  They were taken out of `proofs/Nock/Fuel.lean`, which holds the declarations that go with them. -/

@[expose] public section

namespace Formalization
namespace Nock

def axisPathFuel : Nat -> Nat -> Option (List Bool)
  | 0, _ => none
  | Nat.succ fuel, axis =>
      match axis with
      | 0 => none
      | 1 => some []
      | _ =>
          match axisPathFuel fuel (axis / 2) with
          | none => none
          | some path => some (path ++ [decide (axis % 2 = 1)])

def axisPath (axis : Nat) : Option (List Bool) :=
  axisPathFuel axis axis

def slotAtPath : Noun -> List Bool -> Option Noun
  | subject, [] => some subject
  | Noun.atom _, _ :: _ => none
  | Noun.cell head _, false :: rest => slotAtPath head rest
  | Noun.cell _ tail, true :: rest => slotAtPath tail rest

def slot? (axis : Nat) (subject : Noun) : Option Noun :=
  match axisPath axis with
  | none => none
  | some path => slotAtPath subject path

def editAtPath : List Bool -> Noun -> Noun -> Option Noun
  | [], replacement, _ => some replacement
  | _ :: _, _, Noun.atom _ => none
  | false :: rest, replacement, Noun.cell head tail =>
      match editAtPath rest replacement head with
      | none => none
      | some head' => some (C head' tail)
  | true :: rest, replacement, Noun.cell head tail =>
      match editAtPath rest replacement tail with
      | none => none
      | some tail' => some (C head tail')

def edit? (axis : Nat) (replacement subject : Noun) : Option Noun :=
  match axisPath axis with
  | none => none
  | some path => editAtPath path replacement subject

end Nock
end Formalization

end
