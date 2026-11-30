module

public import lemmas.Hoon.PutBy
public import lemmas.Hoon.Treap
import all lemmas.Pill.Arm.By

@[expose] public section

namespace Formalization
namespace Hoon

open Nock Pill

@[nock_exec] theorem pick_map_loob (x : Option Bool) (yes no : Noun) (k : Noun → Option Noun) :
    ((x.map loob).bind fun t => (pick t yes no).bind k) =
      x.bind fun b => if b then k yes else k no := by
  cases x with
  | none => rfl
  | some b => cases b <;> rfl

/-! ## What `aptF` accepts -/

theorem not_isMap_lone_atom (mug : Noun → Nat) (x : Nat) :
    ¬ IsMap mug (C (A x) (C (A 0) (A 0))) := by
  intro h
  cases h

/-! ## The arm -/

end Hoon
end Formalization

end
