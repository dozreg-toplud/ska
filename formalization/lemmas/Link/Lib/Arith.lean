import lemmas.Link.StdLib
import lemmas.Hoon.Layer1
import lemmas.Hoon.Axis

/-!
# Library links: the arithmetic gates and `+peg` (track LIB)

The gates of the pill's first layer (`Pill.layer1`), each the November link (`lemmas/Hoon/Arith.lean`,
`Dec.lean`, `Axis.lean`, over `nock`) moved to `minkR`, for every trace and scry gate.  The context is the
literal `layer1`: the arms read each other there (`arith_layer1`).  A loobean is in the model's encoder `flag`.

Where the Nock crashes and the model's function is total, the link has a side condition: `+peg` at a zero axis
(`Hoon.pegF` is total), `+sub` below zero (Lean's `-` is truncated), `+dec` of zero.
-/

namespace Formalization
namespace Link

open Nock SkaModel Hoon Compiler Pill

/-- The model's encoder of a loobean and the one of the November lemmas are one function. -/
theorem flag_eq_loob (b : Bool) : flag b = loob b := rfl

/-- **`+peg`** on two axes that are not zero: `Hoon.pegF`, the function every caller's model calls. -/
theorem peg_l2 (lib : Lib) (a b : Nat) (gul : Noun) (tr : Trace) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    minkR lib gul tr (C peg.battery (C (C (A a) (A b)) layer1)) peg.battery
      = some (Tone.zero (A (Hoon.pegF a b))) := by
  obtain ⟨hadd, _, hmul, _, _, _, _, _, _, _, hdiv, hmod⟩ := arith_layer1
  exact minkR_of_nock lib gul tr (peg_gate layer1 ⟨hadd, hmod, hmul, hdiv⟩ a ha b hb)

/-- **`+add`**. -/
theorem add_l2 (lib : Lib) (a b : Nat) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C add.battery (C (C (A a) (A b)) layer1)) add.battery = some (Tone.zero (A (a + b))) :=
  minkR_of_nock lib gul tr (add_gate layer1 decIn_layer1 a b)

/-- **`+sub`** where it does not go below zero (the Nock crashes there, `sub_gate_lt`). -/
theorem sub_l2 (lib : Lib) (a b : Nat) (gul : Noun) (tr : Trace) (h : b ≤ a) :
    minkR lib gul tr (C sub.battery (C (C (A a) (A b)) layer1)) sub.battery = some (Tone.zero (A (a - b))) :=
  minkR_of_nock lib gul tr (sub_gate layer1 decIn_layer1 b a h)

/-- **`+dec`** of a positive number (the Nock crashes at zero, `dec_gate_zero`). -/
theorem dec_l2 (lib : Lib) (n : Nat) (gul : Noun) (tr : Trace) (h : 0 < n) :
    minkR lib gul tr (C dec.battery (C (A n) layer1)) dec.battery = some (Tone.zero (A (n - 1))) :=
  minkR_of_nock lib gul tr (dec_gate layer1 n h)

/-- **`+mul`**. -/
theorem mul_l2 (lib : Lib) (a b : Nat) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C mul.battery (C (C (A a) (A b)) layer1)) mul.battery = some (Tone.zero (A (a * b))) :=
  minkR_of_nock lib gul tr (mul_gate layer1 arith_layer1.1 a b)

/-- **`+lth`**. -/
theorem lth_l2 (lib : Lib) (a b : Nat) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C lth.battery (C (C (A a) (A b)) layer1)) lth.battery
      = some (Tone.zero (flag (decide (a < b)))) :=
  minkR_of_nock lib gul tr (lth_gate layer1 decIn_layer1 a b)

/-- **`+lte`**. -/
theorem lte_l2 (lib : Lib) (a b : Nat) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C lte.battery (C (C (A a) (A b)) layer1)) lte.battery
      = some (Tone.zero (flag (decide (a ≤ b)))) :=
  minkR_of_nock lib gul tr (lte_gate layer1 arith_layer1.2.2.2.1 a b)

/-- **`+gte`**. -/
theorem gte_l2 (lib : Lib) (a b : Nat) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C gte.battery (C (C (A a) (A b)) layer1)) gte.battery
      = some (Tone.zero (flag (decide (b ≤ a)))) :=
  minkR_of_nock lib gul tr (gte_gate layer1 arith_layer1.2.2.2.1 a b)

/-- **`+gth`**. -/
theorem gth_l2 (lib : Lib) (a b : Nat) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C gth.battery (C (C (A a) (A b)) layer1)) gth.battery
      = some (Tone.zero (flag (decide (b < a)))) :=
  minkR_of_nock lib gul tr (gth_gate layer1 arith_layer1.2.2.2.2.1 a b)

/-- **`+max`**. -/
theorem max_l2 (lib : Lib) (a b : Nat) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C max.battery (C (C (A a) (A b)) layer1)) max.battery = some (Tone.zero (A (max a b))) :=
  minkR_of_nock lib gul tr (max_gate layer1 arith_layer1.2.2.2.2.2.2.1 a b)

/-- **`+min`**. -/
theorem min_l2 (lib : Lib) (a b : Nat) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C min.battery (C (C (A a) (A b)) layer1)) min.battery = some (Tone.zero (A (min a b))) :=
  minkR_of_nock lib gul tr (min_gate layer1 arith_layer1.2.2.2.1 a b)

#print axioms peg_l2
#print axioms add_l2
#print axioms sub_l2
#print axioms dec_l2
#print axioms mul_l2
#print axioms lth_l2
#print axioms lte_l2
#print axioms gte_l2
#print axioms gth_l2
#print axioms max_l2
#print axioms min_l2

end Link
end Formalization
