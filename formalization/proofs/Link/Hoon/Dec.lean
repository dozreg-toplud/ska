module

public import proofs.Link.Hoon.Basic
public import proofs.generated.Pill.Arm.Dec
import all proofs.generated.Pill.Arm.Dec
/-!
`+dec` of the pill's `hoon.hoon`, proved against `Nat` subtraction.

```hoon
++  dec
  ~/  %dec
  |=  a=@
  ~_  leaf+"decrement-underflow"
  ?<  =(0 a)
  =+  b=0
  |-  ^-  @
  ?:  =(a +(b))  b
  $(b +(b))
```

The gate reads nothing from its context, so the theorems hold for every
context `c`.  The nouns `dec.arm`, `dec.battery` and `dec.loop` are the ones
in the pill.
-/

@[expose] public section

namespace Formalization
namespace Hoon

open Nock Pill

/-- The context `c` holds the arm `+dec` at its axis. -/
abbrev DecIn (c : Noun) : Prop := slot? dec.axis c = some dec.arm

/-- The loop of `+dec` with counter `b`, in the gate whose sample is `n`. -/
theorem dec_loop (c : Noun) (n : Nat) : ∀ (k b : Nat), b + k + 1 = n →
    nock (C dec.loop (C (A b) (C dec.battery (C (A n) c)))) dec.loop = some (A (n - 1)) := by
  intro k
  induction k with
  | zero =>
    intro b h
    obtain rfl : n = b + 1 := by omega
    nock_open dec.loop
    simp only [nock_exec, ↓reduceIte, Nat.add_sub_cancel]
  | succ k ih =>
    intro b h
    have hne : n ≠ b + 1 := by omega
    nock_open dec.loop
    simp only [nock_exec, Noun.atom.injEq, hne, ↓reduceIte, ih (b + 1) (by omega)]

/-- Slamming the `+dec` gate on a positive atom `n` gives `n - 1`. -/
@[nock_exec] theorem dec_gate (c : Noun) (n : Nat) (h : 0 < n) :
    nock (C dec.battery (C (A n) c)) dec.battery = some (A (n - 1)) := by
  have hne : ¬ (0 = n) := by omega
  nock_open dec.battery
  simp only [nock_exec, Noun.atom.injEq, hne, ↓reduceIte, dec_loop c n (n - 1) 0 (by omega)]

/-- The arm `dec` builds the gate, with a bunted sample. -/
@[nock_exec] theorem dec_arm (c : Noun) : nock c dec.arm = some (C dec.battery (C (A 0) c)) := by
  nock_open dec.arm
  simp only [nock_exec]

end Hoon
end Formalization

end
