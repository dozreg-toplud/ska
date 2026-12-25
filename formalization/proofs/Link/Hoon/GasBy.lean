module

public import proofs.Link.Hoon.PutBy
import all proofs.generated.Pill.Arm.By

/-!
`+gas:by` of the pill's `hoon.hoon` puts a list of pairs into a map, in the
order of the list.

```hoon
++  gas                                               ::  concatenate
  ~/  %gas
  |*  b=(list [p=_?>(?=(^ a) p.n.a) q=_?>(?=(^ a) q.n.a)])
  =>  .(b `(list _?>(?=(^ a) n.a))`b)
  |-  ^+  a
  ?~  b
    a
  $(b t.b, a (put p.i.b q.i.b))
```
-/

@[expose] public section

namespace Formalization
namespace Hoon

open Nock Pill

/-- A pair of nouns as a noun. -/
def pairNoun (x : Noun × Noun) : Noun := C x.1 x.2

/-- `+gas:by`: `putF` of each pair of the list, in order. -/
def gasF (mug : Noun → Nat) : Noun → List (Noun × Noun) → Option Noun
  | a, [] => some a
  | a, (k, v) :: rest =>
    match putF mug k v a with
    | some a' => gasF mug a' rest
    | none => none

@[nock_exec] theorem gas_arm (d : Noun) :
    nock d by.gas.arm = some (C by.gas.battery (C (A 0) d)) := by
  nock_open by.gas.arm; simp only [nock_exec]

theorem gas_loop {mug : Noun → Nat} (ctx : Noun) (hc : GorIn mug ctx ∧ MorIn mug ctx) :
    ∀ (l : List (Noun × Noun)) (a out : Noun), gasF mug a l = some out →
      nock (C by.gas.loop (C by.gas.battery (C (listN (l.map pairNoun)) (C by.battery (C a ctx)))))
        by.gas.loop = some out := by
  intro l
  induction l with
  | nil =>
    intro a out h
    cases h
    nock_open by.gas.loop
    simp [nock_exec]
  | cons x rest ih =>
    intro a out h
    obtain ⟨k, v⟩ := x
    simp only [gasF] at h
    cases hp : putF mug k v a with
    | none => rw [hp] at h; cases h
    | some a' =>
      rw [hp] at h
      nock_open by.gas.loop
      simp [nock_exec, pairNoun, put_arm, put_gate ctx hc k v a a' hp, ih a' out h]

/-- The gate `gas` of the door `by` with map `a`, slammed on a list of pairs. -/
theorem gas_gate {mug : Noun → Nat} (ctx : Noun) (hc : GorIn mug ctx ∧ MorIn mug ctx)
    (l : List (Noun × Noun)) (a out : Noun) (h : gasF mug a l = some out) :
    nock (C by.gas.battery (C (listN (l.map pairNoun)) (C by.battery (C a ctx)))) by.gas.battery
      = some out := by
  nock_open by.gas.battery
  simp only [nock_exec, gas_loop ctx hc l a out h]

end Hoon
end Formalization

end
