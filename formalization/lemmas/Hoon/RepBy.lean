module

public import lemmas.Hoon.TapBy
import all lemmas.Pill.Arm.By

/-!
`+rep:by` and `+rep:in` of the pill's `hoon.hoon` (the two arms are the same
noun): fold a gate over the nodes of a treap.

```hoon
++  rep                                               ::  reduce to product
  ~/  %rep
  |*  b=_=>(~ |=([* *] +<+))
  |-
  ?~  a  +<+.b
  $(a r.a, +<+.b $(a l.a, +<+.b (b n.a +<+.b)))
```

**The order.**  At a node the gate first takes the node and the
accumulator, then the fold goes through the left subtree, then through the
right subtree: the nodes in pre-order (`preorder`).  That is not the order of
the keys; it is the order of the treap's shape, which `+mor` (the mug of the
mug of the keys) decides.  For a map the nodes are the pairs `[k v]`, for a set
the keys.

The gate `b = [bp [e acc] bc]` is slammed as `+rep` does it; the theorems
assume that slamming it on `[x acc]` gives `f x acc` for every `x` and `acc`.
-/

@[expose] public section

namespace Formalization
namespace Hoon

open Nock Pill

@[nock_exec] theorem rep_arm (d : Noun) :
    nock d by.rep.arm
      = some (C by.rep.battery (C (C (C (A 0) (A 13)) (C (C (A 0) (A 0)) (A 0))) d)) := by
  nock_open by.rep.arm; simp only [nock_exec]

/-- The nodes of a tree in pre-order: the root, the left subtree, the right
subtree. -/
def preorder : Noun → List Noun
  | Noun.cell n (Noun.cell l r) => n :: (preorder l ++ preorder r)
  | _ => []

/-- The nodes of a tree in pre-order are those that `+tap` lists. -/
theorem mem_preorder_tapList : ∀ (a x : Noun), x ∈ preorder a ↔ x ∈ tapList a
  | Noun.atom _, x => by simp [preorder, tapList]
  | Noun.cell n (Noun.atom _), x => by simp [preorder, tapList]
  | Noun.cell n (Noun.cell l r), x => by
    have hl := mem_preorder_tapList l x
    have hr := mem_preorder_tapList r x
    simp only [preorder, tapList, List.mem_cons, List.mem_append, hl, hr]
    constructor
    · rintro (h | h | h)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
    · rintro (h | h | h)
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)

end Hoon
end Formalization

end
