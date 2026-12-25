module

public import proofs.Link.Hoon.TapBy
import all proofs.generated.Pill.Arm.By
public import proofs.Model.Hoon.RepBy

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

end Hoon
end Formalization

end
