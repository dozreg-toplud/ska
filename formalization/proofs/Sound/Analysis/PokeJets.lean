import proofs.Sound.Analysis.BakeGraph

/-!
# The reverse of the call graph

`putJu` is `+put:ju` on the maps of the model, and `reverseGraph` is the arm `+reverse-bell-graph`, which the `%jets`
branch of `+poke` runs to find the callers of a bell.  The final theorem has no `%jets` poke.
-/

namespace Formalization
namespace SkaModel

open Nock Ana

namespace Jets

variable {M : Type → Type → Type} [Treap M]

/-- `~(put ju m) k v`. -/
def putJu (m : M Bell (M Bell Unit)) (k v : Bell) : M Bell (M Bell Unit) :=
  Treap.put m k (Treap.put (Treap.gut m k Treap.empty) v ())

/-- `+reverse-bell-graph`: callee to callers. -/
def reverseGraph (g : M Bell (M Bell Unit)) : M Bell (M Bell Unit) :=
  (Treap.rap g).foldl (fun acc e => (Treap.rap e.2).foldl (fun acc c => putJu acc c.1 e.1) acc) Treap.empty

end Jets

end SkaModel
end Formalization
