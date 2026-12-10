module

public import lemmas.Fuel
public import lemmas.Run.Model.Hoon.MapModel
/-!
Lean models of the `hoon.hoon` arms behind `+put:by`, as functions on nouns.

They are models, not specifications: `Hoon/Order.lean` and `Hoon/PutBy.lean`
prove that the Nock of the pill computes them, and `Hoon/Treap.lean` proves
what they do to a map.

`mug` is a parameter.  The proofs need a hash that is a function of the noun
and nothing else about it.
-/

@[expose] public section

namespace Formalization
namespace Hoon

open Nock







end Hoon
end Formalization

end
