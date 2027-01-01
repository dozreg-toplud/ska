import proofs.Total.InstanceTypes
import proofs.Sound.Interpreter.Contract

/-!
# `rets.cache` of a state of the instance, as the contract reads it

`retsSt st` is the reader of `rets.cache`: the entry of a bell, the shape `+rets-scc` wrote for the products of
its function.  It is the `rets` of the contract of the pokes (`proofs/Sound/Interpreter/Contract.lean`) at the
instance.  The table of the contract, `shapeSt` (the shape of every bell with code, entry or not), is in
`proofs/Total/RetsShapeSt.lean`.

Definitions only: this file imports the types of the state and nothing of the proofs about them.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.QRet Formalization.Compiler
open Formalization.SkaModel.Ana Formalization.SkaModel.PokeM Formalization.SkaModel.Raw.RawStGenCheck

variable {M : Type → Type → Type} [Treap M] {H : Type}

/-- **`rets.cache` of a state, read at a bell.** -/
def retsSt (st : StX M H) : RetsOf := fun b => Treap.get st.cache.rest.rets b

end Formalization.SkaModel.Total
