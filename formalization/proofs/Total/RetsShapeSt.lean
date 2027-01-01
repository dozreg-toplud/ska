import proofs.Total.SccOfSpec
import proofs.Total.RetsRead

/-!
# The table of shapes of a state of the instance

`shapeSt st` is the `tab` of the contract of the pokes at the instance: the shape of a bell is what `+rets-scc`
at the SCC of the bell leaves for it, run from `rets.cache` of the state (`shapeAt`,
`proofs/Model/Ska/Rets.lean`), on the tables read off the state alone (`tabSt`): the code table, `calls`, the
flags and the rings of the state, the model of `+inlined`, and for the SCC of a bell what `+scc-of` gives on
`sccs.cache` (`sccRead`).  At a key of `rets.cache` it is the entry (`retsSt`, `RetsRead.lean`); at a bell that
only the model of the driver compiles it is the entry `+rets-scc` would write.

Definitions only.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.QRet Formalization.Compiler
open Formalization.SkaModel.Ana Formalization.SkaModel.PokeM Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec

variable {M : Type → Type → Type} [Treap M] {H : Type}

/-- **The table of the driver read off a state alone**: `tab0X` with the model of `+inlined` at the depth "number
of bells of the code table", the SCC of a bell as `+scc-of` gives it on `sccs.cache`.  (The table `tabX` that a
compile runs on is this one under the invariant of the state: there is one reading of the SCCs, `sccT_unique`.) -/
noncomputable def tabSt (st : StX M H) : Drv.Tab :=
  withInl (tab0X st.long st.jets) (sccOrd (tab0X st.long st.jets) (sccRead sccFuelX st.long st.cache.sccs))
    (fun _ => (Treap.tap st.long.code).length)

/-- **The shape of a bell at a state**: `shapeAt` on the tables of the state, from `rets.cache` of the state, at
the fuel "number of bells of the code table, and one". -/
noncomputable def shapeSt (st : StX M H) : RetsOf :=
  shapeAt (tabSt st).inl (fun b => ((tabSt st).hot b).isSome) (retsKids (tabSt st))
    (fun b => (sccOrd (tab0X st.long st.jets) (sccRead sccFuelX st.long st.cache.sccs) b).1)
    ((Treap.tap st.long.code).length + 1) (Treap.tap st.cache.rest.rets)

end Formalization.SkaModel.Total
