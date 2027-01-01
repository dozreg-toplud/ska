import proofs.Link.State.StateEncoders
import proofs.Link.Interpreter.EvalCall
import proofs.Link.Interpreter.PokeFrame

/-!
# The reader of `rets.cache` on a core that encodes a state

`+eval-blob` reads `rets.cache` in the noun of the compiler's core and pulls `+eval-parts` and `+eval-box` in the
library core behind it.  `Compiler.RetsIn rt cr` says what the link of `+eval-blob` needs of both.  Here it is
proved at every core that is the noun of a state (`coreNoun`), for a reader that gives the entries of that state.

* The library core: the pokes leave axis `15` alone (`pokeReach_frame`).
* The map: axis `1918` of `coreNoun` is the noun of the map `rets.cache` (`cacheNoun`).

Nothing is said about the entries: that an entry is the shape of its bell's product is a fact of `Sound`.
-/

set_option autoImplicit false

namespace Formalization
namespace SkaModel
namespace Frame

open Nock Formalization.Pill Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.Total
open Formalization.SkaModel.QRet Formalization.Hoon

/-- **`RetsIn` at a core that encodes a state**, for a reader that gives the entries of that state. -/
theorem retsIn_coreNoun {rt : Noun → Bell → Option Rets} {cr : Noun} (hc : CorIn cr) {b2 b6 lib pend : Noun} {st : SX}
    (e : cr = coreNoun b2 b6 lib st pend) (hr : ∀ b, rt cr b = Treap.get st.cache.rest.rets b) : RetsIn rt cr := by
  refine ⟨(pokeReach_frame hc.2.2).2.2.trans cor_lib4, FinMap.toNoun Rets.toNoun st.cache.rest.rets, ?_, fun a => ?_⟩
  · subst e
    simp [coreNoun, stNoun, cacheNoun, nock_exec]
  · rw [hr a]
    exact FinMap.getF_toNoun Rets.toNoun st.cache.rest.rets a

end Frame
end SkaModel
end Formalization
