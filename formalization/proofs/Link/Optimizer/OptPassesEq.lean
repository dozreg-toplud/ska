import proofs.Link.Optimizer.OptOnceEqC
import proofs.Link.Optimizer.MiddleEq
import proofs.Link.Restated.AliasLEq
import proofs.Link.Restated.TrimT
import proofs.Link.Restated.SwitchC

/-!
# The glue of the optimizer at the five functions of the links is `optimizeH`

The links of the five optimizer arms that `+optimize-once` and `+optimize` call are stated on functions in the
Nock's shape:

* `+remove-empty-middle`: `removeEmptyMiddleL fuel` (`proofs/Link/Optimizer/Middle.lean`);
* `+alias`: `aliasL` (`proofs/Link/Restated/AliasGateLink.lean`);
* `+trim-trace-hints`: `trimGuardT` (`proofs/Link/Restated/TrimT.lean`);
* `+remove-dead-code`: `removeDeadCodeC` (`proofs/Link/Optimizer/OptDead.lean`);
* `+switch-chains`: `switchChainsC sfuel` (`proofs/Link/Restated/SwitchC.lean`).

Each is the model's pass on blocks with no `%lti` (`removeEmptyMiddleL_eq`, `aliasL_eq`, `trimGuardT_eq`,
`removeDeadCodeC_eq`, `switchChainsC_eq`), `+alias` also with no `%dox` of an empty list (`DoxNe`).  **`optimizeG_passes`** puts the five through `optimizeG_eqHC`: the glue at
these five functions is `Total.optimizeH fuel sfuel`, on a straight whose blocks have `LinkOK`.  No premise is left
on the model's side of the link of `+optimize`.
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp SkaModel.Opt Compiler

/-- **The glue at the functions of the five links is the driver's `+optimize`**, on blocks with `LinkOK`. -/
theorem optimizeG_passes (fuel sfuel : Nat) (s : Straight (TreapMap Hoon.mugF)) (hb : LinkOK s.blocks) :
    optimizeG (optOnceG (removeEmptyMiddleL fuel) aliasL trimGuardT removeDeadCodeC fuel) (switchChainsC sfuel)
      fuel s = Total.optimizeH fuel sfuel s :=
  optimizeG_eqHC fuel sfuel (fun b h => removeEmptyMiddleL_eq fuel b h.1)
    (fun k b rev topo h => aliasL_eq sfuel k b rev topo h.1 h.2) (fun b topo rev h => trimGuardT_eq b topo rev h.1)
    hdea_C (fun b h => switchChainsC_eq sfuel b h.1) s hb

end Link
end Formalization
