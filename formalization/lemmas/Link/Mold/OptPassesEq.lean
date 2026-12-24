import lemmas.Link.Mold.OptOnceEqC
import lemmas.Link.Mold.MiddleEq
import lemmas.Link.ModelEq.AliasLEq
import lemmas.Link.ModelEq.TrimT
import lemmas.Link.ModelEq.SwitchC

/-!
# The glue of the optimizer at the five functions of the links is `optimizeH` (track OPB)

The links of the five optimizer arms that `+optimize-once` and `+optimize` call are stated on functions in the
Nock's shape:

* `+remove-empty-middle`: `removeEmptyMiddleL fuel` (helper k27, `lemmas/Link/Mold/Middle.lean`);
* `+alias`: `aliasL` (track L2M, `lemmas/Link/ModelEq/AliasGateLink.lean`);
* `+trim-trace-hints`: `trimGuardT` (track TRM, `lemmas/Link/ModelEq/TrimT.lean`);
* `+remove-dead-code`: `removeDeadCodeC` (this track, `lemmas/Link/Mold/OptDead.lean`);
* `+switch-chains`: `switchChainsC sfuel` (track L2M, `lemmas/Link/ModelEq/SwitchC.lean`).

Each is the model's pass on blocks with no `%lti` (`removeEmptyMiddleL_eq`, `aliasL_eq`, `trimGuardT_eq`,
`removeDeadCodeC_eq`, `switchChainsC_eq`).  **`optimizeG_passes`** puts the five through `optimizeG_eqHC`: helper
k23's glue at these five functions is `Total.optimizeH fuel sfuel`, on a straight whose blocks have no `%lti`.
No premise is left on the model's side of the link of `+optimize`.
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp SkaModel.Opt Compiler

/-- **The glue at the functions of the five links is the driver's `+optimize`**, on blocks with no `%lti`. -/
theorem optimizeG_passes (fuel sfuel : Nat) (s : Straight (TreapMap Hoon.mugF)) (hb : Opt.NoLti s.blocks) :
    optimizeG (optOnceG (removeEmptyMiddleL fuel) aliasL trimGuardT removeDeadCodeC fuel) (switchChainsC sfuel)
      fuel s = Total.optimizeH fuel sfuel s :=
  optimizeG_eqHC fuel sfuel (fun b h => removeEmptyMiddleL_eq fuel b h)
    (fun k b rev topo h => aliasL_eq sfuel k b rev topo h) (fun b topo rev h => trimGuardT_eq b topo rev h)
    hdea_C (fun b h => switchChainsC_eq sfuel b h) s hb

end Link
end Formalization

#print axioms Formalization.Link.optimizeG_passes
