import proofs.Sound.Compile.FinEnvDef

/-!
# Arms of the door `comp` that the driver's model writes out in a caller

The model of the driver (`proofs/Sound/Compile/FinEnvDef.lean`, `Formalization.SkaModel.RunSpec.Drv`) has no function for two
arms of the door: their text stands inside `Drv.senvOf`, `Drv.sureOf` and `Drv.needOf`.  A link of an arm needs a
function that is the arm.  Here is the one for `+callee-sure`, with the equation to the caller's text.  The model is not changed.

```hoon
++  callee-sure
  |=  b-callee=bell
  ^-  need-ordered
  (~(gut by sure.cache.gen) b-callee [%none ~])
::
++  callee-compiled
  |=  b-callee=bell
  ^-  [need-ordered _gen]
  ?^  s=(~(get by nary.cache.gen) b-callee)  [need.u.s gen]
  =^  new-scc=(set bell)  sccs.cache.gen
    (scc-of b-callee calls.long-ska sccs.cache.gen)
  =^  m=(map bell straight)  cache.gen
    (compile-scc-in new-scc long-ska jets-hot cache.gen)
  [need:(~(got by m) b-callee) gen]
```

* `calleeSure` is the whole arm (it reads `sure.cache.gen`, a `Drv.Cache` here, and returns no `gen`).
* `+callee-compiled` is restated in `proofs/Link/Compile/Callee.lean` (`calleeCompiledX`), on the cache of the poke's model.
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp SkaModel.RunSpec

/-- **`+callee-sure`** (Hoon line 4655). -/
def calleeSure (c : Drv.Cache) (b : Bell) : NeedOrd := (Drv.get c.sure b).getD NeedOrd.none

end Link
end Formalization
