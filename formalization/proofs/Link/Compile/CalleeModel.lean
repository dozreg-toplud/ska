import proofs.Link.Compile.Callee
import proofs.Link.Restated.Drv
import proofs.Total.PokeGlue
import proofs.Total.DrvFinal
import proofs.Total.ScanLoopRet

/-!
# The restated `+callee-sure` is the model function of the driver

`calleeSureX` (`proofs/Link/Compile/Callee.lean`) is `+callee-sure` on the cache of the poke model, the type that
has the noun.  The model of the driver has the arm as `calleeSure` (`proofs/Link/Restated/Drv.lean`) on its own
cache, two association lists.  This file has the one equation between them, at the lists that the poke model hands
to the driver (`Total.cacheOf`).  It stands apart from the restated functions because it alone needs the model of the driver
and the proofs about the poke: the restated functions, which the generated second facts of the trap of `+run` name,
do not wait for those files to be built.
-/

set_option autoImplicit false

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp SkaModel.RunSpec SkaModel.PokeM SkaModel.Total SkaModel.Ana Compiler Pill
open Formalization.SkaModel.Raw.RawStGenCheck

/-- **The restated function equals the model function**: `+callee-sure` on the lists that the poke model hands to the
driver. -/
theorem calleeSureX_eq (c : CacheX) (b : Bell) : calleeSureX c b = calleeSure (cacheOf c) b := by
  unfold calleeSureX calleeSure cacheOf
  rw [get_tap]

end Link
end Formalization
