import proofs.Sound.Analysis.Analysis

/-!
# The bells of a map, in the two orders of a walk

`tapKeys` and `rapKeys`: the keys of a map whose keys are bells, in the order of `+tap` and in the order of `+rep`.
The scan model (`proofs/Total/ScanLoop.lean`) is written with them, and so are the model functions of the arms of
the door `comp` that read the cache (`proofs/Link/Compile/Callee.lean`).  They stand in a file of their own because
those model functions need nothing else of the scan: so the generated second facts of the trap of `+run`, which
name them, do not wait for the long line of files under `proofs/Sound/Run` and `proofs/Sound/Compile` to be built.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Ana

variable {M : Type → Type → Type} [Treap M]

/-- The bells of a map in the order of `~(tap by m)` / `~(tap in s)`. -/
def tapKeys {ν : Type} (m : M Bell ν) : List Bell := (Treap.tap m).map Prod.fst

/-- The bells of a map in the order in which `~(rep by m)` / `~(rep in s)` visits them. -/
def rapKeys {ν : Type} (m : M Bell ν) : List Bell := (Treap.rap m).map Prod.fst

end Formalization.SkaModel.Total
