import proofs.Sound.Converse.BwdHint
import proofs.Sound.Compile.FinEnvSure

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The sure need, the total form: a subject that lacks a sure part makes the callee return the crash

At a soft call the caller's code fetches the parts of the callee's need itself.  Where the callee's SURE need
(`+sure-of`: "the shape of what a function reads first thing: on every path, before any hint that
keeps a trace frame or has an effect, and before any call that may crash") covers a part, a subject that lacks it
makes the CALLER crash at the call, with no call (`+need-soft` `|`).  The forward laws take of this
the PARTIAL promise `SureAt` (`proofs/Sound/Run/RunDirect.lean`): "whenever the reference of the callee returns on such
a subject, it returns the crash with the trace it was entered with", which follows from `SureReadAt`
(`sureAt_of_sureReadAt`, `proofs/Sound/Compile/FinEnvSure.lean`).  The backward direction needs
the TOTAL promise: on such a subject the reference of the callee RETURNS that crash.  Otherwise the code would
crash where Nock runs a call that does not return before it reads the part.

* `SureAtT`: the total form of `SureAt`.
* `SureReadAtT`: the total form of `SureReadAt`.  It holds of the compiler because a read is in the sure need only if
  nothing that `+hinted` answers `&` runs before it, and what `+hinted` answers `|` returns (`BwdHint.lean`).  The
  proof is in `BwdEnvRead.lean`: `sureReadT_envOf` for the environment of a compile, and `env_of_run_start2`,
  `env_of_unary_start2` for every compile of a run of the driver.
* `sureAtT_of_sureReadAtT`: `SureAtT` from `SureReadAtT`, at any need, by the same step as the partial form
  (`needSoft_atom`). -/

namespace Formalization.SkaModel.RunSpec
variable {gul : Noun}

namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck

/-- **(SURE-T) at a callee and its need**: a subject that fits the bell and lacks a part of the need makes the
reference of the callee RETURN the crash with the trace that it was entered with. -/
def SureAtT (code : Bell → Option Nomm) (b : Bell) (ned : NeedOrd) (gul : Noun := A 0) : Prop :=
  ∀ nb, code b = some nb → ∀ x, SkaModel.Fits b.less x → hasPartsOrd ned x = false →
    ∀ t, ∃ m, nommF libT gul code m t x nb = some (Tone.two t)

/-- **The total form of `SureReadAt`, of one entry of `sure.cache`** (a theorem at every compile of the driver, see the
head of the file): where the sure need says that the noun at an axis is a cell and the subject has an atom there, the
reference of the callee RETURNS the crash with the trace it was entered with. -/
def SureReadAtT (code : Bell → Option Nomm) (b : Bell) (sur : NeedOrd) (gul : Noun := A 0) : Prop :=
  ∀ nb, code b = some nb → ∀ x, SkaModel.Fits b.less x → ∀ z a, sureAt z sur b.less = some true →
    slot? z x = some (Noun.atom a) → ∀ t, ∃ m, nommF libT gul code m t x nb = some (Tone.two t)

/-- **(SURE-T) at a bell and a need from (SURE-READ-T)** of the sure need that `+need-soft` was asked with. -/
theorem sureAtT_of_sureReadAtT {code : Bell → Option Nomm} {b : Bell} {sur ned : NeedOrd}
    (hsr : SureReadAtT (gul := gul) code b sur) (hn : needSoft ned sur b.less = some false) : SureAtT (gul := gul) code b ned := by
  intro nb hcb x hx hp t
  obtain ⟨z, a, -, h1, h2⟩ := needSoft_atom ned sur b.less x hn hp
  exact hsr nb hcb x hx z a h1 h2 t

end Drv
end Formalization.SkaModel.RunSpec
