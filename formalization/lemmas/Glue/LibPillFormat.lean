import lemmas.Glue.LibPillLeaves
import lemmas.Glue.Assemble13
import lemmas.Compiler.MookTon
import lemmas.Hoon.ScowUd
import lemmas.Hoon.SoftTank

/-!
# Glue: the format leaves of `libP` (`FormatLeaves13`)

The proofs of the four leaves are in `LibPillLeaves.lean` since track PIL (2026-12-22): they do not need the record of
`Assemble13.lean`, and that file builds on a head where this one does not.

Proved there: `rendRestTonFree` (`RendRestTonFree`) and `evalMookSame`
(`EvalMookSame`), from `Compiler/MookTon.lean`; `SkipMsgTonFree` from the
return of the cord alone (`skipMsgTonFree_of`), the tone half being
`skip_msg_ton`.

`SkipMsgReturns` from `ScowUdTape` (`skipMsgReturns_of`, by `skip_msg_some`):
`+sub`, the interpolation loop and `+crip` return.

`scowUdTape`: `+scow %ud` of layer 4 returns a tape on every atom
(`Hoon.scow_ud_tape`, `lemmas/Hoon/ScowUd.lean`), so `SkipMsgTonFree` holds
(`skipMsgTonFree`).

`softTankUnit`: `(soft tank)` of the pill is `~` or `[~ n]` on every noun
(`Hoon.soft_tank`, `lemmas/Hoon/SoftTank.lean`: the mold `+tank` returns or
crashes under `+mink`, `minkR`).

**`formatLeaves13`: `FormatLeaves13` proved**, with no hypothesis.
-/

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Pill Hoon Compiler

/-- **`FormatLeaves13` from its leaf F2.** -/
theorem formatLeaves13_of (h2 : SoftTankUnit) : FormatLeaves13 :=
  ⟨rendRestTonFree, h2, skipMsgTonFree, evalMookSame⟩

/-- **`FormatLeaves13` proved.** -/
theorem formatLeaves13 : FormatLeaves13 := formatLeaves13_of softTankUnit

end Glue
end SkaModel
end Formalization
