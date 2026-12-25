import proofs.Sound.Compile.FinOracleM
import proofs.Sound.Compile.FinProg
import proofs.Sound.Backward.BwdArgs
import proofs.Sound.Run.RunBlurTrace

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The state-free oracle of `+mink` does not depend on the chosen subject

`minkO need c` (`FinOracleM.lean`) answers a call by arguments by `+mink` on A CHOSEN subject that fits the bell
and splits to the arguments.  That it answers as `+mink` on the subject of the caller is the law of `+mink` at
the same fuel on two subjects that agree at the need of the bell (`BellMAll`, `Drv.bellM_all`):

* `minkO_two`: `+mink` on a second fitting subject that agrees at the need answers as on the first.

No premise other than `BellMAll`, which is a theorem at the states of the pokes (`QRet.bellMJ`,
`FinNeedDetMJ.lean`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp

variable {σ : Type}

variable {code : Bell → Option Nomm} {need : Bell → Option NeedOrd} {c : Nat}

/-- `+mink` with the fuel `c` on a second subject that fits the bell and agrees with the first at the need of
the bell answers as on the first. -/
theorem minkO_two (hB : BellMAll code need) {b : Bell} {nb : Nomm} {nd : NeedOrd} (hc : code b = some nb)
    (hn : need b = some nd) {x y : Noun} (hx : SkaModel.Fits b.less x) (hy : SkaModel.Fits b.less y)
    (hag : Drv.agO nd x y) (gul : Noun) (t : Trace) {r : Tone} (hr : minkF libT gul c t x b.fol = some r) :
    ∃ r', minkF libT gul c t y b.fol = some r' ∧ ToneSame libT r r' :=
  hB gul c b nb nd hc hn x y t t r hx hy hag (Forall2.refl' (fun f => FrameSame.refl f) t) hr

end Formalization.SkaModel.RunSpec
