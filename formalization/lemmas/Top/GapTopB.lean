import lemmas.Top.GapTop
import lemmas.Link.State.Bridge

/-!
# The top at the state bridge (track ST, run one, 2026-12-23)

`Top.fullTop` (`lemmas/Top/GapTop.lean`) is free in the treap `M`, the type `H` of `jets-hot`, the frame bridge
`B` and the value `hot`, and asks `hd0` (the pill's inner core reads as the empty state).  **`fullTopB`** is
`fullTop` at the bridge of track ST (`Frame.bridge`, `lemmas/Link/State/Bridge.lean`): `M := Compiler.FinMap`,
`H := Unit`, `hot := ()`, `B := bridge`, with `hd0` discharged by the theorem `Frame.bridge_hd0`.

Binders gone from the list of what is owed: the data `M`, `H`, `B`, `hot`, and `hd0`.  What is left: the data
`A0`, `softSpot`, `fold`, `frozen`; `hpm` (the pill link, stated through `pkTop bridge ..` and `invTop bridge ..`:
the pill's `+poke` leaves the core `bridge.enc cr ov p st'`, `Frame.bridge_enc`); `hW`, `hWN`, `hRG`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace Formalization
namespace SkaModel
namespace Top

open Nock Formalization.SkaModel.Raw.RawStGenCheck Formalization.SkaModel.Total
open Formalization.SkaModel.PokeM Formalization.SkaModel.Ana Formalization.SkaModel.Bake
open Formalization.SkaModel.QRet Formalization.SkaModel.PokeF
open Formalization.SkaModel.Raw Formalization.SkaModel.RunSpec Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon Formalization.Compiler Formalization.SkaModel.Comp
open Formalization.SkaModel.Total.OptP Formalization.Pill Formalization.SkaModel.Opt Formalization.SkaModel.Opt.QRetO
open Formalization.SkaModel.Frame

/-- **THE TOP AT THE STATE BRIDGE: `Ska.Full`**, from the pill link at `Frame.bridge` and the three binders of the
tracks. -/
theorem fullTopB
    -- DATA: the arms that `%full`, `%fast` and `%dire` do not call (`%jets`, the total `+optimize`).
    (A0 : Arms FinMap TM (JX FinMap Total.Regs) Unit (CRX FinMap))
    -- DATA: the model of `+soft-spot`.
    (softSpot : Noun → Option Noun)
    -- DATA: the two flags of the analysis.
    {fold frozen : Bool}
    -- OWED, owner PIL: the pill's `+poke` computes the poke of the instance on every issued ovum, at every core
    -- that keeps what the interpreter reads and that `bridge.dec` reads as a state with `InvGL` and `StaticX`.
    (hpm : PokeModelAt (pkTop bridge A0 softSpot fold frozen) (invTop bridge A0 softSpot fold frozen))
    -- OWED, owner RN1.
    (hW : Total.WalkPreRest)
    -- OWED, owner RN1.
    (hWN : Total.WalkPreNRest)
    -- OWED, owner FIN.
    (hRG : RetGapS3) :
    Ska.Full :=
  fullTop bridge A0 softSpot bridge_hd0 hpm hW hWN hRG

end Top
end SkaModel
end Formalization

#check @Formalization.SkaModel.Top.fullTopB
#print axioms Formalization.SkaModel.Top.fullTopB
