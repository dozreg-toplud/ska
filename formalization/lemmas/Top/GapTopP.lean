import lemmas.Top.GapTopB
import lemmas.Link.Mold.Raw

/-!
# The top with the data of the pill (track ST, run two, 2026-12-23)

`Top.fullTopB` (`lemmas/Top/GapTopB.lean`) is free in four data: the arms `A0`, the model `softSpot` of
`+soft-spot`, and the two flags `fold`, `frozen` of the analysis.  Here each is the constant that the pill has, and
**`fullTopP`** is `fullTopB` at them: no datum is left free.  What is owed is `hpm` (the pill link), `hW`, `hWN`.

* **`foldP := true`, `frozenP := false`**: the Hoon, `desk/lib/nock-compilation.hoon`.  Line 90: `=/  bake-mode
  bake=~` (the mode is the FACE of the constant).  Line 1498: `=/  fold=?  !@(off:bake-mode & |)`; line 1700:
  `=/  frozen=?  !@(bake:bake-mode & |)`.  `!@(wing a b)` takes `a` when the wing does NOT exist: `off:bake-mode`
  does not exist, so `fold` is `&`; `bake:bake-mode` exists, so `frozen` is `|`.  (By reading; the old instance
  read the same, `lemmas/Glue/Instance17.lean` 39.)
* **`softSpotP := Link.softSpotN`** (`lemmas/Link/Mold/Raw.lean`): the noun itself when it is `[path pint]`, the
  twin of `Compiler.softSpotF` (whose file does not build on this tree).  The analysis reads the field at a `%spot`
  hint with a constant clue (`Ana.spotHint`, `lemmas/Ska/Analysis.lean` 365): the Hoon's `(soft-spot ..)`.  The
  pill's arm is linked to this function: `Link.Gen.Spot.«s8/soft-spot».l2` (`lemmas/Link/Gen/Spot/L2.lean`,
  generated, track PIL).
* **`a0P`**: every arm `none` (`optimize` the identity).  `armsI` replaces every arm that `%full`, `%fast` and
  `%dire` call, and `pokeSF` replaces `optimize`; what is left of `A0` in the poke of the top is `jetsPoke`, the
  `%jets` branch, which is not issued (`Ska.Issued`).  The pill has no degree of freedom here: the choice says that
  the model of the top does not answer a `%jets` poke.

No datum of the four is a degree of freedom of the pill.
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

/-- **The arms that the issued pokes do not call**: none answers.  (Read by the poke of the top at a `%jets` ovum
only.) -/
def a0P : Arms FinMap TM (JX FinMap Total.Regs) Unit (CRX FinMap) where
  skaPoke := fun _ _ _ _ _ => none
  jetRoot := fun _ _ _ => none
  sccOf := fun _ _ _ => none
  compileUnary := fun _ _ _ _ _ _ => none
  compileScc := fun _ _ _ _ _ => none
  optimize := fun s => s
  jetsPoke := fun _ _ => none
  fastPoke := fun _ _ _ => none

/-- **`+soft-spot` of the pill** (linked by `Link.Gen.Spot.«s8/soft-spot».l2`). -/
def softSpotP : Noun → Option Noun := Formalization.Link.softSpotN

/-- **`fold` of the pill**: `!@(off:bake-mode & |)` at `bake-mode = bake=~`. -/
def foldP : Bool := true

/-- **`frozen` of the pill**: `!@(bake:bake-mode & |)` at `bake-mode = bake=~`. -/
def frozenP : Bool := false

/-- **The model's poke at the data of the pill**, on states. -/
noncomputable abbrev pokeP : SX → Ovum → Option (Prod TM × SX) :=
  pokeSF (armsI a0P (envTop softSpotP) foldP frozenP) (optArm passesH)

/-- **THE TOP WITH THE DATA OF THE PILL: `Ska.Full`**, from the pill link and the two binders of the walk. -/
theorem fullTopP
    -- OWED, owner PIL / ST: the pill link of `+poke` at the data of the pill (`Assembly.PokeModel`: an invariant
    -- of the cores with the laws of the one-way `%dire`, and the link at its cores).
    (hpm : Assembly.PokeModel (pkTop bridge a0P softSpotP foldP frozenP))
    -- OWED, owner RN1.
    (hW : Total.WalkPreRest)
    -- OWED, owner RN1.
    (hWN : Total.WalkPreNRest) :
    Ska.Full :=
  fullTopB a0P softSpotP hpm hW hWN

end Top
end SkaModel
end Formalization

#check @Formalization.SkaModel.Top.fullTopP
#print axioms Formalization.SkaModel.Top.fullTopP
