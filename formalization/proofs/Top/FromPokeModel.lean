import proofs.Sound.MainTheorem
import proofs.Link.Library.LibPillLeaves
import proofs.Link.State.OkX
import proofs.Total.RetsRead
import proofs.Total.RetsShapeSt
import proofs.Link.State.Bridge
import proofs.Link.Molds.Raw

/-!
# From a model of the poke to the premises of the assembly

The assembly (`proofs/Top/Assembly.lean`) derives the statement `Ska.Full` of `core/Statement.lean` from a
record of nine premises, `Assembly.Premises`.  The premise `Assembly.PokeModel` says that the Nock of
the pill's `+poke` computes a given model of the poke.  Seven others speak about that model alone.  This
file names the model that the proof uses and proves those seven for it.  The final theorem is
then left with two things to supply, and `proofs/Top/Full.lean` proves both: `Assembly.PokeModel`
(`full_of_pokeModel` and `full_of_pokeLink`), and the premise `checks` (no assertion of the interpreter fires
on the code of the compiler, `SkaModel.ChecksPass`), which is the theorem `pillChecksPass`.

A model function is a Lean function written by hand after the Hoon of one arm.  For example `Regs.registerFast`
(`proofs/Total/RegFastTyped.lean`) is the model function of `+register-fast`.  The model of the poke is the model
function of `+poke`, built from the model functions of the arms that `+poke` calls.

## 1. The definitions

1. `modelPoke B A0 softSpot fold frozen` is the model of the poke on cores.  The model functions work on a
   typed state of the compiler (`StX M H`), and the statement in `core/` speaks about cores, which are nouns.
   The two are connected by a bridge `B : FrBridge ..` (`proofs/Link/State/FrBridge.lean`).  A bridge is a
   reading of the compiler's inner core as a state of the model (`B.dec`), together with the way back
   (`B.enc`).  `modelPoke` reads the state from the core, runs the model of the poke on it, and writes the
   new state into a core.
2. `modelEnv softSpot` is the environment of the analysis: the model functions of `+he-sock` and of
   `+register-fast`, the threshold 32 (`he-threshold` in the Hoon), and a function `softSpot` for the arm
   `+soft-spot`, which stays a parameter here.
3. `coreInvariantOf B A0 softSpot fold frozen` is the property of a core under which the seven premises are
   proved: the bridge reads the core as a state that has the invariants `InvGL` and `StaticX` of
   `proofs/Sound`.
4. `PokeModelAt pk K` is the statement "the Nock of the pill's `+poke` computes the model `pk` at every core
   that has the property `K`".  It is an equality where the ovum comes from outside (`%full`, `%fast`).  On
   a `%dire`, which only the interpreter sends, it is one-way: where the model returns, the Nock returns the
   same, and nothing is said where the model does not return.

5. `retsFr B retsSt` reads `rets.cache` of a core: the shape of a bell's product, by which `+eval-blob` takes a
   product apart.  `retsFr B shapeSt` is the table of shapes that code is compiled against
   (`proofs/Total/RetsRead.lean`, `proofs/Total/RetsShapeSt.lean`).

## 2. The theorem

`premises_of_pokeModel` builds the record `Assembly.Premises` from a proof `hpm` of its first field.  The
other fields are filled as follows.

| field of `Premises` | what it says | filled by |
|---|---|---|
| `contract` | the code that the model returns satisfies the contract of its bell | `QRetO.soundOptC` (`proofs/Sound/MainTheorem.lean`), carried to cores by `sound_fr` |
| `halting` | the model returns on every `%full` whose formula is a cell | `fullAnswersJ`, carried to cores by `halting_fr` |
| `invStart` | the invariant holds at the core that the pill builds | `invGL_emptyN`, `invQM_emptyN`, and the hypothesis `hd0` that this core reads as the empty state |
| `invKept` | a `%fast` poke keeps the invariant | `fastKeepsGL`, `fastKeepsQM`, carried to cores by `invKept_fr` |
| `libSlam`, `libFormat`, `mookFormat` | three facts about the four functions of hoon.hoon that the model of the interpreter takes as given | `libSlam_libP`, `libFormat_libP`, `mookFormat_libP` (`proofs/Link/Library/LibPillLeaves.lean`) |

The theorem is stated for any treap `M`, any type `H` of the field `jets-hot`, and any bridge `B`, because
the facts of `proofs/Sound` and `proofs/Total` that it uses hold for all of them.  Its two hypotheses `hW`
and `hWN` say that the code which `+run` emits has the input invariant of `+optimize`.  They are the
theorems `Total.walkGivesOptimizerInputMono` and `Total.walkGivesOptimizerInput`
(`proofs/Total/WalkGivesOptimizerInput.lean`), and `full_of_pokeModel` passes them in.

`LibAt libP` is a local instance of this file.  The class has no field, and it only says which library the
statements of the section read, here the library `libP` of the pill (`proofs/Link/Library/LibPill.lean`).

## 3. The constants of the pill

The final theorem uses `modelPoke` at one bridge and four constants, and the last section of the file
defines the constants.  None of them is a free choice: each is what the pill does.

1. The bridge is `bridge` of `proofs/Link/State/Bridge.lean`, with `M := Compiler.FinMap` and `H := Unit`.
   The theorem `bridge_hd0` there proves `hd0`.
2. `pillFold := true` and `pillFrozen := false` are the two flags of the baking half of `+ska-poke`.  The
   Hoon (`desk/lib/nock-compilation.hoon`) has `=/  bake-mode  bake=~`, then
   `=/  fold=?  !@(off:bake-mode & |)` and `=/  frozen=?  !@(bake:bake-mode & |)`.  `!@(wing a b)` takes `a`
   when the wing does NOT exist.  `off:bake-mode` does not exist, so `fold` is `&`.  `bake:bake-mode` exists,
   so `frozen` is `|`.
3. `pillSoftSpot := Link.softSpotN` (`proofs/Link/Molds/Raw.lean`) returns the noun itself when it has the
   shape `[path pint]`.  The pill's arm `+soft-spot` is linked to this function by the generated theorem
   `Link.Gen.Spot.«s8/soft-spot».link` (`proofs/generated/Link/Spot/`).
4. `pillArms` has `none` at every arm.  The model of the poke replaces every arm that a `%full`, a `%fast`
   or a `%dire` poke calls by its model function (`armsI`) and `+optimize` by `optArm passesH`.  What is left
   of `pillArms` is read only at a `%jets` ovum.  The statement does not let a `%jets` ovum reach `+poke`
   (`Ska.Issued`), so the choice only says that the model does not answer one.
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
open Formalization.SkaModel.Glue (libP libSlam_libP libFormat_libP mookFormat_libP)
open Formalization.SkaModel.Frame

/-- The library of the section is the pill's, in this file only. -/
local instance libAtP : LibAt libP := ⟨⟩

variable {M : Type → Type → Type} [Treap M] {H : Type}

/-- **The environment of the analysis**: the model function `Compiler.heSock` of `+he-sock`, the model function
`Regs.registerFast` of `+register-fast`, the threshold 32 (`he-threshold`).  The model of `+soft-spot` is the
parameter. -/
noncomputable def modelEnv (softSpot : Noun → Option Noun) : Env Total.Regs := Compiler.heEnv softSpot Regs.registerFast

theorem modelEnv_he (softSpot : Noun → Option Noun) : (modelEnv softSpot).he = Compiler.heSock := rfl

theorem modelEnv_registerFast (softSpot : Noun → Option Noun) : (modelEnv softSpot).registerFast = Regs.registerFast := rfl

/-- **The model of the poke on cores**: the model of the poke at the environment `modelEnv`, with the model
`optArm passesH` of `+optimize`, on the cores that the bridge `B` reads. -/
noncomputable def modelPoke (B : FrBridge (StX M H) OkX) (A0 : Arms M TM (JX M Total.Regs) H (CRX M))
    (softSpot : Noun → Option Noun) (fold frozen : Bool) : Noun → Ovum → Option (Prod TM × Noun) :=
  pkFr B (pokeSF (armsI A0 (modelEnv softSpot) fold frozen) (optArm passesH))

/-- **The invariant under which the premises are proved**, on cores: the bridge reads the core as a state with
`InvGL` and `StaticX`. -/
def coreInvariantOf (B : FrBridge (StX M H) OkX) (A0 : Arms M TM (JX M Total.Regs) H (CRX M))
    (softSpot : Noun → Option Noun) (fold frozen : Bool) : Noun → Prop :=
  InvFr B (fun st => InvGL (M := M) (H := H) libP
    (pokeSF (armsI A0 (modelEnv softSpot) fold frozen) (optArm passesH)) st ∧ StaticX st)

/-! ## The link of `+poke` at the cores of an invariant -/

/-- **The link of `+poke` at the cores with a property `K`**: at every core that still holds the pill's code
(`CorIn`) and has `K`, the Nock of the pill's `+poke` computes the model `pk` as `Compiler.PokeAt` says.  That is
an equality of options on the ova from outside (`%full`, `%fast`), and one-way on a `%dire` (where the model
returns, the Nock returns the same). -/
def PokeModelAt (pk : Noun → Ovum → Option (Prod TM × Noun)) (K : Noun → Prop) : Prop :=
  ∀ cr, CorIn cr → K cr → PokeAt pk cr

/-! ## The premises of the assembly -/

/-- **`Assembly.Premises` at the pill's library `libP`**, from its first field `hpm`.  The other fields are
theorems about states of the model (the table in the header names them).  `sound_fr`, `halting_fr`,
`invKept_fr` and `invStart_fr` (`proofs/Link/State/FrBridge.lean`) carry each of them across the bridge `B` to
cores.  `hd0` says that the bridge reads the pill's inner core `cor` as the empty state.  `hW` and `hWN` are the
theorems `Total.walkGivesOptimizerInputMono` and `Total.walkGivesOptimizerInput`.  `hck` is the field `checks`:
no assertion of the interpreter fires on the code of the compiler.  `pillChecksPass` (`proofs/Top/Full.lean`)
proves it. -/
theorem premises_of_pokeModel (B : FrBridge (StX M H) OkX) (A0 : Arms M TM (JX M Total.Regs) H (CRX M))
    (softSpot : Noun → Option Noun) {fold frozen : Bool} {hot : H}
    (hd0 : B.dec cor = some (emptyN hot))
    (hpm : Assembly.PokeModel (modelPoke B A0 softSpot fold frozen) (retsFr B retsSt))
    (hck : ChecksPass libP (modelPoke B A0 softSpot fold frozen) (retsFr B retsSt) evalSane
      (ReachI libP (modelPoke B A0 softSpot fold frozen) (retsFr B retsSt) cor))
    (hW : Total.WalkGivesOptimizerInputMono) (hWN : Total.WalkGivesOptimizerInput) :
    Assembly.Premises libP (modelPoke B A0 softSpot fold frozen) (retsFr B retsSt) (retsFr B shapeSt)
      (coreInvariantOf B A0 softSpot fold frozen) := by
  have hW' := Total.walkPre_of_rest hW
  have hWN' := Total.walkPreN_of_rest hWN
  have hOk : OkKept (pokeSF (armsI A0 (modelEnv softSpot) fold frozen) (optArm passesH))
      (fun st => InvGL (M := M) (H := H) libP
        (pokeSF (armsI A0 (modelEnv softSpot) fold frozen) (optArm passesH)) st ∧ StaticX st) OkX :=
    okKeptX A0 (modelEnv softSpot) fold frozen _
  have hS : Sound libP (modelPoke B A0 softSpot fold frozen) (retsFr B retsSt) (retsFr B shapeSt)
      (coreInvariantOf B A0 softSpot fold frozen) :=
    sound_fr B hOk (QRetO.soundOptC (libS := libP) A0 hW' hWN')
  have hF : Assembly.InvKept (modelPoke B A0 softSpot fold frozen) (coreInvariantOf B A0 softSpot fold frozen) :=
    invKept_fr B hOk (fun st r q p st' hI hp =>
      ⟨fastKeepsGL A0 (softRetX_all hWN' sccFuelX) hW' hWN'
          (finishOpt_of_softPre RunSpec.softPre) hI.1 hp,
        fastKeepsQM (armsI A0 (modelEnv softSpot) fold frozen) rfl _ hI.2 hp⟩)
  have h0 : Assembly.InvStart (coreInvariantOf B A0 softSpot fold frozen) :=
    invStart_fr B hd0 ⟨invGL_emptyN A0 libP (modelEnv softSpot) fold frozen _ hot, invQM_emptyN _ _ libP hot⟩
  exact
    { checks := hck
      pokeModel := hpm
      contract := hS
      halting := halting_fr B (fun st s f₁ f₂ hI =>
        fullAnswersJ A0 (modelEnv_he softSpot) (modelEnv_registerFast softSpot)
          (softRetX_all hWN' sccFuelX libP) hW' st s f₁ f₂ hI.1.1)
      invStart := h0
      invKept := hF
      libSlam := libSlam_libP
      libFormat := libFormat_libP
      mookFormat := mookFormat_libP }

/-! ## The constants of the pill -/

/-- **The arms that the issued pokes do not call**: none answers.  The model of the poke reads this record
at a `%jets` ovum only. -/
def pillArms : Arms FinMap TM (JX FinMap Total.Regs) Unit (CRX FinMap) where
  skaPoke := fun _ _ _ _ _ => none
  jetRoot := fun _ _ _ => none
  sccOf := fun _ _ _ => none
  compileUnary := fun _ _ _ _ _ _ => none
  compileScc := fun _ _ _ _ _ => none
  optimize := fun s => s
  jetsPoke := fun _ _ => none
  fastPoke := fun _ _ _ => none

/-- **`+soft-spot` of the pill** (linked by `Link.Gen.Spot.«s8/soft-spot».link`). -/
def pillSoftSpot : Noun → Option Noun := Formalization.Link.softSpotN

/-- **`fold` of the pill**: `!@(off:bake-mode & |)` at `bake-mode = bake=~`. -/
def pillFold : Bool := true

/-- **`frozen` of the pill**: `!@(bake:bake-mode & |)` at `bake-mode = bake=~`. -/
def pillFrozen : Bool := false

/-- **The model of the poke at the constants of the pill**, on states. -/
noncomputable abbrev pillPoke : SX → Ovum → Option (Prod TM × SX) :=
  pokeSF (armsI pillArms (modelEnv pillSoftSpot) pillFold pillFrozen) (optArm passesH)

end Top
end SkaModel
end Formalization
