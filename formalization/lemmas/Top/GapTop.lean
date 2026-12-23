import lemmas.Bwd.BwdGapOpt
import lemmas.Glue.LibPillLeaves
import lemmas.Link.State.OkX

/-!
# The top at the pill's library: ONE list of what is owed (track FIN, run twenty-two, 2026-12-23)

The top of the tracks is `QRetO.gapOptC` (`lemmas/Bwd/BwdGapOpt.lean`): `Assembly.Gap` of the instance, at every
library of the class `LibAt`, from a list of binders.  This file takes it to the statement of
`core/Statement.lean`:

* **`pokeModel_of_at`**: THE INDUCTION OVER THE NOCK POKES.  `Assembly.PokeModel pk` asks the pill's `+poke` at
  every core with `CorIn`, that is (`lemmas/Compiler/EvalCall.lean` 54) at every core that the pill's `cor`
  becomes by issued pokes of the NOCK (`PokeReach`), with no word on its state.  A link of the pill holds at a
  core that reads as a state with the invariant of the model.  `PokeModelAt pk InvC` is `PokeModel` with that
  one hypothesis more (`InvC cr`), and `pokeModel_of_at` gives `PokeModel` back from it: by induction over
  `PokeReach`, every such core has `CorIn` and `InvC`, the step being the link at the core (which names the
  model's poke), the mold of the ovum (`Assembly.pokeValid`) and the model's keeps (`PokeSteps` for `%full` and
  `%dire`, `Assembly.InvKept` for `%fast`).
* **`gapTop`**: `gapOptC` at `lib := libP`, the library of the pill (`lemmas/Glue/LibPill.lean`), and at the
  environment `envTop softSpot` of the analysis.  Six binders of `gapOptC` are discharged or narrowed here:
  `hls`, `hlf`, `hmf` (the three facts of the library: `libSlam_libP`, `libFormat_libP`, `mookFormat_libP`,
  `lemmas/Glue/LibPillLeaves.lean`, no hypothesis), `hhe`, `hrf` (the two equations on the environment: `rfl`
  at `envTop`), and `hpm`, which is asked as `PokeModelAt` at the invariant of the top (`invTop`): the keeps
  that the induction reads are the top's own (`soundOptC`; `fastKeepsGL`, `fastKeepsQM`; the empty state).
* **`fullTop`**: `Ska.Full` by `Assembly.full_of` and the theorem `Assembly.cueLink`
  (`lemmas/Hoon/CueLink.lean`).  ITS BINDER LIST IS EVERYTHING STILL OWED; each binder has its owner in the
  signature.

`LibAt libP` is a LOCAL instance of this file (the class has no field: `⟨⟩`; there is no global instance, as
`lemmas/Run/Model/Ska/CompDirect.lean` rules), so every statement below that reads the library of the section
(`libT`) reads `libP`.

THE ENVIRONMENT.  `Env Total.Regs` (`lemmas/Ska/Analysis.lean` 261) has four fields: `he` (`+he-sock`),
`softSpot` (`+soft-spot`), `registerFast` (`+register-fast` on the registrations), `threshold` (`he-threshold`).
The top is free in it: `Ska.Full` does not name it, and the only binder that pins it is `hpm` (the pill's `+poke`
computes the poke of the instance at THIS environment).  `envTop softSpot` is `Compiler.heEnv softSpot
Total.registerFastN` (`lemmas/Compiler/HeSock.lean` 250): `he := Compiler.heSock` (the model that `he_sock_pill`
links to the pill's `+he-sock`), `registerFast := Total.registerFastN` (the totality track's model of the Hoon's
`+register-fast`, `lemmas/Total/RegFast.lean` 256), `threshold := 32` (the Hoon's `he-threshold`).  The field
`softSpot` stays a parameter: no law of the tracks reads it; the pill's is `Compiler.softSpotF`
(`lemmas/Compiler/SoftSpot.lean`, linked there; that file is outside the audit set, so it is not imported here).

THE DATA BINDERS of `fullTop`, each with what pins it.  `Ska.Full` names none of them; their owner is the owner of
the pill link (track PIL), who chooses them so that `hd0` and `hpm` hold.

* `M` with `[Treap M]`: the maps of the model's state (`long`, the three caches).  Pinned by `B` (its type is
  `FrBridge (StX M H) OkX`): the nouns of the pill's `+by` maps have to read as an `M`.  The laws of the tracks hold
  at every `Treap`.
* `H`: the type of `jets-hot` in the state.  Pinned by `B`.  No law reads a value of it: the jetted root of a
  `%full` poke is `jetRootN` (never taken), and `%jets` is not issued.
* `B : FrBridge (StX M H) OkX` (`lemmas/Link/State/FrBridge.lean`, `OkX.lean`; track ST, 2026-12-23): `dec`
  reads the state of a compiler's inner core, a state with `OkX`; `enc cr ov p st'` is the core that the poke of
  `cr` on the ovum `ov` leaves when the model returns the product `p` and the state `st'`; `dec_enc`.  Pinned by
  `hd0` (the pill's `cor` reads as the empty state) and by `hpm` (the core the Nock poke leaves is
  `B.enc cr ov p st'`).  The encoder reads the ovum and the product because two slots of the pill's state are no
  part of the model's state (`pend.jets`, `back.cole`): at the old form `StBridge` (`enc cr st'`) `hpm` was false
  at every bridge (`S/st/PendWitness.lean` of track ST).
* `A0 : Arms ..`: the arms that the three issued pokes do not call.  `armsI` replaces every arm they call
  (`skaPoke`, `sccOf`, `compileUnary`, `compileScc`, `jetRoot`, `fastPoke`), and `pokeSF` replaces `optimize` by
  `optArm passesH`; what is left of `A0` is `jetsPoke`.  Pinned by NOTHING: any value does.
* `softSpot : Noun → Option Noun`: the model of `+soft-spot`, the one field of the environment the top leaves
  free.  Pinned by `hpm`.  The pill's is `Compiler.softSpotF` (`lemmas/Compiler/SoftSpot.lean`, linked there to
  the pill's arm; BY READING here: that file is outside the audit set, so it is not imported and no theorem of
  this file names it).
* `fold frozen : Bool`: the two flags of the baking half of `+ska-poke` (`bake-mode`).  Pinned by `hpm`.  The old
  instance read the Hoon as `fold := true`, `frozen := false` (`lemmas/Glue/Instance17.lean` 39); by reading,
  not checked against the present pill.
* `hot : H`: `jets-hot` of the pill's core.  Pinned by `hd0`.

FROM `Gap` TO `Full`, WHAT IS READ AND ITS STATUS (nothing in this step is owed):

* `Assembly.CueRoot` (the cue of the pill is `root`): theorem `Assembly.cueRoot` (`Pill.Cue.cue_pill`), read
  inside `Assembly.full_of`.
* `Assembly.CueLink` (the pill's `+cue` is `cue` of `core/Cue.lean`): theorem `Assembly.cueLink`.
* `Assembly.OvumMold` (the mold `ovum` of the pill): theorem `Assembly.ovumMold`, read inside `Gap.reach` and the
  three statements.
* `Assembly.MookOther`, `PokeDireBad`, `listMoldIs`: theorems, read inside `Assembly.reach_model`.
* `Assembly.InvKept` (`%fast` keeps the invariant), `Assembly.InvStart` (the invariant at the pill's `cor`),
  `Assembly.Halting`, `Assembly.Contract`: FIELDS of `Gap`, which `gapOptC` gives (`fastKeepsQM`; `invQM_emptyN`
  through `hd0`; `fullAnswers` of the totality track; `soundOptC`).
* `Ska.Issued` (the ova a poke is asked at: `%full` and `%fast` from outside, `%full` and `%dire` by the
  interpreter) is inside the binder `hpm`: the pill's `+poke` is asked at issued ova only.
* `Assembly.PokeModel` itself, a field of `Gap`: `pokeModel_of_at` from the binder `hpm`, here.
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

/-- **The environment of the analysis that the top stands at**: `+he-sock` by its model, `+register-fast` by the
totality track's model on `Regs`, `he-threshold` 32; `+soft-spot` is the parameter. -/
def envTop (softSpot : Noun → Option Noun) : Env Total.Regs := Compiler.heEnv softSpot registerFastN

theorem envTop_he (softSpot : Noun → Option Noun) : (envTop softSpot).he = Compiler.heSock := rfl

theorem envTop_registerFast (softSpot : Noun → Option Noun) : (envTop softSpot).registerFast = registerFastN := rfl

/-- **The poke of the top**: the poke of the instance at `envTop`, with the Hoon's `+optimize`, on the cores that
the bridge `B` reads. -/
noncomputable def pkTop (B : FrBridge (StX M H) OkX) (A0 : Arms M TM (JX M Total.Regs) H (CRX M))
    (softSpot : Noun → Option Noun) (fold frozen : Bool) : Noun → Ovum → Option (Prod TM × Noun) :=
  pkFr B (pokeSF (armsI A0 (envTop softSpot) fold frozen) (optArm passesH))

/-- **The invariant of the top**, on cores: the core reads as a state with `InvGL` and `StaticX`. -/
def invTop (B : FrBridge (StX M H) OkX) (A0 : Arms M TM (JX M Total.Regs) H (CRX M))
    (softSpot : Noun → Option Noun) (fold frozen : Bool) : Noun → Prop :=
  InvFr B (fun st => InvGL (M := M) (H := H) libP
    (pokeSF (armsI A0 (envTop softSpot) fold frozen) (optArm passesH)) st ∧ StaticX st)

/-! ## The pill link at the cores of the invariant is the pill link -/

/-- **The pill link at the cores of an invariant**: `Assembly.PokeModel` (the pill's `+poke` computes `pk` on
every issued ovum at every core with `CorIn`) asked only where `InvC` holds. -/
def PokeModelAt (pk : Noun → Ovum → Option (Prod TM × Noun)) (InvC : Noun → Prop) : Prop :=
  ∀ cr, CorIn cr → InvC cr → ∀ ov : Ovum, Ska.Issued ov.toNoun →
    pokeN cr ov.toNoun = (pk cr ov).map fun r => C r.1.toNoun r.2

/-- `PokeModelAt` is weaker than `PokeModel`. -/
theorem PokeModelAt.ofModel {pk : Noun → Ovum → Option (Prod TM × Noun)} {InvC : Noun → Prop}
    (h : Assembly.PokeModel pk) : PokeModelAt pk InvC := fun cr hc _ ov hiss => h cr hc ov hiss

/-- **Every core that the pill's `cor` becomes by issued pokes of the Nock keeps what the interpreter reads and
has the invariant**, when the invariant holds at `cor`, the model's pokes keep it and the Nock's poke is the
model's at the cores that have it. -/
theorem reach_corIn_inv {pk : Noun → Ovum → Option (Prod TM × Noun)} {InvC : Noun → Prop}
    (hP : PokeSteps pk InvC) (hfast : Assembly.InvKept pk InvC) (h0 : Assembly.InvStart InvC)
    (hAt : PokeModelAt pk InvC) : ∀ cr, PokeReach cr → CorIn cr ∧ InvC cr := by
  intro cr h
  induction h with
  | start => exact ⟨Assembly.corIn_cor, h0⟩
  | @poke c ovo p c' _ hn hiss ih =>
    obtain ⟨hc, hI⟩ := ih
    obtain ⟨ov, rfl⟩ := Assembly.pokeValid Assembly.ovumMold c hc ovo _ hn
    have e := hAt c hc hI ov hiss
    rw [hn] at e
    cases e1 : pk c ov with
    | none => rw [e1] at e; cases e
    | some r =>
      rw [e1, Option.map_some, Option.some.injEq, Noun.cell.injEq] at e
      obtain ⟨-, rfl⟩ := e
      refine ⟨(pokeIs_of_frame hc (pokeFrame_corIn hc) (hAt c hc hI)).2 ov r e1 hiss, ?_⟩
      rcases iss_cases hiss with ⟨s, f, rfl⟩ | ⟨rs, q, rfl⟩ | ⟨b, m, rfl⟩
      · exact (hP.full c s f r.1 r.2 hI e1).1
      · exact hfast c rs q r.1 r.2 hI e1
      · exact (hP.dire c b m r.1 r.2 hI e1).1

/-- **`Assembly.PokeModel` from the link at the cores of the invariant.** -/
theorem pokeModel_of_at {pk : Noun → Ovum → Option (Prod TM × Noun)} {InvC : Noun → Prop}
    (hP : PokeSteps pk InvC) (hfast : Assembly.InvKept pk InvC) (h0 : Assembly.InvStart InvC)
    (hAt : PokeModelAt pk InvC) : Assembly.PokeModel pk :=
  fun cr hc ov hiss => hAt cr hc (reach_corIn_inv hP hfast h0 hAt cr hc.2.2).2 ov hiss

/-! ## The top -/

/-- **`Assembly.Gap` at the pill's library**: the record of `gapOptC` at `libP` and `envTop`, built here over the
frame bridge (`FrBridge`: `sound_fr`, `halting_fr`, `invKept_fr`, `invStart_fr`, with `okKeptX`) from the
state-level theorems that `gapOptC` reads; the three facts of the library and the two equations of the environment
discharged, the pill link asked at the cores of the invariant. -/
theorem gapTop (B : FrBridge (StX M H) OkX) (A0 : Arms M TM (JX M Total.Regs) H (CRX M))
    (softSpot : Noun → Option Noun) {fold frozen : Bool} {hot : H}
    (hd0 : B.dec cor = some (emptyN hot))
    (hpm : PokeModelAt (pkTop B A0 softSpot fold frozen) (invTop B A0 softSpot fold frozen))
    (hW : Total.WalkPreRest) (hWN : Total.WalkPreNRest) (hRG : RetGapS3) :
    Assembly.Gap libP (pkTop B A0 softSpot fold frozen) (invTop B A0 softSpot fold frozen) := by
  have hW' := Total.walkPre_of_rest hW
  have hWN' := Total.walkPreN_of_rest hWN
  have hOk : OkKept (pokeSF (armsI A0 (envTop softSpot) fold frozen) (optArm passesH))
      (fun st => InvGL (M := M) (H := H) libP
        (pokeSF (armsI A0 (envTop softSpot) fold frozen) (optArm passesH)) st ∧ StaticX st) OkX :=
    okKeptX A0 (envTop softSpot) fold frozen _ (fun st hI => (hI.1.1.at (A 0)).ps.invP.flags)
  have hS : Sound libP (pkTop B A0 softSpot fold frozen) (invTop B A0 softSpot fold frozen) :=
    sound_fr B hOk (QRetO.soundOptC (libS := libP) A0 (envTop_registerFast softSpot) hW' hWN' hRG)
  have hF : Assembly.InvKept (pkTop B A0 softSpot fold frozen) (invTop B A0 softSpot fold frozen) :=
    invKept_fr B hOk (fun st r q p st' hI hp =>
      ⟨fastKeepsGL A0 (envTop_registerFast softSpot) (softRetX_all hWN' hRG sccFuelX) hW' hWN'
          (finishOpt_of_softPre RunSpec.softPre) hI.1 hp,
        fastKeepsQM (armsI A0 (envTop softSpot) fold frozen) rfl _ hI.2 hp⟩)
  have h0 : Assembly.InvStart (invTop B A0 softSpot fold frozen) :=
    invStart_fr B hd0 ⟨invGL_emptyN A0 libP (envTop softSpot) fold frozen _ hot, invQM_emptyN _ _ libP hot⟩
  exact
    { pokeModel := pokeModel_of_at hS.toPokeSteps hF h0 hpm
      contract := hS
      halting := halting_fr B (fun st s f₁ f₂ hI =>
        fullAnswersJ A0 (envTop_he softSpot) (envTop_registerFast softSpot)
          (softRetX_all hWN' hRG sccFuelX libP) hW' st s f₁ f₂ hI.1.1)
      invStart := h0
      invKept := hF
      libSlam := libSlam_libP
      libFormat := libFormat_libP
      mookFormat := mookFormat_libP }

/-- **THE TOP: `Ska.Full`** (`core/Statement.lean`), from the list of what is owed.

DATA (free in the statement; chosen by the owner of `hpm`, track PIL): the treap `M`, the type `H` of
`jets-hot`, the bridge `B`, the arms `A0` that the pokes of the statement do not call, `softSpot`, the two flags
of the analysis `fold` and `frozen`, the value `hot`.

OWED, one binder each: `hd0`, `hpm` (PIL); `hW`, `hWN` (the walk: RN1, with the totality track's carries);
`hRG` (FIN, its two fields are RN1's facts). -/
theorem fullTop
    -- DATA, owner ST (track ST builds it; PIL's `hpm` is stated through it): the frame bridge between the
    -- compiler's inner core and the state of the model; its encoder reads the ovum and the product.
    (B : FrBridge (StX M H) OkX)
    -- DATA, owner PIL: the arms that `%full`, `%fast` and `%dire` do not call (`%jets`, the total `+optimize`).
    (A0 : Arms M TM (JX M Total.Regs) H (CRX M))
    -- DATA, owner PIL: the model of `+soft-spot` (the pill's: `Compiler.softSpotF`).
    (softSpot : Noun → Option Noun)
    -- DATA, owner PIL: the two flags of the analysis, and `jets-hot` of the pill's core.
    {fold frozen : Bool} {hot : H}
    -- OWED, owner PIL (brief PIL4, item 5): the pill's inner core `cor` reads as the EMPTY state of the model.
    (hd0 : B.dec cor = some (emptyN hot))
    -- OWED, owner PIL, the largest piece: the pill's `+poke` computes the poke of the instance on every issued
    -- ovum, at every core that keeps what the interpreter reads AND reads as a state with `InvGL` and `StaticX`.
    (hpm : PokeModelAt (pkTop B A0 softSpot fold frozen) (invTop B A0 softSpot fold frozen))
    -- OWED, owner RN1 (the walk at mono `&`; carried by TOT's `walkPre_of_rest`): three fields of `PreOpt` left
    -- (`proxy`, `view`, `cel`).
    (hW : Total.WalkPreRest)
    -- OWED, owner RN1 (the walk at mono `|`; carried by TOT's `walkPreN_of_rest`): five fields of `PreOptN` left
    -- (`proxy`, `args`, `view`, `psrc`, `cel`).
    (hWN : Total.WalkPreNRest)
    -- OWED, owner FIN (`lemmas/Fin/FinGapJ.lean`): two fields left, `norm` and `epi`; both are facts of `+run`
    -- at the state before `+coerce-lazy`, RN1's ((REQ-NORM) and (ENT-NORM); the field `epi` of `CallShape`).
    (hRG : RetGapS3) :
    Ska.Full :=
  Assembly.full_of (gapTop B A0 softSpot hd0 hpm hW hWN hRG) Assembly.cueLink

end Top
end SkaModel
end Formalization

#check @Formalization.SkaModel.Top.pokeModel_of_at
#check @Formalization.SkaModel.Top.gapTop
#check @Formalization.SkaModel.Top.fullTop
#print axioms Formalization.SkaModel.Top.pokeModel_of_at
#print axioms Formalization.SkaModel.Top.gapTop
#print axioms Formalization.SkaModel.Top.fullTop
