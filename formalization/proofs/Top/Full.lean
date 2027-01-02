import core.Statement

import proofs.Top.FromPokeModel
import proofs.Total.WalkGivesOptimizerInput
import proofs.Total.StrClosed
import proofs.Link.State.FastCrash
import proofs.Link.State.PokeLink
import proofs.Link.Analysis.SkaPokeLinkProved
import proofs.Link.Mono.CompiledLinksProved
import proofs.Link.Poke.OptNock
import proofs.Link.Poke.FastBranchLink
import proofs.Sound.Interpreter.ChecksParts
import proofs.Link.Interpreter.SaneOf
import proofs.Link.State.SaneCore
import proofs.Link.State.RetCore
import proofs.Link.State.ArityCore
import proofs.Link.State.ClueCore
import proofs.Link.State.PairCore

/-!
# The final theorem: `ska_full : Ska.Full`

`Ska.Full` is the statement of `core/Statement.lean`.  This file proves it in three steps and one more, and
every step is one application of theorems of other files.  `proofs/Top/README.md` is a sketch of the whole proof.

## The assertions of the interpreter

The interpreter of the IR (`+eval-blob`) asserts what the runtime assumes of the code it runs: the blocks of a
function have no cycle and each register is written once (`+eval-sane`), the hints pair up on the path that
runs (`+eval-pair`), a product returns in the shape that its caller takes it in (the argument `ret` of
`+eval-blob`), and a call passes as many arguments as its callee takes, a `%meaf` frame of a trace as many as
its arm takes.  The model of the pill's interpreter is therefore the interpreter WITH the assertions
(`EvalTopH`, `RunIH` of `proofs/Sound/Interpreter/Checked.lean`; the links are `proofs/Link/Interpreter/`,
complete in both directions).  Every theorem about the meaning of the code is about the interpreter WITHOUT them
(`EvalTop`, `RunI`).

* From the pill to the meaning, an assertion only takes runs away: `evalTopH_evalTop`, `runIH_runI`.
* From the meaning to the pill, the assertions must not fire on the code that the compiler emits.  This is
  `SkaModel.ChecksPass`, at the pill's model of the poke and the states that the pill's core reaches:
  `PillChecksPass` below.  It is a theorem, `pillChecksPass`.  `NockEquivalence` (Nock to interpreter) and
  `MockEquivalence` (`+mock` to interpreter) need it; `Loads`, `CueCorrect`, `Halts` and the two other directions
  do not.

`PillChecksPass` has two fields, `top` (for `+eval-top`) and `run` (for `+eval-top` followed by `+eval-mook`).
Each asks, of the code of every bell that a run calls: (a) `Compiler.evalSane` holds of it
(`proofs/Link/Interpreter/EvalSane.lean`): the walk `bbTopo` from block `0` finds no edge that goes back, and
no register is written twice or is an argument; (b) on the path that the interpreter takes through it, every
epilogue (`%hse`, `%hde`, `%hte`) closes the innermost open prologue of its kind (and of its tag, for `%hse` and
`%hde`; `%hte` closes a trace frame whatever pushed it: `%htp`, `%hmp`, `%hcp`), the clue register of `%hdp`,
`%hde` and `%htp` holds a value, and no hint is open where the activation ends (`%don`, `%dox`,
`%jmp`, `%jsp`); (c) the activation returns in the shape `ret` of its caller: `%don` and `%jsp` where the caller
takes one noun, `%dox` with its own shape equal to `ret`, `%jmp` with `ret` handed on, and `rets.cache` has the
same shape for the bell of a `%cal` before and after its run; (d) every call on that path, and every `%meaf`
frame that `+eval-mook` renders, passes as many values as the code of its bell has arguments.

Each is a theorem: (a) is `saneCode_of` (`proofs/Link/State/SaneCore.lean`), (c) is `retPass_pill`
(`proofs/Link/State/RetCore.lean`), (d) is `arityPass_pill` and `framePass_pill`
(`proofs/Link/State/ArityCore.lean`).  Of (b) the clue registers are `cluePass_pill`
(`proofs/Link/State/ClueCore.lean`): the clue register of an op is one of its real reads, and every real read on
every path from the entry of the code finds a value (`Opt.ReadsOK`).  The pairing of (b) is `pairPass`
(`proofs/Link/State/PairCore.lean`).  It follows from the static bracket of the hints (`SkaModel.Safe`,
`proofs/Sound/Interpreter/PairOf.lean`): the run pairs up where the code has the bracket (`pairPass_of_code`),
every pass of `+optimize` keeps the bracket (`Opt.optArm_safe`, `proofs/Sound/Optimizer/SafeDriver.lean`), and
the code that a compile hands to `+optimize` has it (`safeIn`; the walk of `+run`, `+kerf`, the finish of the
soft calls and `+to-straight` keep the bracket, `proofs/Sound/Run/Hin*.lean` and `proofs/Total/PairIn.lean`).

## The steps

1. `full_of_pokeModel`.  The assembly (`proofs/Top/Assembly.lean`) derives `Ska.Full` from a record of nine
   premises, `Assembly.Premises`.  `premises_of_pokeModel` (`proofs/Top/FromPokeModel.lean`) proves seven of
   them for the model of the poke that the proof uses.  So `Ska.Full` follows from the two others:
   `Assembly.PokeModel` (the Nock of the pill's `+poke` computes that model at every core with an invariant
   that the pokes keep) and `PillChecksPass`.
2. `full_of_pokeLink`.  `Assembly.PokeModel` follows from the link of `+poke`, `PokeLink`
   (`proofs/Link/State/PokeLink.lean`).  A link is a theorem of this form: the Nock of an arm of the
   pill, run on the nouns of typed arguments, returns the noun of what the arm's model function returns.
   The invariant is `CoreInvariant` (`proofs/Link/State/CoreInvariant.lean`).
3. `ska_full_of_checksPass`.  The link of `+poke` follows from the links of the five things that the Hoon of
   `+poke` calls: `+ska-poke`, `+compiled-mono`, `+compiled-nary`, `+optimize`, and the `%fast` branch.
4. `ska_full`.  `PillChecksPass` is `pillChecksPass`.
-/

namespace Formalization.Top

open Formalization.SkaModel Formalization.SkaModel.Top Formalization.SkaModel.Frame
open Formalization.Link Formalization.Link.PokeCore

/-- **No assertion of the interpreter fires on the code of the compiler**, at the states that the pill's core
reaches (`ReachI` from `cor`), for the model of the poke that the proof uses and the check `Compiler.evalSane` of
the pill's `+eval-sane`.  It is a theorem, `pillChecksPass`.  See the header. -/
abbrev PillChecksPass : Prop :=
  ChecksPass Glue.libP (modelPoke bridge pillArms pillSoftSpot pillFold pillFrozen) (retsFr bridge Total.retsSt)
    Compiler.evalSane
    (ReachI Glue.libP (modelPoke bridge pillArms pillSoftSpot pillFold pillFrozen) (retsFr bridge Total.retsSt)
      Pill.cor)

/-- **`Ska.Full` from `PillChecksPass` and a proof that the Nock of the pill's `+poke` computes the model of
the poke.**  The model
is `modelPoke` at the bridge `bridge` and at the four constants of the pill.  A bridge is a reading of the
compiler's inner core as a state of the model, with the way back (`proofs/Link/State/Bridge.lean`).
`bridge_hd0` says that the bridge reads the core that the pill builds as the empty state. -/
theorem full_of_pokeModel (hck : PillChecksPass)
    (hpm : Assembly.PokeModel (modelPoke bridge pillArms pillSoftSpot pillFold pillFrozen)
      (retsFr bridge Total.retsSt)) :
    Ska.Full :=
  Assembly.full_of_premises
    (premises_of_pokeModel bridge pillArms pillSoftSpot bridge_hd0 hpm hck (analysisEnds _)
      Total.walkGivesOptimizerInputMono Total.walkGivesOptimizerInput)
    Assembly.cueLink

/-- **`Ska.Full` from `PillChecksPass` and the link of `+poke`.**  The six parts of `Assembly.PokeModel` are, in
this order: the invariant of the cores (`CoreInvariant`), the property "the bell has code" of a core and a bell
(`HasCode`), the invariant at the core that the pill builds (`coreInvariant_start`), the laws that let the
interpreter send a `%dire` only where the model returns (`direLaws_PR`), the link at every core with the invariant
(`hpm_of_links_core`), and the reader of `rets.cache` at such a core (`retsIn_core`).  Where the model returns
nothing on a `%full` or a `%fast`, the Nock of `+poke` does not return either (`pokeCrashes`). -/
theorem full_of_pokeLink (hck : PillChecksPass) (hL : PokeLink) : Ska.Full :=
  full_of_pokeModel hck
    ⟨CoreInvariant, HasCode, coreInvariant_start,
      direLaws_PR Total.walkGivesOptimizerInputMono Total.walkGivesOptimizerInput returnedCallsReached,
      hpm_of_links_core hL
        (domP Total.walkGivesOptimizerInputMono Total.walkGivesOptimizerInput pokeCrashes),
      retsIn_core fun _ _ => rfl⟩

/-- **Sane code from the static invariant**: where the code that a poke answers with has `Opt.SaneInv`
(`proofs/Sound/Optimizer/SaneInv.lean`), it passes `+eval-sane` (`evalSane_of_inv`). -/
theorem saneCode_of_inv {σ : Type} {poke : σ → Ovum → Option (Prod (Compiler.TreapMap Hoon.mugF) × σ)}
    {K : σ → Prop}
    (h : ∀ st ov b c n st', K st → poke st ov = some (Prod.ir b c n, st') → Opt.SaneInv c.nargs c.blocks) :
    SaneCode poke Compiler.evalSane K :=
  ⟨fun st a m b c n st' hK e => Compiler.evalSane_of_inv (h st _ b c n st' hK e),
   fun st s f b c n st' hK e => Compiler.evalSane_of_inv (h st _ b c n st' hK e)⟩

/-- **`PillChecksPass`, from its parts.**  The pokes keep `CoreInvariantS` (`coreInvariantS_keep`,
`coreInvariantS_fast`), so every core that the model reaches has it (`reachI_keeps`), the code that a poke
answers with there passes `+eval-sane` (`saneCode_of`), and the check of the function passes wherever the
interpreter is entered (`checksPass_of_parts`).  The part of the pairing of the hints is `pairPass`, the part of
the clue registers is `cluePass_pill`, the part of the shape of a product is `retPass_pill`, the part of the
counts of the calls is `arityPass_pill`, the part of the count of a frame is `framePass_pill`. -/
theorem pillChecksPass : PillChecksPass :=
  checksPass_of_parts Glue.libP coreInvariantS_keep
    (reachI_keeps Glue.libP coreInvariantS_keep (fun _ _ _ _ _ hI hp => coreInvariantS_fast hI hp)
      coreInvariantS_start)
    SkaModel.Top.pairPass cluePass_pill retPass_pill arityPass_pill framePass_pill saneCode_of

end Formalization.Top

namespace Formalization

open Formalization.Top Formalization.Link

/-- **`Ska.Full` from `PillChecksPass`**: no assertion of the interpreter fires on the code of the compiler. -/
theorem ska_full_of_checksPass (hck : Top.PillChecksPass) : Ska.Full :=
  full_of_pokeLink hck
    (pokeLink_of_callee_links skaPokeLink compiledMonoLink compiledNaryLink
      optimizeLink fastBranchLink)

/-- **`Ska.Full`, with no hypothesis.** -/
theorem ska_full : Ska.Full :=
  ska_full_of_checksPass Top.pillChecksPass

end Formalization

#print axioms Formalization.ska_full
