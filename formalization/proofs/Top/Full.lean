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
import proofs.Link.State.ArityCore
import proofs.Link.State.ClueCore
import proofs.Sound.Interpreter.PairOf

/-!
# The final theorem, up to the assertions of the interpreter: `ska_full_of_checksPass`

`Ska.Full` is the statement of `core/Statement.lean`.  **This file does not prove it.**  It proves it from one
hypothesis, `PillChecksPass`, in three steps, and every step is one application of theorems of other files.
`proofs/Top/README.md` is a sketch of the whole proof.  `PillChecksPass` in its turn follows from its parts,
`PillChecks` (`pillChecksPass_of_parts`), and `ska_full_of_checks` takes those.

## What is missing

The interpreter of the IR (`+eval-blob`) asserts what the runtime assumes of the code it runs: the blocks of a
function have no cycle and each register is written once (`+eval-sane`), the hints pair up on the path that
runs (`+eval-pair`), and a call passes as many arguments as its callee takes, a `%meaf` frame of a trace as many
as its arm takes.  The model of the pill's interpreter is therefore the interpreter WITH the assertions
(`EvalTopH`, `RunIH` of `proofs/Sound/Interpreter/Checked.lean`; the links are `proofs/Link/Interpreter/`,
complete in both directions).  Every theorem about the meaning of the code is about the interpreter WITHOUT them
(`EvalTop`, `RunI`).

* From the pill to the meaning, an assertion only takes runs away: `evalTopH_evalTop`, `runIH_runI`.  Proved.
* From the meaning to the pill, the assertions must not fire on the code that the compiler emits.  This is
  `SkaModel.ChecksPass`, at the pill's model of the poke and the states that the pill's core reaches:
  `PillChecksPass` below.  NOT proved.  `NockEquivalence` (Nock to interpreter) and `MockEquivalence` (`+mock` to
  interpreter) need it; `Loads`, `CueCorrect`, `Halts` and the two other directions do not.

`PillChecksPass` has two fields, `top` (for `+eval-top`) and `run` (for `+eval-top` followed by `+eval-mook`).
Each asks, of the code of every bell that a run calls: (a) `Compiler.evalSane` holds of it
(`proofs/Link/Interpreter/EvalSane.lean`): the walk `bbTopo` from block `0` finds no edge that goes back, and
no register is written twice or is an argument; (b) on the path that the interpreter takes through it, every
epilogue (`%hse`, `%hde`, `%hte`) closes the innermost open prologue of its kind (and of its tag, for `%hse` and
`%hde`; `%hte` closes a trace frame whatever pushed it: `%htp`, `%hmp`, `%hcp`), the clue register of `%hdp`,
`%hde` and `%htp` holds a value, and no hint is open where the activation ends (`%don`, `%jmp`,
`%jsp`); (c) every call on that path, and every `%meaf` frame that `+eval-mook` renders, passes as many values
as the code of its bell has arguments.  (a) is proved (`saneCode_of`, `proofs/Link/State/SaneCore.lean`): the
passes of the optimizer keep "no cycle, written once, arguments are not written", and `+switch-chains` takes such
blocks to blocks with the static invariant of the check (`switchChains_sane`,
`proofs/Sound/Optimizer/SwitchSane.lean`).  (c) is proved (`arityPass_pill` and `framePass_pill`,
`proofs/Link/State/ArityCore.lean`): a call by arguments is written with the registers of the need of its callee,
and a later `%dire` of the callee answers with code of the same need.  Of (b) the clue registers are a theorem
too, `cluePass_pill` (`proofs/Link/State/ClueCore.lean`): the clue register of an op is one of its real reads,
and every real read on every path from the entry of the code finds a value (`Opt.ReadsOK`).  What is left of (b)
is the pairing.  It is reduced to a statement about code: `pairPass_pill` derives it from the static bracket
`SkaModel.PairCode` (`proofs/Sound/Interpreter/PairOf.lean`), which is the one field `pair` of `PillChecks`.  The
bracket is not proved: it needs an invariant of the open hints through `+run`, the finish and every pass of the
optimizer.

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
-/

namespace Formalization.Top

open Formalization.SkaModel Formalization.SkaModel.Top Formalization.SkaModel.Frame
open Formalization.Link Formalization.Link.PokeCore

/-- **The hypothesis that is left: no assertion of the interpreter fires on the code of the compiler**, at
the states that the pill's core reaches (`ReachI` from `cor`), for the model of the poke that the proof uses
and the check `Compiler.evalSane` of the pill's `+eval-sane`.  See the header. -/
abbrev PillChecksPass : Prop :=
  ChecksPass Glue.libP (modelPoke bridge pillArms pillSoftSpot pillFold pillFrozen) Compiler.evalSane
    (ReachI Glue.libP (modelPoke bridge pillArms pillSoftSpot pillFold pillFrozen) Pill.cor)

/-- **`Ska.Full` from `PillChecksPass` and a proof that the Nock of the pill's `+poke` computes the model of
the poke.**  The model
is `modelPoke` at the bridge `bridge` and at the four constants of the pill.  A bridge is a reading of the
compiler's inner core as a state of the model, with the way back (`proofs/Link/State/Bridge.lean`).
`bridge_hd0` says that the bridge reads the core that the pill builds as the empty state. -/
theorem full_of_pokeModel (hck : PillChecksPass)
    (hpm : Assembly.PokeModel (modelPoke bridge pillArms pillSoftSpot pillFold pillFrozen)) :
    Ska.Full :=
  Assembly.full_of_premises
    (premises_of_pokeModel bridge pillArms pillSoftSpot bridge_hd0 hpm hck
      Total.walkGivesOptimizerInputMono Total.walkGivesOptimizerInput)
    Assembly.cueLink

/-- **`Ska.Full` from `PillChecksPass` and the link of `+poke`.**  The five parts of `Assembly.PokeModel` are, in this order: the
invariant of the cores (`CoreInvariant`), the property "the bell has code" of a core and a bell (`HasCode`), the
invariant at the core that the pill builds (`coreInvariant_start`), the laws that let the interpreter send a
`%dire` only where the model returns (`direLaws_PR`), and the link at every core with the invariant
(`hpm_of_links_core`).  Where the model returns nothing on a `%full` or a `%fast`, the Nock of `+poke` does not
return either (`pokeCrashes`). -/
theorem full_of_pokeLink (hck : PillChecksPass) (hL : PokeLink) : Ska.Full :=
  full_of_pokeModel hck
    ⟨CoreInvariant, HasCode, coreInvariant_start,
      direLaws_PR Total.walkGivesOptimizerInputMono Total.walkGivesOptimizerInput returnedCallsReached,
      hpm_of_links_core hL
        (domP Total.walkGivesOptimizerInputMono Total.walkGivesOptimizerInput pokeCrashes)⟩

/-- **The hypothesis in its parts**, of which one is left, `pair`.  It is a statement about code, with no run of
the interpreter in it: block `0` of the code that a `%dire` or `%full` poke answers with, at a core with the
invariant `CoreInvariantA` (which every core has that a run reaches), is `Safe` at the empty stack of open hints
(`SkaModel.PairCode`, `proofs/Sound/Interpreter/PairOf.lean`).  `Safe bl o h` is the static bracket: the ops of
the block `o` step the stack `h` by `evalPairN` (a prologue pushes, an epilogue pops the entry of its kind and
tag), the stack behind them is empty if the block ends the activation, and every block it may jump to is `Safe`
at that stack.  It is not proved.  That the hints pair up on the path that runs (`PairPass`) follows from it:
`pairPass_pill`.  Four more
parts of `ChecksPass` are theorems and are no fields here: the code that a poke answers with passes `+eval-sane`
(`saneCode_of`, `proofs/Link/State/SaneCore.lean`), the clue registers of `%hdp`, `%hde` and `%htp` hold values
where they are read (`cluePass_pill`, `proofs/Link/State/ClueCore.lean`), every call of the code passes as many
arguments as its callee takes (`arityPass_pill`, `proofs/Link/State/ArityCore.lean`), and a `%meaf` frame that
`+eval-mook` renders holds as many arguments as its arm takes (`framePass_pill`, the same file). -/
structure PillChecks : Prop where
  pair : PairCode (modelPoke bridge pillArms pillSoftSpot pillFold pillFrozen) CoreInvariantA

/-- **The part of the pairing from the static bracket** (`pairPass_of_code`): on the path that runs, every
epilogue closes the innermost open prologue of its kind and tag, and no hint is open where an activation ends. -/
theorem pairPass_pill (h : PairCode (modelPoke bridge pillArms pillSoftSpot pillFold pillFrozen) CoreInvariantA) :
    PairPass Glue.libP (modelPoke bridge pillArms pillSoftSpot pillFold pillFrozen)
      (ReachI Glue.libP (modelPoke bridge pillArms pillSoftSpot pillFold pillFrozen)
        Pill.cor) :=
  pairPass_of_code Glue.libP coreInvariantA_keep
    (reachI_keeps Glue.libP coreInvariantA_keep (fun _ _ _ _ _ hI hp => coreInvariantA_fast hI hp)
      coreInvariantA_start)
    h

/-- **Sane code from the static invariant**: where the code that a poke answers with has `Opt.SaneInv`
(`proofs/Sound/Optimizer/SaneInv.lean`), it passes `+eval-sane` (`evalSane_of_inv`).  What is missing for the part
`sane` of `PillChecks` is the premise at the model of the poke and `CoreInvariant`: the output of `+optimize` has
`SaneInv`. -/
theorem saneCode_of_inv {σ : Type} {poke : σ → Ovum → Option (Prod (Compiler.TreapMap Hoon.mugF) × σ)}
    {K : σ → Prop}
    (h : ∀ st ov b c n st', K st → poke st ov = some (Prod.ir b c n, st') → Opt.SaneInv c.nargs c.blocks) :
    SaneCode poke Compiler.evalSane K :=
  ⟨fun st a m b c n st' hK e => Compiler.evalSane_of_inv (h st _ b c n st' hK e),
   fun st s f b c n st' hK e => Compiler.evalSane_of_inv (h st _ b c n st' hK e)⟩

/-- **`PillChecksPass` from its parts.**  The pokes keep `CoreInvariantS` (`coreInvariantS_keep`,
`coreInvariantS_fast`), so every core that the model reaches has it (`reachI_keeps`), the code that a poke
answers with there passes `+eval-sane` (`saneCode_of`), and the check of the function passes wherever the
interpreter is entered (`checksPass_of_parts`).  The part of the clue registers is `cluePass_pill`, the part of
the counts of the calls is `arityPass_pill`, the part of the count of a frame is `framePass_pill`. -/
theorem pillChecksPass_of_parts (h : PillChecks) : PillChecksPass :=
  checksPass_of_parts Glue.libP coreInvariantS_keep
    (reachI_keeps Glue.libP coreInvariantS_keep (fun _ _ _ _ _ hI hp => coreInvariantS_fast hI hp)
      coreInvariantS_start)
    (pairPass_pill h.pair) cluePass_pill arityPass_pill framePass_pill saneCode_of

end Formalization.Top

namespace Formalization

open Formalization.Top Formalization.Link

/-- **`Ska.Full` from the one hypothesis `PillChecksPass`**: no assertion of the interpreter fires on the code
of the compiler.  The theorem `ska_full : Ska.Full` is not proved on this branch; this is as far as the proof
goes with the assertions in the interpreter. -/
theorem ska_full_of_checksPass (hck : Top.PillChecksPass) : Ska.Full :=
  full_of_pokeLink hck
    (pokeLink_of_callee_links skaPokeLink compiledMonoLink compiledNaryLink
      optimizeLink fastBranchLink)

/-- **`Ska.Full` from the parts of the hypothesis**, `Top.PillChecks`. -/
theorem ska_full_of_checks (h : Top.PillChecks) : Ska.Full :=
  ska_full_of_checksPass (Top.pillChecksPass_of_parts h)

end Formalization

#print axioms Formalization.ska_full_of_checksPass
#print axioms Formalization.ska_full_of_checks
