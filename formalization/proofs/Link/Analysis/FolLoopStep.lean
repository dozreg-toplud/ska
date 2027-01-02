import proofs.Link.Analysis.FolLoopCall
import proofs.Link.Analysis.SoftSpot
import proofs.Link.Hoon.TreapSet

/-!
One level of the trap `fol-loop`, with two of the hypotheses of `fol_loop_step_all`
discharged by theorems: `CalleePutIs` (`calleePutIs`, from `FinMap.putInF_setNoun` of
`proofs/Link/Hoon/TreapSet.lean`) and `SoftSpotIs` (`softSpotIs_of`, for every `env`
whose `softSpot` is `softSpotF`).  What stays assumed: the calls of the trap to
itself (`GoIsW`), the trap `nock-2-direct-non-inlined` with its loop `resolve` (`DirIsW`), `+register-fast`
(`RegisterFastIs`) and `ana` at axis `1023` of the rest of `+run`'s subject.
-/

namespace Formalization
namespace Compiler

open Nock Pill SkaModel Hoon SkaModel.Ana

variable {R : Type}

/-- `+put:in` on the noun of a set of callee entries is the noun of
`Treap.ins`. -/
theorem calleePutIs : CalleePutIs := fun m k => FinMap.putInF_setNoun m k

/-- One level of the trap run by `nockW c`, for any `c` that is `nock` off the
four formulas (`FFar`): `Ana.folStep` with the calls of the trap to itself as
`c` makes them (`GoIsW c`) and the trap `nock-2-direct-non-inlined` as `c`
kicks it (`DirIsW c`). -/
theorem fol_loop_step_allW' (c : Noun → Noun → Option Noun) (hcf : ∀ s f, FFar f → c s f = nock s f)
    (regsNoun : R → Noun) (env : Env R) (hsoft : env.softSpot = softSpotF)
    (cx : RunCtx) (res : Cape → ResGo FinMap R) (go : FolGoS FinMap R) (rest : Noun) (hcx : RestIs cx rest) (hgo : GoIsW c regsNoun rest go)
    (hana : slot? 1023 rest = some ana) (hreg : RegisterFastIs regsNoun env) (hev : EvRuns c regsNoun env.ev)
    (hdir : DirIsW c regsNoun rest res)
    (fol : Noun) (sub : Anno) (seat mk : Option Noun) (bc df : Bool) (gen : GenS FinMap R) :
    nockW c (folSubj regsNoun rest fol sub seat mk bc df gen) fol_loop.battery
      = (Ana.folStep env cx res go fol sub seat mk bc df gen).map (folOutNoun regsNoun) :=
  fol_loop_step_all c hcf regsNoun env cx res go rest hcx hgo hana (softSpotIs_of env hsoft) hreg hev hdir
    fol sub seat mk bc df gen

end Compiler
end Formalization
