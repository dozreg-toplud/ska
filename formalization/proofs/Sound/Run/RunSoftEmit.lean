import proofs.Sound.Run.RunClose
import proofs.Sound.Run.RunRef

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# (SOFT-EMIT): the statement that `+soft-emit` closes the soft calls rightly

At `mono` `|` the laws of `RunClose.lean` speak of the OPEN code, where the soft calls are still open (`RunS`).  The
code that a function body really gets is closed by `+soft-done`, which calls `+soft-emit`.
`Run` is that code: it records the requests at soft labels as `+kern` would (`softRecord`), closes the state
(`softDone (softEmit mine)`) and runs the blocks.  The law says that the two are the same, up to the content of mean frames.

* `OracleTrace`: the oracle does not see the content of mean frames.  `OracleAt` gives it (`OracleAt.trace`).  The
  law needs it, because a deferred `%mean` (kind 2) pushes the subject of a failed try as its trap, and the two runs
  go on with two traces that are the same only up to the content of mean frames.
* `SoftEmit w s t rq`: the law at one state, one jump and one list of requests.  A statement here.  Its proof is in
  `RunSoftEmitCut.lean` (`+soft-cut`) and the files after it.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {ans : CallAns}
variable {gul : Noun}

variable {mine : Formalization.SkaModel.Rets}

section blurGen

variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-- **The oracle does not see the content of mean frames.**  On two traces that are the same up to that content it answers the same, up to that content.  It is the
field `trace` of `OracleAt`. -/
def OracleTrace (O : Oracle σ) : Prop :=
  ∀ st b m vals t t' gul, t.map blurT = t'.map blurT →
    sameAnswer (O.call st b m vals t gul) (O.call st b m vals t' gul)

/-- **(SOFT-EMIT), at one state, one jump and one list of requests**: when `+soft-done` closes the state under the
requests without a crash, the closed code (`Run`) runs as the open code with the soft steps (`RunS`), up to the
content of mean frames, for an oracle that does not see that content. -/
def SoftEmit (w : World σ) (s : GenSf TM) (t : Jmp) (rq : List Req) (gul : Noun := A 0) : Prop :=
  Closes w s rq = true → OracleTrace w.O → blur (Run (gul := gul) w s t rq) = blur (RunS (gul := gul) w s t rq)

end blurGen

end Formalization.SkaModel.RunSpec
