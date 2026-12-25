import proofs.Link.Run.RunTrapHintsCons
import proofs.Link.Run.RunSMCall
import proofs.Sound.Compile.FinEnvDef
import proofs.Total.ShapeRun
import proofs.Link.Molds.CodeTab
import proofs.Link.RunShape.Ev
import proofs.Link.Compile.Callee
import proofs.Link.Support.CacheForm

/-!
# Support facts for the direct call of `%2` of the trap of `+run` at `mono` `|`

A file of its own, so that the tables of `%3`, `%4`, `%5` (which import `RunTrapCases345.lean`) do not rebuild when it
changes.  What the entries `..$@nary-call-..` of `proofs/generated/tools/linkgen/spec-01.txt` use:

* `six_flag_same`: a test of the Nock on a flag with the same value in both branches (the drop test at the goals
  `%done` and `%pick`: no split of the callee's pure flag).
* `cellSound_this`, `alloc_this`: the cell key (the need is `this`: `sof` is `|`, `sub-v` is one register).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp SkaModel.RunSpec SkaModel.PokeM SkaModel.Total SkaModel.Ana Compiler Pill
open Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec.Drv (sofTestS)

/-- **A test of the Nock on a flag, both of whose branches are the same value, is that value** (the matcher is that
of `nommG`'s case `%6`).  The drop test of the direct call reads the callee's pure flag first
(`?: &(callee-pure ?=(%next -.goal) ..)`, Hoon 4071): at the goals `%done` and `%pick` both branches are `|`, and
without this lemma (in `extra`) the loop splits the flag and walks the rest of the call twice. -/
theorem six_flag_same (c : Prop) [Decidable c] (x : Option Tone) (z : Noun → Option Tone) :
    nommG.match_1 (fun _ => Option Tone) (if c then A 0 else A 1) (fun _ => x) (fun _ => x) z = x := by
  split <;> rfl

/-- **`+cell-sound` at the need `this` says yes at every sock** (a need that is not a pair wants no part).  At a
CELL key the callee's need is `this` (Hoon 4090), so the Nock's test `sof` stops at its first test with `|`, as the
model's `sof` does (`RunLaws.sofThis`). -/
theorem cellSound_this (m : Sock) : cellSound m NeedOrd.this = true := by
  cases m <;> rfl

/-- **`+need-ord-alloc-regs` at `this` is one fresh register**: at a cell key `sub-v` is that one register, and
`%csm` takes its head (`-.sub-v`, Hoon 4121).  A loop step of the case scripts puts it in for the need the model
returned (`have hw := alloc_this (by assumption); subst hw`). -/
theorem alloc_this {Map : Type → Type} [HoonMap Map] {g g' : Gen Map} {w : Need}
    (h : needOrdAllocRegs NeedOrd.this g = some (w, g')) : w = Need.this g.re := by
  simp only [needOrdAllocRegs, re, bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.some.injEq,
    Prod.mk.injEq] at h
  exact h.1.symm

end Link
end Formalization
