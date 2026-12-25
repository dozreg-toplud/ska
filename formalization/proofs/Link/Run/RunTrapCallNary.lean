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

* `sndD_made`: (SOUND-COD) at `(made p sup)`, the nomm that `+sound` is asked at (Hoon 4021).
* `made_nodeA`: the inlined `+made` of the trap's nomm computes `made p sup`; `madeRun`, `madeRun_intro`,
  `madeRun_eval`: its run under a name the loop's `simp` does not open (no split of `p` by constructor).
* `six_flag_same`: a test of the Nock on a flag with the same value in both branches (the drop test at the goals
  `%done` and `%pick`: no split of the callee's pure flag).
* `soundFar_this`, `alloc_this`: the cell key (the need is `this`: `sof` is `|`, `sub-v` is one register).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp SkaModel.RunSpec SkaModel.PokeM SkaModel.Total SkaModel.Ana Compiler Pill
open Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec.Drv (sofTestS)

/-- (SOUND-COD) at the nomm `(made p sup)`. -/
theorem sndD_made {cod : Bell → Option Nomm} {p : Nomm} {sup : Option Nomm} (hp : SndD cod 3 p)
    (hs : ∀ s, sup = some s → SndD cod 3 s) : SndD cod 3 (made p sup) := by
  unfold made
  split
  · exact hs _ rfl
  · exact hp

/-- The node of the trap's nomm that is `+made`, inlined at its one call (Hoon 4021): the text of
`madeN` of `proofs/Link/RunShape/RunShape.lean` (that module imports the table of `+run-shape`: no case table of the
trap of `+run` can import it). -/
abbrev madeNodeA : Nomm :=
  .n6 (.n6 (.n6 (.n3 (.n0 12)) (.n6 (.n5 (.n1 (A 0)) (.n0 24)) (.n5 (.n1 (A 1)) (.n0 25)) (.n1 (A 1))) (.n1 (A 1)))
    (.n6 (.n3 (.n0 13)) (.n1 (A 0)) (.n1 (A 1))) (.n1 (A 1))) (.n0 27) (.n0 12)

theorem made_of_neA {p : Nomm} (h : p ≠ .n0 1) (sup : Option Nomm) : made p sup = p := by
  unfold made; split
  · exact absurd rfl h
  · rfl

/-- **The inlined `+made` computes `made p sup`** at any nomm `p` (the proof of `made_node` of
`proofs/Link/RunShape/RunShape.lean`).  A simp lemma of the case scripts, with `↓`: it rewrites the node before the
loop's `simp` opens its tests on `p.toNoun`. -/
theorem made_nodeA (lib : Lib) (gul : Noun) (t : Trace) (a b : Noun) (p : Nomm) (sup : Option Nomm) :
    nommG lib gul t (C a (C (C p.toNoun (unitNoun Nomm.toNoun sup)) b)) madeNodeA =
      some (Tone.zero (made p sup).toNoun) := by
  by_cases hp : p = .n0 1
  · subst hp; cases sup <;> (simp only [made]; link_eval_nomm)
  · rw [made_of_neA hp]
    cases p with
    | n0 ax =>
      have hx : ax ≠ 1 := fun e => hp (by rw [e])
      cases sup <;> link_eval_nomm
    | n2 p q info => cases sup <;> link_eval_nomm
    | _ => cases sup <;> link_eval_nomm

/-- The run of the node of `+made` under a name that the loop's `simp` does not open (CAS C 2's cure): in the
trap's nomm the node stands in the continuation of a bind, `simp` simplifies that continuation before the value is
put in, so `made_nodeA` meets a variable as the subject and does not match, and the equations of `nommG` open the
tests on `p.toNoun`.  `madeRun_intro` (in `extra` with `↓`) folds the node at ANY subject; `madeRun_eval` (plain, in
`extra`) computes it once the subject is in. -/
noncomputable def madeRun (lib : Lib) (gul : Noun) (t : Trace) (s : Noun) : Option Tone := nommG lib gul t s madeNodeA

theorem madeRun_intro (lib : Lib) (gul : Noun) (t : Trace) (s : Noun) :
    nommG lib gul t s madeNodeA = madeRun lib gul t s := rfl

theorem madeRun_eval (lib : Lib) (gul : Noun) (t : Trace) (a b : Noun) (p : Nomm) (sup : Option Nomm) :
    madeRun lib gul t (C a (C (C p.toNoun (unitNoun Nomm.toNoun sup)) b)) =
      some (Tone.zero (made p sup).toNoun) := made_nodeA lib gul t a b p sup

/-- **A test of the Nock on a flag, both of whose branches are the same value, is that value** (the matcher is that
of `nommG`'s case `%6`).  The drop test of the direct call reads the callee's pure flag first
(`?: &(callee-pure ?=(%next -.goal) ..)`, Hoon 3985): at the goals `%done` and `%pick` both branches are `|`, and
without this lemma (in `extra`) the loop splits the flag and walks the rest of the call twice. -/
theorem six_flag_same (c : Prop) [Decidable c] (x : Option Tone) (z : Noun → Option Tone) :
    nommG.match_1 (fun _ => Option Tone) (if c then A 0 else A 1) (fun _ => x) (fun _ => x) z = x := by
  split <;> rfl

/-- **`+sound` at the need `this` says yes at every nomm** (`+sound-far`: a need that is not a pair is
sound).  At a CELL key the callee's need is `this` (Hoon 4003), so the Nock's test `sof` stops at its first test with
`|`, as the model's `sof` does (`RunLaws.sofThis`). -/
theorem soundFar_this (cod : Bell → Option Nomm) (m : Nomm) : soundFar cod 3 m NeedOrd.this = some true := by
  cases m <;> rfl

/-- **`+need-ord-alloc-regs` at `this` is one fresh register**: at a cell key `sub-v` is that one register, and
`%csm` takes its head (`-.sub-v`, Hoon 4034).  A loop step of the case scripts puts it in for the need the model
returned (`have hw := alloc_this (by assumption); subst hw`). -/
theorem alloc_this {Map : Type → Type} [HoonMap Map] {g g' : Gen Map} {w : Need}
    (h : needOrdAllocRegs NeedOrd.this g = some (w, g')) : w = Need.this g.re := by
  simp only [needOrdAllocRegs, re, bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.some.injEq,
    Prod.mk.injEq] at h
  exact h.1.symm

end Link
end Formalization
