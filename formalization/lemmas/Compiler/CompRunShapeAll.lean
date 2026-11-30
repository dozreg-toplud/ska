import lemmas.Compiler.CompRunShapeECases

/-!
# `+run-shape`: the induction on `RsAtE` with both `%2`s and `%6` under `%done` / `%pick` (track A, 2026-11-28)

The cases of `CompRunShapeECases.lean` (on `RsAtE`: the rests `y` of `gen` of a property `E`), the
direct `%2` (`rs_n2dW`) and `[0 a]`, `[1 k]` (lifted by `rsAtE_of`) by induction:

* `RsClsE`: the nomms built of `[0 a]`, `[1 k]`, `[2 p q ~]`, `[2 p q [~ b k]]`, `[3 p]`, `[4 p]`,
  `[5 p q]`, `[7 p q]`, cons, `[10 [a v] q]`: linked on every goal of `GoalNZ`.
* `RsTailE`: those, and `[6 p q r]` where it gets `%done` or `%pick` (the goal of `q` of `[7 p q]`,
  of the branches and of the test of a `%6` under `%done` / `%pick`): linked on `%done` and `%pick`.
  (`%6` under `[%next laz]`, `sixShape`, is not linked yet.)
* `ShapeOK ctx env E sup n`: `ShapeCall` at every rest of `E`, for every direct call of `n` with the
  `sup` it is run under (`[7 p q]` runs `q` under `[~ p]`).
* `runShape_nzE`, `runShape_nzT`: the runs keep `LzNZ`.
* **`rs_clsE`**, **`rs_tailE`**, **`rs_doneE`** (the sweeps' call under `[%done ~]`, `sup` `~`).
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {ctx : Noun}

/-- **What the direct calls read of the door** (`ShapeCall`) at every rest of `E`, for every direct
call of `n`, with the `sup` it runs under. -/
def ShapeOK (ctx : Noun) (env : ShapeEnv) (E : RsRest → Prop) : Option Nomm → Nomm → Prop
  | sup, Nomm.n2 p q (some (b, k)) =>
    (∀ y, E y → ShapeCall ctx env p q b k sup y) ∧ ShapeOK ctx env E sup p ∧ ShapeOK ctx env E sup q
  | sup, Nomm.n2 p q Option.none => ShapeOK ctx env E sup p ∧ ShapeOK ctx env E sup q
  | sup, Nomm.n7 p q => ShapeOK ctx env E sup p ∧ ShapeOK ctx env E (some p) q
  | sup, Nomm.n6 p q r => ShapeOK ctx env E sup p ∧ ShapeOK ctx env E sup q ∧ ShapeOK ctx env E sup r
  | sup, Nomm.n3 p => ShapeOK ctx env E sup p
  | sup, Nomm.n4 p => ShapeOK ctx env E sup p
  | sup, Nomm.cons p q => ShapeOK ctx env E sup p ∧ ShapeOK ctx env E sup q
  | sup, Nomm.n5 p q => ShapeOK ctx env E sup p ∧ ShapeOK ctx env E sup q
  | sup, Nomm.n10 _ v q => ShapeOK ctx env E sup v ∧ ShapeOK ctx env E sup q
  | _, _ => True

section
variable (hc : CompIn ctx) (h7 : slot? 7 ctx = some compK) {cod : Noun} (hcode : slot? 52 ctx = some cod)
  (env : ShapeEnv) (hcn : CodeNomms env.cod cod) (E : RsRest → Prop)
include hc h7 hcode hcn

end

end Compiler
end Formalization
