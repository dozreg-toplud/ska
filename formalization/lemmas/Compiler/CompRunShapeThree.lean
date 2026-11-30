import lemmas.Compiler.CompRunShapeInd
import lemmas.Compiler.CompRunShapeNone

/-!
# `+run-shape`: the case `[3 p]`, and the induction over five cases (track A, 2026-11-27)

`?:  &(?=(%next -.goal) (laze-none-equivalent laz.goal))  $(nomm p.nomm)
$(nomm p.nomm, goal [%next this])`: the run of `p` on the same goal when it is a `%next`
whose `laze` is none-equivalent (`lne_all`), else on `[%next this]`.

* **`rs_n3W`**: the case from the two runs of `p`.
* `RsCls5`: the nomms built of `[0 a]`, `[1 k]`, `[3 p]`, `[4 p]`, `[7 p q]`;
  `runShape_nz5`: the invariant `LzNZ` over them.
* **`rs_cls5`**: on every nomm of `RsCls5`, every `sup`, state and goal of `GoalNZ`, the gate
  of `+run-shape` is `runShape`, under `CompIn ctx` alone.
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {ctx : Noun}

theorem rs_disp_n3 (t s goal sup D : Noun) :
    nock (rsS s (C (A 3) t) goal sup D) rsDol = nock (rsS s (C (A 3) t) goal sup D) rsK3 := by
  nock_open rsDol
  simp [nock_exec, rsS, rsCoreG, rsTc, rsT]

end Compiler
end Formalization
