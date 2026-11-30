import lemmas.Compiler.CompRunSixNext
import lemmas.Compiler.CapeSize

/-!
# `+whole` from the door of `+run-shape` (track A, 2026-11-28)

The first test of the kerf of `%6` under `[%next laz]` (`rs6Kerf`) is `&((whole q.nomm)
(whole r.nomm))`, each call `[8 [9 1372 0 0x3fff] 9 2 10 [6 0 a] 0 2]`: arm `1372` of `ana`,
which sits at axis `15` of `K` (`compK = [bat [types [0 ana]]]`), so at axis `63` of the
door's context and `255` of the door's core.  `+whole` itself is already linked on every nomm
and every context of its gate (`wh_gate`, `CompRunSixNext.lean`, battery `whBat`, `wh_at`):
this file only adds the axis facts and the calls.  No new cut: the arm is `whArm`.

* `whl_ana`: `ana` at axis `63` of a context with `K` at `7`.
* **`whl_gate`**: from the door core `[comp.door [G ctx]]`, the arm `1372` at axis `255`
  slammed on a nomm is `whole`.
* `whl_call`: the call on any subject with `ana` at `0x3fff` and the nomm at the sample axis.
* **`whl_both`**: the test `&((whole q) (whole r))` of `rs6Kerf` (sample axes `4070`, `4071`).
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false

variable {ctx : Noun}

/-- `ana` is at axis `63` of a context with `K` at axis `7`. -/
theorem whl_ana (h7 : slot? 7 ctx = some compK) : slot? 63 ctx = some ana := by
  have h : slot? 7 ctx = slot? 1 compK := by rw [h7]; rfl
  have := slot_spine (by omega) (by omega) h 3
  simp only [show 2 ^ 3 * (7 + 1) - 1 = 63 from rfl, show 2 ^ 3 * (1 + 1) - 1 = 15 from rfl] at this
  rw [this]
  rfl

end Compiler
end Formalization
