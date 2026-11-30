import lemmas.Compiler.CompRunHintKP

/-!
# The run link with hints: the class `HintOk` (README Gaps 25)

`HintOk` is `DirOk` (`CompRunRClass.lean`) with the static hint whose tag is
not `hint-static` (`n11s`, every tag but `%bout` and `%xray`: `%spot`,
`%fast`, `%memo`, an unknown one) and the dynamic hint whose tag is not
`hint-dynamic` (`n11d`: `%memo` with an unsafe clue, `%fast`, an unknown
tag; `partH_n11d_nd`, `CompRunHintD.lean`) nested in any way, and every direct call
hint-free; since 2026-11-27 (second session) also the kept static tag
(`%bout`, `%xray`: `partH_n11s_kept`) and the kept dynamic tag (`%spot` of
`!:`, `%slog`, `%hunk`, ...: `partH_n11d_kept`), with `+sound` returning the
model's `snd` on the formula under every kept hint (`HintSound`).
**`comp_run_hint`**: every member whose direct calls meet
`CallOk` is a `PartH` at `XM E msup` (the link against `runLCH env snd true
msup` on every goal with `GInv`, its result, `+past`), by induction: the
hint-free constructors by the copies of `CompRunHint*.lean`
(`tools/gen/runhintr.py`), the hint by `partH_n11s`, a direct call (hint-free)
by `comp_run_dir` through `runLCH_eq` (`partH_of_partR`).
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSectionVars false

variable {ctx : Noun}

/-- A part of `%6` from its `PartH` and its callees' code entries. -/
theorem sixRH_of (h7 : slot? 7 ctx = some compK) {cod : Noun} (hcode : slot? 52 ctx = some cod)
    {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {msup : Option Nomm} {X : GenRest → Noun → Noun → Prop}
    {n : Nomm} {region : List Nat}
    (N : PartH env snd msup ctx X n region) (hcc : CallCode cod env n) : SixPartsRH env snd msup ctx X n region :=
  ⟨N.link, N.res, pastForkAt_code h7 hcode env hcc⟩

end Compiler
end Formalization
