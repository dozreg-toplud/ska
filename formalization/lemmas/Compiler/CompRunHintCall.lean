import lemmas.Compiler.CompRunHintDir
import lemmas.Compiler.CompRunHint12

/-!
# The run link with hints inside direct calls: the class `HintOkC` (README Gaps 25)

`HintOkC` is `HintOk` (`CompRunHintClass.lean`) with the parts `p`, `q` of a
direct call `[2 p q [~ b ~]]` in the class themselves, so with hints, in
place of hint-free `DirOk` parts.  `HintCallsC` asks `CallOk` of every direct
call, also those under a hint (`HintCalls` stopped at a direct call with
`DirCalls`, which does not look under a hint), and `HintSoundC` is
`HintSound` with the parts of a direct call; since the same session all
three also take `[12 p q]` (`partH_n12`, `CompRunHint12.lean`).

* `crx_iff_mmH`, `partLMH_of_partH`: `PartH` at `XM E msup` is what the
  generated direct call (`CompRunHintDir.lean`, `tools/gen/runhintdir.py`)
  takes of a part.
* **`comp_run_hintC`**: every member whose direct calls meet `CallOk` and
  whose kept hints meet `SoundAt` is a `PartH` at `XM E msup`; the call case
  by `comp_run_n2_directMMH` / `res_n2_directMonoH`.
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSectionVars false

variable {ctx : Noun}

theorem crx_iff_mmH {E : GenRest → Prop} {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {msup : Option Nomm}
    {n : Nomm} {goal : CGoalL CSet} {region : List Nat} {g : Gen (TreapMap mugF)} :
    CompRunAtX (runLCH env snd true msup) ctx (XM E msup) n goal region g ↔
      CompRunAtMMH env snd msup ctx E n goal region g := by
  constructor
  · intro h x hx hE
    exact h x _ _ hx ⟨hE, rfl, rfl⟩
  · rintro h x mono sup hx ⟨hE, rfl, rfl⟩
    exact h x hx hE

/-- `PartH` at `XM E msup` gives `PartLMH`. -/
theorem partLMH_of_partH {E : GenRest → Prop} {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {msup : Option Nomm}
    {n : Nomm} {region : List Nat} (P : PartH env snd msup ctx (XM E msup) n region) :
    PartLMH env snd msup ctx E n region :=
  ⟨fun goal g hi => crx_iff_mmH.1 (P.link goal g hi), P.res⟩

end Compiler
end Formalization
