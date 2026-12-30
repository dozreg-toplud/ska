module

public import proofs.generated.Pill.Cue.D390

/-
A piece of the proof that `cue pill = some root` (proofs/generated/tools/pill.md, section 4, says what each file of
this directory holds).  Written by the script proofs/generated/tools/pill2cue.py from pill/steel.pill; do not edit.
-/

set_option Elab.async false

public section

namespace Formalization
namespace Pill
namespace Cue

open Nock CueRel

theorem d6371760 : Dec pill KV 6371760 s6371760 6384089 23533 23545 := by cue_dec
theorem d6365875 : Dec pill KV 6365875 s6365875 6397052 23530 23551 := by cue_dec
theorem d6420754 : Dec pill KV 6420754 s6420754 6450361 23618 23668 := by cue_dec
theorem d6397052 : Dec pill KV 6397052 k23668 6450384 23552 23669 := by cue_dec
theorem d367 : Dec pill KV 367 k23669 6450384 12 23670 := by cue_dec
theorem d0 : Dec pill KV 0 s0 6460988 0 23678 := by cue_dec

end Cue
end Pill
end Formalization

end
