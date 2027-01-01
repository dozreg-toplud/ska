module

public import proofs.generated.Pill.Cue.D413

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

theorem d6734778 : Dec pill KV 6734778 k24764 6746329 24754 24765 := by cue_dec
theorem d6786670 : Dec pill KV 6786670 s6786670 6798458 24858 24871 := by cue_dec
theorem d6782139 : Dec pill KV 6782139 s6782139 6812289 24856 24879 := by cue_dec
theorem d6762207 : Dec pill KV 6762207 k24879 6812289 24812 24880 := by cue_dec
theorem d6837543 : Dec pill KV 6837543 s6837543 6856431 24948 24990 := by cue_dec
theorem d6829694 : Dec pill KV 6829694 s6829694 6870828 24939 25000 := by cue_dec
theorem d6812289 : Dec pill KV 6812289 k25000 6870851 24880 25001 := by cue_dec
theorem d367 : Dec pill KV 367 k25001 6870851 12 25002 := by cue_dec
theorem d0 : Dec pill KV 0 s0 6881429 0 25010 := by cue_dec

end Cue
end Pill
end Formalization

end
