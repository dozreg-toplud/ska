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

theorem d6371134 : Dec pill KV 6371134 s6371134 6380902 23525 23537 := by cue_dec
theorem d6369224 : Dec pill KV 6369224 s6369224 6394489 23524 23542 := by cue_dec
theorem d6353324 : Dec pill KV 6353324 k23542 6394489 23484 23543 := by cue_dec
theorem d6417763 : Dec pill KV 6417763 s6417763 6444755 23606 23652 := by cue_dec
theorem d367 : Dec pill KV 367 k23653 6444778 12 23654 := by cue_dec
theorem d0 : Dec pill KV 0 s0 6455382 0 23662 := by cue_dec

end Cue
end Pill
end Formalization

end
