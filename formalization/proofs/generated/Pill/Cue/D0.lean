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

theorem d6364587 : Dec pill KV 6364587 k23519 6375618 23510 23520 := by cue_dec
theorem d6408329 : Dec pill KV 6408329 s6408329 6421790 23602 23617 := by cue_dec
theorem d6390521 : Dec pill KV 6390521 k23617 6421790 23560 23618 := by cue_dec
theorem d6441780 : Dec pill KV 6441780 s6441780 6460268 23679 23704 := by cue_dec
theorem d6421790 : Dec pill KV 6421790 k23704 6460291 23618 23705 := by cue_dec
theorem d317 : Dec pill KV 317 s317 6470893 11 23714 := by cue_dec
theorem d0 : Dec pill KV 0 s0 6470895 0 23714 := by cue_dec

end Cue
end Pill
end Formalization

end
