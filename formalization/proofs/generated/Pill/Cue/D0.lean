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

theorem d6371556 : Dec pill KV 6371556 s6371556 6383802 23531 23543 := by cue_dec
theorem d6365684 : Dec pill KV 6365684 s6365684 6396765 23528 23549 := by cue_dec
theorem d6420039 : Dec pill KV 6420039 s6420039 6449572 23613 23663 := by cue_dec
theorem d6396765 : Dec pill KV 6396765 k23663 6449595 23550 23664 := by cue_dec
theorem d367 : Dec pill KV 367 k23664 6449595 12 23665 := by cue_dec
theorem d0 : Dec pill KV 0 s0 6460199 0 23673 := by cue_dec

end Cue
end Pill
end Formalization

end
