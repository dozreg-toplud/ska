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

theorem d6360494 : Dec pill KV 6360494 k23506 6371525 23497 23507 := by cue_dec
theorem d6404236 : Dec pill KV 6404236 s6404236 6417697 23589 23604 := by cue_dec
theorem d6386428 : Dec pill KV 6386428 k23604 6417697 23547 23605 := by cue_dec
theorem d6437687 : Dec pill KV 6437687 s6437687 6456175 23666 23691 := by cue_dec
theorem d6417697 : Dec pill KV 6417697 k23691 6456198 23605 23692 := by cue_dec
theorem d317 : Dec pill KV 317 s317 6466800 11 23701 := by cue_dec
theorem d0 : Dec pill KV 0 s0 6466802 0 23701 := by cue_dec

end Cue
end Pill
end Formalization

end
