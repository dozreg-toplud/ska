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

theorem d6366667 : Dec pill KV 6366667 k23530 6377698 23521 23531 := by cue_dec
theorem d6410409 : Dec pill KV 6410409 s6410409 6423884 23613 23627 := by cue_dec
theorem d6392601 : Dec pill KV 6392601 k23627 6423884 23571 23628 := by cue_dec
theorem d6443874 : Dec pill KV 6443874 s6443874 6462362 23689 23714 := by cue_dec
theorem d6423884 : Dec pill KV 6423884 k23714 6462385 23628 23715 := by cue_dec
theorem d317 : Dec pill KV 317 s317 6472987 11 23724 := by cue_dec
theorem d0 : Dec pill KV 0 s0 6472989 0 23724 := by cue_dec

end Cue
end Pill
end Formalization

end
