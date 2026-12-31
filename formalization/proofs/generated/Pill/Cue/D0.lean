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

theorem d6349199 : Dec pill KV 6349199 s6349199 6361566 23461 23473 := by cue_dec
theorem d6343314 : Dec pill KV 6343314 s6343314 6374308 23458 23481 := by cue_dec
theorem d6397731 : Dec pill KV 6397731 s6397731 6426989 23545 23596 := by cue_dec
theorem d6374308 : Dec pill KV 6374308 k23596 6427012 23482 23597 := by cue_dec
theorem d367 : Dec pill KV 367 k23597 6427012 12 23598 := by cue_dec
theorem d0 : Dec pill KV 0 s0 6437616 0 23606 := by cue_dec

end Cue
end Pill
end Formalization

end
