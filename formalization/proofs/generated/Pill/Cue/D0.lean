module

public import proofs.generated.Pill.Cue.D367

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

theorem d0 : Dec pill KV 0 s0 6435359 0 23600 := by cue_dec

end Cue
end Pill
end Formalization

end
