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

theorem d6481468 : Dec pill KV 6481468 k23945 6492991 23935 23946 := by cue_dec
theorem d6533238 : Dec pill KV 6533238 s6533238 6545051 24040 24053 := by cue_dec
theorem d6528707 : Dec pill KV 6528707 s6528707 6558944 24038 24062 := by cue_dec
theorem d6508759 : Dec pill KV 6508759 k24062 6558944 23993 24063 := by cue_dec
theorem d6584288 : Dec pill KV 6584288 s6584288 6603193 24134 24177 := by cue_dec
theorem d6576407 : Dec pill KV 6576407 s6576407 6617692 24125 24187 := by cue_dec
theorem d6558944 : Dec pill KV 6558944 k24187 6617715 24063 24188 := by cue_dec
theorem d367 : Dec pill KV 367 k24188 6617715 12 24189 := by cue_dec
theorem d0 : Dec pill KV 0 s0 6628293 0 24197 := by cue_dec

end Cue
end Pill
end Formalization

end
