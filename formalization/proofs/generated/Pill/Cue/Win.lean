module

public import proofs.Nock.CuePill

/-
A piece of the proof that `cue pill = some root` (proofs/generated/tools/pill.md, section 4, says what each file of
this directory holds).  Written by the script proofs/generated/tools/pill2cue.py from pill/steel.pill; do not edit.
-/

/-! The windows of the pill: `W<k>` holds its bits `8192 * k` to
`8192 * k + 16384`, as `win<k>` says, for `k < 786`. -/

namespace Formalization
namespace Pill
namespace Cue

open Nock CueRel

cue_windows 786

end Cue
end Pill
end Formalization
