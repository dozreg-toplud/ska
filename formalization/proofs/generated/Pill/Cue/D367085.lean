module

public import proofs.generated.Pill.Cue.D2199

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

theorem d377171 : Dec pill KV 377171 s377171 393911 2514 2614 := by cue_dec
theorem d399162 : Dec pill KV 399162 s399162 410569 2655 2722 := by cue_dec
theorem d394448 : Dec pill KV 394448 s394448 420004 2617 2749 := by cue_dec
theorem d421953 : Dec pill KV 421953 s421953 436982 2775 2830 := by cue_dec
theorem d372927 : Dec pill KV 372927 s372927 447165 2481 2848 := by cue_dec
theorem d447420 : Dec pill KV 447420 s447420 461317 2848 2880 := by cue_dec
theorem d461531 : Dec pill KV 461531 s461531 473399 2880 2951 := by cue_dec
theorem d474168 : Dec pill KV 474168 s474168 488454 2956 2979 := by cue_dec
theorem d488471 : Dec pill KV 488471 s488471 505451 2979 3035 := by cue_dec
theorem d508346 : Dec pill KV 508346 s508346 523177 3062 3143 := by cue_dec
theorem d537423 : Dec pill KV 537423 s537423 557032 3183 3241 := by cue_dec
theorem d535879 : Dec pill KV 535879 s535879 571722 3176 3268 := by cue_dec
theorem d505453 : Dec pill KV 505453 s505453 571722 3035 3268 := by cue_dec
theorem d576727 : Dec pill KV 576727 s576727 587914 3292 3327 := by cue_dec
theorem d367085 : Dec pill KV 367085 k3327 587914 2434 3328 := by cue_dec

end Cue
end Pill
end Formalization

end
