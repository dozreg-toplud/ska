module

public import proofs.generated.Pill.Cue.KV
public import proofs.generated.Pill.Cue.Win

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

theorem d377171 : Dec pill KV 377171 s377171 393911 2537 2638 := by cue_dec
theorem d399162 : Dec pill KV 399162 s399162 410569 2679 2746 := by cue_dec
theorem d394448 : Dec pill KV 394448 s394448 420004 2641 2774 := by cue_dec
theorem d421953 : Dec pill KV 421953 s421953 436982 2800 2856 := by cue_dec
theorem d372927 : Dec pill KV 372927 s372927 447165 2503 2874 := by cue_dec
theorem d447420 : Dec pill KV 447420 s447420 461317 2874 2906 := by cue_dec
theorem d461531 : Dec pill KV 461531 s461531 473399 2906 2978 := by cue_dec
theorem d474168 : Dec pill KV 474168 s474168 488454 2983 3006 := by cue_dec
theorem d488471 : Dec pill KV 488471 s488471 505451 3006 3062 := by cue_dec
theorem d508346 : Dec pill KV 508346 s508346 523177 3089 3170 := by cue_dec
theorem d537423 : Dec pill KV 537423 s537423 557032 3210 3267 := by cue_dec
theorem d535879 : Dec pill KV 535879 s535879 571722 3203 3294 := by cue_dec
theorem d505453 : Dec pill KV 505453 s505453 571722 3062 3294 := by cue_dec
theorem d576727 : Dec pill KV 576727 s576727 587914 3318 3353 := by cue_dec
theorem d367085 : Dec pill KV 367085 k3353 587914 2456 3354 := by cue_dec

end Cue
end Pill
end Formalization

end
