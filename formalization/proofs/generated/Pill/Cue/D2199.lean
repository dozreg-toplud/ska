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

theorem d3261 : Dec pill KV 3261 s3261 10610 49 149 := by cue_dec
theorem d19814 : Dec pill KV 19814 k458 36174 250 459 := by cue_dec
theorem d47760 : Dec pill KV 47760 s47760 56103 583 635 := by cue_dec
theorem d42202 : Dec pill KV 42202 s42202 65445 528 715 := by cue_dec
theorem d72659 : Dec pill KV 72659 s72659 79166 765 793 := by cue_dec
theorem d79170 : Dec pill KV 79170 s79170 82886 793 827 := by cue_dec
theorem d90106 : Dec pill KV 90106 s90106 100088 874 943 := by cue_dec
theorem d100624 : Dec pill KV 100624 s100624 116172 947 1077 := by cue_dec
theorem d118514 : Dec pill KV 118514 s118514 133617 1086 1138 := by cue_dec
theorem d136137 : Dec pill KV 136137 s136137 148931 1154 1222 := by cue_dec
theorem d157246 : Dec pill KV 157246 s157246 170225 1273 1330 := by cue_dec
theorem d151953 : Dec pill KV 151953 s151953 182385 1233 1409 := by cue_dec
theorem d82886 : Dec pill KV 82886 s82886 182385 827 1409 := by cue_dec
theorem d36248 : Dec pill KV 36248 k1410 182974 460 1411 := by cue_dec
theorem d193151 : Dec pill KV 193151 s193151 214927 1494 1653 := by cue_dec
theorem d251825 : Dec pill KV 251825 s251825 260920 1861 1910 := by cue_dec
theorem d261193 : Dec pill KV 261193 k2001 279792 1910 2002 := by cue_dec
theorem d280105 : Dec pill KV 280105 k2063 301770 2002 2064 := by cue_dec
theorem d306154 : Dec pill KV 306154 s306154 318692 2084 2155 := by cue_dec
theorem d329718 : Dec pill KV 329718 s329718 348056 2211 2269 := by cue_dec
theorem d306006 : Dec pill KV 306006 s306006 359865 2084 2379 := by cue_dec
theorem d237986 : Dec pill KV 237986 s237986 361810 1787 2382 := by cue_dec
theorem d219744 : Dec pill KV 219744 s219744 361810 1694 2382 := by cue_dec
theorem d182974 : Dec pill KV 182974 k2382 361810 1411 2383 := by cue_dec
theorem d2199 : Dec pill KV 2199 k2423 366309 32 2424 := by cue_dec

end Cue
end Pill
end Formalization

end
