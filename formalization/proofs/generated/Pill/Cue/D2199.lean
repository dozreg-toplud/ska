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
theorem d47760 : Dec pill KV 47760 s47760 56103 582 634 := by cue_dec
theorem d42202 : Dec pill KV 42202 s42202 65445 528 714 := by cue_dec
theorem d72659 : Dec pill KV 72659 s72659 79166 764 792 := by cue_dec
theorem d79170 : Dec pill KV 79170 s79170 82886 792 826 := by cue_dec
theorem d90106 : Dec pill KV 90106 s90106 100088 873 942 := by cue_dec
theorem d100624 : Dec pill KV 100624 s100624 116172 946 1076 := by cue_dec
theorem d118514 : Dec pill KV 118514 s118514 133617 1085 1136 := by cue_dec
theorem d136137 : Dec pill KV 136137 s136137 148931 1152 1220 := by cue_dec
theorem d157246 : Dec pill KV 157246 s157246 170225 1271 1328 := by cue_dec
theorem d151953 : Dec pill KV 151953 s151953 182385 1231 1407 := by cue_dec
theorem d82886 : Dec pill KV 82886 s82886 182385 826 1407 := by cue_dec
theorem d36248 : Dec pill KV 36248 k1408 182974 460 1409 := by cue_dec
theorem d193151 : Dec pill KV 193151 s193151 214927 1492 1651 := by cue_dec
theorem d251825 : Dec pill KV 251825 s251825 260920 1859 1908 := by cue_dec
theorem d261193 : Dec pill KV 261193 k1999 279792 1908 2000 := by cue_dec
theorem d280105 : Dec pill KV 280105 k2061 301770 2000 2062 := by cue_dec
theorem d306154 : Dec pill KV 306154 s306154 318692 2082 2153 := by cue_dec
theorem d329718 : Dec pill KV 329718 s329718 348056 2208 2266 := by cue_dec
theorem d306006 : Dec pill KV 306006 s306006 359865 2082 2376 := by cue_dec
theorem d237986 : Dec pill KV 237986 s237986 361810 1785 2379 := by cue_dec
theorem d219744 : Dec pill KV 219744 s219744 361810 1692 2379 := by cue_dec
theorem d182974 : Dec pill KV 182974 k2379 361810 1409 2380 := by cue_dec
theorem d2199 : Dec pill KV 2199 k2420 366309 32 2421 := by cue_dec

end Cue
end Pill
end Formalization

end
