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
theorem d42202 : Dec pill KV 42202 s42202 65445 529 716 := by cue_dec
theorem d72659 : Dec pill KV 72659 s72659 79166 766 794 := by cue_dec
theorem d79170 : Dec pill KV 79170 s79170 82886 794 828 := by cue_dec
theorem d90106 : Dec pill KV 90106 s90106 100088 875 945 := by cue_dec
theorem d100624 : Dec pill KV 100624 s100624 116172 949 1079 := by cue_dec
theorem d118514 : Dec pill KV 118514 s118514 133617 1088 1140 := by cue_dec
theorem d136137 : Dec pill KV 136137 s136137 148931 1156 1224 := by cue_dec
theorem d157246 : Dec pill KV 157246 s157246 170225 1276 1333 := by cue_dec
theorem d151953 : Dec pill KV 151953 s151953 182385 1235 1413 := by cue_dec
theorem d82886 : Dec pill KV 82886 s82886 182385 828 1413 := by cue_dec
theorem d36248 : Dec pill KV 36248 k1414 182974 460 1415 := by cue_dec
theorem d193151 : Dec pill KV 193151 s193151 214927 1498 1657 := by cue_dec
theorem d251825 : Dec pill KV 251825 s251825 260920 1865 1914 := by cue_dec
theorem d261193 : Dec pill KV 261193 k2005 279792 1914 2006 := by cue_dec
theorem d280105 : Dec pill KV 280105 k2069 301770 2006 2070 := by cue_dec
theorem d306154 : Dec pill KV 306154 s306154 318692 2090 2161 := by cue_dec
theorem d329718 : Dec pill KV 329718 s329718 348056 2217 2275 := by cue_dec
theorem d306006 : Dec pill KV 306006 s306006 359865 2090 2385 := by cue_dec
theorem d237986 : Dec pill KV 237986 s237986 361810 1791 2388 := by cue_dec
theorem d219744 : Dec pill KV 219744 s219744 361810 1698 2388 := by cue_dec
theorem d182974 : Dec pill KV 182974 k2388 361810 1415 2389 := by cue_dec
theorem d2199 : Dec pill KV 2199 k2429 366309 32 2430 := by cue_dec

end Cue
end Pill
end Formalization

end
