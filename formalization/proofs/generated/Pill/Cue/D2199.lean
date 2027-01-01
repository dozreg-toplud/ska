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
theorem d47760 : Dec pill KV 47760 s47760 56103 584 636 := by cue_dec
theorem d42202 : Dec pill KV 42202 s42202 65445 529 716 := by cue_dec
theorem d72659 : Dec pill KV 72659 s72659 79166 766 794 := by cue_dec
theorem d79170 : Dec pill KV 79170 s79170 82886 794 826 := by cue_dec
theorem d90106 : Dec pill KV 90106 s90106 100088 874 948 := by cue_dec
theorem d100624 : Dec pill KV 100624 s100624 116172 952 1082 := by cue_dec
theorem d118514 : Dec pill KV 118514 s118514 133617 1091 1143 := by cue_dec
theorem d136137 : Dec pill KV 136137 s136137 148931 1159 1228 := by cue_dec
theorem d157246 : Dec pill KV 157246 s157246 170225 1280 1338 := by cue_dec
theorem d151953 : Dec pill KV 151953 s151953 182385 1239 1417 := by cue_dec
theorem d82886 : Dec pill KV 82886 s82886 182385 826 1417 := by cue_dec
theorem d36248 : Dec pill KV 36248 k1419 182974 460 1420 := by cue_dec
theorem d193151 : Dec pill KV 193151 s193151 214927 1503 1662 := by cue_dec
theorem d251825 : Dec pill KV 251825 s251825 260920 1869 1918 := by cue_dec
theorem d261193 : Dec pill KV 261193 k2009 279792 1918 2010 := by cue_dec
theorem d280105 : Dec pill KV 280105 k2071 301770 2010 2072 := by cue_dec
theorem d306154 : Dec pill KV 306154 s306154 318692 2092 2163 := by cue_dec
theorem d329718 : Dec pill KV 329718 s329718 348056 2218 2275 := by cue_dec
theorem d306006 : Dec pill KV 306006 s306006 359865 2092 2385 := by cue_dec
theorem d237986 : Dec pill KV 237986 s237986 361810 1795 2388 := by cue_dec
theorem d219744 : Dec pill KV 219744 s219744 361810 1703 2388 := by cue_dec
theorem d182974 : Dec pill KV 182974 k2388 361810 1420 2389 := by cue_dec
theorem d2199 : Dec pill KV 2199 k2429 366309 32 2430 := by cue_dec

end Cue
end Pill
end Formalization

end
