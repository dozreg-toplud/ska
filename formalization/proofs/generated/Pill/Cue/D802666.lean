module

public import proofs.generated.Pill.Cue.D840126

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

theorem d808897 : Dec pill KV 808897 s808897 819174 4273 4325 := by cue_dec
theorem d829162 : Dec pill KV 829162 s829162 838285 4363 4378 := by cue_dec
theorem d807920 : Dec pill KV 807920 s807920 840124 4267 4385 := by cue_dec
theorem d1221909 : Dec pill KV 1221909 s1221909 1237855 6346 6542 := by cue_dec
theorem d1205795 : Dec pill KV 1205795 s1205795 1237855 6131 6542 := by cue_dec
theorem d1250867 : Dec pill KV 1250867 s1250867 1262580 6620 6740 := by cue_dec
theorem d1242162 : Dec pill KV 1242162 s1242162 1262580 6563 6740 := by cue_dec
theorem d1198349 : Dec pill KV 1198349 s1198349 1270020 6050 6776 := by cue_dec
theorem d1277683 : Dec pill KV 1277683 s1277683 1290848 6804 6841 := by cue_dec
theorem d1195852 : Dec pill KV 1195852 s1195852 1290848 6029 6841 := by cue_dec
theorem d1291577 : Dec pill KV 1291577 s1291577 1307935 6846 6887 := by cue_dec
theorem d1290850 : Dec pill KV 1290850 s1290850 1317465 6841 6922 := by cue_dec
theorem d1317475 : Dec pill KV 1317475 s1317475 1330752 6922 6952 := by cue_dec
theorem d1333293 : Dec pill KV 1333293 s1333293 1346322 6955 6989 := by cue_dec
theorem d802666 : Dec pill KV 802666 k6995 1350977 4253 6996 := by cue_dec

end Cue
end Pill
end Formalization

end
