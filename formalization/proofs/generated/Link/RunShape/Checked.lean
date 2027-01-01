import proofs.generated.Link.RunShape.Rows0
import proofs.generated.Link.RunShape.Rows1
import proofs.generated.Link.RunShape.Rows2
import proofs.generated.Link.RunShape.Rows3
import proofs.generated.Link.RunShape.Rows4
import proofs.generated.Link.RunShape.Rows5
import proofs.generated.Link.RunShape.Rows6
import proofs.generated.Link.RunShape.Rows7

/-
The checks of this table as a whole, collected node by node of its tree from the checks of the rows in
`Rows0.lean`, `Rows1.lean`, ..: `table_socks_normal` (every row has a normal sock over the store) and `table_claims_checked` (every row with a
claim passes the checker).
Arms: s7/need-ordered/$ s15/set/$/^0/$+ s6/sure-ordered/$ s6/laze-way/$+ s6/laze-ent/$ s6/look-ord/$/^0/$/^0/$+ s6/look-ord/$/^0/$+ s6/looks/$ s6/look-ord/$+ s6/uni-need-ord/$+ s6/laze-want/$/^0/$ s6/laze-want/$ s6/lax-ord/$ s6/lay-join/$ s6/lay-slot/$ s6/lay-edit/$ s6/comp/$/callee-rets/$ s6/comp/$/lay-of/$/^0/$ s6/comp/$/lay-of/$ s6/movable/$ s6/comp/$/laze-soft-ok/$/^0/$ s6/comp/$/laze-soft-ok/$ s6/comp/$/laze-lerf/$ s8/safe-nomm/$ s8/safe-fol-fol/$ s6/none-equivalent/$+ s6/comp/$/laze-none-equivalent/$+ s6/comp/$/split-sure/$/^0/$ s6/comp/$/laze-split-sure/$ s6/comp/$/ent-if/$ s6/comp/$/laze-split/$/^0/$ s6/comp/$/laze-split/$ s6/comp/$/ent-ne/$ s6/comp/$/laze-copy/$/^1/$ s6/comp/$/laze-copy/$/^3/$ s6/comp/$/laze-copy/$ s6/comp/$/laze-from-sure/$/^2/$ s6/comp/$/laze-from-sure/$+ s6/comp/$/laze-from/$/^0/$+ s6/comp/$/laze-from/$ s6/gep/$ s6/comp/$/laze-into-sure/$/^0/$ s6/comp/$/laze-into-sure/$/^1/$/^0/$ s6/comp/$/laze-into-sure/$/^1/$ s6/comp/$/laze-into-sure/$ s6/comp/$/laze-into/$/^0/$ s6/comp/$/laze-into/$ s6/hinted/$+ s6/comp/$/laze-past/$ s6/sure-at/$ s6/need-soft/$ s6/need-ord-edit/$ s6/sound-far/$+ s6/comp/$/sound/$ s6/comp/$/laze-past-if/$ s6/comp/$/side/$ s6/comp/$/laze-bound/$ s6/comp/$/laze-side/$ s6/comp/$/laze-sect/$ s8/eval-finalized/$/^0/have/$/^0/$ s8/eval-finalized/$/^0/have/$ s8/eval-finalized/$/^0/$ s8/eval-finalized/$ s6/comp/$/mean-konst/$ s6/comp/$/callee-need/$ s6/comp/$/callee-sure/$ s6/comp/$/run-shape/$ s6/comp/$/cell-sound/$ s6/comp/$/rets-ord/$ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.RunShape

open Nock

/-! The table closed node by node of its tree, from the theorems of the rows. -/

theorem tn0_sock_normal : tn0.all (rowU base) = true := Tr.all_node row127_sock_normal Tr.all_nil Tr.all_nil
theorem tn1_sock_normal : tn1.all (rowU base) = true := Tr.all_node row63_sock_normal tn0_sock_normal Tr.all_nil
theorem tn2_sock_normal : tn2.all (rowU base) = true := Tr.all_node row159_sock_normal Tr.all_nil Tr.all_nil
theorem tn3_sock_normal : tn3.all (rowU base) = true := Tr.all_node row95_sock_normal tn2_sock_normal Tr.all_nil
theorem tn4_sock_normal : tn4.all (rowU base) = true := Tr.all_node row31_sock_normal tn1_sock_normal tn3_sock_normal
theorem tn5_sock_normal : tn5.all (rowU base) = true := Tr.all_node row143_sock_normal Tr.all_nil Tr.all_nil
theorem tn6_sock_normal : tn6.all (rowU base) = true := Tr.all_node row79_sock_normal tn5_sock_normal Tr.all_nil
theorem tn7_sock_normal : tn7.all (rowU base) = true := Tr.all_node row175_sock_normal Tr.all_nil Tr.all_nil
theorem tn8_sock_normal : tn8.all (rowU base) = true := Tr.all_node row111_sock_normal tn7_sock_normal Tr.all_nil
theorem tn9_sock_normal : tn9.all (rowU base) = true := Tr.all_node row47_sock_normal tn6_sock_normal tn8_sock_normal
theorem tn10_sock_normal : tn10.all (rowU base) = true := Tr.all_node row15_sock_normal tn4_sock_normal tn9_sock_normal
theorem tn11_sock_normal : tn11.all (rowU base) = true := Tr.all_node row135_sock_normal Tr.all_nil Tr.all_nil
theorem tn12_sock_normal : tn12.all (rowU base) = true := Tr.all_node row71_sock_normal tn11_sock_normal Tr.all_nil
theorem tn13_sock_normal : tn13.all (rowU base) = true := Tr.all_node row167_sock_normal Tr.all_nil Tr.all_nil
theorem tn14_sock_normal : tn14.all (rowU base) = true := Tr.all_node row103_sock_normal tn13_sock_normal Tr.all_nil
theorem tn15_sock_normal : tn15.all (rowU base) = true := Tr.all_node row39_sock_normal tn12_sock_normal tn14_sock_normal
theorem tn16_sock_normal : tn16.all (rowU base) = true := Tr.all_node row151_sock_normal Tr.all_nil Tr.all_nil
theorem tn17_sock_normal : tn17.all (rowU base) = true := Tr.all_node row87_sock_normal tn16_sock_normal Tr.all_nil
theorem tn18_sock_normal : tn18.all (rowU base) = true := Tr.all_node row183_sock_normal Tr.all_nil Tr.all_nil
theorem tn19_sock_normal : tn19.all (rowU base) = true := Tr.all_node row119_sock_normal tn18_sock_normal Tr.all_nil
theorem tn20_sock_normal : tn20.all (rowU base) = true := Tr.all_node row55_sock_normal tn17_sock_normal tn19_sock_normal
theorem tn21_sock_normal : tn21.all (rowU base) = true := Tr.all_node row23_sock_normal tn15_sock_normal tn20_sock_normal
theorem tn22_sock_normal : tn22.all (rowU base) = true := Tr.all_node row7_sock_normal tn10_sock_normal tn21_sock_normal
theorem tn23_sock_normal : tn23.all (rowU base) = true := Tr.all_node row131_sock_normal Tr.all_nil Tr.all_nil
theorem tn24_sock_normal : tn24.all (rowU base) = true := Tr.all_node row67_sock_normal tn23_sock_normal Tr.all_nil
theorem tn25_sock_normal : tn25.all (rowU base) = true := Tr.all_node row163_sock_normal Tr.all_nil Tr.all_nil
theorem tn26_sock_normal : tn26.all (rowU base) = true := Tr.all_node row99_sock_normal tn25_sock_normal Tr.all_nil
theorem tn27_sock_normal : tn27.all (rowU base) = true := Tr.all_node row35_sock_normal tn24_sock_normal tn26_sock_normal
theorem tn28_sock_normal : tn28.all (rowU base) = true := Tr.all_node row147_sock_normal Tr.all_nil Tr.all_nil
theorem tn29_sock_normal : tn29.all (rowU base) = true := Tr.all_node row83_sock_normal tn28_sock_normal Tr.all_nil
theorem tn30_sock_normal : tn30.all (rowU base) = true := Tr.all_node row179_sock_normal Tr.all_nil Tr.all_nil
theorem tn31_sock_normal : tn31.all (rowU base) = true := Tr.all_node row115_sock_normal tn30_sock_normal Tr.all_nil
theorem tn32_sock_normal : tn32.all (rowU base) = true := Tr.all_node row51_sock_normal tn29_sock_normal tn31_sock_normal
theorem tn33_sock_normal : tn33.all (rowU base) = true := Tr.all_node row19_sock_normal tn27_sock_normal tn32_sock_normal
theorem tn34_sock_normal : tn34.all (rowU base) = true := Tr.all_node row139_sock_normal Tr.all_nil Tr.all_nil
theorem tn35_sock_normal : tn35.all (rowU base) = true := Tr.all_node row75_sock_normal tn34_sock_normal Tr.all_nil
theorem tn36_sock_normal : tn36.all (rowU base) = true := Tr.all_node row171_sock_normal Tr.all_nil Tr.all_nil
theorem tn37_sock_normal : tn37.all (rowU base) = true := Tr.all_node row107_sock_normal tn36_sock_normal Tr.all_nil
theorem tn38_sock_normal : tn38.all (rowU base) = true := Tr.all_node row43_sock_normal tn35_sock_normal tn37_sock_normal
theorem tn39_sock_normal : tn39.all (rowU base) = true := Tr.all_node row155_sock_normal Tr.all_nil Tr.all_nil
theorem tn40_sock_normal : tn40.all (rowU base) = true := Tr.all_node row91_sock_normal tn39_sock_normal Tr.all_nil
theorem tn41_sock_normal : tn41.all (rowU base) = true := Tr.all_node row123_sock_normal Tr.all_nil Tr.all_nil
theorem tn42_sock_normal : tn42.all (rowU base) = true := Tr.all_node row59_sock_normal tn40_sock_normal tn41_sock_normal
theorem tn43_sock_normal : tn43.all (rowU base) = true := Tr.all_node row27_sock_normal tn38_sock_normal tn42_sock_normal
theorem tn44_sock_normal : tn44.all (rowU base) = true := Tr.all_node row11_sock_normal tn33_sock_normal tn43_sock_normal
theorem tn45_sock_normal : tn45.all (rowU base) = true := Tr.all_node row3_sock_normal tn22_sock_normal tn44_sock_normal
theorem tn46_sock_normal : tn46.all (rowU base) = true := Tr.all_node row129_sock_normal Tr.all_nil Tr.all_nil
theorem tn47_sock_normal : tn47.all (rowU base) = true := Tr.all_node row65_sock_normal tn46_sock_normal Tr.all_nil
theorem tn48_sock_normal : tn48.all (rowU base) = true := Tr.all_node row161_sock_normal Tr.all_nil Tr.all_nil
theorem tn49_sock_normal : tn49.all (rowU base) = true := Tr.all_node row97_sock_normal tn48_sock_normal Tr.all_nil
theorem tn50_sock_normal : tn50.all (rowU base) = true := Tr.all_node row33_sock_normal tn47_sock_normal tn49_sock_normal
theorem tn51_sock_normal : tn51.all (rowU base) = true := Tr.all_node row145_sock_normal Tr.all_nil Tr.all_nil
theorem tn52_sock_normal : tn52.all (rowU base) = true := Tr.all_node row81_sock_normal tn51_sock_normal Tr.all_nil
theorem tn53_sock_normal : tn53.all (rowU base) = true := Tr.all_node row177_sock_normal Tr.all_nil Tr.all_nil
theorem tn54_sock_normal : tn54.all (rowU base) = true := Tr.all_node row113_sock_normal tn53_sock_normal Tr.all_nil
theorem tn55_sock_normal : tn55.all (rowU base) = true := Tr.all_node row49_sock_normal tn52_sock_normal tn54_sock_normal
theorem tn56_sock_normal : tn56.all (rowU base) = true := Tr.all_node row17_sock_normal tn50_sock_normal tn55_sock_normal
theorem tn57_sock_normal : tn57.all (rowU base) = true := Tr.all_node row137_sock_normal Tr.all_nil Tr.all_nil
theorem tn58_sock_normal : tn58.all (rowU base) = true := Tr.all_node row73_sock_normal tn57_sock_normal Tr.all_nil
theorem tn59_sock_normal : tn59.all (rowU base) = true := Tr.all_node row169_sock_normal Tr.all_nil Tr.all_nil
theorem tn60_sock_normal : tn60.all (rowU base) = true := Tr.all_node row105_sock_normal tn59_sock_normal Tr.all_nil
theorem tn61_sock_normal : tn61.all (rowU base) = true := Tr.all_node row41_sock_normal tn58_sock_normal tn60_sock_normal
theorem tn62_sock_normal : tn62.all (rowU base) = true := Tr.all_node row153_sock_normal Tr.all_nil Tr.all_nil
theorem tn63_sock_normal : tn63.all (rowU base) = true := Tr.all_node row89_sock_normal tn62_sock_normal Tr.all_nil
theorem tn64_sock_normal : tn64.all (rowU base) = true := Tr.all_node row185_sock_normal Tr.all_nil Tr.all_nil
theorem tn65_sock_normal : tn65.all (rowU base) = true := Tr.all_node row121_sock_normal tn64_sock_normal Tr.all_nil
theorem tn66_sock_normal : tn66.all (rowU base) = true := Tr.all_node row57_sock_normal tn63_sock_normal tn65_sock_normal
theorem tn67_sock_normal : tn67.all (rowU base) = true := Tr.all_node row25_sock_normal tn61_sock_normal tn66_sock_normal
theorem tn68_sock_normal : tn68.all (rowU base) = true := Tr.all_node row9_sock_normal tn56_sock_normal tn67_sock_normal
theorem tn69_sock_normal : tn69.all (rowU base) = true := Tr.all_node row133_sock_normal Tr.all_nil Tr.all_nil
theorem tn70_sock_normal : tn70.all (rowU base) = true := Tr.all_node row69_sock_normal tn69_sock_normal Tr.all_nil
theorem tn71_sock_normal : tn71.all (rowU base) = true := Tr.all_node row165_sock_normal Tr.all_nil Tr.all_nil
theorem tn72_sock_normal : tn72.all (rowU base) = true := Tr.all_node row101_sock_normal tn71_sock_normal Tr.all_nil
theorem tn73_sock_normal : tn73.all (rowU base) = true := Tr.all_node row37_sock_normal tn70_sock_normal tn72_sock_normal
theorem tn74_sock_normal : tn74.all (rowU base) = true := Tr.all_node row149_sock_normal Tr.all_nil Tr.all_nil
theorem tn75_sock_normal : tn75.all (rowU base) = true := Tr.all_node row85_sock_normal tn74_sock_normal Tr.all_nil
theorem tn76_sock_normal : tn76.all (rowU base) = true := Tr.all_node row181_sock_normal Tr.all_nil Tr.all_nil
theorem tn77_sock_normal : tn77.all (rowU base) = true := Tr.all_node row117_sock_normal tn76_sock_normal Tr.all_nil
theorem tn78_sock_normal : tn78.all (rowU base) = true := Tr.all_node row53_sock_normal tn75_sock_normal tn77_sock_normal
theorem tn79_sock_normal : tn79.all (rowU base) = true := Tr.all_node row21_sock_normal tn73_sock_normal tn78_sock_normal
theorem tn80_sock_normal : tn80.all (rowU base) = true := Tr.all_node row141_sock_normal Tr.all_nil Tr.all_nil
theorem tn81_sock_normal : tn81.all (rowU base) = true := Tr.all_node row77_sock_normal tn80_sock_normal Tr.all_nil
theorem tn82_sock_normal : tn82.all (rowU base) = true := Tr.all_node row173_sock_normal Tr.all_nil Tr.all_nil
theorem tn83_sock_normal : tn83.all (rowU base) = true := Tr.all_node row109_sock_normal tn82_sock_normal Tr.all_nil
theorem tn84_sock_normal : tn84.all (rowU base) = true := Tr.all_node row45_sock_normal tn81_sock_normal tn83_sock_normal
theorem tn85_sock_normal : tn85.all (rowU base) = true := Tr.all_node row157_sock_normal Tr.all_nil Tr.all_nil
theorem tn86_sock_normal : tn86.all (rowU base) = true := Tr.all_node row93_sock_normal tn85_sock_normal Tr.all_nil
theorem tn87_sock_normal : tn87.all (rowU base) = true := Tr.all_node row125_sock_normal Tr.all_nil Tr.all_nil
theorem tn88_sock_normal : tn88.all (rowU base) = true := Tr.all_node row61_sock_normal tn86_sock_normal tn87_sock_normal
theorem tn89_sock_normal : tn89.all (rowU base) = true := Tr.all_node row29_sock_normal tn84_sock_normal tn88_sock_normal
theorem tn90_sock_normal : tn90.all (rowU base) = true := Tr.all_node row13_sock_normal tn79_sock_normal tn89_sock_normal
theorem tn91_sock_normal : tn91.all (rowU base) = true := Tr.all_node row5_sock_normal tn68_sock_normal tn90_sock_normal
theorem tn92_sock_normal : tn92.all (rowU base) = true := Tr.all_node row1_sock_normal tn45_sock_normal tn91_sock_normal
theorem tn93_sock_normal : tn93.all (rowU base) = true := Tr.all_node row128_sock_normal Tr.all_nil Tr.all_nil
theorem tn94_sock_normal : tn94.all (rowU base) = true := Tr.all_node row64_sock_normal tn93_sock_normal Tr.all_nil
theorem tn95_sock_normal : tn95.all (rowU base) = true := Tr.all_node row160_sock_normal Tr.all_nil Tr.all_nil
theorem tn96_sock_normal : tn96.all (rowU base) = true := Tr.all_node row96_sock_normal tn95_sock_normal Tr.all_nil
theorem tn97_sock_normal : tn97.all (rowU base) = true := Tr.all_node row32_sock_normal tn94_sock_normal tn96_sock_normal
theorem tn98_sock_normal : tn98.all (rowU base) = true := Tr.all_node row144_sock_normal Tr.all_nil Tr.all_nil
theorem tn99_sock_normal : tn99.all (rowU base) = true := Tr.all_node row80_sock_normal tn98_sock_normal Tr.all_nil
theorem tn100_sock_normal : tn100.all (rowU base) = true := Tr.all_node row176_sock_normal Tr.all_nil Tr.all_nil
theorem tn101_sock_normal : tn101.all (rowU base) = true := Tr.all_node row112_sock_normal tn100_sock_normal Tr.all_nil
theorem tn102_sock_normal : tn102.all (rowU base) = true := Tr.all_node row48_sock_normal tn99_sock_normal tn101_sock_normal
theorem tn103_sock_normal : tn103.all (rowU base) = true := Tr.all_node row16_sock_normal tn97_sock_normal tn102_sock_normal
theorem tn104_sock_normal : tn104.all (rowU base) = true := Tr.all_node row136_sock_normal Tr.all_nil Tr.all_nil
theorem tn105_sock_normal : tn105.all (rowU base) = true := Tr.all_node row72_sock_normal tn104_sock_normal Tr.all_nil
theorem tn106_sock_normal : tn106.all (rowU base) = true := Tr.all_node row168_sock_normal Tr.all_nil Tr.all_nil
theorem tn107_sock_normal : tn107.all (rowU base) = true := Tr.all_node row104_sock_normal tn106_sock_normal Tr.all_nil
theorem tn108_sock_normal : tn108.all (rowU base) = true := Tr.all_node row40_sock_normal tn105_sock_normal tn107_sock_normal
theorem tn109_sock_normal : tn109.all (rowU base) = true := Tr.all_node row152_sock_normal Tr.all_nil Tr.all_nil
theorem tn110_sock_normal : tn110.all (rowU base) = true := Tr.all_node row88_sock_normal tn109_sock_normal Tr.all_nil
theorem tn111_sock_normal : tn111.all (rowU base) = true := Tr.all_node row184_sock_normal Tr.all_nil Tr.all_nil
theorem tn112_sock_normal : tn112.all (rowU base) = true := Tr.all_node row120_sock_normal tn111_sock_normal Tr.all_nil
theorem tn113_sock_normal : tn113.all (rowU base) = true := Tr.all_node row56_sock_normal tn110_sock_normal tn112_sock_normal
theorem tn114_sock_normal : tn114.all (rowU base) = true := Tr.all_node row24_sock_normal tn108_sock_normal tn113_sock_normal
theorem tn115_sock_normal : tn115.all (rowU base) = true := Tr.all_node row8_sock_normal tn103_sock_normal tn114_sock_normal
theorem tn116_sock_normal : tn116.all (rowU base) = true := Tr.all_node row132_sock_normal Tr.all_nil Tr.all_nil
theorem tn117_sock_normal : tn117.all (rowU base) = true := Tr.all_node row68_sock_normal tn116_sock_normal Tr.all_nil
theorem tn118_sock_normal : tn118.all (rowU base) = true := Tr.all_node row164_sock_normal Tr.all_nil Tr.all_nil
theorem tn119_sock_normal : tn119.all (rowU base) = true := Tr.all_node row100_sock_normal tn118_sock_normal Tr.all_nil
theorem tn120_sock_normal : tn120.all (rowU base) = true := Tr.all_node row36_sock_normal tn117_sock_normal tn119_sock_normal
theorem tn121_sock_normal : tn121.all (rowU base) = true := Tr.all_node row148_sock_normal Tr.all_nil Tr.all_nil
theorem tn122_sock_normal : tn122.all (rowU base) = true := Tr.all_node row84_sock_normal tn121_sock_normal Tr.all_nil
theorem tn123_sock_normal : tn123.all (rowU base) = true := Tr.all_node row180_sock_normal Tr.all_nil Tr.all_nil
theorem tn124_sock_normal : tn124.all (rowU base) = true := Tr.all_node row116_sock_normal tn123_sock_normal Tr.all_nil
theorem tn125_sock_normal : tn125.all (rowU base) = true := Tr.all_node row52_sock_normal tn122_sock_normal tn124_sock_normal
theorem tn126_sock_normal : tn126.all (rowU base) = true := Tr.all_node row20_sock_normal tn120_sock_normal tn125_sock_normal
theorem tn127_sock_normal : tn127.all (rowU base) = true := Tr.all_node row140_sock_normal Tr.all_nil Tr.all_nil
theorem tn128_sock_normal : tn128.all (rowU base) = true := Tr.all_node row76_sock_normal tn127_sock_normal Tr.all_nil
theorem tn129_sock_normal : tn129.all (rowU base) = true := Tr.all_node row172_sock_normal Tr.all_nil Tr.all_nil
theorem tn130_sock_normal : tn130.all (rowU base) = true := Tr.all_node row108_sock_normal tn129_sock_normal Tr.all_nil
theorem tn131_sock_normal : tn131.all (rowU base) = true := Tr.all_node row44_sock_normal tn128_sock_normal tn130_sock_normal
theorem tn132_sock_normal : tn132.all (rowU base) = true := Tr.all_node row156_sock_normal Tr.all_nil Tr.all_nil
theorem tn133_sock_normal : tn133.all (rowU base) = true := Tr.all_node row92_sock_normal tn132_sock_normal Tr.all_nil
theorem tn134_sock_normal : tn134.all (rowU base) = true := Tr.all_node row124_sock_normal Tr.all_nil Tr.all_nil
theorem tn135_sock_normal : tn135.all (rowU base) = true := Tr.all_node row60_sock_normal tn133_sock_normal tn134_sock_normal
theorem tn136_sock_normal : tn136.all (rowU base) = true := Tr.all_node row28_sock_normal tn131_sock_normal tn135_sock_normal
theorem tn137_sock_normal : tn137.all (rowU base) = true := Tr.all_node row12_sock_normal tn126_sock_normal tn136_sock_normal
theorem tn138_sock_normal : tn138.all (rowU base) = true := Tr.all_node row4_sock_normal tn115_sock_normal tn137_sock_normal
theorem tn139_sock_normal : tn139.all (rowU base) = true := Tr.all_node row130_sock_normal Tr.all_nil Tr.all_nil
theorem tn140_sock_normal : tn140.all (rowU base) = true := Tr.all_node row66_sock_normal tn139_sock_normal Tr.all_nil
theorem tn141_sock_normal : tn141.all (rowU base) = true := Tr.all_node row162_sock_normal Tr.all_nil Tr.all_nil
theorem tn142_sock_normal : tn142.all (rowU base) = true := Tr.all_node row98_sock_normal tn141_sock_normal Tr.all_nil
theorem tn143_sock_normal : tn143.all (rowU base) = true := Tr.all_node row34_sock_normal tn140_sock_normal tn142_sock_normal
theorem tn144_sock_normal : tn144.all (rowU base) = true := Tr.all_node row146_sock_normal Tr.all_nil Tr.all_nil
theorem tn145_sock_normal : tn145.all (rowU base) = true := Tr.all_node row82_sock_normal tn144_sock_normal Tr.all_nil
theorem tn146_sock_normal : tn146.all (rowU base) = true := Tr.all_node row178_sock_normal Tr.all_nil Tr.all_nil
theorem tn147_sock_normal : tn147.all (rowU base) = true := Tr.all_node row114_sock_normal tn146_sock_normal Tr.all_nil
theorem tn148_sock_normal : tn148.all (rowU base) = true := Tr.all_node row50_sock_normal tn145_sock_normal tn147_sock_normal
theorem tn149_sock_normal : tn149.all (rowU base) = true := Tr.all_node row18_sock_normal tn143_sock_normal tn148_sock_normal
theorem tn150_sock_normal : tn150.all (rowU base) = true := Tr.all_node row138_sock_normal Tr.all_nil Tr.all_nil
theorem tn151_sock_normal : tn151.all (rowU base) = true := Tr.all_node row74_sock_normal tn150_sock_normal Tr.all_nil
theorem tn152_sock_normal : tn152.all (rowU base) = true := Tr.all_node row170_sock_normal Tr.all_nil Tr.all_nil
theorem tn153_sock_normal : tn153.all (rowU base) = true := Tr.all_node row106_sock_normal tn152_sock_normal Tr.all_nil
theorem tn154_sock_normal : tn154.all (rowU base) = true := Tr.all_node row42_sock_normal tn151_sock_normal tn153_sock_normal
theorem tn155_sock_normal : tn155.all (rowU base) = true := Tr.all_node row154_sock_normal Tr.all_nil Tr.all_nil
theorem tn156_sock_normal : tn156.all (rowU base) = true := Tr.all_node row90_sock_normal tn155_sock_normal Tr.all_nil
theorem tn157_sock_normal : tn157.all (rowU base) = true := Tr.all_node row122_sock_normal Tr.all_nil Tr.all_nil
theorem tn158_sock_normal : tn158.all (rowU base) = true := Tr.all_node row58_sock_normal tn156_sock_normal tn157_sock_normal
theorem tn159_sock_normal : tn159.all (rowU base) = true := Tr.all_node row26_sock_normal tn154_sock_normal tn158_sock_normal
theorem tn160_sock_normal : tn160.all (rowU base) = true := Tr.all_node row10_sock_normal tn149_sock_normal tn159_sock_normal
theorem tn161_sock_normal : tn161.all (rowU base) = true := Tr.all_node row134_sock_normal Tr.all_nil Tr.all_nil
theorem tn162_sock_normal : tn162.all (rowU base) = true := Tr.all_node row70_sock_normal tn161_sock_normal Tr.all_nil
theorem tn163_sock_normal : tn163.all (rowU base) = true := Tr.all_node row166_sock_normal Tr.all_nil Tr.all_nil
theorem tn164_sock_normal : tn164.all (rowU base) = true := Tr.all_node row102_sock_normal tn163_sock_normal Tr.all_nil
theorem tn165_sock_normal : tn165.all (rowU base) = true := Tr.all_node row38_sock_normal tn162_sock_normal tn164_sock_normal
theorem tn166_sock_normal : tn166.all (rowU base) = true := Tr.all_node row150_sock_normal Tr.all_nil Tr.all_nil
theorem tn167_sock_normal : tn167.all (rowU base) = true := Tr.all_node row86_sock_normal tn166_sock_normal Tr.all_nil
theorem tn168_sock_normal : tn168.all (rowU base) = true := Tr.all_node row182_sock_normal Tr.all_nil Tr.all_nil
theorem tn169_sock_normal : tn169.all (rowU base) = true := Tr.all_node row118_sock_normal tn168_sock_normal Tr.all_nil
theorem tn170_sock_normal : tn170.all (rowU base) = true := Tr.all_node row54_sock_normal tn167_sock_normal tn169_sock_normal
theorem tn171_sock_normal : tn171.all (rowU base) = true := Tr.all_node row22_sock_normal tn165_sock_normal tn170_sock_normal
theorem tn172_sock_normal : tn172.all (rowU base) = true := Tr.all_node row142_sock_normal Tr.all_nil Tr.all_nil
theorem tn173_sock_normal : tn173.all (rowU base) = true := Tr.all_node row78_sock_normal tn172_sock_normal Tr.all_nil
theorem tn174_sock_normal : tn174.all (rowU base) = true := Tr.all_node row174_sock_normal Tr.all_nil Tr.all_nil
theorem tn175_sock_normal : tn175.all (rowU base) = true := Tr.all_node row110_sock_normal tn174_sock_normal Tr.all_nil
theorem tn176_sock_normal : tn176.all (rowU base) = true := Tr.all_node row46_sock_normal tn173_sock_normal tn175_sock_normal
theorem tn177_sock_normal : tn177.all (rowU base) = true := Tr.all_node row158_sock_normal Tr.all_nil Tr.all_nil
theorem tn178_sock_normal : tn178.all (rowU base) = true := Tr.all_node row94_sock_normal tn177_sock_normal Tr.all_nil
theorem tn179_sock_normal : tn179.all (rowU base) = true := Tr.all_node row126_sock_normal Tr.all_nil Tr.all_nil
theorem tn180_sock_normal : tn180.all (rowU base) = true := Tr.all_node row62_sock_normal tn178_sock_normal tn179_sock_normal
theorem tn181_sock_normal : tn181.all (rowU base) = true := Tr.all_node row30_sock_normal tn176_sock_normal tn180_sock_normal
theorem tn182_sock_normal : tn182.all (rowU base) = true := Tr.all_node row14_sock_normal tn171_sock_normal tn181_sock_normal
theorem tn183_sock_normal : tn183.all (rowU base) = true := Tr.all_node row6_sock_normal tn160_sock_normal tn182_sock_normal
theorem tn184_sock_normal : tn184.all (rowU base) = true := Tr.all_node row2_sock_normal tn138_sock_normal tn183_sock_normal
theorem tn185_sock_normal : tn185.all (rowU base) = true := Tr.all_node row0_sock_normal tn92_sock_normal tn184_sock_normal

theorem tn0_claim_checked : tn0.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row127_claim_checked Tr.all_nil Tr.all_nil
theorem tn1_claim_checked : tn1.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row63_claim_checked tn0_claim_checked Tr.all_nil
theorem tn2_claim_checked : tn2.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row159_claim_checked Tr.all_nil Tr.all_nil
theorem tn3_claim_checked : tn3.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row95_claim_checked tn2_claim_checked Tr.all_nil
theorem tn4_claim_checked : tn4.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row31_claim_checked tn1_claim_checked tn3_claim_checked
theorem tn5_claim_checked : tn5.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row143_claim_checked Tr.all_nil Tr.all_nil
theorem tn6_claim_checked : tn6.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row79_claim_checked tn5_claim_checked Tr.all_nil
theorem tn7_claim_checked : tn7.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row175_claim_checked Tr.all_nil Tr.all_nil
theorem tn8_claim_checked : tn8.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row111_claim_checked tn7_claim_checked Tr.all_nil
theorem tn9_claim_checked : tn9.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row47_claim_checked tn6_claim_checked tn8_claim_checked
theorem tn10_claim_checked : tn10.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row15_claim_checked tn4_claim_checked tn9_claim_checked
theorem tn11_claim_checked : tn11.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row135_claim_checked Tr.all_nil Tr.all_nil
theorem tn12_claim_checked : tn12.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row71_claim_checked tn11_claim_checked Tr.all_nil
theorem tn13_claim_checked : tn13.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row167_claim_checked Tr.all_nil Tr.all_nil
theorem tn14_claim_checked : tn14.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row103_claim_checked tn13_claim_checked Tr.all_nil
theorem tn15_claim_checked : tn15.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row39_claim_checked tn12_claim_checked tn14_claim_checked
theorem tn16_claim_checked : tn16.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row151_claim_checked Tr.all_nil Tr.all_nil
theorem tn17_claim_checked : tn17.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row87_claim_checked tn16_claim_checked Tr.all_nil
theorem tn18_claim_checked : tn18.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row183_claim_checked Tr.all_nil Tr.all_nil
theorem tn19_claim_checked : tn19.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row119_claim_checked tn18_claim_checked Tr.all_nil
theorem tn20_claim_checked : tn20.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row55_claim_checked tn17_claim_checked tn19_claim_checked
theorem tn21_claim_checked : tn21.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row23_claim_checked tn15_claim_checked tn20_claim_checked
theorem tn22_claim_checked : tn22.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row7_claim_checked tn10_claim_checked tn21_claim_checked
theorem tn23_claim_checked : tn23.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row131_claim_checked Tr.all_nil Tr.all_nil
theorem tn24_claim_checked : tn24.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row67_claim_checked tn23_claim_checked Tr.all_nil
theorem tn25_claim_checked : tn25.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row163_claim_checked Tr.all_nil Tr.all_nil
theorem tn26_claim_checked : tn26.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row99_claim_checked tn25_claim_checked Tr.all_nil
theorem tn27_claim_checked : tn27.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row35_claim_checked tn24_claim_checked tn26_claim_checked
theorem tn28_claim_checked : tn28.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row147_claim_checked Tr.all_nil Tr.all_nil
theorem tn29_claim_checked : tn29.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row83_claim_checked tn28_claim_checked Tr.all_nil
theorem tn30_claim_checked : tn30.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row179_claim_checked Tr.all_nil Tr.all_nil
theorem tn31_claim_checked : tn31.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row115_claim_checked tn30_claim_checked Tr.all_nil
theorem tn32_claim_checked : tn32.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row51_claim_checked tn29_claim_checked tn31_claim_checked
theorem tn33_claim_checked : tn33.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row19_claim_checked tn27_claim_checked tn32_claim_checked
theorem tn34_claim_checked : tn34.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row139_claim_checked Tr.all_nil Tr.all_nil
theorem tn35_claim_checked : tn35.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row75_claim_checked tn34_claim_checked Tr.all_nil
theorem tn36_claim_checked : tn36.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row171_claim_checked Tr.all_nil Tr.all_nil
theorem tn37_claim_checked : tn37.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row107_claim_checked tn36_claim_checked Tr.all_nil
theorem tn38_claim_checked : tn38.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row43_claim_checked tn35_claim_checked tn37_claim_checked
theorem tn39_claim_checked : tn39.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row155_claim_checked Tr.all_nil Tr.all_nil
theorem tn40_claim_checked : tn40.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row91_claim_checked tn39_claim_checked Tr.all_nil
theorem tn41_claim_checked : tn41.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row123_claim_checked Tr.all_nil Tr.all_nil
theorem tn42_claim_checked : tn42.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row59_claim_checked tn40_claim_checked tn41_claim_checked
theorem tn43_claim_checked : tn43.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row27_claim_checked tn38_claim_checked tn42_claim_checked
theorem tn44_claim_checked : tn44.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row11_claim_checked tn33_claim_checked tn43_claim_checked
theorem tn45_claim_checked : tn45.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row3_claim_checked tn22_claim_checked tn44_claim_checked
theorem tn46_claim_checked : tn46.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row129_claim_checked Tr.all_nil Tr.all_nil
theorem tn47_claim_checked : tn47.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row65_claim_checked tn46_claim_checked Tr.all_nil
theorem tn48_claim_checked : tn48.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row161_claim_checked Tr.all_nil Tr.all_nil
theorem tn49_claim_checked : tn49.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row97_claim_checked tn48_claim_checked Tr.all_nil
theorem tn50_claim_checked : tn50.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row33_claim_checked tn47_claim_checked tn49_claim_checked
theorem tn51_claim_checked : tn51.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row145_claim_checked Tr.all_nil Tr.all_nil
theorem tn52_claim_checked : tn52.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row81_claim_checked tn51_claim_checked Tr.all_nil
theorem tn53_claim_checked : tn53.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row177_claim_checked Tr.all_nil Tr.all_nil
theorem tn54_claim_checked : tn54.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row113_claim_checked tn53_claim_checked Tr.all_nil
theorem tn55_claim_checked : tn55.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row49_claim_checked tn52_claim_checked tn54_claim_checked
theorem tn56_claim_checked : tn56.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row17_claim_checked tn50_claim_checked tn55_claim_checked
theorem tn57_claim_checked : tn57.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row137_claim_checked Tr.all_nil Tr.all_nil
theorem tn58_claim_checked : tn58.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row73_claim_checked tn57_claim_checked Tr.all_nil
theorem tn59_claim_checked : tn59.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row169_claim_checked Tr.all_nil Tr.all_nil
theorem tn60_claim_checked : tn60.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row105_claim_checked tn59_claim_checked Tr.all_nil
theorem tn61_claim_checked : tn61.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row41_claim_checked tn58_claim_checked tn60_claim_checked
theorem tn62_claim_checked : tn62.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row153_claim_checked Tr.all_nil Tr.all_nil
theorem tn63_claim_checked : tn63.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row89_claim_checked tn62_claim_checked Tr.all_nil
theorem tn64_claim_checked : tn64.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row185_claim_checked Tr.all_nil Tr.all_nil
theorem tn65_claim_checked : tn65.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row121_claim_checked tn64_claim_checked Tr.all_nil
theorem tn66_claim_checked : tn66.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row57_claim_checked tn63_claim_checked tn65_claim_checked
theorem tn67_claim_checked : tn67.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row25_claim_checked tn61_claim_checked tn66_claim_checked
theorem tn68_claim_checked : tn68.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row9_claim_checked tn56_claim_checked tn67_claim_checked
theorem tn69_claim_checked : tn69.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row133_claim_checked Tr.all_nil Tr.all_nil
theorem tn70_claim_checked : tn70.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row69_claim_checked tn69_claim_checked Tr.all_nil
theorem tn71_claim_checked : tn71.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row165_claim_checked Tr.all_nil Tr.all_nil
theorem tn72_claim_checked : tn72.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row101_claim_checked tn71_claim_checked Tr.all_nil
theorem tn73_claim_checked : tn73.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row37_claim_checked tn70_claim_checked tn72_claim_checked
theorem tn74_claim_checked : tn74.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row149_claim_checked Tr.all_nil Tr.all_nil
theorem tn75_claim_checked : tn75.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row85_claim_checked tn74_claim_checked Tr.all_nil
theorem tn76_claim_checked : tn76.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row181_claim_checked Tr.all_nil Tr.all_nil
theorem tn77_claim_checked : tn77.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row117_claim_checked tn76_claim_checked Tr.all_nil
theorem tn78_claim_checked : tn78.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row53_claim_checked tn75_claim_checked tn77_claim_checked
theorem tn79_claim_checked : tn79.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row21_claim_checked tn73_claim_checked tn78_claim_checked
theorem tn80_claim_checked : tn80.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row141_claim_checked Tr.all_nil Tr.all_nil
theorem tn81_claim_checked : tn81.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row77_claim_checked tn80_claim_checked Tr.all_nil
theorem tn82_claim_checked : tn82.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row173_claim_checked Tr.all_nil Tr.all_nil
theorem tn83_claim_checked : tn83.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row109_claim_checked tn82_claim_checked Tr.all_nil
theorem tn84_claim_checked : tn84.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row45_claim_checked tn81_claim_checked tn83_claim_checked
theorem tn85_claim_checked : tn85.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row157_claim_checked Tr.all_nil Tr.all_nil
theorem tn86_claim_checked : tn86.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row93_claim_checked tn85_claim_checked Tr.all_nil
theorem tn87_claim_checked : tn87.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row125_claim_checked Tr.all_nil Tr.all_nil
theorem tn88_claim_checked : tn88.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row61_claim_checked tn86_claim_checked tn87_claim_checked
theorem tn89_claim_checked : tn89.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row29_claim_checked tn84_claim_checked tn88_claim_checked
theorem tn90_claim_checked : tn90.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row13_claim_checked tn79_claim_checked tn89_claim_checked
theorem tn91_claim_checked : tn91.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row5_claim_checked tn68_claim_checked tn90_claim_checked
theorem tn92_claim_checked : tn92.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row1_claim_checked tn45_claim_checked tn91_claim_checked
theorem tn93_claim_checked : tn93.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row128_claim_checked Tr.all_nil Tr.all_nil
theorem tn94_claim_checked : tn94.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row64_claim_checked tn93_claim_checked Tr.all_nil
theorem tn95_claim_checked : tn95.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row160_claim_checked Tr.all_nil Tr.all_nil
theorem tn96_claim_checked : tn96.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row96_claim_checked tn95_claim_checked Tr.all_nil
theorem tn97_claim_checked : tn97.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row32_claim_checked tn94_claim_checked tn96_claim_checked
theorem tn98_claim_checked : tn98.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row144_claim_checked Tr.all_nil Tr.all_nil
theorem tn99_claim_checked : tn99.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row80_claim_checked tn98_claim_checked Tr.all_nil
theorem tn100_claim_checked : tn100.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row176_claim_checked Tr.all_nil Tr.all_nil
theorem tn101_claim_checked : tn101.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row112_claim_checked tn100_claim_checked Tr.all_nil
theorem tn102_claim_checked : tn102.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row48_claim_checked tn99_claim_checked tn101_claim_checked
theorem tn103_claim_checked : tn103.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row16_claim_checked tn97_claim_checked tn102_claim_checked
theorem tn104_claim_checked : tn104.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row136_claim_checked Tr.all_nil Tr.all_nil
theorem tn105_claim_checked : tn105.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row72_claim_checked tn104_claim_checked Tr.all_nil
theorem tn106_claim_checked : tn106.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row168_claim_checked Tr.all_nil Tr.all_nil
theorem tn107_claim_checked : tn107.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row104_claim_checked tn106_claim_checked Tr.all_nil
theorem tn108_claim_checked : tn108.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row40_claim_checked tn105_claim_checked tn107_claim_checked
theorem tn109_claim_checked : tn109.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row152_claim_checked Tr.all_nil Tr.all_nil
theorem tn110_claim_checked : tn110.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row88_claim_checked tn109_claim_checked Tr.all_nil
theorem tn111_claim_checked : tn111.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row184_claim_checked Tr.all_nil Tr.all_nil
theorem tn112_claim_checked : tn112.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row120_claim_checked tn111_claim_checked Tr.all_nil
theorem tn113_claim_checked : tn113.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row56_claim_checked tn110_claim_checked tn112_claim_checked
theorem tn114_claim_checked : tn114.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row24_claim_checked tn108_claim_checked tn113_claim_checked
theorem tn115_claim_checked : tn115.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row8_claim_checked tn103_claim_checked tn114_claim_checked
theorem tn116_claim_checked : tn116.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row132_claim_checked Tr.all_nil Tr.all_nil
theorem tn117_claim_checked : tn117.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row68_claim_checked tn116_claim_checked Tr.all_nil
theorem tn118_claim_checked : tn118.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row164_claim_checked Tr.all_nil Tr.all_nil
theorem tn119_claim_checked : tn119.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row100_claim_checked tn118_claim_checked Tr.all_nil
theorem tn120_claim_checked : tn120.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row36_claim_checked tn117_claim_checked tn119_claim_checked
theorem tn121_claim_checked : tn121.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row148_claim_checked Tr.all_nil Tr.all_nil
theorem tn122_claim_checked : tn122.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row84_claim_checked tn121_claim_checked Tr.all_nil
theorem tn123_claim_checked : tn123.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row180_claim_checked Tr.all_nil Tr.all_nil
theorem tn124_claim_checked : tn124.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row116_claim_checked tn123_claim_checked Tr.all_nil
theorem tn125_claim_checked : tn125.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row52_claim_checked tn122_claim_checked tn124_claim_checked
theorem tn126_claim_checked : tn126.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row20_claim_checked tn120_claim_checked tn125_claim_checked
theorem tn127_claim_checked : tn127.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row140_claim_checked Tr.all_nil Tr.all_nil
theorem tn128_claim_checked : tn128.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row76_claim_checked tn127_claim_checked Tr.all_nil
theorem tn129_claim_checked : tn129.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row172_claim_checked Tr.all_nil Tr.all_nil
theorem tn130_claim_checked : tn130.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row108_claim_checked tn129_claim_checked Tr.all_nil
theorem tn131_claim_checked : tn131.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row44_claim_checked tn128_claim_checked tn130_claim_checked
theorem tn132_claim_checked : tn132.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row156_claim_checked Tr.all_nil Tr.all_nil
theorem tn133_claim_checked : tn133.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row92_claim_checked tn132_claim_checked Tr.all_nil
theorem tn134_claim_checked : tn134.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row124_claim_checked Tr.all_nil Tr.all_nil
theorem tn135_claim_checked : tn135.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row60_claim_checked tn133_claim_checked tn134_claim_checked
theorem tn136_claim_checked : tn136.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row28_claim_checked tn131_claim_checked tn135_claim_checked
theorem tn137_claim_checked : tn137.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row12_claim_checked tn126_claim_checked tn136_claim_checked
theorem tn138_claim_checked : tn138.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row4_claim_checked tn115_claim_checked tn137_claim_checked
theorem tn139_claim_checked : tn139.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row130_claim_checked Tr.all_nil Tr.all_nil
theorem tn140_claim_checked : tn140.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row66_claim_checked tn139_claim_checked Tr.all_nil
theorem tn141_claim_checked : tn141.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row162_claim_checked Tr.all_nil Tr.all_nil
theorem tn142_claim_checked : tn142.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row98_claim_checked tn141_claim_checked Tr.all_nil
theorem tn143_claim_checked : tn143.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row34_claim_checked tn140_claim_checked tn142_claim_checked
theorem tn144_claim_checked : tn144.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row146_claim_checked Tr.all_nil Tr.all_nil
theorem tn145_claim_checked : tn145.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row82_claim_checked tn144_claim_checked Tr.all_nil
theorem tn146_claim_checked : tn146.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row178_claim_checked Tr.all_nil Tr.all_nil
theorem tn147_claim_checked : tn147.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row114_claim_checked tn146_claim_checked Tr.all_nil
theorem tn148_claim_checked : tn148.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row50_claim_checked tn145_claim_checked tn147_claim_checked
theorem tn149_claim_checked : tn149.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row18_claim_checked tn143_claim_checked tn148_claim_checked
theorem tn150_claim_checked : tn150.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row138_claim_checked Tr.all_nil Tr.all_nil
theorem tn151_claim_checked : tn151.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row74_claim_checked tn150_claim_checked Tr.all_nil
theorem tn152_claim_checked : tn152.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row170_claim_checked Tr.all_nil Tr.all_nil
theorem tn153_claim_checked : tn153.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row106_claim_checked tn152_claim_checked Tr.all_nil
theorem tn154_claim_checked : tn154.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row42_claim_checked tn151_claim_checked tn153_claim_checked
theorem tn155_claim_checked : tn155.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row154_claim_checked Tr.all_nil Tr.all_nil
theorem tn156_claim_checked : tn156.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row90_claim_checked tn155_claim_checked Tr.all_nil
theorem tn157_claim_checked : tn157.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row122_claim_checked Tr.all_nil Tr.all_nil
theorem tn158_claim_checked : tn158.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row58_claim_checked tn156_claim_checked tn157_claim_checked
theorem tn159_claim_checked : tn159.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row26_claim_checked tn154_claim_checked tn158_claim_checked
theorem tn160_claim_checked : tn160.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row10_claim_checked tn149_claim_checked tn159_claim_checked
theorem tn161_claim_checked : tn161.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row134_claim_checked Tr.all_nil Tr.all_nil
theorem tn162_claim_checked : tn162.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row70_claim_checked tn161_claim_checked Tr.all_nil
theorem tn163_claim_checked : tn163.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row166_claim_checked Tr.all_nil Tr.all_nil
theorem tn164_claim_checked : tn164.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row102_claim_checked tn163_claim_checked Tr.all_nil
theorem tn165_claim_checked : tn165.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row38_claim_checked tn162_claim_checked tn164_claim_checked
theorem tn166_claim_checked : tn166.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row150_claim_checked Tr.all_nil Tr.all_nil
theorem tn167_claim_checked : tn167.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row86_claim_checked tn166_claim_checked Tr.all_nil
theorem tn168_claim_checked : tn168.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row182_claim_checked Tr.all_nil Tr.all_nil
theorem tn169_claim_checked : tn169.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row118_claim_checked tn168_claim_checked Tr.all_nil
theorem tn170_claim_checked : tn170.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row54_claim_checked tn167_claim_checked tn169_claim_checked
theorem tn171_claim_checked : tn171.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row22_claim_checked tn165_claim_checked tn170_claim_checked
theorem tn172_claim_checked : tn172.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row142_claim_checked Tr.all_nil Tr.all_nil
theorem tn173_claim_checked : tn173.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row78_claim_checked tn172_claim_checked Tr.all_nil
theorem tn174_claim_checked : tn174.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row174_claim_checked Tr.all_nil Tr.all_nil
theorem tn175_claim_checked : tn175.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row110_claim_checked tn174_claim_checked Tr.all_nil
theorem tn176_claim_checked : tn176.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row46_claim_checked tn173_claim_checked tn175_claim_checked
theorem tn177_claim_checked : tn177.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row158_claim_checked Tr.all_nil Tr.all_nil
theorem tn178_claim_checked : tn178.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row94_claim_checked tn177_claim_checked Tr.all_nil
theorem tn179_claim_checked : tn179.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row126_claim_checked Tr.all_nil Tr.all_nil
theorem tn180_claim_checked : tn180.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row62_claim_checked tn178_claim_checked tn179_claim_checked
theorem tn181_claim_checked : tn181.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row30_claim_checked tn176_claim_checked tn180_claim_checked
theorem tn182_claim_checked : tn182.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row14_claim_checked tn171_claim_checked tn181_claim_checked
theorem tn183_claim_checked : tn183.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row6_claim_checked tn160_claim_checked tn182_claim_checked
theorem tn184_claim_checked : tn184.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row2_claim_checked tn138_claim_checked tn183_claim_checked
theorem tn185_claim_checked : tn185.all (rowCl (store.vars base) table fuel base) = true := Tr.all_node row0_claim_checked tn92_claim_checked tn184_claim_checked

theorem table_socks_normal : table.all (rowU base) = true := tn185_sock_normal

/-- Every row with a claim passes the walk (a row without one is not walked). -/
theorem table_claims_checked : table.all (rowCl (store.vars base) table fuel base) = true := tn185_claim_checked


end Gen.RunShape
end Link
end Formalization
