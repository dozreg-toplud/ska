import proofs.generated.Link.WalkKern.Table0
import proofs.generated.Link.WalkKern.Table1

/-
The table `table` of all rows of `Table0.lean`, `Table1.lean`, .., as a tree in which every node is a definition (`tnN`).
Arms: s6/gep/$ s6/comp/$/soft-look/$ s6/comp/$/soft-rel/$ s6/comp/$/soft-ask/$ s6/comp/$/soft-end/$ s7/need/$ s7/lazy-way/$+ s15/set/$/^0/$+ s7/sure/$ s7/lazy-ent/$+ s7/need-lazy/$+ s6/comp/$/add-ops/$ s6/comp/$/must/$ s6/comp/$/flatten-need/$ s6/comp/$/lax-whole/$ s6/comp/$/must-at/$ s6/comp/$/split-need/$ s6/comp/$/sure-require-look/$/^0/$/^0/$ s6/comp/$/sure-require-look/$/^0/$ s6/looks/$ s6/comp/$/sure-require-look/$+ s6/comp/$/proxy/$+ s6/comp/$/kern-need/$/^0/$ s6/comp/$/kern-need/$ s6/comp/$/walk-lazy s6/comp/$/walk-lazy/$ s6/comp/$/kern/$/^0/$ s6/comp/$/kern/$ s6/comp/$/emir/$ s6/comp/$/emit/$ s6/comp/$/kerf/$ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.WalkKern

open Nock

/-- The fuel of the total evaluation. -/
abbrev fuel : Nat := 4000

noncomputable section

noncomputable def tn0 : Tr Row := Tr.node (some row127) Tr.nil Tr.nil
noncomputable def tn1 : Tr Row := Tr.node (some row63) tn0 Tr.nil
noncomputable def tn2 : Tr Row := Tr.node (some row95) Tr.nil Tr.nil
noncomputable def tn3 : Tr Row := Tr.node (some row31) tn1 tn2
noncomputable def tn4 : Tr Row := Tr.node (some row79) Tr.nil Tr.nil
noncomputable def tn5 : Tr Row := Tr.node (some row111) Tr.nil Tr.nil
noncomputable def tn6 : Tr Row := Tr.node (some row47) tn4 tn5
noncomputable def tn7 : Tr Row := Tr.node (some row15) tn3 tn6
noncomputable def tn8 : Tr Row := Tr.node (some row135) Tr.nil Tr.nil
noncomputable def tn9 : Tr Row := Tr.node (some row71) tn8 Tr.nil
noncomputable def tn10 : Tr Row := Tr.node (some row103) Tr.nil Tr.nil
noncomputable def tn11 : Tr Row := Tr.node (some row39) tn9 tn10
noncomputable def tn12 : Tr Row := Tr.node (some row87) Tr.nil Tr.nil
noncomputable def tn13 : Tr Row := Tr.node (some row119) Tr.nil Tr.nil
noncomputable def tn14 : Tr Row := Tr.node (some row55) tn12 tn13
noncomputable def tn15 : Tr Row := Tr.node (some row23) tn11 tn14
noncomputable def tn16 : Tr Row := Tr.node (some row7) tn7 tn15
noncomputable def tn17 : Tr Row := Tr.node (some row131) Tr.nil Tr.nil
noncomputable def tn18 : Tr Row := Tr.node (some row67) tn17 Tr.nil
noncomputable def tn19 : Tr Row := Tr.node (some row99) Tr.nil Tr.nil
noncomputable def tn20 : Tr Row := Tr.node (some row35) tn18 tn19
noncomputable def tn21 : Tr Row := Tr.node (some row83) Tr.nil Tr.nil
noncomputable def tn22 : Tr Row := Tr.node (some row115) Tr.nil Tr.nil
noncomputable def tn23 : Tr Row := Tr.node (some row51) tn21 tn22
noncomputable def tn24 : Tr Row := Tr.node (some row19) tn20 tn23
noncomputable def tn25 : Tr Row := Tr.node (some row75) Tr.nil Tr.nil
noncomputable def tn26 : Tr Row := Tr.node (some row107) Tr.nil Tr.nil
noncomputable def tn27 : Tr Row := Tr.node (some row43) tn25 tn26
noncomputable def tn28 : Tr Row := Tr.node (some row91) Tr.nil Tr.nil
noncomputable def tn29 : Tr Row := Tr.node (some row123) Tr.nil Tr.nil
noncomputable def tn30 : Tr Row := Tr.node (some row59) tn28 tn29
noncomputable def tn31 : Tr Row := Tr.node (some row27) tn27 tn30
noncomputable def tn32 : Tr Row := Tr.node (some row11) tn24 tn31
noncomputable def tn33 : Tr Row := Tr.node (some row3) tn16 tn32
noncomputable def tn34 : Tr Row := Tr.node (some row129) Tr.nil Tr.nil
noncomputable def tn35 : Tr Row := Tr.node (some row65) tn34 Tr.nil
noncomputable def tn36 : Tr Row := Tr.node (some row97) Tr.nil Tr.nil
noncomputable def tn37 : Tr Row := Tr.node (some row33) tn35 tn36
noncomputable def tn38 : Tr Row := Tr.node (some row81) Tr.nil Tr.nil
noncomputable def tn39 : Tr Row := Tr.node (some row113) Tr.nil Tr.nil
noncomputable def tn40 : Tr Row := Tr.node (some row49) tn38 tn39
noncomputable def tn41 : Tr Row := Tr.node (some row17) tn37 tn40
noncomputable def tn42 : Tr Row := Tr.node (some row137) Tr.nil Tr.nil
noncomputable def tn43 : Tr Row := Tr.node (some row73) tn42 Tr.nil
noncomputable def tn44 : Tr Row := Tr.node (some row105) Tr.nil Tr.nil
noncomputable def tn45 : Tr Row := Tr.node (some row41) tn43 tn44
noncomputable def tn46 : Tr Row := Tr.node (some row89) Tr.nil Tr.nil
noncomputable def tn47 : Tr Row := Tr.node (some row121) Tr.nil Tr.nil
noncomputable def tn48 : Tr Row := Tr.node (some row57) tn46 tn47
noncomputable def tn49 : Tr Row := Tr.node (some row25) tn45 tn48
noncomputable def tn50 : Tr Row := Tr.node (some row9) tn41 tn49
noncomputable def tn51 : Tr Row := Tr.node (some row133) Tr.nil Tr.nil
noncomputable def tn52 : Tr Row := Tr.node (some row69) tn51 Tr.nil
noncomputable def tn53 : Tr Row := Tr.node (some row101) Tr.nil Tr.nil
noncomputable def tn54 : Tr Row := Tr.node (some row37) tn52 tn53
noncomputable def tn55 : Tr Row := Tr.node (some row85) Tr.nil Tr.nil
noncomputable def tn56 : Tr Row := Tr.node (some row117) Tr.nil Tr.nil
noncomputable def tn57 : Tr Row := Tr.node (some row53) tn55 tn56
noncomputable def tn58 : Tr Row := Tr.node (some row21) tn54 tn57
noncomputable def tn59 : Tr Row := Tr.node (some row77) Tr.nil Tr.nil
noncomputable def tn60 : Tr Row := Tr.node (some row109) Tr.nil Tr.nil
noncomputable def tn61 : Tr Row := Tr.node (some row45) tn59 tn60
noncomputable def tn62 : Tr Row := Tr.node (some row93) Tr.nil Tr.nil
noncomputable def tn63 : Tr Row := Tr.node (some row125) Tr.nil Tr.nil
noncomputable def tn64 : Tr Row := Tr.node (some row61) tn62 tn63
noncomputable def tn65 : Tr Row := Tr.node (some row29) tn61 tn64
noncomputable def tn66 : Tr Row := Tr.node (some row13) tn58 tn65
noncomputable def tn67 : Tr Row := Tr.node (some row5) tn50 tn66
noncomputable def tn68 : Tr Row := Tr.node (some row1) tn33 tn67
noncomputable def tn69 : Tr Row := Tr.node (some row128) Tr.nil Tr.nil
noncomputable def tn70 : Tr Row := Tr.node (some row64) tn69 Tr.nil
noncomputable def tn71 : Tr Row := Tr.node (some row96) Tr.nil Tr.nil
noncomputable def tn72 : Tr Row := Tr.node (some row32) tn70 tn71
noncomputable def tn73 : Tr Row := Tr.node (some row80) Tr.nil Tr.nil
noncomputable def tn74 : Tr Row := Tr.node (some row112) Tr.nil Tr.nil
noncomputable def tn75 : Tr Row := Tr.node (some row48) tn73 tn74
noncomputable def tn76 : Tr Row := Tr.node (some row16) tn72 tn75
noncomputable def tn77 : Tr Row := Tr.node (some row136) Tr.nil Tr.nil
noncomputable def tn78 : Tr Row := Tr.node (some row72) tn77 Tr.nil
noncomputable def tn79 : Tr Row := Tr.node (some row104) Tr.nil Tr.nil
noncomputable def tn80 : Tr Row := Tr.node (some row40) tn78 tn79
noncomputable def tn81 : Tr Row := Tr.node (some row88) Tr.nil Tr.nil
noncomputable def tn82 : Tr Row := Tr.node (some row120) Tr.nil Tr.nil
noncomputable def tn83 : Tr Row := Tr.node (some row56) tn81 tn82
noncomputable def tn84 : Tr Row := Tr.node (some row24) tn80 tn83
noncomputable def tn85 : Tr Row := Tr.node (some row8) tn76 tn84
noncomputable def tn86 : Tr Row := Tr.node (some row132) Tr.nil Tr.nil
noncomputable def tn87 : Tr Row := Tr.node (some row68) tn86 Tr.nil
noncomputable def tn88 : Tr Row := Tr.node (some row100) Tr.nil Tr.nil
noncomputable def tn89 : Tr Row := Tr.node (some row36) tn87 tn88
noncomputable def tn90 : Tr Row := Tr.node (some row84) Tr.nil Tr.nil
noncomputable def tn91 : Tr Row := Tr.node (some row116) Tr.nil Tr.nil
noncomputable def tn92 : Tr Row := Tr.node (some row52) tn90 tn91
noncomputable def tn93 : Tr Row := Tr.node (some row20) tn89 tn92
noncomputable def tn94 : Tr Row := Tr.node (some row76) Tr.nil Tr.nil
noncomputable def tn95 : Tr Row := Tr.node (some row108) Tr.nil Tr.nil
noncomputable def tn96 : Tr Row := Tr.node (some row44) tn94 tn95
noncomputable def tn97 : Tr Row := Tr.node (some row92) Tr.nil Tr.nil
noncomputable def tn98 : Tr Row := Tr.node (some row124) Tr.nil Tr.nil
noncomputable def tn99 : Tr Row := Tr.node (some row60) tn97 tn98
noncomputable def tn100 : Tr Row := Tr.node (some row28) tn96 tn99
noncomputable def tn101 : Tr Row := Tr.node (some row12) tn93 tn100
noncomputable def tn102 : Tr Row := Tr.node (some row4) tn85 tn101
noncomputable def tn103 : Tr Row := Tr.node (some row130) Tr.nil Tr.nil
noncomputable def tn104 : Tr Row := Tr.node (some row66) tn103 Tr.nil
noncomputable def tn105 : Tr Row := Tr.node (some row98) Tr.nil Tr.nil
noncomputable def tn106 : Tr Row := Tr.node (some row34) tn104 tn105
noncomputable def tn107 : Tr Row := Tr.node (some row82) Tr.nil Tr.nil
noncomputable def tn108 : Tr Row := Tr.node (some row114) Tr.nil Tr.nil
noncomputable def tn109 : Tr Row := Tr.node (some row50) tn107 tn108
noncomputable def tn110 : Tr Row := Tr.node (some row18) tn106 tn109
noncomputable def tn111 : Tr Row := Tr.node (some row74) Tr.nil Tr.nil
noncomputable def tn112 : Tr Row := Tr.node (some row106) Tr.nil Tr.nil
noncomputable def tn113 : Tr Row := Tr.node (some row42) tn111 tn112
noncomputable def tn114 : Tr Row := Tr.node (some row90) Tr.nil Tr.nil
noncomputable def tn115 : Tr Row := Tr.node (some row122) Tr.nil Tr.nil
noncomputable def tn116 : Tr Row := Tr.node (some row58) tn114 tn115
noncomputable def tn117 : Tr Row := Tr.node (some row26) tn113 tn116
noncomputable def tn118 : Tr Row := Tr.node (some row10) tn110 tn117
noncomputable def tn119 : Tr Row := Tr.node (some row134) Tr.nil Tr.nil
noncomputable def tn120 : Tr Row := Tr.node (some row70) tn119 Tr.nil
noncomputable def tn121 : Tr Row := Tr.node (some row102) Tr.nil Tr.nil
noncomputable def tn122 : Tr Row := Tr.node (some row38) tn120 tn121
noncomputable def tn123 : Tr Row := Tr.node (some row86) Tr.nil Tr.nil
noncomputable def tn124 : Tr Row := Tr.node (some row118) Tr.nil Tr.nil
noncomputable def tn125 : Tr Row := Tr.node (some row54) tn123 tn124
noncomputable def tn126 : Tr Row := Tr.node (some row22) tn122 tn125
noncomputable def tn127 : Tr Row := Tr.node (some row78) Tr.nil Tr.nil
noncomputable def tn128 : Tr Row := Tr.node (some row110) Tr.nil Tr.nil
noncomputable def tn129 : Tr Row := Tr.node (some row46) tn127 tn128
noncomputable def tn130 : Tr Row := Tr.node (some row94) Tr.nil Tr.nil
noncomputable def tn131 : Tr Row := Tr.node (some row126) Tr.nil Tr.nil
noncomputable def tn132 : Tr Row := Tr.node (some row62) tn130 tn131
noncomputable def tn133 : Tr Row := Tr.node (some row30) tn129 tn132
noncomputable def tn134 : Tr Row := Tr.node (some row14) tn126 tn133
noncomputable def tn135 : Tr Row := Tr.node (some row6) tn118 tn134
noncomputable def tn136 : Tr Row := Tr.node (some row2) tn102 tn135
noncomputable def tn137 : Tr Row := Tr.node (some row0) tn68 tn136

noncomputable def table : Tr Row := tn137

end

end Gen.WalkKern
end Link
end Formalization
