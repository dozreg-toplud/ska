import proofs.generated.Link.SoftDone.Table0

/-
The table `table` of all rows of `Table0.lean`, `Table1.lean`, .., as a tree in which every node is a definition (`tnN`).
Arms: s6/comp/$/soft-done/^0/$ s6/comp/$/soft-done (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.SoftDone

open Nock

/-- The fuel of the total evaluation. -/
abbrev fuel : Nat := 4000

noncomputable section

noncomputable def tn0 : Tr Row := Tr.node (some row63) Tr.nil Tr.nil
noncomputable def tn1 : Tr Row := Tr.node (some row31) tn0 Tr.nil
noncomputable def tn2 : Tr Row := Tr.node (some row79) Tr.nil Tr.nil
noncomputable def tn3 : Tr Row := Tr.node (some row47) tn2 Tr.nil
noncomputable def tn4 : Tr Row := Tr.node (some row15) tn1 tn3
noncomputable def tn5 : Tr Row := Tr.node (some row71) Tr.nil Tr.nil
noncomputable def tn6 : Tr Row := Tr.node (some row39) tn5 Tr.nil
noncomputable def tn7 : Tr Row := Tr.node (some row55) Tr.nil Tr.nil
noncomputable def tn8 : Tr Row := Tr.node (some row23) tn6 tn7
noncomputable def tn9 : Tr Row := Tr.node (some row7) tn4 tn8
noncomputable def tn10 : Tr Row := Tr.node (some row67) Tr.nil Tr.nil
noncomputable def tn11 : Tr Row := Tr.node (some row35) tn10 Tr.nil
noncomputable def tn12 : Tr Row := Tr.node (some row51) Tr.nil Tr.nil
noncomputable def tn13 : Tr Row := Tr.node (some row19) tn11 tn12
noncomputable def tn14 : Tr Row := Tr.node (some row75) Tr.nil Tr.nil
noncomputable def tn15 : Tr Row := Tr.node (some row43) tn14 Tr.nil
noncomputable def tn16 : Tr Row := Tr.node (some row59) Tr.nil Tr.nil
noncomputable def tn17 : Tr Row := Tr.node (some row27) tn15 tn16
noncomputable def tn18 : Tr Row := Tr.node (some row11) tn13 tn17
noncomputable def tn19 : Tr Row := Tr.node (some row3) tn9 tn18
noncomputable def tn20 : Tr Row := Tr.node (some row65) Tr.nil Tr.nil
noncomputable def tn21 : Tr Row := Tr.node (some row33) tn20 Tr.nil
noncomputable def tn22 : Tr Row := Tr.node (some row81) Tr.nil Tr.nil
noncomputable def tn23 : Tr Row := Tr.node (some row49) tn22 Tr.nil
noncomputable def tn24 : Tr Row := Tr.node (some row17) tn21 tn23
noncomputable def tn25 : Tr Row := Tr.node (some row73) Tr.nil Tr.nil
noncomputable def tn26 : Tr Row := Tr.node (some row41) tn25 Tr.nil
noncomputable def tn27 : Tr Row := Tr.node (some row57) Tr.nil Tr.nil
noncomputable def tn28 : Tr Row := Tr.node (some row25) tn26 tn27
noncomputable def tn29 : Tr Row := Tr.node (some row9) tn24 tn28
noncomputable def tn30 : Tr Row := Tr.node (some row69) Tr.nil Tr.nil
noncomputable def tn31 : Tr Row := Tr.node (some row37) tn30 Tr.nil
noncomputable def tn32 : Tr Row := Tr.node (some row53) Tr.nil Tr.nil
noncomputable def tn33 : Tr Row := Tr.node (some row21) tn31 tn32
noncomputable def tn34 : Tr Row := Tr.node (some row77) Tr.nil Tr.nil
noncomputable def tn35 : Tr Row := Tr.node (some row45) tn34 Tr.nil
noncomputable def tn36 : Tr Row := Tr.node (some row61) Tr.nil Tr.nil
noncomputable def tn37 : Tr Row := Tr.node (some row29) tn35 tn36
noncomputable def tn38 : Tr Row := Tr.node (some row13) tn33 tn37
noncomputable def tn39 : Tr Row := Tr.node (some row5) tn29 tn38
noncomputable def tn40 : Tr Row := Tr.node (some row1) tn19 tn39
noncomputable def tn41 : Tr Row := Tr.node (some row64) Tr.nil Tr.nil
noncomputable def tn42 : Tr Row := Tr.node (some row32) tn41 Tr.nil
noncomputable def tn43 : Tr Row := Tr.node (some row80) Tr.nil Tr.nil
noncomputable def tn44 : Tr Row := Tr.node (some row48) tn43 Tr.nil
noncomputable def tn45 : Tr Row := Tr.node (some row16) tn42 tn44
noncomputable def tn46 : Tr Row := Tr.node (some row72) Tr.nil Tr.nil
noncomputable def tn47 : Tr Row := Tr.node (some row40) tn46 Tr.nil
noncomputable def tn48 : Tr Row := Tr.node (some row56) Tr.nil Tr.nil
noncomputable def tn49 : Tr Row := Tr.node (some row24) tn47 tn48
noncomputable def tn50 : Tr Row := Tr.node (some row8) tn45 tn49
noncomputable def tn51 : Tr Row := Tr.node (some row68) Tr.nil Tr.nil
noncomputable def tn52 : Tr Row := Tr.node (some row36) tn51 Tr.nil
noncomputable def tn53 : Tr Row := Tr.node (some row52) Tr.nil Tr.nil
noncomputable def tn54 : Tr Row := Tr.node (some row20) tn52 tn53
noncomputable def tn55 : Tr Row := Tr.node (some row76) Tr.nil Tr.nil
noncomputable def tn56 : Tr Row := Tr.node (some row44) tn55 Tr.nil
noncomputable def tn57 : Tr Row := Tr.node (some row60) Tr.nil Tr.nil
noncomputable def tn58 : Tr Row := Tr.node (some row28) tn56 tn57
noncomputable def tn59 : Tr Row := Tr.node (some row12) tn54 tn58
noncomputable def tn60 : Tr Row := Tr.node (some row4) tn50 tn59
noncomputable def tn61 : Tr Row := Tr.node (some row66) Tr.nil Tr.nil
noncomputable def tn62 : Tr Row := Tr.node (some row34) tn61 Tr.nil
noncomputable def tn63 : Tr Row := Tr.node (some row50) Tr.nil Tr.nil
noncomputable def tn64 : Tr Row := Tr.node (some row18) tn62 tn63
noncomputable def tn65 : Tr Row := Tr.node (some row74) Tr.nil Tr.nil
noncomputable def tn66 : Tr Row := Tr.node (some row42) tn65 Tr.nil
noncomputable def tn67 : Tr Row := Tr.node (some row58) Tr.nil Tr.nil
noncomputable def tn68 : Tr Row := Tr.node (some row26) tn66 tn67
noncomputable def tn69 : Tr Row := Tr.node (some row10) tn64 tn68
noncomputable def tn70 : Tr Row := Tr.node (some row70) Tr.nil Tr.nil
noncomputable def tn71 : Tr Row := Tr.node (some row38) tn70 Tr.nil
noncomputable def tn72 : Tr Row := Tr.node (some row54) Tr.nil Tr.nil
noncomputable def tn73 : Tr Row := Tr.node (some row22) tn71 tn72
noncomputable def tn74 : Tr Row := Tr.node (some row78) Tr.nil Tr.nil
noncomputable def tn75 : Tr Row := Tr.node (some row46) tn74 Tr.nil
noncomputable def tn76 : Tr Row := Tr.node (some row62) Tr.nil Tr.nil
noncomputable def tn77 : Tr Row := Tr.node (some row30) tn75 tn76
noncomputable def tn78 : Tr Row := Tr.node (some row14) tn73 tn77
noncomputable def tn79 : Tr Row := Tr.node (some row6) tn69 tn78
noncomputable def tn80 : Tr Row := Tr.node (some row2) tn60 tn79
noncomputable def tn81 : Tr Row := Tr.node (some row0) tn40 tn80

noncomputable def table : Tr Row := tn81

end

end Gen.SoftDone
end Link
end Formalization
