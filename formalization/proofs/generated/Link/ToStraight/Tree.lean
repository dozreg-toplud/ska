import proofs.generated.Link.ToStraight.Table0
import proofs.generated.Link.ToStraight.Table1
import proofs.generated.Link.ToStraight.Table2
import proofs.generated.Link.ToStraight.Table3

/-
The table `table` of all rows of `Table0.lean`, `Table1.lean`, .., as a tree in which every node is a definition (`tnN`).
Arms: s6/comp/$/to-straight/$/^3/rer/$ s6/comp/$/to-straight/$/^3/chase/$/^0/$ s6/comp/$/to-straight/$/^3/chase/$ s6/comp/$/to-straight/$/^3/rewrite-par/$/^0/$ s6/comp/$/to-straight/$/^3/rewrite-par/$+ s6/comp/$/to-straight/$/^3/rewrite-args/$/^gate/$ s6/comp/$/to-straight/$/^3/rewrite-args/$+ s6/comp/$/to-straight/$/^3/rewrite-op/$ s7/pole/$+ s6/comp/$/to-straight/$/^3/rewrite-body/$/^0/$ s6/comp/$/to-straight/$/^3/rewrite-body/$+ s6/comp/$/to-straight/$/^3/rewrite-hop/$ s6/comp/$/to-straight/$/^3/rewrite-jump/$ s6/comp/$/to-straight/$/^3/rewrite-fin/$ s6/comp/$/to-straight/$/^0/$ s6/comp/$/to-straight/$/^1/$ s6/comp/$/to-straight/$/^2/$ s7/map-regs/$/$/^1/$+ s7/map-regs/$/$+ s6/comp/$/to-straight/$/^3/chase-fin/$/^0/$ s6/comp/$/to-straight/$/^3/chase-fin/$+ s6/comp/$/to-straight/$/^3/rewrite-input/$/^0/$ s6/comp/$/to-straight/$/^3/rewrite-input/$+ s6/comp/$/to-straight/$/^3/$/^0/$+ s6/comp/$/to-straight/$/^3/$/^gate/$+ s6/count-args/$ s6/comp/$/flatten-need/$ s7/termin/$+ s7/blob/$+ s15/map/$/^0/$+ s6/comp/$/to-straight/$/^3/$+ s6/comp/$/to-straight/$+ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.ToStraight

open Nock

/-- The fuel of the total evaluation. -/
abbrev fuel : Nat := 4000

noncomputable section

noncomputable def tn0 : Tr Row := Tr.node (some row63) Tr.nil Tr.nil
noncomputable def tn1 : Tr Row := Tr.node (some row31) tn0 Tr.nil
noncomputable def tn2 : Tr Row := Tr.node (some row47) Tr.nil Tr.nil
noncomputable def tn3 : Tr Row := Tr.node (some row15) tn1 tn2
noncomputable def tn4 : Tr Row := Tr.node (some row39) Tr.nil Tr.nil
noncomputable def tn5 : Tr Row := Tr.node (some row55) Tr.nil Tr.nil
noncomputable def tn6 : Tr Row := Tr.node (some row23) tn4 tn5
noncomputable def tn7 : Tr Row := Tr.node (some row7) tn3 tn6
noncomputable def tn8 : Tr Row := Tr.node (some row67) Tr.nil Tr.nil
noncomputable def tn9 : Tr Row := Tr.node (some row35) tn8 Tr.nil
noncomputable def tn10 : Tr Row := Tr.node (some row51) Tr.nil Tr.nil
noncomputable def tn11 : Tr Row := Tr.node (some row19) tn9 tn10
noncomputable def tn12 : Tr Row := Tr.node (some row43) Tr.nil Tr.nil
noncomputable def tn13 : Tr Row := Tr.node (some row59) Tr.nil Tr.nil
noncomputable def tn14 : Tr Row := Tr.node (some row27) tn12 tn13
noncomputable def tn15 : Tr Row := Tr.node (some row11) tn11 tn14
noncomputable def tn16 : Tr Row := Tr.node (some row3) tn7 tn15
noncomputable def tn17 : Tr Row := Tr.node (some row65) Tr.nil Tr.nil
noncomputable def tn18 : Tr Row := Tr.node (some row33) tn17 Tr.nil
noncomputable def tn19 : Tr Row := Tr.node (some row49) Tr.nil Tr.nil
noncomputable def tn20 : Tr Row := Tr.node (some row17) tn18 tn19
noncomputable def tn21 : Tr Row := Tr.node (some row41) Tr.nil Tr.nil
noncomputable def tn22 : Tr Row := Tr.node (some row57) Tr.nil Tr.nil
noncomputable def tn23 : Tr Row := Tr.node (some row25) tn21 tn22
noncomputable def tn24 : Tr Row := Tr.node (some row9) tn20 tn23
noncomputable def tn25 : Tr Row := Tr.node (some row69) Tr.nil Tr.nil
noncomputable def tn26 : Tr Row := Tr.node (some row37) tn25 Tr.nil
noncomputable def tn27 : Tr Row := Tr.node (some row53) Tr.nil Tr.nil
noncomputable def tn28 : Tr Row := Tr.node (some row21) tn26 tn27
noncomputable def tn29 : Tr Row := Tr.node (some row45) Tr.nil Tr.nil
noncomputable def tn30 : Tr Row := Tr.node (some row61) Tr.nil Tr.nil
noncomputable def tn31 : Tr Row := Tr.node (some row29) tn29 tn30
noncomputable def tn32 : Tr Row := Tr.node (some row13) tn28 tn31
noncomputable def tn33 : Tr Row := Tr.node (some row5) tn24 tn32
noncomputable def tn34 : Tr Row := Tr.node (some row1) tn16 tn33
noncomputable def tn35 : Tr Row := Tr.node (some row64) Tr.nil Tr.nil
noncomputable def tn36 : Tr Row := Tr.node (some row32) tn35 Tr.nil
noncomputable def tn37 : Tr Row := Tr.node (some row48) Tr.nil Tr.nil
noncomputable def tn38 : Tr Row := Tr.node (some row16) tn36 tn37
noncomputable def tn39 : Tr Row := Tr.node (some row40) Tr.nil Tr.nil
noncomputable def tn40 : Tr Row := Tr.node (some row56) Tr.nil Tr.nil
noncomputable def tn41 : Tr Row := Tr.node (some row24) tn39 tn40
noncomputable def tn42 : Tr Row := Tr.node (some row8) tn38 tn41
noncomputable def tn43 : Tr Row := Tr.node (some row68) Tr.nil Tr.nil
noncomputable def tn44 : Tr Row := Tr.node (some row36) tn43 Tr.nil
noncomputable def tn45 : Tr Row := Tr.node (some row52) Tr.nil Tr.nil
noncomputable def tn46 : Tr Row := Tr.node (some row20) tn44 tn45
noncomputable def tn47 : Tr Row := Tr.node (some row44) Tr.nil Tr.nil
noncomputable def tn48 : Tr Row := Tr.node (some row60) Tr.nil Tr.nil
noncomputable def tn49 : Tr Row := Tr.node (some row28) tn47 tn48
noncomputable def tn50 : Tr Row := Tr.node (some row12) tn46 tn49
noncomputable def tn51 : Tr Row := Tr.node (some row4) tn42 tn50
noncomputable def tn52 : Tr Row := Tr.node (some row66) Tr.nil Tr.nil
noncomputable def tn53 : Tr Row := Tr.node (some row34) tn52 Tr.nil
noncomputable def tn54 : Tr Row := Tr.node (some row50) Tr.nil Tr.nil
noncomputable def tn55 : Tr Row := Tr.node (some row18) tn53 tn54
noncomputable def tn56 : Tr Row := Tr.node (some row42) Tr.nil Tr.nil
noncomputable def tn57 : Tr Row := Tr.node (some row58) Tr.nil Tr.nil
noncomputable def tn58 : Tr Row := Tr.node (some row26) tn56 tn57
noncomputable def tn59 : Tr Row := Tr.node (some row10) tn55 tn58
noncomputable def tn60 : Tr Row := Tr.node (some row38) Tr.nil Tr.nil
noncomputable def tn61 : Tr Row := Tr.node (some row54) Tr.nil Tr.nil
noncomputable def tn62 : Tr Row := Tr.node (some row22) tn60 tn61
noncomputable def tn63 : Tr Row := Tr.node (some row46) Tr.nil Tr.nil
noncomputable def tn64 : Tr Row := Tr.node (some row62) Tr.nil Tr.nil
noncomputable def tn65 : Tr Row := Tr.node (some row30) tn63 tn64
noncomputable def tn66 : Tr Row := Tr.node (some row14) tn62 tn65
noncomputable def tn67 : Tr Row := Tr.node (some row6) tn59 tn66
noncomputable def tn68 : Tr Row := Tr.node (some row2) tn51 tn67
noncomputable def tn69 : Tr Row := Tr.node (some row0) tn34 tn68

noncomputable def table : Tr Row := tn69

end

end Gen.ToStraight
end Link
end Formalization
