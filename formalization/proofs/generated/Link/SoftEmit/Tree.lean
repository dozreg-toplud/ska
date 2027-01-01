import proofs.generated.Link.SoftEmit.Table0

/-
The table `table` of all rows of `Table0.lean`, `Table1.lean`, .., as a tree in which every node is a definition (`tnN`).
Arms: s6/sure-at/$ s6/comp/$/soft-cut/$/^0/$ s6/comp/$/soft-cut/$ s6/gep/$ s6/need-to-ordered/$+ s6/comp/$/need-has-none/$ s6/comp/$/flatten-need/$ s6/comp/$/emir/$ s6/comp/$/emit/$ s6/comp/$/need-ord-alloc-regs/$ s6/comp/$/mono-try-call/$/^0/$ s6/comp/$/mono-try-call/$ s6/comp/$/soft-try/$ s6/comp/$/soft-cons/$/^0/$ s6/comp/$/soft-cons/$ s6/comp/$/soft-walk-emit/$ s6/comp/$/soft-walks/$/^0/$ s6/comp/$/soft-walks/$ s6/comp/$/soft-axes/$/^0/$ s6/comp/$/soft-axes/$ s6/comp/$/soft-fits/$/^0/$/^0/$ s6/comp/$/soft-fits/$/^0/$ s6/comp/$/soft-fits/$ s7/jmp-regs/$+ s7/get-regs/$ s6/comp/$/soft-free/$/^0/$/^0/$ s6/comp/$/soft-free/$/^0/$ s6/comp/$/soft-free/$ s6/rets-size/$ s6/comp/$/rets-regs/$/^0/$ s6/comp/$/rets-regs/$ s6/comp/$/rtls/$/^0/$ s6/comp/$/rtls/$ s6/comp/$/conv/$ s6/comp/$/soft-back/$ s6/comp/$/soft-emit/$/^0/$ s6/comp/$/soft-emit/$/^4/$/^0/$ s6/comp/$/soft-emit/$/^4/$/^1/$ s6/comp/$/soft-emit/$/^4/$ s6/comp/$/soft-emit/$/^6/$ s6/comp/$/soft-emit/$/^7/$ s6/comp/$/soft-emit/$/^8/$ s6/comp/$/soft-emit/$ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.SoftEmit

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
noncomputable def tn22 : Tr Row := Tr.node (some row49) Tr.nil Tr.nil
noncomputable def tn23 : Tr Row := Tr.node (some row17) tn21 tn22
noncomputable def tn24 : Tr Row := Tr.node (some row73) Tr.nil Tr.nil
noncomputable def tn25 : Tr Row := Tr.node (some row41) tn24 Tr.nil
noncomputable def tn26 : Tr Row := Tr.node (some row57) Tr.nil Tr.nil
noncomputable def tn27 : Tr Row := Tr.node (some row25) tn25 tn26
noncomputable def tn28 : Tr Row := Tr.node (some row9) tn23 tn27
noncomputable def tn29 : Tr Row := Tr.node (some row69) Tr.nil Tr.nil
noncomputable def tn30 : Tr Row := Tr.node (some row37) tn29 Tr.nil
noncomputable def tn31 : Tr Row := Tr.node (some row53) Tr.nil Tr.nil
noncomputable def tn32 : Tr Row := Tr.node (some row21) tn30 tn31
noncomputable def tn33 : Tr Row := Tr.node (some row77) Tr.nil Tr.nil
noncomputable def tn34 : Tr Row := Tr.node (some row45) tn33 Tr.nil
noncomputable def tn35 : Tr Row := Tr.node (some row61) Tr.nil Tr.nil
noncomputable def tn36 : Tr Row := Tr.node (some row29) tn34 tn35
noncomputable def tn37 : Tr Row := Tr.node (some row13) tn32 tn36
noncomputable def tn38 : Tr Row := Tr.node (some row5) tn28 tn37
noncomputable def tn39 : Tr Row := Tr.node (some row1) tn19 tn38
noncomputable def tn40 : Tr Row := Tr.node (some row64) Tr.nil Tr.nil
noncomputable def tn41 : Tr Row := Tr.node (some row32) tn40 Tr.nil
noncomputable def tn42 : Tr Row := Tr.node (some row80) Tr.nil Tr.nil
noncomputable def tn43 : Tr Row := Tr.node (some row48) tn42 Tr.nil
noncomputable def tn44 : Tr Row := Tr.node (some row16) tn41 tn43
noncomputable def tn45 : Tr Row := Tr.node (some row72) Tr.nil Tr.nil
noncomputable def tn46 : Tr Row := Tr.node (some row40) tn45 Tr.nil
noncomputable def tn47 : Tr Row := Tr.node (some row56) Tr.nil Tr.nil
noncomputable def tn48 : Tr Row := Tr.node (some row24) tn46 tn47
noncomputable def tn49 : Tr Row := Tr.node (some row8) tn44 tn48
noncomputable def tn50 : Tr Row := Tr.node (some row68) Tr.nil Tr.nil
noncomputable def tn51 : Tr Row := Tr.node (some row36) tn50 Tr.nil
noncomputable def tn52 : Tr Row := Tr.node (some row52) Tr.nil Tr.nil
noncomputable def tn53 : Tr Row := Tr.node (some row20) tn51 tn52
noncomputable def tn54 : Tr Row := Tr.node (some row76) Tr.nil Tr.nil
noncomputable def tn55 : Tr Row := Tr.node (some row44) tn54 Tr.nil
noncomputable def tn56 : Tr Row := Tr.node (some row60) Tr.nil Tr.nil
noncomputable def tn57 : Tr Row := Tr.node (some row28) tn55 tn56
noncomputable def tn58 : Tr Row := Tr.node (some row12) tn53 tn57
noncomputable def tn59 : Tr Row := Tr.node (some row4) tn49 tn58
noncomputable def tn60 : Tr Row := Tr.node (some row66) Tr.nil Tr.nil
noncomputable def tn61 : Tr Row := Tr.node (some row34) tn60 Tr.nil
noncomputable def tn62 : Tr Row := Tr.node (some row50) Tr.nil Tr.nil
noncomputable def tn63 : Tr Row := Tr.node (some row18) tn61 tn62
noncomputable def tn64 : Tr Row := Tr.node (some row74) Tr.nil Tr.nil
noncomputable def tn65 : Tr Row := Tr.node (some row42) tn64 Tr.nil
noncomputable def tn66 : Tr Row := Tr.node (some row58) Tr.nil Tr.nil
noncomputable def tn67 : Tr Row := Tr.node (some row26) tn65 tn66
noncomputable def tn68 : Tr Row := Tr.node (some row10) tn63 tn67
noncomputable def tn69 : Tr Row := Tr.node (some row70) Tr.nil Tr.nil
noncomputable def tn70 : Tr Row := Tr.node (some row38) tn69 Tr.nil
noncomputable def tn71 : Tr Row := Tr.node (some row54) Tr.nil Tr.nil
noncomputable def tn72 : Tr Row := Tr.node (some row22) tn70 tn71
noncomputable def tn73 : Tr Row := Tr.node (some row78) Tr.nil Tr.nil
noncomputable def tn74 : Tr Row := Tr.node (some row46) tn73 Tr.nil
noncomputable def tn75 : Tr Row := Tr.node (some row62) Tr.nil Tr.nil
noncomputable def tn76 : Tr Row := Tr.node (some row30) tn74 tn75
noncomputable def tn77 : Tr Row := Tr.node (some row14) tn72 tn76
noncomputable def tn78 : Tr Row := Tr.node (some row6) tn68 tn77
noncomputable def tn79 : Tr Row := Tr.node (some row2) tn59 tn78
noncomputable def tn80 : Tr Row := Tr.node (some row0) tn39 tn79

noncomputable def table : Tr Row := tn80

end

end Gen.SoftEmit
end Link
end Formalization
