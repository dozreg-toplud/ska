import proofs.generated.Link.RemoveDeadCode.Checked
import proofs.Link.Checker.Attr

/-
The first fact of each arm of this table (`ARM.runs_nomm`): `+mink` on the arm's formula in the pill returns what the
Lean evaluator of nomm returns on the arm's nomm.  It follows from the row's check by the theorem of the checker.
Arms: s7/jmp-regs/$ s7/get-regs/$ s5/remove-dead-code/$/^0/$/^0/$+ s5/remove-dead-code/$/^0/$ s5/remove-dead-code/$ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.RemoveDeadCode

open Nock

open SkaModel

noncomputable def n0 : Nomm := (Nomm.cons (Nomm.n0 26) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 131071) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.weld.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1684825463) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 25030634) (C (A 0) (A 131071)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 97710) (C (A 0) (A 131071)))))))) (C (A 0) (A 2))))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 118) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno))))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 25030634) (C (A 0) (A 131071)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 97710) (C (A 0) (A 131071)))))))) (C (A 0) (A 2))))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 119) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 8).fol) (some (Prod.mk (bellAt store table 8) (Prod.mk none Sock.dunno)))))))
noncomputable def n1 : Nomm := (Nomm.cons (Nomm.n0 26) (Nomm.cons (Nomm.n0 54) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 131071) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.weld.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1684825463) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 25030634) (C (A 0) (A 131071)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 97710) (C (A 0) (A 131071)))))))) (C (A 0) (A 2))))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 238) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno))))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 25030634) (C (A 0) (A 131071)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 97710) (C (A 0) (A 131071)))))))) (C (A 0) (A 2))))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 239) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 8).fol) (some (Prod.mk (bellAt store table 8) (Prod.mk none Sock.dunno))))))))
noncomputable def n2 : Nomm := (Nomm.cons (Nomm.n0 26) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 131071) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.weld.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1684825463) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 25030634) (C (A 0) (A 131071)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 97710) (C (A 0) (A 131071)))))))) (C (A 0) (A 2))))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 118) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno))))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 25030634) (C (A 0) (A 131071)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 97710) (C (A 0) (A 131071)))))))) (C (A 0) (A 2))))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 119) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 8).fol) (some (Prod.mk (bellAt store table 8) (Prod.mk none Sock.dunno)))))))
noncomputable def n3 : Nomm := (Nomm.cons (Nomm.n0 26) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 131071) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.weld.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1684825463) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 25030634) (C (A 0) (A 131071)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 97710) (C (A 0) (A 131071)))))))) (C (A 0) (A 2))))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 118) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno))))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 25030634) (C (A 0) (A 131071)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 97710) (C (A 0) (A 131071)))))))) (C (A 0) (A 2))))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 119) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 8).fol) (some (Prod.mk (bellAt store table 8) (Prod.mk none Sock.dunno)))))))
noncomputable def n4 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7368552)) (Nomm.n0 12)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 25030634) (C (A 0) (A 131071)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 97710) (C (A 0) (A 131071)))))))) (C (A 0) (A 2))))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 29) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno)))))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7368042)) (Nomm.n0 12)) (Nomm.n0 27) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6712682)) (Nomm.n0 12)) (Nomm.n0 54) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7369578)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 7) (Nomm.n1 (A 0)))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6714218)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 14) (Nomm.n1 (A 0)))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7237476)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 3) (Nomm.n1 (A 0)))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7892836)) (Nomm.n0 12)) (Nomm.n0 26) (Nomm.n11d 1936945012 (Nomm.n5 (Nomm.n1 (A 7171938)) (Nomm.n0 12)) (Nomm.n1 (A 0)) (store.env 0)))))))))
noncomputable def n5 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 8024674)) (Nomm.n0 12)) n3 n4)
noncomputable def n6 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7238242)) (Nomm.n0 12)) n2 n5)
noncomputable def n7 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7434597)) (Nomm.n0 12)) n1 n6)
noncomputable def n8 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7433315)) (Nomm.n0 12)) n0 n7)
noncomputable def n9 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7107698)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 7) (Nomm.n1 (A 0)))) n8)
noncomputable def n10 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7172963)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 14) (Nomm.cons (Nomm.n0 30) (Nomm.n1 (A 0))))) n9)
noncomputable def n11 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6714211)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 14) (Nomm.cons (Nomm.n0 30) (Nomm.n1 (A 0))))) n10)
noncomputable def n12 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7107427)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 14) (Nomm.cons (Nomm.n0 15) (Nomm.n1 (A 0))))) n11)
noncomputable def n13 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7168355)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 30) (Nomm.n0 14))) n12)
noncomputable def n14 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6709603)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 30) (Nomm.n0 14))) n13)
noncomputable def n15 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7102819)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 15) (Nomm.n0 14))) n14)
noncomputable def n16 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7040878)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 6) (Nomm.cons (Nomm.n0 14) (Nomm.cons (Nomm.n0 15) (Nomm.n1 (A 0)))))) n15)
noncomputable def n17 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7958643)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 6) (Nomm.cons (Nomm.n0 14) (Nomm.cons (Nomm.n0 15) (Nomm.n1 (A 0)))))) n16)
noncomputable def n18 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6648936)) (Nomm.n0 12)) (Nomm.n1 (A 0)) n17)
noncomputable def n19 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7365480)) (Nomm.n0 12)) (Nomm.n1 (A 0)) n18)
noncomputable def n20 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7368040)) (Nomm.n0 12)) (Nomm.n0 54) n19)
noncomputable def n21 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7369832)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 14) (Nomm.n1 (A 0)))) n20)
noncomputable def n22 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6644840)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 14) (Nomm.n1 (A 0)))) n21)
noncomputable def n23 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7365736)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 14) (Nomm.n1 (A 0)))) n22)
noncomputable def n24 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6648680)) (Nomm.n0 12)) (Nomm.n1 (A 0)) n23)
noncomputable def n25 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7369576)) (Nomm.n0 12)) (Nomm.n1 (A 0)) n24)
noncomputable def n26 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7696741)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 6) (Nomm.cons (Nomm.n0 7) (Nomm.n1 (A 0))))) n25)
noncomputable def n27 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6451052)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 3) (Nomm.n1 (A 0)))) n26)
noncomputable def n28 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7103843)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 3) (Nomm.n1 (A 0)))) n27)
noncomputable def n29 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7102836)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 6) (Nomm.cons (Nomm.n0 7) (Nomm.n1 (A 0))))) n28)
noncomputable def n30 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6579560)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 6) (Nomm.cons (Nomm.n0 7) (Nomm.n1 (A 0))))) n29)
noncomputable def n31 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7237475)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 6) (Nomm.cons (Nomm.n0 14) (Nomm.cons (Nomm.n0 15) (Nomm.n1 (A 0)))))) n30)
noncomputable def n32 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6516329)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 6) (Nomm.cons (Nomm.n0 7) (Nomm.n1 (A 0))))) n31)
noncomputable def n33 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7761773)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 6) (Nomm.cons (Nomm.n0 7) (Nomm.n1 (A 0))))) n32)
noncomputable def x540 : Noun := link_no_info% C (C (A 9) (C (A 12515316) (C (A 0) (A 131071)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 687) (C (A 0) (A 7)))) Pill.nh69fcae1317ce)))) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 687) (C (A 0) (A 7)))) Pill.comp.hee3f3036228f)))))) (C (A 0) (A 2))))))
noncomputable def x541 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 7237476)) (C (A 0) (A 12)))) (C (C (A 7) (C (C (A 0) (A 6)) (C (C (A 0) (A 3)) (C (A 1) (A 0))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7892836)) (C (A 0) (A 12)))) (C (C (A 0) (A 26)) (C (A 11) (C (C (A 1936945012) (C (A 5) (C (C (A 1) (A 7171938)) (C (A 0) (A 12))))) (C (A 1) (A 0))))))))
noncomputable def x542 : Noun := link_no_info% C (C (A 0) (A 54)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7369578)) (C (A 0) (A 12)))) (C (C (A 7) (C (C (A 0) (A 6)) (C (C (A 0) (A 7)) (C (A 1) (A 0))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 6714218)) (C (A 0) (A 12)))) (C (C (A 7) (C (C (A 0) (A 6)) (C (C (A 0) (A 14)) (C (A 1) (A 0))))) (C (A 6) x541)))))))
noncomputable def x543 : Noun := link_no_info% C (A 6) (C (C (A 5) (C (C (A 1) (A 7368552)) (C (A 0) (A 12)))) (C (C (A 8) (C (C (A 9) (C (A 687) (C (A 0) (A 7)))) Pill.comp.h71fd9e0501bb)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7368042)) (C (A 0) (A 12)))) (C (C (A 0) (A 27)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 6712682)) (C (A 0) (A 12)))) x542)))))))
noncomputable def x544 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 7434597)) (C (A 0) (A 12)))) (C (C (C (A 0) (A 26)) (C (C (A 0) (A 54)) (C (A 8) x540))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7238242)) (C (A 0) (A 12)))) (C Pill.nheb4dc3d3f6f1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 8024674)) (C (A 0) (A 12)))) (C Pill.nheb4dc3d3f6f1 x543)))))))
noncomputable def x545 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 7172963)) (C (A 0) (A 12)))) (C Pill.nhef2dd7692e98 (C (A 6) (C (C (A 5) (C (C (A 1) (A 7107698)) (C (A 0) (A 12)))) (C (C (A 7) (C (C (A 0) (A 6)) (C (C (A 0) (A 7)) (C (A 1) (A 0))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7433315)) (C (A 0) (A 12)))) (C Pill.nheb4dc3d3f6f1 (C (A 6) x544))))))))
noncomputable def x546 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 7168355)) (C (A 0) (A 12)))) (C (C (A 7) (C (C (A 0) (A 6)) (C (C (A 0) (A 30)) (C (A 0) (A 14))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7107427)) (C (A 0) (A 12)))) (C (C (A 7) Pill.nh4f1561d443fc) (C (A 6) (C (C (A 5) (C (C (A 1) (A 6714211)) (C (A 0) (A 12)))) (C Pill.nhef2dd7692e98 (C (A 6) x545))))))))
noncomputable def x547 : Noun := link_no_info% C Pill.nh0c5efa8504fd (C (A 6) (C (C (A 5) (C (C (A 1) (A 7102819)) (C (A 0) (A 12)))) (C (C (A 7) (C (C (A 0) (A 6)) (C (C (A 0) (A 15)) (C (A 0) (A 14))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 6709603)) (C (A 0) (A 12)))) (C (C (A 7) (C (C (A 0) (A 6)) (C (C (A 0) (A 30)) (C (A 0) (A 14))))) (C (A 6) x546)))))))
noncomputable def x548 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 7365480)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 6648936)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7958643)) (C (A 0) (A 12)))) (C Pill.nh0c5efa8504fd (C (A 6) (C (C (A 5) (C (C (A 1) (A 7040878)) (C (A 0) (A 12)))) x547)))))))))
noncomputable def x549 : Noun := link_no_info% C (C (A 7) (C (C (A 0) (A 6)) (C (C (A 0) (A 14)) (C (A 1) (A 0))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7369832)) (C (A 0) (A 12)))) (C (C (A 7) (C (C (A 0) (A 6)) (C (C (A 0) (A 14)) (C (A 1) (A 0))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7368040)) (C (A 0) (A 12)))) (C (C (A 0) (A 54)) (C (A 6) x548)))))))
noncomputable def x550 : Noun := link_no_info% C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 6648680)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7365736)) (C (A 0) (A 12)))) (C (C (A 7) (C (C (A 0) (A 6)) (C (C (A 0) (A 14)) (C (A 1) (A 0))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 6644840)) (C (A 0) (A 12)))) x549))))))))
noncomputable def x551 : Noun := link_no_info% C (C (A 7) (C (C (A 0) (A 6)) (C (C (A 0) (A 3)) (C (A 1) (A 0))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 6451052)) (C (A 0) (A 12)))) (C (C (A 7) (C (C (A 0) (A 6)) (C (C (A 0) (A 3)) (C (A 1) (A 0))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7696741)) (C (A 0) (A 12)))) (C Pill.nha0a2b259d3d1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 7369576)) (C (A 0) (A 12)))) x550))))))))
noncomputable def x552 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 7237475)) (C (A 0) (A 12)))) (C Pill.nh0c5efa8504fd (C (A 6) (C (C (A 5) (C (C (A 1) (A 6579560)) (C (A 0) (A 12)))) (C Pill.nha0a2b259d3d1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 7102836)) (C (A 0) (A 12)))) (C Pill.nha0a2b259d3d1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 7103843)) (C (A 0) (A 12)))) x551)))))))))
noncomputable def x553 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 7171433)) (C (A 0) (A 12)))) (C (C (A 7) (C (C (A 0) (A 6)) (C (C (A 0) (A 7)) (C (A 1) (A 0))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7761773)) (C (A 0) (A 12)))) (C Pill.nha0a2b259d3d1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 6516329)) (C (A 0) (A 12)))) (C Pill.nha0a2b259d3d1 (C (A 6) x552))))))))
noncomputable def x554 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 7107427)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 6714211)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7172963)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 11) (C (C (A 1936945012) (C (A 5) (C (C (A 1) (A 7107698)) (C (A 0) (A 2))))) (C (A 1) (A 0)))))))))))
noncomputable def x555 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 7040878)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7102819)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 6709603)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7168355)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 6) x554)))))))))))
noncomputable def x556 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 7368040)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7365480)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 6648936)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7958643)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 6) x555)))))))))))
noncomputable def x557 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 6648680)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7365736)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 6644840)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7369832)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 6) x556)))))))))))
noncomputable def x558 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 7103843)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 6451052)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7696741)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7369576)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 6) x557)))))))))))
noncomputable def x559 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 7237475)) (C (A 0) (A 2)))) (C (C (C (A 1) (A 0)) (C (A 0) (A 15))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 6579560)) (C (A 0) (A 2)))) (C (C (C (A 1) (A 0)) (C (A 0) (A 7))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7102836)) (C (A 0) (A 2)))) (C (C (C (A 1) (A 0)) (C (A 0) (A 7))) (C (A 6) x558))))))))
noncomputable def x560 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 7171433)) (C (A 0) (A 2)))) (C (C (C (A 1) (A 0)) (C (A 0) (A 7))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7761773)) (C (A 0) (A 2)))) (C (C (C (A 1) (A 0)) (C (A 0) (A 7))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 6516329)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 6) x559))))))))
noncomputable def n55 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6451052)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7696741)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7369576)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6648680)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7365736)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6644840)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7369832)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7368040)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7365480)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6648936)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7958643)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7040878)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7102819)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6709603)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7168355)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7107427)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6714211)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7172963)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (Nomm.n11d 1936945012 (Nomm.n5 (Nomm.n1 (A 7107698)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (store.env 0))))))))))))))))))))
noncomputable def n56 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7103843)) (Nomm.n0 2)) (Nomm.n1 (A 0)) n55)
noncomputable def n57 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7102836)) (Nomm.n0 2)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 7)) n56)
noncomputable def n58 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6579560)) (Nomm.n0 2)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 7)) n57)
noncomputable def n59 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7237475)) (Nomm.n0 2)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 15)) n58)
noncomputable def n60 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6516329)) (Nomm.n0 2)) (Nomm.n1 (A 0)) n59)
noncomputable def n61 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7761773)) (Nomm.n0 2)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 7)) n60)
noncomputable def n62 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7171433)) (Nomm.n0 2)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 7)) n61)
noncomputable def n63 : Nomm := (Nomm.n7 (Nomm.n0 6) n62)
noncomputable def n64 : Nomm := (Nomm.n7 (Nomm.n0 1) n63)
noncomputable def n65 : Nomm := (Nomm.n7 (Nomm.n10 6 (Nomm.n0 60) (Nomm.n0 2)) n64)
noncomputable def n66 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4095) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 7107698) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 7) (C (C (A 0) (A 6)) (C (A 6) x560)))) (Nomm.n0 1))))) (Nomm.n0 1)) n65)
noncomputable def n67 : Nomm := (Nomm.cons n66 (Nomm.n0 1))
noncomputable def n68 : Nomm := (Nomm.n6 (Nomm.n3 (Nomm.n0 2)) (Nomm.n6 (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 134217727) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 510) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.has.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7561576) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 13) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 5).fol) (some (Prod.mk (bellAt store table 5) (Prod.mk none Sock.dunno)))))) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))
noncomputable def n69 : Nomm := (Nomm.n7 (Nomm.n10 126 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 134217727) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 510) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.gas.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7561575) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 8191) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 7171938) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) x553)) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 124) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 1).fol) (some (Prod.mk (bellAt store table 1) (Prod.mk none Sock.dunno))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 6).fol) (some (Prod.mk (bellAt store table 6) (Prod.mk none Sock.dunno)))))) (Nomm.n10 14 (Nomm.n0 61) (Nomm.n10 6 (Nomm.cons (Nomm.n0 60) (Nomm.n0 14)) (Nomm.n0 3)))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno)))))
noncomputable def n70 : Nomm := (Nomm.n6 n68 (Nomm.n7 (Nomm.n10 14 (Nomm.n0 61) (Nomm.n0 3)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno))))) n69)
noncomputable def n71 : Nomm := (Nomm.n7 n67 n70)
noncomputable def x561 : Noun := link_no_info% C (C (A 3) (C (A 0) (A 2))) (C (C (A 6) (C (C (A 6) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 134217727)))) (C (A 9) (C (A 381) (C (A 10) (C (C (A 6) (C (A 0) (A 510))) (C (A 0) (A 2)))))))) Pill.comp.h8316933028a2)) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1)))
noncomputable def x562 : Noun := link_no_info% C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 134217727)))) (C (A 9) (C (A 187) (C (A 10) (C (C (A 6) (C (A 0) (A 510))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 340) (C (A 0) (A 8191)))) Pill.comp.h2ea7983ea251))))) (C (A 0) (A 2))))))
noncomputable def x563 : Noun := link_no_info% C (C (A 8) (C (C (A 9) (C (A 750) (C (A 0) (A 4095)))) Pill.comp.hfbe169f1d98a)) (C (A 6) (C (C (A 6) x561) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 14) (C (A 0) (A 61))) (C (A 0) (A 3)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 126) (C (A 8) x562)) (C (A 10) (C (C (A 14) (C (A 0) (A 61))) (C (A 10) (C (C (A 6) (C (C (A 0) (A 60)) (C (A 0) (A 14)))) (C (A 0) (A 3)))))))))))))
noncomputable def n75 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 252) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.got.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 506) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 9).fol) (some (Prod.mk (bellAt store table 9) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n76 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 8388607) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.flop.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1886350438) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 26) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 10).fol) (some (Prod.mk (bellAt store table 10) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n77 : Nomm := (Nomm.n7 (Nomm.n10 30 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 16777215) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 62) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.gas.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7561575) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1023) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 7171938) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) x553)) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 59) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 1).fol) (some (Prod.mk (bellAt store table 1) (Prod.mk none Sock.dunno))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 6).fol) (some (Prod.mk (bellAt store table 6) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 14)))) (C (C (C (A 0) (A 6)) (C (A 0) (A 126))) (C (A 8) x563))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno))))))))
noncomputable def n78 : Nomm := (Nomm.n7 n76 n77)
noncomputable def n79 : Nomm := (Nomm.cons n78 (Nomm.n0 1))
noncomputable def n80 : Nomm := (Nomm.n7 (Nomm.n10 62 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 16777215) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 126) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.put.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7632240) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 2042) (Nomm.n7 (Nomm.n0 3) (Nomm.n10 6 (Nomm.n0 4) (Nomm.n0 6)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 11).fol) (some (Prod.mk (bellAt store table 11) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 125 (Nomm.n0 1019) (Nomm.n10 6 (Nomm.n0 5) (Nomm.n0 7))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 3).fol) (some (Prod.mk (bellAt store table 3) (Prod.mk none Sock.dunno))))))
noncomputable def n81 : Nomm := (Nomm.n7 n79 n80)
noncomputable def n82 : Nomm := (Nomm.n7 n75 n81)
noncomputable def x564 : Noun := link_no_info% C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 16777215)))) (C (A 9) (C (A 187) (C (A 10) (C (C (A 6) (C (A 0) (A 62))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 340) (C (A 0) (A 1023)))) Pill.comp.h33e37faac32a))))) (C (A 0) (A 2))))))
noncomputable def x565 : Noun := link_no_info% C (C (A 8) (C (C (A 9) (C (A 3128703) (C (A 0) (A 8388607)))) Pill.nh5cf6d54bda8b)) (C (A 7) (C (C (A 10) (C (C (A 30) (C (A 8) x564)) (C (A 0) (A 1)))) (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 14)))) (C (C (C (A 0) (A 6)) (C (A 0) (A 126))) (C (A 8) x563))))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))))
noncomputable def x566 : Noun := link_no_info% C (C (A 10) (C (C (A 62) (C (A 8) (C Pill.nh57b5a473e264 (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 2042)) (C (A 7) (C (C (A 0) (A 3)) (C (A 10) (C (C (A 6) (C (A 0) (A 4))) (C (A 0) (A 6)))))))) (C (A 0) (A 2))))))))) (C (A 0) (A 1)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 125) (C (A 0) (A 1019))) (C (A 10) (C (C (A 6) (C (A 0) (A 5))) (C (A 0) (A 7))))))))

attribute [link_gen] n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14 n15 n16 n17 n18 n19
attribute [link_gen] n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30 n31 n32 n33 n55 n56 n57 n58 n59 n60
attribute [link_gen] n61 n62 n63 n64 n65 n66 n67 n68 n69 n70 n71 n75 n76 n77 n78 n79 n80 n81 n82

/-- The row of `s7/jmp-regs/$`. -/
noncomputable abbrev «s7/jmp-regs/$».row : Row := row0

theorem «s7/jmp-regs/$».row_at : table.get 0 = some «s7/jmp-regs/$».row := by kernel_rfl

/-- The nomm of `s7/jmp-regs/$`, as the dump has it. -/
noncomputable def «s7/jmp-regs/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 131071) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 15)) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.murn.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1852994925) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 28) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n0 131071) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 0) (A 6))) (Nomm.n0 1))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 7).fol) (some (Prod.mk (bellAt store table 7) (Prod.mk none Sock.dunno))))))

theorem «s7/jmp-regs/$».nomm_eq : nommOf store table «s7/jmp-regs/$».row.c = «s7/jmp-regs/$».nomm := by kernel_rfl

/-- **The first fact of `s7/jmp-regs/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s7/jmp-regs/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s7/jmp-regs/$».row.k x) :
    minkR lib gul t x (store.env «s7/jmp-regs/$».row.f) = nommG lib gul t x «s7/jmp-regs/$».nomm :=
  «s7/jmp-regs/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s7/jmp-regs/$».row_at row0_checked gul t hx

/-- the formula of row 0: s7/jmp-regs/$ -/
noncomputable def formula0 : Noun := (C (A 8) (C (C (A 9) (C (A 25030634) (C (A 0) (A 131071)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 97710) (C (A 0) (A 131071)))))))) (C (A 0) (A 2))))))))

@[link_gen] theorem bell0_formula : (bellAt store table 0).fol = formula0 := by kernel_rfl

/-- the formula of row 7: s15/murn/$ -/
noncomputable def formula7 : Noun := Pill.murn.battery

@[link_gen] theorem bell7_formula : (bellAt store table 7).fol = formula7 := by kernel_rfl

/-- The row of `s7/get-regs/$`. -/
noncomputable abbrev «s7/get-regs/$».row : Row := row1

theorem «s7/get-regs/$».row_at : table.get 1 = some «s7/get-regs/$».row := by kernel_rfl

/-- The nomm of `s7/get-regs/$`, as the dump has it. -/
noncomputable def «s7/get-regs/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7171433)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 7) (Nomm.n1 (A 0)))) n33)

theorem «s7/get-regs/$».nomm_eq : nommOf store table «s7/get-regs/$».row.c = «s7/get-regs/$».nomm := by kernel_rfl

/-- **The first fact of `s7/get-regs/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s7/get-regs/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s7/get-regs/$».row.k x) :
    minkR lib gul t x (store.env «s7/get-regs/$».row.f) = nommG lib gul t x «s7/get-regs/$».nomm :=
  «s7/get-regs/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s7/get-regs/$».row_at row1_checked gul t hx

/-- the formula of row 1: s7/get-regs/$ -/
noncomputable def formula1 : Noun := (C (A 6) x553)

@[link_gen] theorem bell1_formula : (bellAt store table 1).fol = formula1 := by kernel_rfl

/-- the formula of row 8: s15/weld/$ -/
noncomputable def formula8 : Noun := Pill.weld.battery

@[link_gen] theorem bell8_formula : (bellAt store table 8).fol = formula8 := by kernel_rfl

/-- The row of `s5/remove-dead-code/$/^0/$/^0/$`. -/
noncomputable abbrev «s5/remove-dead-code/$/^0/$/^0/$».row : Row := row2

theorem «s5/remove-dead-code/$/^0/$/^0/$».row_at : table.get 2 = some «s5/remove-dead-code/$/^0/$/^0/$».row := by kernel_rfl

/-- The nomm of `s5/remove-dead-code/$/^0/$/^0/$`, as the dump has it. -/
noncomputable def «s5/remove-dead-code/$/^0/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 14)) (Nomm.cons (Nomm.n0 6) (Nomm.n0 126)) n71)

theorem «s5/remove-dead-code/$/^0/$/^0/$».nomm_eq : nommOf store table «s5/remove-dead-code/$/^0/$/^0/$».row.c = «s5/remove-dead-code/$/^0/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s5/remove-dead-code/$/^0/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/remove-dead-code/$/^0/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/remove-dead-code/$/^0/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s5/remove-dead-code/$/^0/$/^0/$».row.f) = nommG lib gul t x «s5/remove-dead-code/$/^0/$/^0/$».nomm :=
  «s5/remove-dead-code/$/^0/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/remove-dead-code/$/^0/$/^0/$».row_at row2_checked gul t hx

/-- the formula of row 2: s5/remove-dead-code/$/^0/$/^0/$ -/
noncomputable def formula2 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 14)))) (C (C (C (A 0) (A 6)) (C (A 0) (A 126))) (C (A 8) x563))))

@[link_gen] theorem bell2_formula : (bellAt store table 2).fol = formula2 := by kernel_rfl

/-- the formula of row 5: None -/
noncomputable def formula5 : Noun := Pill.in.has.battery

@[link_gen] theorem bell5_formula : (bellAt store table 5).fol = formula5 := by kernel_rfl

/-- the formula of row 6: None -/
noncomputable def formula6 : Noun := Pill.in.gas.battery

@[link_gen] theorem bell6_formula : (bellAt store table 6).fol = formula6 := by kernel_rfl

/-- The row of `s5/remove-dead-code/$/^0/$`. -/
noncomputable abbrev «s5/remove-dead-code/$/^0/$».row : Row := row3

theorem «s5/remove-dead-code/$/^0/$».row_at : table.get 3 = some «s5/remove-dead-code/$/^0/$».row := by kernel_rfl

/-- The nomm of `s5/remove-dead-code/$/^0/$`, as the dump has it. -/
noncomputable def «s5/remove-dead-code/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 125)) (Nomm.n0 14) n82)

theorem «s5/remove-dead-code/$/^0/$».nomm_eq : nommOf store table «s5/remove-dead-code/$/^0/$».row.c = «s5/remove-dead-code/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s5/remove-dead-code/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/remove-dead-code/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/remove-dead-code/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s5/remove-dead-code/$/^0/$».row.f) = nommG lib gul t x «s5/remove-dead-code/$/^0/$».nomm :=
  «s5/remove-dead-code/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/remove-dead-code/$/^0/$».row_at row3_checked gul t hx

/-- the formula of row 3: s5/remove-dead-code/$/^0/$ -/
noncomputable def formula3 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 125)))) (C (C (A 0) (A 14)) (C (A 8) (C Pill.nh834737d229d3 (C (A 8) (C (C (A 8) x565) (C (A 7) x566))))))))

@[link_gen] theorem bell3_formula : (bellAt store table 3).fol = formula3 := by kernel_rfl

/-- the formula of row 9: None -/
noncomputable def formula9 : Noun := Pill.by.got.battery

@[link_gen] theorem bell9_formula : (bellAt store table 9).fol = formula9 := by kernel_rfl

/-- the formula of row 10: s15/flop/$ -/
noncomputable def formula10 : Noun := Pill.flop.battery

@[link_gen] theorem bell10_formula : (bellAt store table 10).fol = formula10 := by kernel_rfl

/-- the formula of row 11: None -/
noncomputable def formula11 : Noun := Pill.by.put.battery

@[link_gen] theorem bell11_formula : (bellAt store table 11).fol = formula11 := by kernel_rfl

/-- The row of `s5/remove-dead-code/$`. -/
noncomputable abbrev «s5/remove-dead-code/$».row : Row := row4

theorem «s5/remove-dead-code/$».row_at : table.get 4 = some «s5/remove-dead-code/$».row := by kernel_rfl

/-- The nomm of `s5/remove-dead-code/$`, as the dump has it. -/
noncomputable def «s5/remove-dead-code/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 125)))) (C (C (A 0) (A 14)) (C (A 8) (C Pill.nh834737d229d3 (C (A 8) (C (C (A 8) x565) (C (A 7) x566))))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 3).fol) (some (Prod.mk (bellAt store table 3) (Prod.mk none Sock.dunno))))))))

theorem «s5/remove-dead-code/$».nomm_eq : nommOf store table «s5/remove-dead-code/$».row.c = «s5/remove-dead-code/$».nomm := by kernel_rfl

/-- **The first fact of `s5/remove-dead-code/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/remove-dead-code/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/remove-dead-code/$».row.k x) :
    minkR lib gul t x (store.env «s5/remove-dead-code/$».row.f) = nommG lib gul t x «s5/remove-dead-code/$».nomm :=
  «s5/remove-dead-code/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/remove-dead-code/$».row_at row4_checked gul t hx

/-- the formula of row 4: s5/remove-dead-code/$ -/
noncomputable def formula4 : Noun := (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 125)))) (C (C (A 0) (A 14)) (C (A 8) (C Pill.nh834737d229d3 (C (A 8) (C (C (A 8) x565) (C (A 7) x566))))))))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))))

@[link_gen] theorem bell4_formula : (bellAt store table 4).fol = formula4 := by kernel_rfl

end Gen.RemoveDeadCode
end Link
end Formalization
