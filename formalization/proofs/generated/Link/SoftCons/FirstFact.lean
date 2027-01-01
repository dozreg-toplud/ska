import proofs.generated.Link.SoftCons.Checked
import proofs.Link.Checker.Attr

/-
The first fact of each arm of this table (`ARM.runs_nomm`): `+mink` on the arm's formula in the pill returns what the
Lean evaluator of nomm returns on the arm's nomm.  It follows from the row's check by the theorem of the checker.
Arms: s6/need-to-ordered/$+ s6/comp/$/need-has-none/$ s6/comp/$/uses-up/$ s6/comp/$/proxy/$+ s6/comp/$/emir/$ s6/comp/$/emit/$ s6/comp/$/soft-cons/$/^0/$ s6/comp/$/soft-cons/$ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.SoftCons

open Nock

open SkaModel

noncomputable def x613 : Noun := link_no_info% C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 12)))))))))) (C (C (A 1) (A 1)) (C (A 6) (C Pill.comp.h103def9cddb6 (C (C (A 1) (A 0)) (C (A 6) (C Pill.comp.h07541e01ff6d (C (C (A 1) (A 0)) (C (A 1) (A 1)))))))))
noncomputable def n1 : Nomm := (Nomm.cons (Nomm.n0 2) (Nomm.n10 254 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 8388607) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 16254) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.put.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7632240) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 6) (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n0 28) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 8388607) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 8126) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.got.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 61) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 9).fol) (some (Prod.mk (bellAt store table 9) (Prod.mk none Sock.dunno))))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 8).fol) (some (Prod.mk (bellAt store table 8) (Prod.mk none Sock.dunno)))))) (Nomm.n0 62)))
noncomputable def n2 : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n1 (A 1)))) (Nomm.cons (Nomm.n0 2) (Nomm.n0 62)) n1)
noncomputable def n3 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n2)
noncomputable def n4 : Nomm := (Nomm.n7 (Nomm.n10 62 (Nomm.n0 5) (Nomm.n0 1)) n3)
noncomputable def n5 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n0 12) (Nomm.n10 2 (Nomm.n4 (Nomm.n0 12)) (Nomm.n0 6)))))) (Nomm.n0 1)) n4)
noncomputable def x614 : Noun := link_no_info% C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 6)) (C (A 7) (C (C (A 0) (A 3)) (C (C (A 0) (A 28)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 8388607)))) (C (A 9) (C (A 701) (C (A 10) (C (C (A 6) (C (A 0) (A 8126))) (C (A 0) (A 2)))))))) Pill.comp.h1fb266ca8b2c))))))) (C (A 0) (A 2)))))
noncomputable def x615 : Noun := link_no_info% C (C (A 9) (C (A 96234) (C (A 0) (A 15)))) (C (C (C (A 0) (A 2)) (C (A 0) (A 62))) (C (C (A 0) (A 2)) (C (A 10) (C (C (A 254) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 8388607)))) (C (A 9) (C (A 340) (C (A 10) (C (C (A 6) (C (A 0) (A 16254))) (C (A 0) (A 2)))))))) x614))) (C (A 0) (A 62))))))
noncomputable def n8 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 16777215) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 250) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.get.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7628135) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 11).fol) (some (Prod.mk (bellAt store table 11) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n9 : Nomm := (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n0 12) (Nomm.n10 2 (Nomm.n4 (Nomm.n0 12)) (Nomm.n0 6)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 510 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.cons (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.cons (Nomm.cons (Nomm.n1 (A 7171433)) (Nomm.cons (Nomm.n0 1015) (Nomm.n0 2))) (Nomm.n1 (A 0))) (Nomm.n0 2))) (Nomm.n0 510))))))
noncomputable def n10 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 65535) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.so.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28531) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.so.hed.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6579560) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 1019) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n0 6) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 12)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 13)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))) (Nomm.n1 (C (A 1) (A 0))) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 26)) (Nomm.cons (Nomm.n0 24) (Nomm.n0 26))))))))
noncomputable def n11 : Nomm := (Nomm.n10 60 (Nomm.n0 4) (Nomm.n10 6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 134217727) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.peg.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6776176) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 62) (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 2)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 12).fol) (some (Prod.mk (bellAt store table 12) (Prod.mk none Sock.dunno)))))) (Nomm.n0 7)))
noncomputable def n12 : Nomm := (Nomm.n10 123 n10 n11)
noncomputable def n13 : Nomm := (Nomm.n7 n12 (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 6).fol) (some (Prod.mk (bellAt store table 6) (Prod.mk none Sock.dunno)))))
noncomputable def n14 : Nomm := (Nomm.n7 (Nomm.n0 1) n13)
noncomputable def n15 : Nomm := (Nomm.cons n14 (Nomm.n0 1))
noncomputable def n16 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 131071) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.so.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28531) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.so.tel.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7103860) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 2043) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n0 6) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 12)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 13)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))) (Nomm.n1 (C (A 1) (A 0))) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 27)) (Nomm.cons (Nomm.n0 25) (Nomm.n0 27))))))))
noncomputable def n17 : Nomm := (Nomm.n10 60 (Nomm.n0 13) (Nomm.n10 6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 268435455) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.peg.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6776176) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 126) (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 3)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 12).fol) (some (Prod.mk (bellAt store table 12) (Prod.mk none Sock.dunno)))))) (Nomm.n0 15)))
noncomputable def n18 : Nomm := (Nomm.n10 123 n16 n17)
noncomputable def n19 : Nomm := (Nomm.n7 n18 (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 6).fol) (some (Prod.mk (bellAt store table 6) (Prod.mk none Sock.dunno)))))
noncomputable def n20 : Nomm := (Nomm.n7 (Nomm.n0 1) n19)
noncomputable def n21 : Nomm := (Nomm.cons n20 (Nomm.n0 1))
noncomputable def n22 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.cons (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 536870911) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.weld.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1684825463) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 60) (Nomm.n0 28)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 13).fol) (some (Prod.mk (bellAt store table 13) (Prod.mk none Sock.dunno)))))) (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 536870911) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.weld.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1684825463) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 2) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 250) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n0 2) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 122) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.cons (Nomm.n1 (A 7237475)) (Nomm.cons (Nomm.n0 59) (Nomm.cons (Nomm.n0 27) (Nomm.n0 2)))) (Nomm.n1 (A 0)))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 13).fol) (some (Prod.mk (bellAt store table 13) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 13).fol) (some (Prod.mk (bellAt store table 13) (Prod.mk none Sock.dunno))))))) (Nomm.n0 2))) (Nomm.n0 4094)))
noncomputable def n23 : Nomm := (Nomm.n7 (Nomm.n10 4094 (Nomm.n0 5) (Nomm.n0 1)) n22)
noncomputable def n24 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 511) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n0 12) (Nomm.n10 2 (Nomm.n4 (Nomm.n0 12)) (Nomm.n0 6)))))) (Nomm.n0 1)) n23)
noncomputable def n25 : Nomm := (Nomm.n7 (Nomm.n0 1) n24)
noncomputable def n26 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n25)
noncomputable def n27 : Nomm := (Nomm.n7 (Nomm.n10 2046 (Nomm.n0 5) (Nomm.n0 1)) n26)
noncomputable def n28 : Nomm := (Nomm.n7 n21 n27)
noncomputable def n29 : Nomm := (Nomm.n7 (Nomm.n0 1) n28)
noncomputable def n30 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n29)
noncomputable def n31 : Nomm := (Nomm.n7 (Nomm.n10 1022 (Nomm.n0 5) (Nomm.n0 1)) n30)
noncomputable def n32 : Nomm := (Nomm.n7 n15 n31)
noncomputable def n33 : Nomm := (Nomm.n7 (Nomm.n0 1) n32)
noncomputable def n34 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 124) (Nomm.n0 1)) n33)
noncomputable def n35 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 248)) (Nomm.n11d 1851876717 (Nomm.n1 (A 2057427070488563480409969549402476)) (Nomm.n0 0) (store.env 2)) n34)
noncomputable def n36 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 248)) n9 n35)
noncomputable def n37 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 248)) (Nomm.cons (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 498))) (Nomm.n0 254)) n36)
noncomputable def n38 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 248)) (Nomm.cons (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 249))) (Nomm.n0 254)) n37)
noncomputable def n39 : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 6) x613))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 252) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 1).fol) (some (Prod.mk (bellAt store table 1) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n0 12) (Nomm.n10 2 (Nomm.n4 (Nomm.n0 12)) (Nomm.n0 6)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 510 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.cons (Nomm.cons (Nomm.cons (Nomm.cons (Nomm.n0 13) (Nomm.cons (Nomm.n0 252) (Nomm.cons (Nomm.n0 507) (Nomm.n0 2)))) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 2))) (Nomm.n0 510)))))) (Nomm.cons (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 5))) (Nomm.n0 254)))
noncomputable def n40 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 2)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) n38 n39)
noncomputable def x616 : Noun := link_no_info% C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 47871) (C (A 0) (A 63)))))) (C (A 7) (C (C (A 10) (C (C (A 510) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (C (C (A 1) (A 0)) (C (C (C (C (A 1) (A 7171433)) (C (C (A 0) (A 1015)) (C (A 0) (A 2)))) (C (A 1) (A 0))) (C (A 0) (A 2)))) (C (A 0) (A 510)))))))
noncomputable def x617 : Noun := link_no_info% C (C (A 123) (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 11) (C (A 0) (A 65535)))) (C (A 9) (C (A 686) (C (A 0) (A 1)))))) Pill.comp.h47dda269512b))) (C (A 10) (C (C (A 60) (C (A 0) (A 4))) (C (A 10) (C (C (A 6) (C (A 8) (C (C (A 9) (C (A 46) (C (A 0) (A 134217727)))) Pill.nhac43ea70d0b1))) (C (A 0) (A 7))))))
noncomputable def x618 : Noun := link_no_info% C (C (A 123) (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 11) (C (A 0) (A 131071)))) (C (A 9) (C (A 94) (C (A 0) (A 1)))))) Pill.comp.h3127f12a6875))) (C (A 10) (C (C (A 60) (C (A 0) (A 13))) (C (A 10) (C (C (A 6) (C (A 8) (C (C (A 9) (C (A 46) (C (A 0) (A 268435455)))) Pill.comp.h1a8c5f7a27c2))) (C (A 0) (A 15))))))
noncomputable def x619 : Noun := link_no_info% C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 0) (A 2)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 122)) (C (A 7) (C (C (A 0) (A 3)) (C (A 7) (C (C (A 0) (A 3)) (C (C (C (A 1) (A 7237475)) (C (C (A 0) (A 59)) (C (C (A 0) (A 27)) (C (A 0) (A 2))))) (C (A 1) (A 0))))))))) (C (A 0) (A 2)))))))))
noncomputable def x620 : Noun := link_no_info% C (C (C (A 8) (C (C (A 9) (C (A 12515316) (C (A 0) (A 536870911)))) Pill.nh8330baa71f00)) (C (C (A 8) (C (C (A 9) (C (A 12515316) (C (A 0) (A 536870911)))) (C (A 8) (C (C (A 0) (A 2)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 250)) x619)) (C (A 0) (A 2)))))))))) (C (A 0) (A 2)))) (C (A 0) (A 4094))
noncomputable def x621 : Noun := link_no_info% C (C (A 10) (C (C (A 2046) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 47871) (C (A 0) (A 511)))))) (C (A 7) (C (C (A 10) (C (C (A 4094) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) x620))))))))))
noncomputable def x622 : Noun := link_no_info% C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) x617))))) (C (A 7) (C (C (A 10) (C (C (A 1022) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) x618))))) (C (A 7) x621)))))))))
noncomputable def x623 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 248)))) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x616))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 248)))) (C (C (A 11) (C (C (A 1851876717) (C (A 1) (A 2057427070488563480409969549402476))) (C (A 0) (A 0)))) (C (A 8) (C (C (A 0) (A 124)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x622)))))))))
noncomputable def x624 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 248)))) (C (C (C (C (A 1) (A 0)) (C (C (A 1) (A 0)) (C (A 0) (A 249)))) (C (A 0) (A 254))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 248)))) (C (C (C (C (A 1) (A 0)) (C (C (A 1) (A 0)) (C (A 0) (A 498)))) (C (A 0) (A 254))) (C (A 6) x623)))))
noncomputable def x625 : Noun := link_no_info% C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 47871) (C (A 0) (A 63)))))) (C (A 7) (C (C (A 10) (C (C (A 510) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (C (C (C (C (A 0) (A 13)) (C (C (A 0) (A 252)) (C (C (A 0) (A 507)) (C (A 0) (A 2))))) (C (A 1) (A 0))) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C (A 0) (A 510)))))))
noncomputable def x626 : Noun := link_no_info% C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 16777215)))) (C (A 9) (C (A 764) (C (A 10) (C (C (A 6) (C (A 0) (A 250))) (C (A 0) (A 2)))))))) Pill.comp.hc5808a113229)) (C (A 6) (C Pill.comp.hea6e60cb1a1d (C (C (A 6) x624) (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 24540) (C (A 0) (A 63)))) Pill.comp.h50171f255803)) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x625))) (C (C (C (A 1) (A 0)) (C (C (A 1) (A 0)) (C (A 0) (A 5)))) (C (A 0) (A 254)))))))))
noncomputable def n52 : Nomm := (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 28) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 29) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno))))))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 12)) (Nomm.cons (Nomm.n1 (A 1752461154)) (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 118) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 119) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno)))))))) (Nomm.n11d 1936945012 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 12)) (Nomm.cons (Nomm.n1 (A 7889260)) (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 238) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 239) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno)))))))) (store.env 267))))
noncomputable def n53 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 12)) (Nomm.n1 (C (A 1936287860) (A 0))) n52)
noncomputable def n54 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 12)) (Nomm.n1 (C (A 1701736302) (A 0))) n53)

attribute [link_gen] n1 n2 n3 n4 n5 n8 n9 n10 n11 n12 n13 n14 n15 n16 n17 n18 n19 n20 n21 n22
attribute [link_gen] n23 n24 n25 n26 n27 n28 n29 n30 n31 n32 n33 n34 n35 n36 n37 n38 n39 n40 n52 n53
attribute [link_gen] n54

/-- The row of `s6/need-to-ordered/$`. -/
noncomputable abbrev «s6/need-to-ordered/$».row : Row := row0

theorem «s6/need-to-ordered/$».row_at : table.get 0 = some «s6/need-to-ordered/$».row := by kernel_rfl

/-- The nomm of `s6/need-to-ordered/$`, as the dump has it. -/
noncomputable def «s6/need-to-ordered/$».nomm : Nomm := (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (C (A 7) (C (C (A 0) (A 1)) (C (A 6) x34)))) (some (Prod.mk (bellAt store table 10) (Prod.mk (some (A 0)) Sock.dunno))))

theorem «s6/need-to-ordered/$».nomm_eq : nommOf store table «s6/need-to-ordered/$».row.c = «s6/need-to-ordered/$».nomm := by kernel_rfl

/-- **The first fact of `s6/need-to-ordered/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/need-to-ordered/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/need-to-ordered/$».row.k x) :
    minkR lib gul t x (store.env «s6/need-to-ordered/$».row.f) = nommG lib gul t x «s6/need-to-ordered/$».nomm :=
  «s6/need-to-ordered/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/need-to-ordered/$».row_at row0_checked gul t hx

/-- the formula of row 0: s6/need-to-ordered/$ -/
noncomputable def formula0 : Noun := (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) (C (A 7) (C (C (A 0) (A 1)) (C (A 6) x34)))))

@[link_gen] theorem bell0_formula : (bellAt store table 0).fol = formula0 := by kernel_rfl

/-- the formula of row 10: None -/
noncomputable def formula10 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 6) x34)))

@[link_gen] theorem bell10_formula : (bellAt store table 10).fol = formula10 := by kernel_rfl

/-- The row of `s6/comp/$/need-has-none/$`. -/
noncomputable abbrev «s6/comp/$/need-has-none/$».row : Row := row1

theorem «s6/comp/$/need-has-none/$».row_at : table.get 1 = some «s6/comp/$/need-has-none/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/need-has-none/$`, as the dump has it. -/
noncomputable def «s6/comp/$/need-has-none/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 12)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 12)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 12)) (Nomm.n1 (A 0)) (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 12)))) (Nomm.n1 (A 1)) (Nomm.n6 (Nomm.n7 (Nomm.n10 6 (Nomm.n0 12) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 1).fol) (some (Prod.mk (bellAt store table 1) (Prod.mk none Sock.dunno))))) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n7 (Nomm.n10 6 (Nomm.n0 13) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 1).fol) (some (Prod.mk (bellAt store table 1) (Prod.mk none Sock.dunno))))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))))))

theorem «s6/comp/$/need-has-none/$».nomm_eq : nommOf store table «s6/comp/$/need-has-none/$».row.c = «s6/comp/$/need-has-none/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/need-has-none/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/need-has-none/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/need-has-none/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/need-has-none/$».row.f) = nommG lib gul t x «s6/comp/$/need-has-none/$».nomm :=
  «s6/comp/$/need-has-none/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/need-has-none/$».row_at row1_checked gul t hx

/-- the formula of row 1: s6/comp/$/need-has-none/$ -/
noncomputable def formula1 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 6) x613))))

@[link_gen] theorem bell1_formula : (bellAt store table 1).fol = formula1 := by kernel_rfl

/-- The row of `s6/comp/$/uses-up/$`. -/
noncomputable abbrev «s6/comp/$/uses-up/$».row : Row := row2

theorem «s6/comp/$/uses-up/$».row_at : table.get 2 = some «s6/comp/$/uses-up/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/uses-up/$`, as the dump has it. -/
noncomputable def «s6/comp/$/uses-up/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 26)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n6 (Nomm.n3 (Nomm.n0 24)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 26)) (Nomm.n1 (A 1)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 26)) (Nomm.n6 (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 24) (Nomm.n0 222)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno))))) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 25) (Nomm.n0 223)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno))))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))) (Nomm.n11d 1936945012 (Nomm.n3 (Nomm.n0 26)) (Nomm.n6 (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 24) (Nomm.n0 26)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno))))) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 25) (Nomm.n0 27)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno))))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))) (store.env 720)))))) (Nomm.n1 (A 1))))

theorem «s6/comp/$/uses-up/$».nomm_eq : nommOf store table «s6/comp/$/uses-up/$».row.c = «s6/comp/$/uses-up/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/uses-up/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/uses-up/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/uses-up/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/uses-up/$».row.f) = nommG lib gul t x «s6/comp/$/uses-up/$».nomm :=
  «s6/comp/$/uses-up/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/uses-up/$».row_at row2_checked gul t hx

/-- the formula of row 2: s6/comp/$/uses-up/$ -/
noncomputable def formula2 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 24)))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 26)))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (A 6) (C (C (A 3) (C (A 0) (A 24))) (C (C (A 6) x143) (C (A 1) (A 1))))))))

@[link_gen] theorem bell2_formula : (bellAt store table 2).fol = formula2 := by kernel_rfl

/-- The row of `s6/comp/$/proxy/$`. -/
noncomputable abbrev «s6/comp/$/proxy/$».row : Row := row3

theorem «s6/comp/$/proxy/$».row_at : table.get 3 = some «s6/comp/$/proxy/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/proxy/$`, as the dump has it. -/
noncomputable def «s6/comp/$/proxy/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) n5)

theorem «s6/comp/$/proxy/$».nomm_eq : nommOf store table «s6/comp/$/proxy/$».row.c = «s6/comp/$/proxy/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/proxy/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/proxy/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/proxy/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/proxy/$».row.f) = nommG lib gul t x «s6/comp/$/proxy/$».nomm :=
  «s6/comp/$/proxy/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/proxy/$».row_at row3_checked gul t hx

/-- the formula of row 3: s6/comp/$/proxy/$ -/
noncomputable def formula3 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 47871) (C (A 0) (A 7)))))) (C (A 7) (C (C (A 10) (C (C (A 62) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 6) x615)))))))))

@[link_gen] theorem bell3_formula : (bellAt store table 3).fol = formula3 := by kernel_rfl

/-- the formula of row 8: None -/
noncomputable def formula8 : Noun := Pill.by.put.battery

@[link_gen] theorem bell8_formula : (bellAt store table 8).fol = formula8 := by kernel_rfl

/-- the formula of row 9: None -/
noncomputable def formula9 : Noun := Pill.by.got.battery

@[link_gen] theorem bell9_formula : (bellAt store table 9).fol = formula9 := by kernel_rfl

/-- The row of `s6/comp/$/emir/$`. -/
noncomputable abbrev «s6/comp/$/emir/$».row : Row := row4

theorem «s6/comp/$/emir/$».row_at : table.get 4 = some «s6/comp/$/emir/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/emir/$`, as the dump has it. -/
noncomputable def «s6/comp/$/emir/$».nomm : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n1 (A 1)))) (Nomm.n0 30) (Nomm.n10 62 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 2014) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.put.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7632240) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 28) (Nomm.n0 29)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 8).fol) (some (Prod.mk (bellAt store table 8) (Prod.mk none Sock.dunno)))))) (Nomm.n0 30)))

theorem «s6/comp/$/emir/$».nomm_eq : nommOf store table «s6/comp/$/emir/$».row.c = «s6/comp/$/emir/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/emir/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/emir/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/emir/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/emir/$».row.f) = nommG lib gul t x «s6/comp/$/emir/$».nomm :=
  «s6/comp/$/emir/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/emir/$».row_at row4_checked gul t hx

/-- the formula of row 4: s6/comp/$/emir/$ -/
noncomputable def formula4 : Noun := Pill.comp.emir.battery

@[link_gen] theorem bell4_formula : (bellAt store table 4).fol = formula4 := by kernel_rfl

/-- The row of `s6/comp/$/emit/$`. -/
noncomputable abbrev «s6/comp/$/emit/$».row : Row := row5

theorem «s6/comp/$/emit/$».row_at : table.get 5 = some «s6/comp/$/emit/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/emit/$`, as the dump has it. -/
noncomputable def «s6/comp/$/emit/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n0 26) (Nomm.n10 6 (Nomm.n4 (Nomm.n0 26)) (Nomm.n0 6)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 62 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.cons (Nomm.n0 2) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 0) (C (A 7171938) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.comp.emir.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2110525663795166932835) (C (C (A 0) (A 524287)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 6) (Nomm.n0 30)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 4).fol) (some (Prod.mk (bellAt store table 4) (Prod.mk none Sock.dunno)))))))))))

theorem «s6/comp/$/emit/$».nomm_eq : nommOf store table «s6/comp/$/emit/$».row.c = «s6/comp/$/emit/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/emit/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/emit/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/emit/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/emit/$».row.f) = nommG lib gul t x «s6/comp/$/emit/$».nomm :=
  «s6/comp/$/emit/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/emit/$».row_at row5_checked gul t hx

/-- the formula of row 5: s6/comp/$/emit/$ -/
noncomputable def formula5 : Noun := Pill.comp.emit.battery

@[link_gen] theorem bell5_formula : (bellAt store table 5).fol = formula5 := by kernel_rfl

/-- The row of `s6/comp/$/soft-cons/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/soft-cons/$/^0/$».row : Row := row6

theorem «s6/comp/$/soft-cons/$/^0/$».row_at : table.get 6 = some «s6/comp/$/soft-cons/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-cons/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-cons/$/^0/$».nomm : Nomm := (Nomm.n7 n8 n40)

theorem «s6/comp/$/soft-cons/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/soft-cons/$/^0/$».row.c = «s6/comp/$/soft-cons/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-cons/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-cons/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-cons/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-cons/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/soft-cons/$/^0/$».nomm :=
  «s6/comp/$/soft-cons/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-cons/$/^0/$».row_at row6_checked gul t hx

/-- the formula of row 6: s6/comp/$/soft-cons/$/^0/$ -/
noncomputable def formula6 : Noun := (C (A 8) x626)

@[link_gen] theorem bell6_formula : (bellAt store table 6).fol = formula6 := by kernel_rfl

/-- the formula of row 11: None -/
noncomputable def formula11 : Noun := Pill.by.get.battery

@[link_gen] theorem bell11_formula : (bellAt store table 11).fol = formula11 := by kernel_rfl

/-- the formula of row 12: s16/peg/$ -/
noncomputable def formula12 : Noun := Pill.peg.battery

@[link_gen] theorem bell12_formula : (bellAt store table 12).fol = formula12 := by kernel_rfl

/-- the formula of row 13: s15/weld/$ -/
noncomputable def formula13 : Noun := Pill.weld.battery

@[link_gen] theorem bell13_formula : (bellAt store table 13).fol = formula13 := by kernel_rfl

/-- The row of `s6/comp/$/soft-cons/$`. -/
noncomputable abbrev «s6/comp/$/soft-cons/$».row : Row := row7

theorem «s6/comp/$/soft-cons/$».row_at : table.get 7 = some «s6/comp/$/soft-cons/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-cons/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-cons/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 1)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 8) x626)) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 6).fol) (some (Prod.mk (bellAt store table 6) (Prod.mk none Sock.dunno)))))))

theorem «s6/comp/$/soft-cons/$».nomm_eq : nommOf store table «s6/comp/$/soft-cons/$».row.c = «s6/comp/$/soft-cons/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-cons/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-cons/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-cons/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-cons/$».row.f) = nommG lib gul t x «s6/comp/$/soft-cons/$».nomm :=
  «s6/comp/$/soft-cons/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-cons/$».row_at row7_checked gul t hx

/-- the formula of row 7: s6/comp/$/soft-cons/$ -/
noncomputable def formula7 : Noun := (C (A 8) (C (C (A 1) (A 1)) (C (A 8) (C (C (A 1) (C (A 8) x626)) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))

@[link_gen] theorem bell7_formula : (bellAt store table 7).fol = formula7 := by kernel_rfl

/-- The row of `row10/`. -/
noncomputable abbrev «row10/».row : Row := row10

theorem «row10/».row_at : table.get 10 = some «row10/».row := by kernel_rfl

/-- The nomm of `row10/`, as the dump has it. -/
noncomputable def «row10/».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) n54)

theorem «row10/».nomm_eq : nommOf store table «row10/».row.c = «row10/».nomm := by kernel_rfl

/-- **The first fact of `row10/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row10/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row10/».row.k x) :
    minkR lib gul t x (store.env «row10/».row.f) = nommG lib gul t x «row10/».nomm :=
  «row10/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row10/».row_at row10_checked gul t hx

end Gen.SoftCons
end Link
end Formalization
