import proofs.generated.Link.CoerceSoft.Checked
import proofs.Link.Checker.Attr

/-
The first fact of each arm of this table (`ARM.runs_nomm`): `+mink` on the arm's formula in the pill returns what the
Lean evaluator of nomm returns on the arm's nomm.  It follows from the row's check by the theorem of the checker.
Arms: s6/comp/$/emir/$ s6/comp/$/emit/$ s6/comp/$/need-has-none/$ s6/comp/$/soft-cons/$/^0/$ s6/comp/$/soft-cons/$ s6/comp/$/mono-try-call/$/^0/$ s6/comp/$/mono-try-call/$ s6/comp/$/whole-pre/$/^0/$ s6/comp/$/whole-pre/$ s6/comp/$/whole-need/$ s6/rets-size/$ s6/comp/$/rets-regs/$/^0/$ s6/comp/$/rets-regs/$ s6/comp/$/conv/$ s6/comp/$/soft-back/$ s6/comp/$/coerce-soft/$/^0/$ s6/comp/$/coerce-soft/$/^1/$ s6/comp/$/coerce-soft/$ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.CoerceSoft

open Nock

open SkaModel

noncomputable def x667 : Noun := link_no_info% C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 12)))))))))) (C (C (A 1) (A 1)) (C (A 6) (C Pill.comp.h103def9cddb6 (C (C (A 1) (A 0)) (C (A 6) (C Pill.comp.h07541e01ff6d (C (C (A 1) (A 0)) (C (A 1) (A 1)))))))))
noncomputable def n1 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 16777215) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 250) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.get.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7628135) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 19).fol) (some (Prod.mk (bellAt store table 19) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n2 : Nomm := (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n0 12) (Nomm.n10 2 (Nomm.n4 (Nomm.n0 12)) (Nomm.n0 6)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 510 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.cons (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.cons (Nomm.cons (Nomm.n1 (A 7171433)) (Nomm.cons (Nomm.n0 1015) (Nomm.n0 2))) (Nomm.n1 (A 0))) (Nomm.n0 2))) (Nomm.n0 510))))))
noncomputable def n3 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 65535) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.so.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28531) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.so.hed.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6579560) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 1019) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n0 6) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 12)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 13)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))) (Nomm.n1 (C (A 1) (A 0))) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 26)) (Nomm.cons (Nomm.n0 24) (Nomm.n0 26))))))))
noncomputable def n4 : Nomm := (Nomm.n10 60 (Nomm.n0 4) (Nomm.n10 6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 134217727) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.peg.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6776176) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 62) (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 2)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 20).fol) (some (Prod.mk (bellAt store table 20) (Prod.mk none Sock.dunno)))))) (Nomm.n0 7)))
noncomputable def n5 : Nomm := (Nomm.n10 123 n3 n4)
noncomputable def n6 : Nomm := (Nomm.n7 n5 (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 3).fol) (some (Prod.mk (bellAt store table 3) (Prod.mk none Sock.dunno)))))
noncomputable def n7 : Nomm := (Nomm.n7 (Nomm.n0 1) n6)
noncomputable def n8 : Nomm := (Nomm.cons n7 (Nomm.n0 1))
noncomputable def n9 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 131071) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.so.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28531) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.so.tel.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7103860) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 2043) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n0 6) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 12)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 13)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))) (Nomm.n1 (C (A 1) (A 0))) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 27)) (Nomm.cons (Nomm.n0 25) (Nomm.n0 27))))))))
noncomputable def n10 : Nomm := (Nomm.n10 60 (Nomm.n0 13) (Nomm.n10 6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 268435455) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.peg.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6776176) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 126) (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 3)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 20).fol) (some (Prod.mk (bellAt store table 20) (Prod.mk none Sock.dunno)))))) (Nomm.n0 15)))
noncomputable def n11 : Nomm := (Nomm.n10 123 n9 n10)
noncomputable def n12 : Nomm := (Nomm.n7 n11 (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 3).fol) (some (Prod.mk (bellAt store table 3) (Prod.mk none Sock.dunno)))))
noncomputable def n13 : Nomm := (Nomm.n7 (Nomm.n0 1) n12)
noncomputable def n14 : Nomm := (Nomm.cons n13 (Nomm.n0 1))
noncomputable def n15 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.cons (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 536870911) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.weld.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1684825463) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 60) (Nomm.n0 28)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 21).fol) (some (Prod.mk (bellAt store table 21) (Prod.mk none Sock.dunno)))))) (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 536870911) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.weld.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1684825463) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 2) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 250) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n0 2) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 122) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.cons (Nomm.n1 (A 7237475)) (Nomm.cons (Nomm.n0 59) (Nomm.cons (Nomm.n0 27) (Nomm.n0 2)))) (Nomm.n1 (A 0)))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 21).fol) (some (Prod.mk (bellAt store table 21) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 21).fol) (some (Prod.mk (bellAt store table 21) (Prod.mk none Sock.dunno))))))) (Nomm.n0 2))) (Nomm.n0 4094)))
noncomputable def n16 : Nomm := (Nomm.n7 (Nomm.n10 4094 (Nomm.n0 5) (Nomm.n0 1)) n15)
noncomputable def n17 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 511) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n0 12) (Nomm.n10 2 (Nomm.n4 (Nomm.n0 12)) (Nomm.n0 6)))))) (Nomm.n0 1)) n16)
noncomputable def n18 : Nomm := (Nomm.n7 (Nomm.n0 1) n17)
noncomputable def n19 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n18)
noncomputable def n20 : Nomm := (Nomm.n7 (Nomm.n10 2046 (Nomm.n0 5) (Nomm.n0 1)) n19)
noncomputable def n21 : Nomm := (Nomm.n7 n14 n20)
noncomputable def n22 : Nomm := (Nomm.n7 (Nomm.n0 1) n21)
noncomputable def n23 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n22)
noncomputable def n24 : Nomm := (Nomm.n7 (Nomm.n10 1022 (Nomm.n0 5) (Nomm.n0 1)) n23)
noncomputable def n25 : Nomm := (Nomm.n7 n8 n24)
noncomputable def n26 : Nomm := (Nomm.n7 (Nomm.n0 1) n25)
noncomputable def n27 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 124) (Nomm.n0 1)) n26)
noncomputable def n28 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 248)) (Nomm.n11d 1851876717 (Nomm.n1 (A 2057427070488563480409969549402476)) (Nomm.n0 0) (store.env 2)) n27)
noncomputable def n29 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 248)) n2 n28)
noncomputable def n30 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 248)) (Nomm.cons (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 498))) (Nomm.n0 254)) n29)
noncomputable def n31 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 248)) (Nomm.cons (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 249))) (Nomm.n0 254)) n30)
noncomputable def n32 : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 6) x667))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 252) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n0 12) (Nomm.n10 2 (Nomm.n4 (Nomm.n0 12)) (Nomm.n0 6)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 510 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.cons (Nomm.cons (Nomm.cons (Nomm.cons (Nomm.n0 13) (Nomm.cons (Nomm.n0 252) (Nomm.cons (Nomm.n0 507) (Nomm.n0 2)))) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 2))) (Nomm.n0 510)))))) (Nomm.cons (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 5))) (Nomm.n0 254)))
noncomputable def n33 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 2)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) n31 n32)
noncomputable def x668 : Noun := link_no_info% C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 47871) (C (A 0) (A 63)))))) (C (A 7) (C (C (A 10) (C (C (A 510) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (C (C (A 1) (A 0)) (C (C (C (C (A 1) (A 7171433)) (C (C (A 0) (A 1015)) (C (A 0) (A 2)))) (C (A 1) (A 0))) (C (A 0) (A 2)))) (C (A 0) (A 510)))))))
noncomputable def x669 : Noun := link_no_info% C (C (A 123) (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 11) (C (A 0) (A 65535)))) (C (A 9) (C (A 686) (C (A 0) (A 1)))))) Pill.comp.h47dda269512b))) (C (A 10) (C (C (A 60) (C (A 0) (A 4))) (C (A 10) (C (C (A 6) (C (A 8) (C (C (A 9) (C (A 46) (C (A 0) (A 134217727)))) Pill.nhac43ea70d0b1))) (C (A 0) (A 7))))))
noncomputable def x670 : Noun := link_no_info% C (C (A 123) (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 11) (C (A 0) (A 131071)))) (C (A 9) (C (A 94) (C (A 0) (A 1)))))) Pill.comp.h3127f12a6875))) (C (A 10) (C (C (A 60) (C (A 0) (A 13))) (C (A 10) (C (C (A 6) (C (A 8) (C (C (A 9) (C (A 46) (C (A 0) (A 268435455)))) Pill.comp.h1a8c5f7a27c2))) (C (A 0) (A 15))))))
noncomputable def x671 : Noun := link_no_info% C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 0) (A 2)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 122)) (C (A 7) (C (C (A 0) (A 3)) (C (A 7) (C (C (A 0) (A 3)) (C (C (C (A 1) (A 7237475)) (C (C (A 0) (A 59)) (C (C (A 0) (A 27)) (C (A 0) (A 2))))) (C (A 1) (A 0))))))))) (C (A 0) (A 2)))))))))
noncomputable def x672 : Noun := link_no_info% C (C (C (A 8) (C (C (A 9) (C (A 12515316) (C (A 0) (A 536870911)))) Pill.nh8330baa71f00)) (C (C (A 8) (C (C (A 9) (C (A 12515316) (C (A 0) (A 536870911)))) (C (A 8) (C (C (A 0) (A 2)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 250)) x671)) (C (A 0) (A 2)))))))))) (C (A 0) (A 2)))) (C (A 0) (A 4094))
noncomputable def x673 : Noun := link_no_info% C (C (A 10) (C (C (A 2046) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 47871) (C (A 0) (A 511)))))) (C (A 7) (C (C (A 10) (C (C (A 4094) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) x672))))))))))
noncomputable def x674 : Noun := link_no_info% C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) x669))))) (C (A 7) (C (C (A 10) (C (C (A 1022) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) x670))))) (C (A 7) x673)))))))))
noncomputable def x675 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 248)))) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x668))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 248)))) (C (C (A 11) (C (C (A 1851876717) (C (A 1) (A 2057427070488563480409969549402476))) (C (A 0) (A 0)))) (C (A 8) (C (C (A 0) (A 124)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x674)))))))))
noncomputable def x676 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 248)))) (C (C (C (C (A 1) (A 0)) (C (C (A 1) (A 0)) (C (A 0) (A 249)))) (C (A 0) (A 254))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 248)))) (C (C (C (C (A 1) (A 0)) (C (C (A 1) (A 0)) (C (A 0) (A 498)))) (C (A 0) (A 254))) (C (A 6) x675)))))
noncomputable def x677 : Noun := link_no_info% C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 47871) (C (A 0) (A 63)))))) (C (A 7) (C (C (A 10) (C (C (A 510) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (C (C (C (C (A 0) (A 13)) (C (C (A 0) (A 252)) (C (C (A 0) (A 507)) (C (A 0) (A 2))))) (C (A 1) (A 0))) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C (A 0) (A 510)))))))
noncomputable def x678 : Noun := link_no_info% C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 16777215)))) (C (A 9) (C (A 764) (C (A 10) (C (C (A 6) (C (A 0) (A 250))) (C (A 0) (A 2)))))))) Pill.comp.hc5808a113229)) (C (A 6) (C Pill.comp.hea6e60cb1a1d (C (C (A 6) x676) (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 24540) (C (A 0) (A 63)))) Pill.comp.h50171f255803)) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x677))) (C (C (C (A 1) (A 0)) (C (C (A 1) (A 0)) (C (A 0) (A 5)))) (C (A 0) (A 254)))))))))
noncomputable def n45 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n0 30) (Nomm.n0 505)) (Nomm.n0 0) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 7171938) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.comp.emit.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2147419151942586036067) (C (C (A 0) (A 524287)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.cons (Nomm.n1 (A 7761773)) (Nomm.cons (Nomm.n0 30) (Nomm.n0 505))) (Nomm.n1 (A 0)))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 7368552))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.n0 14))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 1).fol) (some (Prod.mk (bellAt store table 1) (Prod.mk none Sock.dunno)))))))
noncomputable def n46 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 2047) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 7171938) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.comp.emit.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2147419151942586036067) (C (C (A 0) (A 524287)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.cons (Nomm.n1 (A 6579560)) (Nomm.cons (Nomm.n0 510) (Nomm.n0 14))) (Nomm.cons (Nomm.cons (Nomm.n1 (A 7102836)) (Nomm.cons (Nomm.n0 510) (Nomm.n0 30))) (Nomm.n1 (A 0))))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 7368552))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.n0 6))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 1).fol) (some (Prod.mk (bellAt store table 1) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1))
noncomputable def n47 : Nomm := (Nomm.n7 (Nomm.n10 16382 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4095) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 7171938) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.comp.emit.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2147419151942586036067) (C (C (A 0) (A 524287)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n1 (A 7433315)) (Nomm.cons (Nomm.n0 1022) (Nomm.cons (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 2)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 510)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 1).fol) (some (Prod.mk (bellAt store table 1) (Prod.mk none Sock.dunno))))))))
noncomputable def n48 : Nomm := (Nomm.n7 n46 n47)
noncomputable def n49 : Nomm := (Nomm.n7 (Nomm.n0 1) n48)
noncomputable def n50 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n49)
noncomputable def n51 : Nomm := (Nomm.n7 (Nomm.n10 8190 (Nomm.n0 5) (Nomm.n0 1)) n50)
noncomputable def n52 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 252 (Nomm.n0 4088) (Nomm.n10 30 (Nomm.n0 6) (Nomm.n10 6 (Nomm.n0 2) (Nomm.n0 15)))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 5).fol) (some (Prod.mk (bellAt store table 5) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) n51)
noncomputable def n53 : Nomm := (Nomm.n7 (Nomm.n0 1) n52)
noncomputable def n54 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n53)
noncomputable def n55 : Nomm := (Nomm.n7 (Nomm.n10 4094 (Nomm.n0 5) (Nomm.n0 1)) n54)
noncomputable def n56 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 252 (Nomm.n0 2041) (Nomm.n10 30 (Nomm.n0 6) (Nomm.n0 7))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 5).fol) (some (Prod.mk (bellAt store table 5) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) n55)
noncomputable def n57 : Nomm := (Nomm.n7 (Nomm.n0 1) n56)
noncomputable def n58 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n57)
noncomputable def n59 : Nomm := (Nomm.n7 (Nomm.n10 2046 (Nomm.n0 5) (Nomm.n0 1)) n58)
noncomputable def n60 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n0 12) (Nomm.n10 2 (Nomm.n4 (Nomm.n0 12)) (Nomm.n0 6)))))) (Nomm.n0 1)) n59)
noncomputable def n61 : Nomm := (Nomm.n7 (Nomm.n0 1) n60)
noncomputable def n62 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n61)
noncomputable def n63 : Nomm := (Nomm.n7 (Nomm.n10 1022 (Nomm.n0 5) (Nomm.n0 1)) n62)
noncomputable def n64 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n0 12) (Nomm.n10 2 (Nomm.n4 (Nomm.n0 12)) (Nomm.n0 6)))))) (Nomm.n0 1)) n63)
noncomputable def n65 : Nomm := (Nomm.n7 (Nomm.n0 1) n64)
noncomputable def n66 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n5 (Nomm.n0 510) (Nomm.n0 16370)) (Nomm.n0 0) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 2047) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 7171938) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.comp.emit.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2147419151942586036067) (C (C (A 0) (A 524287)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.cons (Nomm.n1 (A 6579560)) (Nomm.cons (Nomm.n0 510) (Nomm.n0 14))) (Nomm.cons (Nomm.cons (Nomm.n1 (A 7102836)) (Nomm.cons (Nomm.n0 510) (Nomm.n0 30))) (Nomm.cons (Nomm.cons (Nomm.n1 (A 7761773)) (Nomm.cons (Nomm.n0 510) (Nomm.n0 16370))) (Nomm.n1 (A 0)))))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 7368552))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.n0 6))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 1).fol) (some (Prod.mk (bellAt store table 1) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 1))
noncomputable def n67 : Nomm := (Nomm.n7 (Nomm.n10 16382 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4095) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 7171938) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.comp.emit.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2147419151942586036067) (C (C (A 0) (A 524287)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n1 (A 7433315)) (Nomm.cons (Nomm.n0 1022) (Nomm.cons (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 2)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 510)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 1).fol) (some (Prod.mk (bellAt store table 1) (Prod.mk none Sock.dunno))))))))
noncomputable def n68 : Nomm := (Nomm.n7 n66 n67)
noncomputable def n69 : Nomm := (Nomm.n7 (Nomm.n0 1) n68)
noncomputable def n70 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n69)
noncomputable def n71 : Nomm := (Nomm.n7 (Nomm.n10 8190 (Nomm.n0 5) (Nomm.n0 1)) n70)
noncomputable def n72 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 252 (Nomm.n0 16358) (Nomm.n10 30 (Nomm.n0 6) (Nomm.n10 6 (Nomm.n0 2) (Nomm.n0 15)))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 5).fol) (some (Prod.mk (bellAt store table 5) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) n71)
noncomputable def n73 : Nomm := (Nomm.n7 (Nomm.n0 1) n72)
noncomputable def n74 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n73)
noncomputable def n75 : Nomm := (Nomm.n7 (Nomm.n10 4094 (Nomm.n0 5) (Nomm.n0 1)) n74)
noncomputable def n76 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 252 (Nomm.n0 8167) (Nomm.n10 30 (Nomm.n0 6) (Nomm.n0 7))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 5).fol) (some (Prod.mk (bellAt store table 5) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) n75)
noncomputable def n77 : Nomm := (Nomm.n7 (Nomm.n0 1) n76)
noncomputable def n78 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n77)
noncomputable def n79 : Nomm := (Nomm.n7 (Nomm.n10 2046 (Nomm.n0 5) (Nomm.n0 1)) n78)
noncomputable def n80 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n0 12) (Nomm.n10 2 (Nomm.n4 (Nomm.n0 12)) (Nomm.n0 6)))))) (Nomm.n0 1)) n79)
noncomputable def n81 : Nomm := (Nomm.n7 (Nomm.n0 1) n80)
noncomputable def n82 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n81)
noncomputable def n83 : Nomm := (Nomm.n7 (Nomm.n10 1022 (Nomm.n0 5) (Nomm.n0 1)) n82)
noncomputable def n84 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n0 12) (Nomm.n10 2 (Nomm.n4 (Nomm.n0 12)) (Nomm.n0 6)))))) (Nomm.n0 1)) n83)
noncomputable def n85 : Nomm := (Nomm.n7 (Nomm.n0 1) n84)
noncomputable def n86 : Nomm := (Nomm.n11d 1936945012 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 504)) n85 (store.env 893))
noncomputable def n87 : Nomm := (Nomm.n6 (Nomm.n3 (Nomm.n0 504)) n65 n86)
noncomputable def n88 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 504)) n45 n87)
noncomputable def n89 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 504)) (Nomm.n11d 1851876717 (Nomm.n1 (A 2057427070488563480409969549402476)) (Nomm.n0 0) (store.env 2)) n88)
noncomputable def x679 : Noun := link_no_info% C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))) (C (C (A 7) (C (C (A 0) (A 3)) (C (C (C (A 1) (A 7761773)) (C (C (A 0) (A 30)) (C (A 0) (A 505)))) (C (A 1) (A 0))))) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 7368552)))) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))) (C (A 0) (A 14))))))
noncomputable def x680 : Noun := link_no_info% C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))) (C (C (A 7) (C (C (A 0) (A 3)) (C (C (C (A 1) (A 6579560)) (C (C (A 0) (A 510)) (C (A 0) (A 14)))) (C (C (C (A 1) (A 7102836)) (C (C (A 0) (A 510)) (C (A 0) (A 30)))) (C (A 1) (A 0)))))) Pill.comp.h62e54a35083e))) (C (A 0) (A 2)))
noncomputable def x681 : Noun := link_no_info% C (A 7) (C (C (A 10) (C (C (A 8190) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 682) (C (A 0) (A 2047)))) (C (A 9) (C (A 2) x680)))))) Pill.comp.hce21b981e1a5)))))))
noncomputable def x682 : Noun := link_no_info% C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 252) (C (A 0) (A 2041))) (C (A 10) (C (C (A 30) (C (A 0) (A 6))) (C (A 0) (A 7)))))))))) (C (A 7) (C (C (A 10) (C (C (A 4094) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 252) (C (A 0) (A 4088))) Pill.comp.hde8ab2399235)))))) x681))))))))
noncomputable def x683 : Noun := link_no_info% C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 47871) (C (A 0) (A 255)))))) (C (A 7) (C (C (A 10) (C (C (A 2046) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x682)))))))))))
noncomputable def x684 : Noun := link_no_info% C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))) (C (C (A 7) (C (C (A 0) (A 3)) (C (C (C (A 1) (A 6579560)) (C (C (A 0) (A 510)) (C (A 0) (A 14)))) (C (C (C (A 1) (A 7102836)) (C (C (A 0) (A 510)) (C (A 0) (A 30)))) (C (C (C (A 1) (A 7761773)) (C (C (A 0) (A 510)) (C (A 0) (A 16370)))) (C (A 1) (A 0))))))) Pill.comp.h62e54a35083e)
noncomputable def x685 : Noun := link_no_info% C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 0) (A 510)) (C (A 0) (A 16370)))) (C (C (A 0) (A 0)) (C (A 8) (C (C (A 9) (C (A 682) (C (A 0) (A 2047)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) x684) (C (A 0) (A 2))))))))))))) Pill.comp.hce21b981e1a5)))
noncomputable def x686 : Noun := link_no_info% C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 252) (C (A 0) (A 16358))) Pill.comp.hde8ab2399235)))))) (C (A 7) (C (C (A 10) (C (C (A 8190) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) x685))))))))
noncomputable def x687 : Noun := link_no_info% C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 252) (C (A 0) (A 8167))) (C (A 10) (C (C (A 30) (C (A 0) (A 6))) (C (A 0) (A 7)))))))))) (C (A 7) (C (C (A 10) (C (C (A 4094) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) x686)))))))
noncomputable def x688 : Noun := link_no_info% C (C (A 10) (C (C (A 1022) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 47871) (C (A 0) (A 255)))))) (C (A 7) (C (C (A 10) (C (C (A 2046) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) x687)))))))))
noncomputable def x689 : Noun := link_no_info% C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 47871) (C (A 0) (A 127)))))) (C (A 7) (C (C (A 10) (C (C (A 1022) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) x683))))))) (C (A 11) (C (C (A 1936945012) (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 504))))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 47871) (C (A 0) (A 127)))))) (C (A 7) x688)))))))
noncomputable def x690 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 504)))) (C (C (A 6) (C (C (A 5) (C (C (A 0) (A 30)) (C (A 0) (A 505)))) (C (C (A 0) (A 0)) (C (A 8) (C (C (A 9) (C (A 682) (C (A 0) (A 127)))) (C (A 9) (C (A 2) (C (A 10) (C x679 (C (A 0) (A 2))))))))))) (C (A 6) (C (C (A 3) (C (A 0) (A 504))) x689)))
noncomputable def x691 : Noun := link_no_info% C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 504)))) (C (C (C (A 0) (A 6)) (C (A 0) (A 510))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 504)))) (C (C (A 11) (C (C (A 1851876717) (C (A 1) (A 2057427070488563480409969549402476))) (C (A 0) (A 0)))) (C (A 6) x690)))))))
noncomputable def x692 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 12)))) (C (C (A 0) (A 13)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 12)))) (C (C (A 0) (A 26)) (C (A 11) (C (C (A 1936945012) (C (A 1) (A 0))) (C (A 11) (C (C (A 1851876717) (C (A 1) (A 2280460156784978665908828548065399))) (C (A 0) (A 0))))))))))
noncomputable def x693 : Noun := link_no_info% C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 125)) (C (A 7) (C (C (A 0) (A 3)) (C (A 7) (C (C (A 0) (A 3)) (C (C (C (A 1) (A 7237475)) (C (C (A 8) (C (C (A 0) (A 6)) Pill.comp.h2ea7983ea251)) (C (C (A 8) (C (C (A 0) (A 6)) Pill.comp.hfbe169f1d98a)) (C (A 0) (A 2))))) (C (A 1) (A 0))))))))) (C (A 0) (A 2))))
noncomputable def x694 : Noun := link_no_info% C (C (C (A 1) (A 1752461154)) (C (C (A 0) (A 2)) (C (C (A 0) (A 60)) (C (A 0) (A 28))))) (C (A 8) (C (C (A 9) (C (A 12515316) (C (A 0) (A 67108863)))) (C (A 8) (C (C (A 0) (A 2)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 253)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 0) (A 2)) (C (A 9) x693))))))) (C (A 0) (A 2))))))))))
noncomputable def x695 : Noun := link_no_info% C (C (A 8) (C (C (A 1) (C (A 1701736302) (A 0))) (C (C (A 1) (C (A 6) x692)) (C (A 0) (A 1))))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 47871) (C (A 0) (A 63)))))) (C (A 7) (C (C (A 10) (C (C (A 510) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C x694 (C (A 0) (A 510)))))))))))
noncomputable def x696 : Noun := link_no_info% C (C (A 10) (C (C (A 62) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C Pill.comp.h147bb9e59927 (C (A 7) (C (C (A 10) (C (C (A 126) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 8) x695)))))))))))
noncomputable def x697 : Noun := link_no_info% C (C (C (C (A 0) (A 6)) (C (A 1) (A 0))) (C (A 0) (A 30))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 12)))) (C (C (C (C (A 0) (A 6)) (C (A 1) (A 0))) (C (A 0) (A 30))) (C (A 11) (C (C (A 1936945012) (C (A 3) (C (A 0) (A 12)))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C Pill.comp.h08b036caf169 (C (A 7) x696))))))))))
noncomputable def x698 : Noun := link_no_info% C (C (A 11) (C (C (A 1851876717) (C (A 1) (A 526661876192685206878570650948036727))) (C (A 0) (A 0)))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 12)))) (C (C (A 11) (C (C (A 1851876717) (C (A 1) (A 2057427070488563480409969549402476))) (C (A 0) (A 0)))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 12)))) x697)))))
noncomputable def n110 : Nomm := (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 31) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 12)))) x698))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 124) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 9).fol) (some (Prod.mk (bellAt store table 9) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 254 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.cons (Nomm.cons (Nomm.n0 4) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 33554431) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.weld.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1684825463) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 30) (Nomm.n0 13)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 21).fol) (some (Prod.mk (bellAt store table 21) (Prod.mk none Sock.dunno))))))) (Nomm.n0 254))))))
noncomputable def n111 : Nomm := (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 30 (Nomm.cons (Nomm.n0 120) (Nomm.n0 990)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 7).fol) (some (Prod.mk (bellAt store table 7) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 254 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 30 (Nomm.cons (Nomm.n0 249) (Nomm.n0 2015)) (Nomm.n10 6 (Nomm.n0 5) (Nomm.n0 3))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 7).fol) (some (Prod.mk (bellAt store table 7) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 510 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.cons (Nomm.cons (Nomm.cons (Nomm.n0 12) (Nomm.n0 4)) (Nomm.n0 5)) (Nomm.n0 510))))))))))
noncomputable def n112 : Nomm := (Nomm.n11d 1936945012 (Nomm.n3 (Nomm.n0 122)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 30 (Nomm.cons (Nomm.n0 120) (Nomm.n0 122)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 7).fol) (some (Prod.mk (bellAt store table 7) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 254 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 30 (Nomm.cons (Nomm.n0 249) (Nomm.n0 251)) (Nomm.n10 6 (Nomm.n0 5) (Nomm.n0 3))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 7).fol) (some (Prod.mk (bellAt store table 7) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 510 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.cons (Nomm.cons (Nomm.cons (Nomm.n0 12) (Nomm.n0 4)) (Nomm.n0 5)) (Nomm.n0 510)))))))))) (store.env 1546))
noncomputable def n113 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 122)) n111 n112)
noncomputable def n114 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 122)) (Nomm.n1 (A 0)) (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 122))) n110 n113)
noncomputable def n115 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 122)) (Nomm.cons (Nomm.cons (Nomm.n0 60) (Nomm.n0 6)) (Nomm.n0 126)) n114)
noncomputable def n116 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 2) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 253) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n0 2) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 125) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.cons (Nomm.n1 (A 7237475)) (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n0 6) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 124) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 12)) (Nomm.n0 13) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 12)) (Nomm.n0 26) (Nomm.n11d 1936945012 (Nomm.n1 (A 0)) (Nomm.n11d 1851876717 (Nomm.n1 (A 2280460156784978665908828548065399)) (Nomm.n0 0) (store.env 2)) (store.env 1094))))))) (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n0 6) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 60) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 12)) (Nomm.n0 13) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 12)) (Nomm.n0 26) (Nomm.n11d 1936945012 (Nomm.n1 (A 0)) (Nomm.n11d 1851876717 (Nomm.n1 (A 2280460156784978665908828548065399)) (Nomm.n0 0) (store.env 2)) (store.env 1094))))))) (Nomm.n0 2)))) (Nomm.n1 (A 0)))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 21).fol) (some (Prod.mk (bellAt store table 21) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 21).fol) (some (Prod.mk (bellAt store table 21) (Prod.mk none Sock.dunno))))))
noncomputable def n117 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 67108863) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.weld.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1684825463) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) n116)
noncomputable def n118 : Nomm := (Nomm.cons (Nomm.cons (Nomm.n1 (A 1752461154)) (Nomm.cons (Nomm.n0 2) (Nomm.cons (Nomm.n0 60) (Nomm.n0 28)))) n117)
noncomputable def n119 : Nomm := (Nomm.cons n118 (Nomm.n0 510))
noncomputable def n120 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n119)
noncomputable def n121 : Nomm := (Nomm.n7 (Nomm.n10 510 (Nomm.n0 5) (Nomm.n0 1)) n120)
noncomputable def n122 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n0 12) (Nomm.n10 2 (Nomm.n4 (Nomm.n0 12)) (Nomm.n0 6)))))) (Nomm.n0 1)) n121)
noncomputable def n123 : Nomm := (Nomm.n7 (Nomm.n0 1) n122)
noncomputable def n124 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) x692)) (Nomm.n0 1))) (Nomm.n0 1)) n123)
noncomputable def n125 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n124)
noncomputable def n126 : Nomm := (Nomm.n7 (Nomm.n10 126 (Nomm.n0 5) (Nomm.n0 1)) n125)
noncomputable def n127 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 29) (Nomm.n0 3)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 9).fol) (some (Prod.mk (bellAt store table 9) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) n126)
noncomputable def n128 : Nomm := (Nomm.n7 (Nomm.n0 1) n127)
noncomputable def n129 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n128)
noncomputable def n130 : Nomm := (Nomm.n7 (Nomm.n10 62 (Nomm.n0 5) (Nomm.n0 1)) n129)
noncomputable def n131 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 12) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 9).fol) (some (Prod.mk (bellAt store table 9) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) n130)
noncomputable def n132 : Nomm := (Nomm.n7 (Nomm.n0 1) n131)
noncomputable def n133 : Nomm := (Nomm.n11d 1936945012 (Nomm.n3 (Nomm.n0 12)) n132 (store.env 1168))
noncomputable def n134 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 12)) (Nomm.cons (Nomm.cons (Nomm.n0 6) (Nomm.n1 (A 0))) (Nomm.n0 30)) n133)
noncomputable def n135 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 12)) (Nomm.cons (Nomm.cons (Nomm.n0 6) (Nomm.n1 (A 0))) (Nomm.n0 30)) n134)
noncomputable def n136 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 12)) (Nomm.n11d 1851876717 (Nomm.n1 (A 2057427070488563480409969549402476)) (Nomm.n0 0) (store.env 2)) n135)
noncomputable def x699 : Noun := link_no_info% C (C (A 10) (C (C (A 510) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 14) (C (A 8) (C (C (A 9) (C (A 2398) (C (A 0) (A 134217727)))) Pill.comp.hde8f0ee2c325))) (C (A 10) (C (C (A 6) (C (C (A 0) (A 2)) (C (A 0) (A 14)))) (C (A 0) (A 3))))))))))
noncomputable def x700 : Noun := link_no_info% C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 14)))) (C (C (C (A 8) (C (C (A 9) (C (A 3128703) (C (A 0) (A 33554431)))) Pill.comp.hc5808a113229)) (C (A 0) (A 254))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 47871) (C (A 0) (A 63)))))) (C (A 7) x699)))))))
noncomputable def n139 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 6) (Nomm.cons (Nomm.n0 1002) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 33554431) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.scag.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1734435699) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 30) (Nomm.n0 507)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 25).fol) (some (Prod.mk (bellAt store table 25) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 15)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 13).fol) (some (Prod.mk (bellAt store table 13) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n140 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 6) (Nomm.cons (Nomm.n0 2027) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 67108863) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.slag.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1734438003) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 62) (Nomm.n0 1019)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 26).fol) (some (Prod.mk (bellAt store table 26) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 31)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 13).fol) (some (Prod.mk (bellAt store table 13) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 1022 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.cons (Nomm.cons (Nomm.cons (Nomm.n1 (A 7103843)) (Nomm.n0 508)) (Nomm.cons (Nomm.cons (Nomm.n1 (A 6579560)) (Nomm.cons (Nomm.n0 508) (Nomm.n0 30))) (Nomm.cons (Nomm.cons (Nomm.n1 (A 7102836)) (Nomm.cons (Nomm.n0 508) (Nomm.n0 14))) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 134217727) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.weld.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1684825463) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 14) (Nomm.n0 6)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 21).fol) (some (Prod.mk (bellAt store table 21) (Prod.mk none Sock.dunno))))))))) (Nomm.n0 1022)))))
noncomputable def n141 : Nomm := (Nomm.n7 (Nomm.n0 1) n140)
noncomputable def n142 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n141)
noncomputable def n143 : Nomm := (Nomm.n7 (Nomm.n10 510 (Nomm.n0 5) (Nomm.n0 1)) n142)
noncomputable def n144 : Nomm := (Nomm.n7 n139 n143)
noncomputable def n145 : Nomm := (Nomm.n7 (Nomm.n0 1) n144)
noncomputable def n146 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n145)
noncomputable def n147 : Nomm := (Nomm.n7 (Nomm.n10 254 (Nomm.n0 5) (Nomm.n0 1)) n146)
noncomputable def n148 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 31) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n0 12) (Nomm.n10 2 (Nomm.n4 (Nomm.n0 12)) (Nomm.n0 6)))))) (Nomm.n0 1)) n147)
noncomputable def n149 : Nomm := (Nomm.n7 (Nomm.n0 1) n148)
noncomputable def n150 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n149)
noncomputable def n151 : Nomm := (Nomm.n7 (Nomm.n10 126 (Nomm.n0 5) (Nomm.n0 1)) n150)
noncomputable def n152 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n0 12) (Nomm.n10 2 (Nomm.n4 (Nomm.n0 12)) (Nomm.n0 6)))))) (Nomm.n0 1)) n151)
noncomputable def n153 : Nomm := (Nomm.n7 (Nomm.n0 1) n152)
noncomputable def n154 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 1) (A 1)) Pill.nha70461879b8f)))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 234) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 10).fol) (some (Prod.mk (bellAt store table 10) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) n153)
noncomputable def x701 : Noun := link_no_info% C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (C (C (C (A 1) (A 7103843)) (C (A 0) (A 508))) (C (C (C (A 1) (A 6579560)) (C (C (A 0) (A 508)) (C (A 0) (A 30)))) (C (C (C (A 1) (A 7102836)) (C (C (A 0) (A 508)) (C (A 0) (A 14)))) (C (A 8) (C (C (A 9) (C (A 12515316) (C (A 0) (A 134217727)))) Pill.comp.ha918b67eae27))))) (C (A 0) (A 1022)))
noncomputable def x702 : Noun := link_no_info% C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 6)) (C (C (A 0) (A 2027)) (C (A 8) (C (C (A 9) (C (A 782174) (C (A 0) (A 67108863)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 62)) (C (A 0) (A 1019)))) (C (A 0) (A 2))))))))))) (C (A 0) (A 31)))))))) (C (A 7) (C (C (A 10) (C (C (A 1022) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) x701)))
noncomputable def x703 : Noun := link_no_info% C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 6)) (C (C (A 0) (A 1002)) (C (A 8) (C (C (A 9) (C (A 50061270) (C (A 0) (A 33554431)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 30)) (C (A 0) (A 507)))) (C (A 0) (A 2))))))))))) (C (A 0) (A 15)))))))) (C (A 7) (C (C (A 10) (C (C (A 510) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x702)))))))
noncomputable def x704 : Noun := link_no_info% C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 47871) (C (A 0) (A 31)))))) (C (A 7) (C (C (A 10) (C (C (A 254) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x703)))))))))))
noncomputable def x705 : Noun := link_no_info% C (C (A 8) (C (C (A 9) (C (A 5620) (C (A 0) (A 127)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 234))) (C (A 0) (A 2)))))))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 47871) (C (A 0) (A 15)))))) (C (A 7) (C (C (A 10) (C (C (A 126) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) x704)))))))
noncomputable def n160 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 7171938) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.comp.emit.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2147419151942586036067) (C (C (A 0) (A 524287)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n0 60) (Nomm.n7 (Nomm.n0 3) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 118)) (Nomm.cons (Nomm.n1 (A 7369578)) (Nomm.cons (Nomm.n0 58) (Nomm.n0 119))) (Nomm.cons (Nomm.n1 (A 6714218)) (Nomm.cons (Nomm.n0 58) (Nomm.cons (Nomm.n0 119) (Nomm.n0 237)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 1).fol) (some (Prod.mk (bellAt store table 1) (Prod.mk none Sock.dunno))))))
noncomputable def n161 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 26)))) (C (C (A 6) (C (C (A 3) (C (A 0) (A 27))) (C (C (C (C (C (A 1) (A 7761773)) (C (C (A 0) (A 12)) (C (A 0) (A 54)))) (C (A 1) (A 0))) (C (A 0) (A 30))) (C (A 0) (A 0))))) (C (A 8) x705))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 14) (Nomm.cons (Nomm.n0 30) (Nomm.n0 6))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 13).fol) (some (Prod.mk (bellAt store table 13) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1))
noncomputable def n162 : Nomm := (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 67108863) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.weld.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1684825463) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 2) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 1020) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n0 2) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 1014)) (Nomm.cons (Nomm.n1 (A 7107427)) (Nomm.cons (Nomm.n0 506) (Nomm.cons (Nomm.n0 1015) (Nomm.n0 14)))) (Nomm.cons (Nomm.n1 (A 6714211)) (Nomm.cons (Nomm.n0 506) (Nomm.cons (Nomm.n0 1015) (Nomm.cons (Nomm.n0 14) (Nomm.n0 2029)))))) (Nomm.n1 (A 0))))) (Nomm.n0 14)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 21).fol) (some (Prod.mk (bellAt store table 21) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 21).fol) (some (Prod.mk (bellAt store table 21) (Prod.mk none Sock.dunno)))))))) (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n1 (A 7892836)) (Nomm.cons (Nomm.n0 6) (Nomm.n0 30)))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 1).fol) (some (Prod.mk (bellAt store table 1) (Prod.mk none Sock.dunno)))))
noncomputable def n163 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 7171938) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.comp.emit.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2147419151942586036067) (C (C (A 0) (A 524287)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) n162)
noncomputable def n164 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n163)
noncomputable def n165 : Nomm := (Nomm.n7 (Nomm.n10 510 (Nomm.n0 5) (Nomm.n0 1)) n164)
noncomputable def n166 : Nomm := (Nomm.n7 n161 n165)
noncomputable def n167 : Nomm := (Nomm.n7 (Nomm.n0 1) n166)
noncomputable def n168 : Nomm := (Nomm.n6 (Nomm.n3 (Nomm.n0 2)) n167 (Nomm.n0 0))
noncomputable def n169 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n168)
noncomputable def n170 : Nomm := (Nomm.n7 (Nomm.n10 254 (Nomm.n0 5) (Nomm.n0 1)) n169)
noncomputable def n171 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 31) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 5620) (C (A 0) (A 127)))) Pill.comp.hc5808a113229)) (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) x700) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 12).fol) (some (Prod.mk (bellAt store table 12) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1)) n170)
noncomputable def n172 : Nomm := (Nomm.n7 (Nomm.n0 1) n171)
noncomputable def n173 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n172)
noncomputable def n174 : Nomm := (Nomm.n7 (Nomm.n10 126 (Nomm.n0 5) (Nomm.n0 1)) n173)
noncomputable def n175 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n0 12) (Nomm.n10 2 (Nomm.n4 (Nomm.n0 12)) (Nomm.n0 6)))))) (Nomm.n0 1)) n174)
noncomputable def n176 : Nomm := (Nomm.n7 (Nomm.n0 1) n175)
noncomputable def n177 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 2)) n160 n176)
noncomputable def x706 : Noun := link_no_info% C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))) (C (C (A 0) (A 60)) (C (A 7) (C (C (A 0) (A 3)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 118)))) (C (C (C (A 1) (A 7369578)) (C (C (A 0) (A 58)) (C (A 0) (A 119)))) (C (C (A 1) (A 6714218)) (C (C (A 0) (A 58)) (C (C (A 0) (A 119)) (C (A 0) (A 237)))))))))))
noncomputable def x707 : Noun := link_no_info% C (C (A 0) (A 3)) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 1014)))) (C (C (C (A 1) (A 7107427)) (C (C (A 0) (A 506)) (C (C (A 0) (A 1015)) (C (A 0) (A 14))))) (C (C (A 1) (A 6714211)) (C (C (A 0) (A 506)) (C (C (A 0) (A 1015)) (C (C (A 0) (A 14)) (C (A 0) (A 2029))))))))) (C (A 1) (A 0)))
noncomputable def x708 : Noun := link_no_info% C (C (A 9) (C (A 12515316) (C (A 0) (A 67108863)))) (C (A 8) (C (C (A 0) (A 2)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 1020)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 0) (A 2)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 7) x707))) (C (A 0) (A 14)))) (C (A 0) (A 2)))))))))))) (C (A 0) (A 2))))))))
noncomputable def x709 : Noun := link_no_info% C (A 8) (C (C (A 9) (C (A 682) (C (A 0) (A 127)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 8) x708))) (C (A 7) (C (C (A 0) (A 3)) (C (C (A 1) (A 7892836)) (C (C (A 0) (A 6)) (C (A 0) (A 30))))))))) (C (A 0) (A 2)))))))
noncomputable def x710 : Noun := link_no_info% C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 96255) (C (A 0) (A 63)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 14)) (C (C (A 0) (A 30)) (C (A 0) (A 6))))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 10) (C (C (A 510) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) x709))))
noncomputable def x711 : Noun := link_no_info% C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 12014) (C (A 0) (A 31)))) Pill.comp.hc5808a113229)))) (C (A 7) (C (C (A 10) (C (C (A 254) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 6) (C (C (A 3) (C (A 0) (A 2))) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x710))) (C (A 0) (A 0)))))))))
noncomputable def x712 : Noun := link_no_info% C (C (A 8) (C (C (A 9) (C (A 682) (C (A 0) (A 15)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) x706) (C (A 0) (A 2)))))))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 47871) (C (A 0) (A 15)))))) (C (A 7) (C (C (A 10) (C (C (A 126) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x711)))))))))))
noncomputable def n185 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 4016)) (Nomm.cons (Nomm.cons (Nomm.n0 2008) (Nomm.cons (Nomm.n0 14) (Nomm.n0 6))) (Nomm.n0 254)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n0 12) (Nomm.n10 2 (Nomm.n4 (Nomm.n0 12)) (Nomm.n0 6)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 510 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.cons (Nomm.cons (Nomm.cons (Nomm.n1 (A 1936287860)) (Nomm.n0 2)) (Nomm.cons (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 8112)) (Nomm.n0 30) (Nomm.cons (Nomm.cons (Nomm.n0 2) (Nomm.n0 4056)) (Nomm.n0 30))) (Nomm.n0 14))) (Nomm.n0 510)))))))
noncomputable def n186 : Nomm := (Nomm.cons (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 4016)) (Nomm.n11d 1851876717 (Nomm.n1 (A 2057427070488563480409969549402476)) (Nomm.n0 0) (store.env 2)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 4016)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n0 2008) (Nomm.n0 2008))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 4016)) (Nomm.cons (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 4017)) (Nomm.n1 (C (C (A 1701736302) (A 0)) (C (A 1701736302) (A 0))))) (Nomm.n6 (Nomm.n3 (Nomm.n0 4016)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 2008)) (Nomm.n11d 1936945012 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 4016)) (Nomm.cons (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 8034)) (Nomm.cons (Nomm.n0 16070) (Nomm.n0 16071))) (store.env 1622)))))) (Nomm.n0 1))
noncomputable def n187 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 511) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 12)))) x698))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n0 12) (Nomm.n0 4))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 9).fol) (some (Prod.mk (bellAt store table 9) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1))
noncomputable def n188 : Nomm := (Nomm.n7 (Nomm.n10 4094 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 8)) (Nomm.cons (Nomm.cons (Nomm.cons (Nomm.n0 28) (Nomm.n0 12)) (Nomm.cons (Nomm.n0 26) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 536870911) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.weld.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1684825463) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 2) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 123) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n0 2) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 29) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.cons (Nomm.n1 (A 7761773)) (Nomm.cons (Nomm.n0 18) (Nomm.n0 121))) (Nomm.n1 (A 0)))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 21).fol) (some (Prod.mk (bellAt store table 21) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 21).fol) (some (Prod.mk (bellAt store table 21) (Prod.mk none Sock.dunno))))))))) (Nomm.n0 4094)) (Nomm.n0 0))))
noncomputable def n189 : Nomm := (Nomm.n7 n187 n188)
noncomputable def n190 : Nomm := (Nomm.n7 (Nomm.n0 1) n189)
noncomputable def n191 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 28)) (Nomm.cons (Nomm.cons (Nomm.cons (Nomm.n0 12) (Nomm.n0 4)) (Nomm.cons (Nomm.n0 10) (Nomm.n0 11))) (Nomm.n0 2046)) n190)
noncomputable def n192 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 8)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n0 0) n191)
noncomputable def n193 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n192)
noncomputable def n194 : Nomm := (Nomm.n7 (Nomm.n10 2046 (Nomm.n0 5) (Nomm.n0 1)) n193)
noncomputable def n195 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 2008 (Nomm.n0 27) (Nomm.n10 124 (Nomm.n0 1017) (Nomm.n10 14 (Nomm.n0 10) (Nomm.n10 6 (Nomm.n0 11) (Nomm.n0 7))))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 15).fol) (some (Prod.mk (bellAt store table 15) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) n194)
noncomputable def n196 : Nomm := (Nomm.n7 (Nomm.n0 1) n195)
noncomputable def n197 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n196)
noncomputable def n198 : Nomm := (Nomm.n7 (Nomm.n10 1022 (Nomm.n0 5) (Nomm.n0 1)) n197)
noncomputable def n199 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 2008 (Nomm.n0 10) (Nomm.n10 124 (Nomm.n0 504) (Nomm.n10 14 (Nomm.n0 30) (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 3))))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 15).fol) (some (Prod.mk (bellAt store table 15) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) n198)
noncomputable def n200 : Nomm := (Nomm.n7 (Nomm.n0 1) n199)
noncomputable def n201 : Nomm := (Nomm.n7 n186 n200)
noncomputable def n202 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 4016)) (Nomm.n11d 1851876717 (Nomm.n1 (A 2057427070488563480409969549402476)) (Nomm.n0 0) (store.env 2)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 4016)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n0 12) (Nomm.n10 2 (Nomm.n4 (Nomm.n0 12)) (Nomm.n0 6)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 510 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.cons (Nomm.cons (Nomm.n0 2) (Nomm.cons (Nomm.n0 4056) (Nomm.n0 4056))) (Nomm.n0 510)))))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 4016)) (Nomm.cons (Nomm.cons (Nomm.n0 4017) (Nomm.n1 (C (C (A 1701736302) (A 0)) (C (A 1701736302) (A 0))))) (Nomm.n0 254)) (Nomm.n6 (Nomm.n3 (Nomm.n0 4016)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n0 12) (Nomm.n10 2 (Nomm.n4 (Nomm.n0 12)) (Nomm.n0 6)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 510 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.cons (Nomm.cons (Nomm.n0 2) (Nomm.n0 4056)) (Nomm.n0 510)))))) (Nomm.n11d 1936945012 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 4016)) (Nomm.cons (Nomm.cons (Nomm.n0 8034) (Nomm.cons (Nomm.n0 16070) (Nomm.n0 16071))) (Nomm.n0 254)) (store.env 1775))))))) (Nomm.n0 1))
noncomputable def n203 : Nomm := (Nomm.n7 (Nomm.n10 510 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 2008 (Nomm.n0 10) (Nomm.n10 124 (Nomm.n0 1010) (Nomm.n10 14 (Nomm.n0 30) (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 3))))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 15).fol) (some (Prod.mk (bellAt store table 15) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 1022 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 2008 (Nomm.n0 27) (Nomm.n10 124 (Nomm.n0 2035) (Nomm.n10 14 (Nomm.n0 10) (Nomm.n10 6 (Nomm.n0 11) (Nomm.n0 7))))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 15).fol) (some (Prod.mk (bellAt store table 15) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 2046 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 8)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n0 0) (Nomm.cons (Nomm.cons (Nomm.cons (Nomm.n1 (A 1752461154)) (Nomm.cons (Nomm.n0 28) (Nomm.cons (Nomm.n0 12) (Nomm.n0 4)))) (Nomm.cons (Nomm.n0 10) (Nomm.n0 11))) (Nomm.n0 2046)))))))))))))
noncomputable def n204 : Nomm := (Nomm.n7 n202 n203)
noncomputable def n205 : Nomm := (Nomm.n7 (Nomm.n0 1) n204)
noncomputable def n206 : Nomm := (Nomm.n11d 1936945012 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 248)) n205 (store.env 1841))
noncomputable def n207 : Nomm := (Nomm.n6 (Nomm.n3 (Nomm.n0 248)) n201 n206)
noncomputable def n208 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 248)) n185 n207)
noncomputable def n209 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 248)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 4016)) (Nomm.cons (Nomm.cons (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.cons (Nomm.n0 14) (Nomm.n0 6))) (Nomm.n0 254)) (Nomm.n0 0)) n208)
noncomputable def x713 : Noun := link_no_info% C (C (A 10) (C (C (A 510) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (C (C (C (A 1) (A 1936287860)) (C (A 0) (A 2))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 8112)))) (C (C (A 0) (A 30)) (C (C (C (A 0) (A 2)) (C (A 0) (A 4056))) (C (A 0) (A 30)))))) (C (A 0) (A 14)))) (C (A 0) (A 510)))))
noncomputable def x714 : Noun := link_no_info% C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 4016)))) (C (C (C (C (A 0) (A 2008)) (C (C (A 0) (A 14)) (C (A 0) (A 6)))) (C (A 0) (A 254))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 47871) (C (A 0) (A 63)))))) (C (A 7) x713)))))))) (C (A 6) (C (C (A 3) (C (A 0) (A 248))) Pill.comp.h3ae52d16d58b))
noncomputable def x715 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 248)))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 4016)))) (C (C (C (C (A 1) (C (A 1701736302) (A 0))) (C (C (A 0) (A 14)) (C (A 0) (A 6)))) (C (A 0) (A 254))) (C (A 0) (A 0))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 248)))) x714)))
noncomputable def x716 : Noun := link_no_info% C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 95581) (C (A 0) (A 8191)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 121)) (C (C (A 0) (A 14)) (C (A 7) (C (C (A 0) (A 3)) (C (C (A 0) (A 56)) (C (A 0) (A 30)))))))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 10) (C (C (A 65534) (C (A 0) (A 5))) (C (A 0) (A 1)))) Pill.comp.h895c6f27ac0f))
noncomputable def n214 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 11)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.n1 (A 1)))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))) (Nomm.cons (Nomm.n0 1007) (Nomm.n0 254)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 7171938) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.comp.emit.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2147419151942586036067) (C (C (A 0) (A 524287)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n0 27) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 7368552))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.n0 2031))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 1).fol) (some (Prod.mk (bellAt store table 1) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 1))
noncomputable def n215 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 67108863) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 4192958) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.get.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7628135) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 131039) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 19).fol) (some (Prod.mk (bellAt store table 19) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n216 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1701736302) (A 0)) (C (A 0) (C (A 1) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 1) (A 1)) (C (A 8) (C (C (A 1) (C (A 8) x678)) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 60) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.n0 524222))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 4).fol) (some (Prod.mk (bellAt store table 4) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1))
noncomputable def n217 : Nomm := (Nomm.n7 (Nomm.n10 2046 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 511) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (C (A 1) (A 0)) (C (A 0) (A 0))) (C (A 0) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 0) (A 63487)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) x712))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 26) (Nomm.cons (Nomm.n0 524255) (Nomm.cons (Nomm.n0 14) (Nomm.n0 27)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 14).fol) (some (Prod.mk (bellAt store table 14) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 4094 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n0 250) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 62) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 14)))) (C (C (C (A 0) (A 6)) (C (A 0) (A 32766))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x716))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 16).fol) (some (Prod.mk (bellAt store table 16) (Prod.mk none Sock.dunno))))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 8190 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.cons (Nomm.cons (Nomm.n1 (A 1954047342)) (Nomm.cons (Nomm.cons (Nomm.cons (Nomm.n0 252) (Nomm.n1 (A 0))) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 2)))) (Nomm.n0 8190))))))))))))
noncomputable def n218 : Nomm := (Nomm.n7 n216 n217)
noncomputable def n219 : Nomm := (Nomm.n7 (Nomm.n0 1) n218)
noncomputable def n220 : Nomm := (Nomm.n7 n215 n219)
noncomputable def n221 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n1 (A 1)))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))) (Nomm.cons (Nomm.cons (Nomm.n1 (A 1954047342)) (Nomm.cons (Nomm.cons (Nomm.cons (Nomm.n0 12) (Nomm.n1 (A 0))) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 2)))) (Nomm.n0 510)) n220)
noncomputable def n222 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n221)
noncomputable def n223 : Nomm := (Nomm.n7 (Nomm.n10 510 (Nomm.n0 5) (Nomm.n0 1)) n222)
noncomputable def n224 : Nomm := (Nomm.n7 n214 n223)
noncomputable def n225 : Nomm := (Nomm.n7 (Nomm.n0 1) n224)
noncomputable def n226 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n225)
noncomputable def n227 : Nomm := (Nomm.n7 (Nomm.n10 254 (Nomm.n0 5) (Nomm.n0 1)) n226)
noncomputable def n228 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 248)))) (C (C (A 11) (C (C (A 1851876717) (C (A 1) (A 2057427070488563480409969549402476))) (C (A 0) (A 0)))) (C (A 6) x715))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 15).fol) (some (Prod.mk (bellAt store table 15) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1)) n227)
noncomputable def n229 : Nomm := (Nomm.n7 (Nomm.n0 1) n228)
noncomputable def n230 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) n229)

attribute [link_gen] n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14 n15 n16 n17 n18 n19 n20
attribute [link_gen] n21 n22 n23 n24 n25 n26 n27 n28 n29 n30 n31 n32 n33 n45 n46 n47 n48 n49 n50 n51
attribute [link_gen] n52 n53 n54 n55 n56 n57 n58 n59 n60 n61 n62 n63 n64 n65 n66 n67 n68 n69 n70 n71
attribute [link_gen] n72 n73 n74 n75 n76 n77 n78 n79 n80 n81 n82 n83 n84 n85 n86 n87 n88 n89 n110 n111
attribute [link_gen] n112 n113 n114 n115 n116 n117 n118 n119 n120 n121 n122 n123 n124 n125 n126 n127 n128 n129 n130 n131
attribute [link_gen] n132 n133 n134 n135 n136 n139 n140 n141 n142 n143 n144 n145 n146 n147 n148 n149 n150 n151 n152 n153
attribute [link_gen] n154 n160 n161 n162 n163 n164 n165 n166 n167 n168 n169 n170 n171 n172 n173 n174 n175 n176 n177 n185
attribute [link_gen] n186 n187 n188 n189 n190 n191 n192 n193 n194 n195 n196 n197 n198 n199 n200 n201 n202 n203 n204 n205
attribute [link_gen] n206 n207 n208 n209 n214 n215 n216 n217 n218 n219 n220 n221 n222 n223 n224 n225 n226 n227 n228 n229
attribute [link_gen] n230

/-- The row of `s6/comp/$/emir/$`. -/
noncomputable abbrev «s6/comp/$/emir/$».row : Row := row0

theorem «s6/comp/$/emir/$».row_at : table.get 0 = some «s6/comp/$/emir/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/emir/$`, as the dump has it. -/
noncomputable def «s6/comp/$/emir/$».nomm : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n1 (A 1)))) (Nomm.n0 30) (Nomm.n10 62 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 2014) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.put.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7632240) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 28) (Nomm.n0 29)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 18).fol) (some (Prod.mk (bellAt store table 18) (Prod.mk none Sock.dunno)))))) (Nomm.n0 30)))

theorem «s6/comp/$/emir/$».nomm_eq : nommOf store table «s6/comp/$/emir/$».row.c = «s6/comp/$/emir/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/emir/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/emir/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/emir/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/emir/$».row.f) = nommG lib gul t x «s6/comp/$/emir/$».nomm :=
  «s6/comp/$/emir/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/emir/$».row_at row0_checked gul t hx

/-- the formula of row 0: s6/comp/$/emir/$ -/
noncomputable def formula0 : Noun := Pill.comp.emir.battery

@[link_gen] theorem bell0_formula : (bellAt store table 0).fol = formula0 := by kernel_rfl

/-- the formula of row 18: None -/
noncomputable def formula18 : Noun := Pill.by.put.battery

@[link_gen] theorem bell18_formula : (bellAt store table 18).fol = formula18 := by kernel_rfl

/-- The row of `s6/comp/$/emit/$`. -/
noncomputable abbrev «s6/comp/$/emit/$».row : Row := row1

theorem «s6/comp/$/emit/$».row_at : table.get 1 = some «s6/comp/$/emit/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/emit/$`, as the dump has it. -/
noncomputable def «s6/comp/$/emit/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n0 26) (Nomm.n10 6 (Nomm.n4 (Nomm.n0 26)) (Nomm.n0 6)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 62 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.cons (Nomm.n0 2) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 0) (C (A 7171938) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.comp.emir.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2110525663795166932835) (C (C (A 0) (A 524287)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 6) (Nomm.n0 30)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno)))))))))))

theorem «s6/comp/$/emit/$».nomm_eq : nommOf store table «s6/comp/$/emit/$».row.c = «s6/comp/$/emit/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/emit/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/emit/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/emit/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/emit/$».row.f) = nommG lib gul t x «s6/comp/$/emit/$».nomm :=
  «s6/comp/$/emit/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/emit/$».row_at row1_checked gul t hx

/-- the formula of row 1: s6/comp/$/emit/$ -/
noncomputable def formula1 : Noun := Pill.comp.emit.battery

@[link_gen] theorem bell1_formula : (bellAt store table 1).fol = formula1 := by kernel_rfl

/-- The row of `s6/comp/$/need-has-none/$`. -/
noncomputable abbrev «s6/comp/$/need-has-none/$».row : Row := row2

theorem «s6/comp/$/need-has-none/$».row_at : table.get 2 = some «s6/comp/$/need-has-none/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/need-has-none/$`, as the dump has it. -/
noncomputable def «s6/comp/$/need-has-none/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 12)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 12)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 12)) (Nomm.n1 (A 0)) (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 12)))) (Nomm.n1 (A 1)) (Nomm.n6 (Nomm.n7 (Nomm.n10 6 (Nomm.n0 12) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno))))) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n7 (Nomm.n10 6 (Nomm.n0 13) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno))))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))))))

theorem «s6/comp/$/need-has-none/$».nomm_eq : nommOf store table «s6/comp/$/need-has-none/$».row.c = «s6/comp/$/need-has-none/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/need-has-none/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/need-has-none/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/need-has-none/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/need-has-none/$».row.f) = nommG lib gul t x «s6/comp/$/need-has-none/$».nomm :=
  «s6/comp/$/need-has-none/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/need-has-none/$».row_at row2_checked gul t hx

/-- the formula of row 2: s6/comp/$/need-has-none/$ -/
noncomputable def formula2 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 6) x667))))

@[link_gen] theorem bell2_formula : (bellAt store table 2).fol = formula2 := by kernel_rfl

/-- The row of `s6/comp/$/soft-cons/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/soft-cons/$/^0/$».row : Row := row3

theorem «s6/comp/$/soft-cons/$/^0/$».row_at : table.get 3 = some «s6/comp/$/soft-cons/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-cons/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-cons/$/^0/$».nomm : Nomm := (Nomm.n7 n1 n33)

theorem «s6/comp/$/soft-cons/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/soft-cons/$/^0/$».row.c = «s6/comp/$/soft-cons/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-cons/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-cons/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-cons/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-cons/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/soft-cons/$/^0/$».nomm :=
  «s6/comp/$/soft-cons/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-cons/$/^0/$».row_at row3_checked gul t hx

/-- the formula of row 3: s6/comp/$/soft-cons/$/^0/$ -/
noncomputable def formula3 : Noun := (C (A 8) x678)

@[link_gen] theorem bell3_formula : (bellAt store table 3).fol = formula3 := by kernel_rfl

/-- the formula of row 19: None -/
noncomputable def formula19 : Noun := Pill.by.get.battery

@[link_gen] theorem bell19_formula : (bellAt store table 19).fol = formula19 := by kernel_rfl

/-- the formula of row 20: s16/peg/$ -/
noncomputable def formula20 : Noun := Pill.peg.battery

@[link_gen] theorem bell20_formula : (bellAt store table 20).fol = formula20 := by kernel_rfl

/-- the formula of row 21: s15/weld/$ -/
noncomputable def formula21 : Noun := Pill.weld.battery

@[link_gen] theorem bell21_formula : (bellAt store table 21).fol = formula21 := by kernel_rfl

/-- The row of `s6/comp/$/soft-cons/$`. -/
noncomputable abbrev «s6/comp/$/soft-cons/$».row : Row := row4

theorem «s6/comp/$/soft-cons/$».row_at : table.get 4 = some «s6/comp/$/soft-cons/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-cons/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-cons/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 1)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 8) x678)) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 3).fol) (some (Prod.mk (bellAt store table 3) (Prod.mk none Sock.dunno)))))))

theorem «s6/comp/$/soft-cons/$».nomm_eq : nommOf store table «s6/comp/$/soft-cons/$».row.c = «s6/comp/$/soft-cons/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-cons/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-cons/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-cons/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-cons/$».row.f) = nommG lib gul t x «s6/comp/$/soft-cons/$».nomm :=
  «s6/comp/$/soft-cons/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-cons/$».row_at row4_checked gul t hx

/-- the formula of row 4: s6/comp/$/soft-cons/$ -/
noncomputable def formula4 : Noun := (C (A 8) (C (C (A 1) (A 1)) (C (A 8) (C (C (A 1) (C (A 8) x678)) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))

@[link_gen] theorem bell4_formula : (bellAt store table 4).fol = formula4 := by kernel_rfl

/-- The row of `s6/comp/$/mono-try-call/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/mono-try-call/$/^0/$».row : Row := row5

theorem «s6/comp/$/mono-try-call/$/^0/$».row_at : table.get 5 = some «s6/comp/$/mono-try-call/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/mono-try-call/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/mono-try-call/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 504)) (Nomm.cons (Nomm.n0 6) (Nomm.n0 510)) n89)

theorem «s6/comp/$/mono-try-call/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/mono-try-call/$/^0/$».row.c = «s6/comp/$/mono-try-call/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/mono-try-call/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/mono-try-call/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/mono-try-call/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/mono-try-call/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/mono-try-call/$/^0/$».nomm :=
  «s6/comp/$/mono-try-call/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/mono-try-call/$/^0/$».row_at row5_checked gul t hx

/-- the formula of row 5: s6/comp/$/mono-try-call/$/^0/$ -/
noncomputable def formula5 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 504)))) (C (C (C (A 0) (A 6)) (C (A 0) (A 510))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 504)))) (C (C (A 11) (C (C (A 1851876717) (C (A 1) (A 2057427070488563480409969549402476))) (C (A 0) (A 0)))) (C (A 6) x690)))))))

@[link_gen] theorem bell5_formula : (bellAt store table 5).fol = formula5 := by kernel_rfl

/-- The row of `s6/comp/$/mono-try-call/$`. -/
noncomputable abbrev «s6/comp/$/mono-try-call/$».row : Row := row6

theorem «s6/comp/$/mono-try-call/$».row_at : table.get 6 = some «s6/comp/$/mono-try-call/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/mono-try-call/$`, as the dump has it. -/
noncomputable def «s6/comp/$/mono-try-call/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 54) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 119) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 122) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 504)))) (C (C (C (A 0) (A 6)) (C (A 0) (A 510))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 504)))) (C (C (A 11) (C (C (A 1851876717) (C (A 1) (A 2057427070488563480409969549402476))) (C (A 0) (A 0)))) (C (A 6) x690)))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 5).fol) (some (Prod.mk (bellAt store table 5) (Prod.mk none Sock.dunno)))))))))

theorem «s6/comp/$/mono-try-call/$».nomm_eq : nommOf store table «s6/comp/$/mono-try-call/$».row.c = «s6/comp/$/mono-try-call/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/mono-try-call/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/mono-try-call/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/mono-try-call/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/mono-try-call/$».row.f) = nommG lib gul t x «s6/comp/$/mono-try-call/$».nomm :=
  «s6/comp/$/mono-try-call/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/mono-try-call/$».row_at row6_checked gul t hx

/-- the formula of row 6: s6/comp/$/mono-try-call/$ -/
noncomputable def formula6 : Noun := (C (A 8) (C (C (A 0) (A 54)) (C (A 8) (C (C (A 0) (A 119)) (C (A 8) (C (C (A 0) (A 122)) (C (A 8) (C x691 (C (A 9) (C (A 2) (C (A 0) (A 1))))))))))))

@[link_gen] theorem bell6_formula : (bellAt store table 6).fol = formula6 := by kernel_rfl

/-- The row of `s6/comp/$/whole-pre/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/whole-pre/$/^0/$».row : Row := row7

theorem «s6/comp/$/whole-pre/$/^0/$».row_at : table.get 7 = some «s6/comp/$/whole-pre/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/whole-pre/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/whole-pre/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n3 (Nomm.n0 120)) n115 (Nomm.cons (Nomm.cons (Nomm.n0 60) (Nomm.n0 6)) (Nomm.n0 126)))

theorem «s6/comp/$/whole-pre/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/whole-pre/$/^0/$».row.c = «s6/comp/$/whole-pre/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/whole-pre/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/whole-pre/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/whole-pre/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/whole-pre/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/whole-pre/$/^0/$».nomm :=
  «s6/comp/$/whole-pre/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/whole-pre/$/^0/$».row_at row7_checked gul t hx

/-- the formula of row 7: s6/comp/$/whole-pre/$/^0/$ -/
noncomputable def formula7 : Noun := (C (A 6) (C (C (A 3) (C (A 0) (A 120))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 122)))) (C (C (C (C (A 0) (A 60)) (C (A 0) (A 6))) (C (A 0) (A 126))) (C (A 6) x195)))) (C (C (C (A 0) (A 60)) (C (A 0) (A 6))) (C (A 0) (A 126))))))

@[link_gen] theorem bell7_formula : (bellAt store table 7).fol = formula7 := by kernel_rfl

/-- the formula of row 9: s6/comp/$/whole-need/$ -/
noncomputable def formula9 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 12)))) x698))

@[link_gen] theorem bell9_formula : (bellAt store table 9).fol = formula9 := by kernel_rfl

/-- The row of `s6/comp/$/whole-pre/$`. -/
noncomputable abbrev «s6/comp/$/whole-pre/$».row : Row := row8

theorem «s6/comp/$/whole-pre/$».row_at : table.get 8 = some «s6/comp/$/whole-pre/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/whole-pre/$`, as the dump has it. -/
noncomputable def «s6/comp/$/whole-pre/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 3) (C (A 0) (A 120))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 122)))) (C (C (C (C (A 0) (A 60)) (C (A 0) (A 6))) (C (A 0) (A 126))) (C (A 6) x195)))) (C (C (C (A 0) (A 60)) (C (A 0) (A 6))) (C (A 0) (A 126))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 7).fol) (some (Prod.mk (bellAt store table 7) (Prod.mk none Sock.dunno)))))))

theorem «s6/comp/$/whole-pre/$».nomm_eq : nommOf store table «s6/comp/$/whole-pre/$».row.c = «s6/comp/$/whole-pre/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/whole-pre/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/whole-pre/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/whole-pre/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/whole-pre/$».row.f) = nommG lib gul t x «s6/comp/$/whole-pre/$».nomm :=
  «s6/comp/$/whole-pre/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/whole-pre/$».row_at row8_checked gul t hx

/-- the formula of row 8: s6/comp/$/whole-pre/$ -/
noncomputable def formula8 : Noun := (C (A 8) (C (C (A 1) (A 0)) (C (A 8) x196)))

@[link_gen] theorem bell8_formula : (bellAt store table 8).fol = formula8 := by kernel_rfl

/-- The row of `s6/comp/$/whole-need/$`. -/
noncomputable abbrev «s6/comp/$/whole-need/$».row : Row := row9

theorem «s6/comp/$/whole-need/$».row_at : table.get 9 = some «s6/comp/$/whole-need/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/whole-need/$`, as the dump has it. -/
noncomputable def «s6/comp/$/whole-need/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 12)) (Nomm.n11d 1851876717 (Nomm.n1 (A 526661876192685206878570650948036727)) (Nomm.n0 0) (store.env 2)) n136)

theorem «s6/comp/$/whole-need/$».nomm_eq : nommOf store table «s6/comp/$/whole-need/$».row.c = «s6/comp/$/whole-need/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/whole-need/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/whole-need/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/whole-need/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/whole-need/$».row.f) = nommG lib gul t x «s6/comp/$/whole-need/$».nomm :=
  «s6/comp/$/whole-need/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/whole-need/$».row_at row9_checked gul t hx

/-- The row of `s6/rets-size/$`. -/
noncomputable abbrev «s6/rets-size/$».row : Row := row10

theorem «s6/rets-size/$».row_at : table.get 10 = some «s6/rets-size/$».row := by kernel_rfl

/-- The nomm of `s6/rets-size/$`, as the dump has it. -/
noncomputable def «s6/rets-size/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 6)) (Nomm.n1 (A 1)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 524287) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.add.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6579297) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 26) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 10).fol) (some (Prod.mk (bellAt store table 10) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 27) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 10).fol) (some (Prod.mk (bellAt store table 10) (Prod.mk none Sock.dunno))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 22).fol) (some (Prod.mk (bellAt store table 22) (Prod.mk none Sock.dunno)))))))

theorem «s6/rets-size/$».nomm_eq : nommOf store table «s6/rets-size/$».row.c = «s6/rets-size/$».nomm := by kernel_rfl

/-- **The first fact of `s6/rets-size/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/rets-size/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/rets-size/$».row.k x) :
    minkR lib gul t x (store.env «s6/rets-size/$».row.f) = nommG lib gul t x «s6/rets-size/$».nomm :=
  «s6/rets-size/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/rets-size/$».row_at row10_checked gul t hx

/-- the formula of row 10: s6/rets-size/$ -/
noncomputable def formula10 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 1) (A 1)) Pill.nha70461879b8f)))

@[link_gen] theorem bell10_formula : (bellAt store table 10).fol = formula10 := by kernel_rfl

/-- the formula of row 22: s16/add/$ -/
noncomputable def formula22 : Noun := Pill.add.battery

@[link_gen] theorem bell22_formula : (bellAt store table 22).fol = formula22 := by kernel_rfl

/-- The row of `s6/comp/$/rets-regs/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/rets-regs/$/^0/$».row : Row := row11

theorem «s6/comp/$/rets-regs/$/^0/$».row_at : table.get 11 = some «s6/comp/$/rets-regs/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/rets-regs/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/rets-regs/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 14)) (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 33554431) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.flop.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1886350438) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 23).fol) (some (Prod.mk (bellAt store table 23) (Prod.mk none Sock.dunno)))))) (Nomm.n0 254)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n0 12) (Nomm.n10 2 (Nomm.n4 (Nomm.n0 12)) (Nomm.n0 6)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 510 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.n7 (Nomm.n10 14 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 134217727) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.dec.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6514020) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 62) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 24).fol) (some (Prod.mk (bellAt store table 24) (Prod.mk none Sock.dunno)))))) (Nomm.n10 6 (Nomm.cons (Nomm.n0 2) (Nomm.n0 14)) (Nomm.n0 3))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 11).fol) (some (Prod.mk (bellAt store table 11) (Prod.mk none Sock.dunno))))))))))

theorem «s6/comp/$/rets-regs/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/rets-regs/$/^0/$».row.c = «s6/comp/$/rets-regs/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/rets-regs/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/rets-regs/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/rets-regs/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/rets-regs/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/rets-regs/$/^0/$».nomm :=
  «s6/comp/$/rets-regs/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/rets-regs/$/^0/$».row_at row11_checked gul t hx

/-- the formula of row 11: s6/comp/$/rets-regs/$/^0/$ -/
noncomputable def formula11 : Noun := x700

@[link_gen] theorem bell11_formula : (bellAt store table 11).fol = formula11 := by kernel_rfl

/-- the formula of row 23: s15/flop/$ -/
noncomputable def formula23 : Noun := Pill.flop.battery

@[link_gen] theorem bell23_formula : (bellAt store table 23).fol = formula23 := by kernel_rfl

/-- the formula of row 24: s16/dec/$ -/
noncomputable def formula24 : Noun := Pill.dec.battery

@[link_gen] theorem bell24_formula : (bellAt store table 24).fol = formula24 := by kernel_rfl

/-- The row of `s6/comp/$/rets-regs/$`. -/
noncomputable abbrev «s6/comp/$/rets-regs/$».row : Row := row12

theorem «s6/comp/$/rets-regs/$».row_at : table.get 12 = some «s6/comp/$/rets-regs/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/rets-regs/$`, as the dump has it. -/
noncomputable def «s6/comp/$/rets-regs/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 1) (A 1)) Pill.nha70461879b8f)))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 10).fol) (some (Prod.mk (bellAt store table 10) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 x700) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 11).fol) (some (Prod.mk (bellAt store table 11) (Prod.mk none Sock.dunno))))))))

theorem «s6/comp/$/rets-regs/$».nomm_eq : nommOf store table «s6/comp/$/rets-regs/$».row.c = «s6/comp/$/rets-regs/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/rets-regs/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/rets-regs/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/rets-regs/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/rets-regs/$».row.f) = nommG lib gul t x «s6/comp/$/rets-regs/$».nomm :=
  «s6/comp/$/rets-regs/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/rets-regs/$».row_at row12_checked gul t hx

/-- the formula of row 12: s6/comp/$/rets-regs/$ -/
noncomputable def formula12 : Noun := (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 5620) (C (A 0) (A 127)))) Pill.comp.hc5808a113229)) (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) x700) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))))

@[link_gen] theorem bell12_formula : (bellAt store table 12).fol = formula12 := by kernel_rfl

/-- The row of `s6/comp/$/conv/$`. -/
noncomputable abbrev «s6/comp/$/conv/$».row : Row := row13

theorem «s6/comp/$/conv/$».row_at : table.get 13 = some «s6/comp/$/conv/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/conv/$`, as the dump has it. -/
noncomputable def «s6/comp/$/conv/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 26)) (Nomm.n6 (Nomm.n3 (Nomm.n0 27)) (Nomm.cons (Nomm.cons (Nomm.cons (Nomm.n1 (A 7761773)) (Nomm.cons (Nomm.n0 12) (Nomm.n0 54))) (Nomm.n1 (A 0))) (Nomm.n0 30)) (Nomm.n0 0)) n154)

theorem «s6/comp/$/conv/$».nomm_eq : nommOf store table «s6/comp/$/conv/$».row.c = «s6/comp/$/conv/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/conv/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/conv/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/conv/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/conv/$».row.f) = nommG lib gul t x «s6/comp/$/conv/$».nomm :=
  «s6/comp/$/conv/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/conv/$».row_at row13_checked gul t hx

/-- the formula of row 13: s6/comp/$/conv/$ -/
noncomputable def formula13 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 26)))) (C (C (A 6) (C (C (A 3) (C (A 0) (A 27))) (C (C (C (C (C (A 1) (A 7761773)) (C (C (A 0) (A 12)) (C (A 0) (A 54)))) (C (A 1) (A 0))) (C (A 0) (A 30))) (C (A 0) (A 0))))) (C (A 8) x705))))

@[link_gen] theorem bell13_formula : (bellAt store table 13).fol = formula13 := by kernel_rfl

/-- the formula of row 25: s15/scag/$ -/
noncomputable def formula25 : Noun := Pill.scag.battery

@[link_gen] theorem bell25_formula : (bellAt store table 25).fol = formula25 := by kernel_rfl

/-- the formula of row 26: s15/slag/$ -/
noncomputable def formula26 : Noun := Pill.slag.battery

@[link_gen] theorem bell26_formula : (bellAt store table 26).fol = formula26 := by kernel_rfl

/-- The row of `s6/comp/$/soft-back/$`. -/
noncomputable abbrev «s6/comp/$/soft-back/$».row : Row := row14

theorem «s6/comp/$/soft-back/$».row_at : table.get 14 = some «s6/comp/$/soft-back/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-back/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-back/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 63487) (Nomm.n0 1)) n177)

theorem «s6/comp/$/soft-back/$».nomm_eq : nommOf store table «s6/comp/$/soft-back/$».row.c = «s6/comp/$/soft-back/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-back/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-back/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-back/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-back/$».row.f) = nommG lib gul t x «s6/comp/$/soft-back/$».nomm :=
  «s6/comp/$/soft-back/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-back/$».row_at row14_checked gul t hx

/-- the formula of row 14: s6/comp/$/soft-back/$ -/
noncomputable def formula14 : Noun := (C (A 8) (C (C (A 0) (A 63487)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) x712))))

@[link_gen] theorem bell14_formula : (bellAt store table 14).fol = formula14 := by kernel_rfl

/-- The row of `s6/comp/$/coerce-soft/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/coerce-soft/$/^0/$».row : Row := row15

theorem «s6/comp/$/coerce-soft/$/^0/$».row_at : table.get 15 = some «s6/comp/$/coerce-soft/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/coerce-soft/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/coerce-soft/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 248)) (Nomm.n11d 1851876717 (Nomm.n1 (A 2057427070488563480409969549402476)) (Nomm.n0 0) (store.env 2)) n209)

theorem «s6/comp/$/coerce-soft/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/coerce-soft/$/^0/$».row.c = «s6/comp/$/coerce-soft/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/coerce-soft/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/coerce-soft/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/coerce-soft/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/coerce-soft/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/coerce-soft/$/^0/$».nomm :=
  «s6/comp/$/coerce-soft/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/coerce-soft/$/^0/$».row_at row15_checked gul t hx

/-- the formula of row 15: s6/comp/$/coerce-soft/$/^0/$ -/
noncomputable def formula15 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 248)))) (C (C (A 11) (C (C (A 1851876717) (C (A 1) (A 2057427070488563480409969549402476))) (C (A 0) (A 0)))) (C (A 6) x715))))

@[link_gen] theorem bell15_formula : (bellAt store table 15).fol = formula15 := by kernel_rfl

/-- The row of `s6/comp/$/coerce-soft/$/^1/$`. -/
noncomputable abbrev «s6/comp/$/coerce-soft/$/^1/$».row : Row := row16

theorem «s6/comp/$/coerce-soft/$/^1/$».row_at : table.get 16 = some «s6/comp/$/coerce-soft/$/^1/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/coerce-soft/$/^1/$`, as the dump has it. -/
noncomputable def «s6/comp/$/coerce-soft/$/^1/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 14)) (Nomm.cons (Nomm.n0 6) (Nomm.n0 32766)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 8191) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1701736302) (A 0)) (C (A 0) (C (A 0) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 0) (A 54)) (C (A 8) (C (C (A 0) (A 119)) (C (A 8) (C (C (A 0) (A 122)) (C (A 8) (C x691 (C (A 9) (C (A 2) (C (A 0) (A 1))))))))))))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 9445006826332878585246660398261830589181795) (C (C (A 0) (A 524287)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 121) (Nomm.cons (Nomm.n0 14) (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n0 56) (Nomm.n0 30))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 6).fol) (some (Prod.mk (bellAt store table 6) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 65534 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.n7 (Nomm.n10 14 (Nomm.n0 61) (Nomm.n10 6 (Nomm.n0 2) (Nomm.n0 3))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 16).fol) (some (Prod.mk (bellAt store table 16) (Prod.mk none Sock.dunno))))))))))

theorem «s6/comp/$/coerce-soft/$/^1/$».nomm_eq : nommOf store table «s6/comp/$/coerce-soft/$/^1/$».row.c = «s6/comp/$/coerce-soft/$/^1/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/coerce-soft/$/^1/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/coerce-soft/$/^1/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/coerce-soft/$/^1/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/coerce-soft/$/^1/$».row.f) = nommG lib gul t x «s6/comp/$/coerce-soft/$/^1/$».nomm :=
  «s6/comp/$/coerce-soft/$/^1/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/coerce-soft/$/^1/$».row_at row16_checked gul t hx

/-- the formula of row 16: s6/comp/$/coerce-soft/$/^1/$ -/
noncomputable def formula16 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 14)))) (C (C (C (A 0) (A 6)) (C (A 0) (A 32766))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x716))))))

@[link_gen] theorem bell16_formula : (bellAt store table 16).fol = formula16 := by kernel_rfl

/-- The row of `s6/comp/$/coerce-soft/$`. -/
noncomputable abbrev «s6/comp/$/coerce-soft/$».row : Row := row17

theorem «s6/comp/$/coerce-soft/$».row_at : table.get 17 = some «s6/comp/$/coerce-soft/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/coerce-soft/$`, as the dump has it. -/
noncomputable def «s6/comp/$/coerce-soft/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) n230)

theorem «s6/comp/$/coerce-soft/$».nomm_eq : nommOf store table «s6/comp/$/coerce-soft/$».row.c = «s6/comp/$/coerce-soft/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/coerce-soft/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/coerce-soft/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/coerce-soft/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/coerce-soft/$».row.f) = nommG lib gul t x «s6/comp/$/coerce-soft/$».nomm :=
  «s6/comp/$/coerce-soft/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/coerce-soft/$».row_at row17_checked gul t hx

/-- the formula of row 17: s6/comp/$/coerce-soft/$ -/
noncomputable def formula17 : Noun := (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (A 0)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) Pill.comp.h38b0e83a1088)))))))

@[link_gen] theorem bell17_formula : (bellAt store table 17).fol = formula17 := by kernel_rfl

end Gen.CoerceSoft
end Link
end Formalization
