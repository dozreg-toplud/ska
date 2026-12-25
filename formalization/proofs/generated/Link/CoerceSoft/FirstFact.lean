import proofs.generated.Link.CoerceSoft.Checked
import proofs.Link.Checker.Attr

/-
The first fact of each arm of this table (`ARM.runs_nomm`): `+mink` on the arm's formula in the pill returns what the
Lean evaluator of nomm returns on the arm's nomm.  It follows from the row's check by the theorem of the checker.
Arms: s6/comp/$/emir/$ s6/comp/$/emit/$ s6/comp/$/need-has-none/$ s6/comp/$/soft-cons/$/^0/$ s6/comp/$/soft-cons/$ s6/comp/$/mono-try-call/$/^0/$ s6/comp/$/mono-try-call/$ s6/comp/$/coerce-soft/$/^0/$ s6/comp/$/coerce-soft/$/^1/$ s6/comp/$/coerce-soft/$ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.CoerceSoft

open Nock

open SkaModel

noncomputable def x524 : Noun := link_no_info% C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 12)))))))))) (C (C (A 1) (A 1)) (C (A 6) (C Pill.comp.h103def9cddb6 (C (C (A 1) (A 0)) (C (A 6) (C Pill.comp.h07541e01ff6d (C (C (A 1) (A 0)) (C (A 1) (A 1)))))))))
noncomputable def n1 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 16777215) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 250) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.get.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7628135) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 11).fol) (some (Prod.mk (bellAt store table 11) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n2 : Nomm := (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n0 12) (Nomm.n10 2 (Nomm.n4 (Nomm.n0 12)) (Nomm.n0 6)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 510 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.cons (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.cons (Nomm.cons (Nomm.n1 (A 7171433)) (Nomm.cons (Nomm.n0 1015) (Nomm.n0 2))) (Nomm.n1 (A 0))) (Nomm.n0 2))) (Nomm.n0 510))))))
noncomputable def n3 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 65535) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.so.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28531) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.so.hed.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6579560) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 1019) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n0 6) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 12)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 13)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))) (Nomm.n1 (C (A 1) (A 0))) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 26)) (Nomm.cons (Nomm.n0 24) (Nomm.n0 26))))))))
noncomputable def n4 : Nomm := (Nomm.n10 60 (Nomm.n0 4) (Nomm.n10 6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 134217727) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.peg.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6776176) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 62) (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 2)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 12).fol) (some (Prod.mk (bellAt store table 12) (Prod.mk none Sock.dunno)))))) (Nomm.n0 7)))
noncomputable def n5 : Nomm := (Nomm.n10 123 n3 n4)
noncomputable def n6 : Nomm := (Nomm.n7 n5 (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 3).fol) (some (Prod.mk (bellAt store table 3) (Prod.mk none Sock.dunno)))))
noncomputable def n7 : Nomm := (Nomm.n7 (Nomm.n0 1) n6)
noncomputable def n8 : Nomm := (Nomm.cons n7 (Nomm.n0 1))
noncomputable def n9 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 131071) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.so.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28531) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.so.tel.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7103860) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 2043) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n0 6) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 12)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 13)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))) (Nomm.n1 (C (A 1) (A 0))) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 27)) (Nomm.cons (Nomm.n0 25) (Nomm.n0 27))))))))
noncomputable def n10 : Nomm := (Nomm.n10 60 (Nomm.n0 13) (Nomm.n10 6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 268435455) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.peg.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6776176) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 126) (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 3)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 12).fol) (some (Prod.mk (bellAt store table 12) (Prod.mk none Sock.dunno)))))) (Nomm.n0 15)))
noncomputable def n11 : Nomm := (Nomm.n10 123 n9 n10)
noncomputable def n12 : Nomm := (Nomm.n7 n11 (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 3).fol) (some (Prod.mk (bellAt store table 3) (Prod.mk none Sock.dunno)))))
noncomputable def n13 : Nomm := (Nomm.n7 (Nomm.n0 1) n12)
noncomputable def n14 : Nomm := (Nomm.cons n13 (Nomm.n0 1))
noncomputable def n15 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.cons (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 536870911) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.weld.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1684825463) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 60) (Nomm.n0 28)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 13).fol) (some (Prod.mk (bellAt store table 13) (Prod.mk none Sock.dunno)))))) (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 536870911) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.weld.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1684825463) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 2) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 250) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n0 2) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 122) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.cons (Nomm.n1 (A 7237475)) (Nomm.cons (Nomm.n0 59) (Nomm.cons (Nomm.n0 27) (Nomm.n0 2)))) (Nomm.n1 (A 0)))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 13).fol) (some (Prod.mk (bellAt store table 13) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 13).fol) (some (Prod.mk (bellAt store table 13) (Prod.mk none Sock.dunno))))))) (Nomm.n0 2))) (Nomm.n0 4094)))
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
noncomputable def n32 : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 6) x524))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 252) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n0 12) (Nomm.n10 2 (Nomm.n4 (Nomm.n0 12)) (Nomm.n0 6)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 510 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.cons (Nomm.cons (Nomm.cons (Nomm.cons (Nomm.n0 13) (Nomm.cons (Nomm.n0 252) (Nomm.cons (Nomm.n0 507) (Nomm.n0 2)))) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 2))) (Nomm.n0 510)))))) (Nomm.cons (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 5))) (Nomm.n0 254)))
noncomputable def n33 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 2)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) n31 n32)
noncomputable def n34 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n0 30) (Nomm.n0 505)) (Nomm.n0 0) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 7171938) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.comp.emit.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2147419151942586036067) (C (C (A 0) (A 524287)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.cons (Nomm.n1 (A 7761773)) (Nomm.cons (Nomm.n0 30) (Nomm.n0 505))) (Nomm.n1 (A 0)))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 7368552))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.n0 14))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 1).fol) (some (Prod.mk (bellAt store table 1) (Prod.mk none Sock.dunno)))))))
noncomputable def n35 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 2047) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 7171938) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.comp.emit.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2147419151942586036067) (C (C (A 0) (A 524287)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.cons (Nomm.n1 (A 6579560)) (Nomm.cons (Nomm.n0 510) (Nomm.n0 14))) (Nomm.cons (Nomm.cons (Nomm.n1 (A 7102836)) (Nomm.cons (Nomm.n0 510) (Nomm.n0 30))) (Nomm.n1 (A 0))))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 7368552))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.n0 6))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 1).fol) (some (Prod.mk (bellAt store table 1) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1))
noncomputable def n36 : Nomm := (Nomm.n7 (Nomm.n10 16382 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4095) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 7171938) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.comp.emit.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2147419151942586036067) (C (C (A 0) (A 524287)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n1 (A 7433315)) (Nomm.cons (Nomm.n0 1022) (Nomm.cons (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 2)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 510)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 1).fol) (some (Prod.mk (bellAt store table 1) (Prod.mk none Sock.dunno))))))))
noncomputable def n37 : Nomm := (Nomm.n7 n35 n36)
noncomputable def n38 : Nomm := (Nomm.n7 (Nomm.n0 1) n37)
noncomputable def n39 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n38)
noncomputable def n40 : Nomm := (Nomm.n7 (Nomm.n10 8190 (Nomm.n0 5) (Nomm.n0 1)) n39)
noncomputable def n41 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 252 (Nomm.n0 4088) (Nomm.n10 30 (Nomm.n0 6) (Nomm.n10 6 (Nomm.n0 2) (Nomm.n0 15)))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 5).fol) (some (Prod.mk (bellAt store table 5) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) n40)
noncomputable def n42 : Nomm := (Nomm.n7 (Nomm.n0 1) n41)
noncomputable def n43 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n42)
noncomputable def n44 : Nomm := (Nomm.n7 (Nomm.n10 4094 (Nomm.n0 5) (Nomm.n0 1)) n43)
noncomputable def n45 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 252 (Nomm.n0 2041) (Nomm.n10 30 (Nomm.n0 6) (Nomm.n0 7))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 5).fol) (some (Prod.mk (bellAt store table 5) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) n44)
noncomputable def n46 : Nomm := (Nomm.n7 (Nomm.n0 1) n45)
noncomputable def n47 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n46)
noncomputable def n48 : Nomm := (Nomm.n7 (Nomm.n10 2046 (Nomm.n0 5) (Nomm.n0 1)) n47)
noncomputable def n49 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n0 12) (Nomm.n10 2 (Nomm.n4 (Nomm.n0 12)) (Nomm.n0 6)))))) (Nomm.n0 1)) n48)
noncomputable def n50 : Nomm := (Nomm.n7 (Nomm.n0 1) n49)
noncomputable def n51 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n50)
noncomputable def n52 : Nomm := (Nomm.n7 (Nomm.n10 1022 (Nomm.n0 5) (Nomm.n0 1)) n51)
noncomputable def n53 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n0 12) (Nomm.n10 2 (Nomm.n4 (Nomm.n0 12)) (Nomm.n0 6)))))) (Nomm.n0 1)) n52)
noncomputable def n54 : Nomm := (Nomm.n7 (Nomm.n0 1) n53)
noncomputable def n55 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n5 (Nomm.n0 510) (Nomm.n0 16370)) (Nomm.n0 0) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 2047) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 7171938) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.comp.emit.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2147419151942586036067) (C (C (A 0) (A 524287)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.cons (Nomm.n1 (A 6579560)) (Nomm.cons (Nomm.n0 510) (Nomm.n0 14))) (Nomm.cons (Nomm.cons (Nomm.n1 (A 7102836)) (Nomm.cons (Nomm.n0 510) (Nomm.n0 30))) (Nomm.cons (Nomm.cons (Nomm.n1 (A 7761773)) (Nomm.cons (Nomm.n0 510) (Nomm.n0 16370))) (Nomm.n1 (A 0)))))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 7368552))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.n0 6))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 1).fol) (some (Prod.mk (bellAt store table 1) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 1))
noncomputable def n56 : Nomm := (Nomm.n7 (Nomm.n10 16382 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4095) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 7171938) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.comp.emit.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2147419151942586036067) (C (C (A 0) (A 524287)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n1 (A 7433315)) (Nomm.cons (Nomm.n0 1022) (Nomm.cons (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 2)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 510)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 1).fol) (some (Prod.mk (bellAt store table 1) (Prod.mk none Sock.dunno))))))))
noncomputable def n57 : Nomm := (Nomm.n7 n55 n56)
noncomputable def n58 : Nomm := (Nomm.n7 (Nomm.n0 1) n57)
noncomputable def n59 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n58)
noncomputable def n60 : Nomm := (Nomm.n7 (Nomm.n10 8190 (Nomm.n0 5) (Nomm.n0 1)) n59)
noncomputable def n61 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 252 (Nomm.n0 16358) (Nomm.n10 30 (Nomm.n0 6) (Nomm.n10 6 (Nomm.n0 2) (Nomm.n0 15)))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 5).fol) (some (Prod.mk (bellAt store table 5) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) n60)
noncomputable def n62 : Nomm := (Nomm.n7 (Nomm.n0 1) n61)
noncomputable def n63 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n62)
noncomputable def n64 : Nomm := (Nomm.n7 (Nomm.n10 4094 (Nomm.n0 5) (Nomm.n0 1)) n63)
noncomputable def n65 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 252 (Nomm.n0 8167) (Nomm.n10 30 (Nomm.n0 6) (Nomm.n0 7))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 5).fol) (some (Prod.mk (bellAt store table 5) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) n64)
noncomputable def n66 : Nomm := (Nomm.n7 (Nomm.n0 1) n65)
noncomputable def n67 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n66)
noncomputable def n68 : Nomm := (Nomm.n7 (Nomm.n10 2046 (Nomm.n0 5) (Nomm.n0 1)) n67)
noncomputable def n69 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n0 12) (Nomm.n10 2 (Nomm.n4 (Nomm.n0 12)) (Nomm.n0 6)))))) (Nomm.n0 1)) n68)
noncomputable def n70 : Nomm := (Nomm.n7 (Nomm.n0 1) n69)
noncomputable def n71 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n70)
noncomputable def n72 : Nomm := (Nomm.n7 (Nomm.n10 1022 (Nomm.n0 5) (Nomm.n0 1)) n71)
noncomputable def n73 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n0 12) (Nomm.n10 2 (Nomm.n4 (Nomm.n0 12)) (Nomm.n0 6)))))) (Nomm.n0 1)) n72)
noncomputable def n74 : Nomm := (Nomm.n7 (Nomm.n0 1) n73)
noncomputable def n75 : Nomm := (Nomm.n11d 1936945012 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 504)) n74 (store.env 760))
noncomputable def n76 : Nomm := (Nomm.n6 (Nomm.n3 (Nomm.n0 504)) n54 n75)
noncomputable def n77 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 504)) n34 n76)
noncomputable def n78 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 504)) (Nomm.n11d 1851876717 (Nomm.n1 (A 2057427070488563480409969549402476)) (Nomm.n0 0) (store.env 2)) n77)
noncomputable def x525 : Noun := link_no_info% C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))) (C (C (A 7) (C (C (A 0) (A 3)) (C (C (C (A 1) (A 7761773)) (C (C (A 0) (A 30)) (C (A 0) (A 505)))) (C (A 1) (A 0))))) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 7368552)))) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))) (C (A 0) (A 14))))))
noncomputable def x526 : Noun := link_no_info% C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))) (C (C (A 7) (C (C (A 0) (A 3)) (C (C (C (A 1) (A 6579560)) (C (C (A 0) (A 510)) (C (A 0) (A 14)))) (C (C (C (A 1) (A 7102836)) (C (C (A 0) (A 510)) (C (A 0) (A 30)))) (C (A 1) (A 0)))))) Pill.comp.h62e54a35083e))) (C (A 0) (A 2)))
noncomputable def x527 : Noun := link_no_info% C (A 7) (C (C (A 10) (C (C (A 8190) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 682) (C (A 0) (A 2047)))) (C (A 9) (C (A 2) x526)))))) Pill.comp.hce21b981e1a5)))))))
noncomputable def x528 : Noun := link_no_info% C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 252) (C (A 0) (A 2041))) (C (A 10) (C (C (A 30) (C (A 0) (A 6))) (C (A 0) (A 7)))))))))) (C (A 7) (C (C (A 10) (C (C (A 4094) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 252) (C (A 0) (A 4088))) Pill.comp.hde8ab2399235)))))) x527))))))))
noncomputable def x529 : Noun := link_no_info% C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 47871) (C (A 0) (A 255)))))) (C (A 7) (C (C (A 10) (C (C (A 2046) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x528)))))))))))
noncomputable def x530 : Noun := link_no_info% C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))) (C (C (A 7) (C (C (A 0) (A 3)) (C (C (C (A 1) (A 6579560)) (C (C (A 0) (A 510)) (C (A 0) (A 14)))) (C (C (C (A 1) (A 7102836)) (C (C (A 0) (A 510)) (C (A 0) (A 30)))) (C (C (C (A 1) (A 7761773)) (C (C (A 0) (A 510)) (C (A 0) (A 16370)))) (C (A 1) (A 0))))))) Pill.comp.h62e54a35083e)
noncomputable def x531 : Noun := link_no_info% C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 0) (A 510)) (C (A 0) (A 16370)))) (C (C (A 0) (A 0)) (C (A 8) (C (C (A 9) (C (A 682) (C (A 0) (A 2047)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) x530) (C (A 0) (A 2))))))))))))) Pill.comp.hce21b981e1a5)))
noncomputable def x532 : Noun := link_no_info% C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 252) (C (A 0) (A 16358))) Pill.comp.hde8ab2399235)))))) (C (A 7) (C (C (A 10) (C (C (A 8190) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) x531))))))))
noncomputable def x533 : Noun := link_no_info% C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 252) (C (A 0) (A 8167))) (C (A 10) (C (C (A 30) (C (A 0) (A 6))) (C (A 0) (A 7)))))))))) (C (A 7) (C (C (A 10) (C (C (A 4094) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) x532)))))))
noncomputable def x534 : Noun := link_no_info% C (C (A 10) (C (C (A 1022) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 47871) (C (A 0) (A 255)))))) (C (A 7) (C (C (A 10) (C (C (A 2046) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) x533)))))))))
noncomputable def x535 : Noun := link_no_info% C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 47871) (C (A 0) (A 127)))))) (C (A 7) (C (C (A 10) (C (C (A 1022) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) x529))))))) (C (A 11) (C (C (A 1936945012) (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 504))))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 47871) (C (A 0) (A 127)))))) (C (A 7) x534)))))))
noncomputable def x536 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 504)))) (C (C (A 6) (C (C (A 5) (C (C (A 0) (A 30)) (C (A 0) (A 505)))) (C (C (A 0) (A 0)) (C (A 8) (C (C (A 9) (C (A 682) (C (A 0) (A 127)))) (C (A 9) (C (A 2) (C (A 10) (C x525 (C (A 0) (A 2))))))))))) (C (A 6) (C (C (A 3) (C (A 0) (A 504))) x535)))
noncomputable def x537 : Noun := link_no_info% C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 504)))) (C (C (C (A 0) (A 6)) (C (A 0) (A 510))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 504)))) (C (C (A 11) (C (C (A 1851876717) (C (A 1) (A 2057427070488563480409969549402476))) (C (A 0) (A 0)))) (C (A 6) x536)))))))
noncomputable def n92 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 1968)) (Nomm.cons (Nomm.cons (Nomm.n0 984) (Nomm.n0 6)) (Nomm.n0 126)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 31) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n0 12) (Nomm.n10 2 (Nomm.n4 (Nomm.n0 12)) (Nomm.n0 6)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 254 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.cons (Nomm.cons (Nomm.cons (Nomm.n1 (A 1936287860)) (Nomm.n0 2)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 4016)) (Nomm.n0 14) (Nomm.cons (Nomm.cons (Nomm.n0 2) (Nomm.n0 2008)) (Nomm.n0 14)))) (Nomm.n0 254)))))))
noncomputable def n93 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 1968)) (Nomm.cons (Nomm.n0 984) (Nomm.n0 984)) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 1968)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n0 0) (Nomm.n0 984))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 984 (Nomm.n0 4) (Nomm.n10 60 (Nomm.n0 248) (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 3)))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 7).fol) (some (Prod.mk (bellAt store table 7) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 510 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 984 (Nomm.n0 13) (Nomm.n10 60 (Nomm.n0 505) (Nomm.n10 6 (Nomm.n0 5) (Nomm.n0 7)))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 7).fol) (some (Prod.mk (bellAt store table 7) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 1022 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 8)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n0 0) (Nomm.cons (Nomm.cons (Nomm.cons (Nomm.n0 12) (Nomm.n0 4)) (Nomm.n0 5)) (Nomm.n0 1022))))))))))))
noncomputable def n94 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 1968)) (Nomm.n11d 1851876717 (Nomm.n1 (A 2057427070488563480409969549402476)) (Nomm.n0 0) (store.env 2)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 1968)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 31) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n0 12) (Nomm.n10 2 (Nomm.n4 (Nomm.n0 12)) (Nomm.n0 6)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 254 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.cons (Nomm.cons (Nomm.n0 2) (Nomm.cons (Nomm.n0 2008) (Nomm.n0 2008))) (Nomm.n0 254)))))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 1968)) (Nomm.cons (Nomm.cons (Nomm.n0 1969) (Nomm.n1 (C (C (A 1701736302) (A 0)) (C (A 1701736302) (A 0))))) (Nomm.n0 126)) (Nomm.n6 (Nomm.n3 (Nomm.n0 1968)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 31) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n0 12) (Nomm.n10 2 (Nomm.n4 (Nomm.n0 12)) (Nomm.n0 6)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 254 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.cons (Nomm.cons (Nomm.n0 2) (Nomm.n0 2008)) (Nomm.n0 254)))))) (Nomm.n11d 1936945012 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 1968)) (Nomm.cons (Nomm.cons (Nomm.n0 3938) (Nomm.cons (Nomm.n0 7878) (Nomm.n0 7879))) (Nomm.n0 126)) (store.env 1034))))))) (Nomm.n0 1))
noncomputable def n95 : Nomm := (Nomm.n7 (Nomm.n10 254 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 984 (Nomm.n0 10) (Nomm.n10 60 (Nomm.n0 498) (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 3)))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 7).fol) (some (Prod.mk (bellAt store table 7) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 510 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 984 (Nomm.n0 27) (Nomm.n10 60 (Nomm.n0 1011) (Nomm.n10 6 (Nomm.n0 5) (Nomm.n0 7)))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 7).fol) (some (Prod.mk (bellAt store table 7) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 1022 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 8)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n0 0) (Nomm.cons (Nomm.cons (Nomm.cons (Nomm.n1 (A 1752461154)) (Nomm.cons (Nomm.n0 28) (Nomm.cons (Nomm.n0 12) (Nomm.n0 4)))) (Nomm.n0 5)) (Nomm.n0 1022)))))))))))))
noncomputable def n96 : Nomm := (Nomm.n7 n94 n95)
noncomputable def n97 : Nomm := (Nomm.n7 (Nomm.n0 1) n96)
noncomputable def n98 : Nomm := (Nomm.n11d 1936945012 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 120)) n97 (store.env 1101))
noncomputable def n99 : Nomm := (Nomm.n6 (Nomm.n3 (Nomm.n0 120)) n93 n98)
noncomputable def n100 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 120)) n92 n99)
noncomputable def n101 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 120)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 1968)) (Nomm.cons (Nomm.cons (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n0 6)) (Nomm.n0 126)) (Nomm.n0 0)) n100)
noncomputable def x538 : Noun := link_no_info% C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 47790) (C (A 0) (A 2047)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 121)) (C (C (A 0) (A 14)) (C (A 7) (C (C (A 0) (A 3)) (C (C (A 0) (A 56)) (C (A 0) (A 30)))))))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 10) (C (C (A 16382) (C (A 0) (A 5))) (C (A 0) (A 1)))) Pill.comp.h895c6f27ac0f))
noncomputable def n103 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 16777215) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 1047230) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.get.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7628135) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 32735) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 11).fol) (some (Prod.mk (bellAt store table 11) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n104 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1701736302) (A 0)) (C (A 0) (C (A 1) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 1) (A 1)) (C (A 8) (C (C (A 1) Pill.comp.h467185682394) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 28) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.n0 131006))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 4).fol) (some (Prod.mk (bellAt store table 4) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1))
noncomputable def n105 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 7171938) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.comp.emit.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2147419151942586036067) (C (C (A 0) (A 524287)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n0 26) (Nomm.n7 (Nomm.n0 3) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 6)) (Nomm.cons (Nomm.n1 (A 7369578)) (Nomm.cons (Nomm.n0 65503) (Nomm.n0 11))) (Nomm.cons (Nomm.n1 (A 6714218)) (Nomm.cons (Nomm.n0 65503) (Nomm.cons (Nomm.n0 11) (Nomm.n0 13)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 1).fol) (some (Prod.mk (bellAt store table 1) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1))
noncomputable def n106 : Nomm := (Nomm.n7 (Nomm.n10 1022 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n0 61) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 8175) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 14)))) (C (C (C (A 0) (A 6)) (C (A 0) (A 8190))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x538))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 8).fol) (some (Prod.mk (bellAt store table 8) (Prod.mk none Sock.dunno))))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 2046 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.cons (Nomm.cons (Nomm.n1 (A 1954047342)) (Nomm.cons (Nomm.cons (Nomm.cons (Nomm.n0 124) (Nomm.n1 (A 0))) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 2)))) (Nomm.n0 2046))))))))
noncomputable def n107 : Nomm := (Nomm.n7 n105 n106)
noncomputable def n108 : Nomm := (Nomm.n7 (Nomm.n0 1) n107)
noncomputable def n109 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n108)
noncomputable def n110 : Nomm := (Nomm.n7 (Nomm.n10 510 (Nomm.n0 5) (Nomm.n0 1)) n109)
noncomputable def n111 : Nomm := (Nomm.n7 n104 n110)
noncomputable def n112 : Nomm := (Nomm.n7 (Nomm.n0 1) n111)
noncomputable def n113 : Nomm := (Nomm.n7 n103 n112)
noncomputable def n114 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 5)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n7 (Nomm.n0 31) (Nomm.n7 (Nomm.n0 1) (Nomm.n1 (A 1)))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))) (Nomm.cons (Nomm.cons (Nomm.n1 (A 1954047342)) (Nomm.cons (Nomm.cons (Nomm.cons (Nomm.n0 4) (Nomm.n1 (A 0))) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 495)))) (Nomm.n0 126)) n113)
noncomputable def n115 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n114)
noncomputable def n116 : Nomm := (Nomm.n7 (Nomm.n10 126 (Nomm.n0 5) (Nomm.n0 1)) n115)
noncomputable def n117 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 120)))) (C (C (A 11) (C (C (A 1851876717) (C (A 1) (A 2057427070488563480409969549402476))) (C (A 0) (A 0)))) (C (A 6) Pill.comp.habe38eb81b20))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 7).fol) (some (Prod.mk (bellAt store table 7) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1)) n116)
noncomputable def n118 : Nomm := (Nomm.n7 (Nomm.n0 1) n117)
noncomputable def x539 : Noun := link_no_info% C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))) (C (C (A 0) (A 26)) (C (A 7) (C (C (A 0) (A 3)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (C (A 1) (A 7369578)) (C (C (A 0) (A 65503)) (C (A 0) (A 11)))) (C (C (A 1) (A 6714218)) (C (C (A 0) (A 65503)) (C (C (A 0) (A 11)) (C (A 0) (A 13)))))))))))
noncomputable def x540 : Noun := link_no_info% C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 0) (A 61)) (C (A 8) (C (C (A 0) (A 8175)) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 14)))) (C (C (C (A 0) (A 6)) (C (A 0) (A 8190))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x538))))))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))))
noncomputable def x541 : Noun := link_no_info% C (C (A 0) (A 1)) (C (A 8) (C x540 (C (A 7) (C (C (A 10) (C (C (A 2046) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (C (C (A 1) (A 1954047342)) (C (C (C (C (A 0) (A 124)) (C (A 1) (A 0))) (C (A 1) (A 0))) (C (C (A 1) (A 0)) (C (A 0) (A 2))))) (C (A 0) (A 2046)))))))))
noncomputable def x542 : Noun := link_no_info% C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 682) (C (A 0) (A 127)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) x539) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 10) (C (C (A 1022) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) x541))))))
noncomputable def x543 : Noun := link_no_info% C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 92) (C (A 0) (A 63)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))) (C (A 0) (A 131006))))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 10) (C (C (A 510) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) x542))))))
noncomputable def x544 : Noun := link_no_info% C (C (C (C (A 1) (A 1954047342)) (C (C (C (C (A 0) (A 4)) (C (A 1) (A 0))) (C (A 1) (A 0))) (C (C (A 1) (A 0)) (C (A 0) (A 495))))) (C (A 0) (A 126))) (C (A 8) (C (C (A 8) (C Pill.comp.hcf8afd532a5a (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 32735))) (C (A 0) (A 2)))))))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x543)))))
noncomputable def x545 : Noun := link_no_info% C (C (A 10) (C (C (A 126) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 5)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 9) (C (A 12026) (C (A 0) (A 31)))) (C (C (A 1) (A 0)) (C (A 1) (A 1)))))))) x544))))
noncomputable def x546 : Noun := link_no_info% C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 120)))) (C (C (A 11) (C (C (A 1851876717) (C (A 1) (A 2057427070488563480409969549402476))) (C (A 0) (A 0)))) (C (A 6) Pill.comp.habe38eb81b20))))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))) (C (A 7) x545)

attribute [link_gen] n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14 n15 n16 n17 n18 n19 n20
attribute [link_gen] n21 n22 n23 n24 n25 n26 n27 n28 n29 n30 n31 n32 n33 n34 n35 n36 n37 n38 n39 n40
attribute [link_gen] n41 n42 n43 n44 n45 n46 n47 n48 n49 n50 n51 n52 n53 n54 n55 n56 n57 n58 n59 n60
attribute [link_gen] n61 n62 n63 n64 n65 n66 n67 n68 n69 n70 n71 n72 n73 n74 n75 n76 n77 n78 n92 n93
attribute [link_gen] n94 n95 n96 n97 n98 n99 n100 n101 n103 n104 n105 n106 n107 n108 n109 n110 n111 n112 n113 n114
attribute [link_gen] n115 n116 n117 n118

/-- The row of `s6/comp/$/emir/$`. -/
noncomputable abbrev «s6/comp/$/emir/$».row : Row := row0

theorem «s6/comp/$/emir/$».row_at : table.get 0 = some «s6/comp/$/emir/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/emir/$`, as the dump has it. -/
noncomputable def «s6/comp/$/emir/$».nomm : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n1 (A 1)))) (Nomm.n0 30) (Nomm.n10 62 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 2014) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.put.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7632240) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 28) (Nomm.n0 29)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 10).fol) (some (Prod.mk (bellAt store table 10) (Prod.mk none Sock.dunno)))))) (Nomm.n0 30)))

theorem «s6/comp/$/emir/$».nomm_eq : nommOf store table «s6/comp/$/emir/$».row.c = «s6/comp/$/emir/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/emir/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/emir/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/emir/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/emir/$».row.f) = nommG lib gul t x «s6/comp/$/emir/$».nomm :=
  «s6/comp/$/emir/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/emir/$».row_at row0_checked gul t hx

/-- the formula of row 0: s6/comp/$/emir/$ -/
noncomputable def formula0 : Noun := Pill.comp.emir.battery

@[link_gen] theorem bell0_formula : (bellAt store table 0).fol = formula0 := by kernel_rfl

/-- the formula of row 10: None -/
noncomputable def formula10 : Noun := Pill.by.put.battery

@[link_gen] theorem bell10_formula : (bellAt store table 10).fol = formula10 := by kernel_rfl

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
noncomputable def formula2 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 6) x524))))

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
noncomputable def formula3 : Noun := Pill.comp.h467185682394

@[link_gen] theorem bell3_formula : (bellAt store table 3).fol = formula3 := by kernel_rfl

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
noncomputable abbrev «s6/comp/$/soft-cons/$».row : Row := row4

theorem «s6/comp/$/soft-cons/$».row_at : table.get 4 = some «s6/comp/$/soft-cons/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-cons/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-cons/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 1)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.comp.h467185682394) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 3).fol) (some (Prod.mk (bellAt store table 3) (Prod.mk none Sock.dunno)))))))

theorem «s6/comp/$/soft-cons/$».nomm_eq : nommOf store table «s6/comp/$/soft-cons/$».row.c = «s6/comp/$/soft-cons/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-cons/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-cons/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-cons/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-cons/$».row.f) = nommG lib gul t x «s6/comp/$/soft-cons/$».nomm :=
  «s6/comp/$/soft-cons/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-cons/$».row_at row4_checked gul t hx

/-- the formula of row 4: s6/comp/$/soft-cons/$ -/
noncomputable def formula4 : Noun := (C (A 8) (C (C (A 1) (A 1)) (C (A 8) (C (C (A 1) Pill.comp.h467185682394) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))

@[link_gen] theorem bell4_formula : (bellAt store table 4).fol = formula4 := by kernel_rfl

/-- The row of `s6/comp/$/mono-try-call/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/mono-try-call/$/^0/$».row : Row := row5

theorem «s6/comp/$/mono-try-call/$/^0/$».row_at : table.get 5 = some «s6/comp/$/mono-try-call/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/mono-try-call/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/mono-try-call/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 504)) (Nomm.cons (Nomm.n0 6) (Nomm.n0 510)) n78)

theorem «s6/comp/$/mono-try-call/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/mono-try-call/$/^0/$».row.c = «s6/comp/$/mono-try-call/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/mono-try-call/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/mono-try-call/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/mono-try-call/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/mono-try-call/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/mono-try-call/$/^0/$».nomm :=
  «s6/comp/$/mono-try-call/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/mono-try-call/$/^0/$».row_at row5_checked gul t hx

/-- the formula of row 5: s6/comp/$/mono-try-call/$/^0/$ -/
noncomputable def formula5 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 504)))) (C (C (C (A 0) (A 6)) (C (A 0) (A 510))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 504)))) (C (C (A 11) (C (C (A 1851876717) (C (A 1) (A 2057427070488563480409969549402476))) (C (A 0) (A 0)))) (C (A 6) x536)))))))

@[link_gen] theorem bell5_formula : (bellAt store table 5).fol = formula5 := by kernel_rfl

/-- The row of `s6/comp/$/mono-try-call/$`. -/
noncomputable abbrev «s6/comp/$/mono-try-call/$».row : Row := row6

theorem «s6/comp/$/mono-try-call/$».row_at : table.get 6 = some «s6/comp/$/mono-try-call/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/mono-try-call/$`, as the dump has it. -/
noncomputable def «s6/comp/$/mono-try-call/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 54) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 119) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 122) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 504)))) (C (C (C (A 0) (A 6)) (C (A 0) (A 510))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 504)))) (C (C (A 11) (C (C (A 1851876717) (C (A 1) (A 2057427070488563480409969549402476))) (C (A 0) (A 0)))) (C (A 6) x536)))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 5).fol) (some (Prod.mk (bellAt store table 5) (Prod.mk none Sock.dunno)))))))))

theorem «s6/comp/$/mono-try-call/$».nomm_eq : nommOf store table «s6/comp/$/mono-try-call/$».row.c = «s6/comp/$/mono-try-call/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/mono-try-call/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/mono-try-call/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/mono-try-call/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/mono-try-call/$».row.f) = nommG lib gul t x «s6/comp/$/mono-try-call/$».nomm :=
  «s6/comp/$/mono-try-call/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/mono-try-call/$».row_at row6_checked gul t hx

/-- the formula of row 6: s6/comp/$/mono-try-call/$ -/
noncomputable def formula6 : Noun := (C (A 8) (C (C (A 0) (A 54)) (C (A 8) (C (C (A 0) (A 119)) (C (A 8) (C (C (A 0) (A 122)) (C (A 8) (C x537 (C (A 9) (C (A 2) (C (A 0) (A 1))))))))))))

@[link_gen] theorem bell6_formula : (bellAt store table 6).fol = formula6 := by kernel_rfl

/-- The row of `s6/comp/$/coerce-soft/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/coerce-soft/$/^0/$».row : Row := row7

theorem «s6/comp/$/coerce-soft/$/^0/$».row_at : table.get 7 = some «s6/comp/$/coerce-soft/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/coerce-soft/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/coerce-soft/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 120)) (Nomm.n11d 1851876717 (Nomm.n1 (A 2057427070488563480409969549402476)) (Nomm.n0 0) (store.env 2)) n101)

theorem «s6/comp/$/coerce-soft/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/coerce-soft/$/^0/$».row.c = «s6/comp/$/coerce-soft/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/coerce-soft/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/coerce-soft/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/coerce-soft/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/coerce-soft/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/coerce-soft/$/^0/$».nomm :=
  «s6/comp/$/coerce-soft/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/coerce-soft/$/^0/$».row_at row7_checked gul t hx

/-- the formula of row 7: s6/comp/$/coerce-soft/$/^0/$ -/
noncomputable def formula7 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 120)))) (C (C (A 11) (C (C (A 1851876717) (C (A 1) (A 2057427070488563480409969549402476))) (C (A 0) (A 0)))) (C (A 6) Pill.comp.habe38eb81b20))))

@[link_gen] theorem bell7_formula : (bellAt store table 7).fol = formula7 := by kernel_rfl

/-- The row of `s6/comp/$/coerce-soft/$/^1/$`. -/
noncomputable abbrev «s6/comp/$/coerce-soft/$/^1/$».row : Row := row8

theorem «s6/comp/$/coerce-soft/$/^1/$».row_at : table.get 8 = some «s6/comp/$/coerce-soft/$/^1/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/coerce-soft/$/^1/$`, as the dump has it. -/
noncomputable def «s6/comp/$/coerce-soft/$/^1/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 14)) (Nomm.cons (Nomm.n0 6) (Nomm.n0 8190)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 2047) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1701736302) (A 0)) (C (A 0) (C (A 0) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 0) (A 54)) (C (A 8) (C (C (A 0) (A 119)) (C (A 8) (C (C (A 0) (A 122)) (C (A 8) (C x537 (C (A 9) (C (A 2) (C (A 0) (A 1))))))))))))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 9445006826332878585246660398261830589181795) (C (C (A 0) (A 524287)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 121) (Nomm.cons (Nomm.n0 14) (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n0 56) (Nomm.n0 30))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 6).fol) (some (Prod.mk (bellAt store table 6) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 16382 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.n7 (Nomm.n10 14 (Nomm.n0 61) (Nomm.n10 6 (Nomm.n0 2) (Nomm.n0 3))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 8).fol) (some (Prod.mk (bellAt store table 8) (Prod.mk none Sock.dunno))))))))))

theorem «s6/comp/$/coerce-soft/$/^1/$».nomm_eq : nommOf store table «s6/comp/$/coerce-soft/$/^1/$».row.c = «s6/comp/$/coerce-soft/$/^1/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/coerce-soft/$/^1/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/coerce-soft/$/^1/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/coerce-soft/$/^1/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/coerce-soft/$/^1/$».row.f) = nommG lib gul t x «s6/comp/$/coerce-soft/$/^1/$».nomm :=
  «s6/comp/$/coerce-soft/$/^1/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/coerce-soft/$/^1/$».row_at row8_checked gul t hx

/-- the formula of row 8: s6/comp/$/coerce-soft/$/^1/$ -/
noncomputable def formula8 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 14)))) (C (C (C (A 0) (A 6)) (C (A 0) (A 8190))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x538))))))

@[link_gen] theorem bell8_formula : (bellAt store table 8).fol = formula8 := by kernel_rfl

/-- The row of `s6/comp/$/coerce-soft/$`. -/
noncomputable abbrev «s6/comp/$/coerce-soft/$».row : Row := row9

theorem «s6/comp/$/coerce-soft/$».row_at : table.get 9 = some «s6/comp/$/coerce-soft/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/coerce-soft/$`, as the dump has it. -/
noncomputable def «s6/comp/$/coerce-soft/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) n118)

theorem «s6/comp/$/coerce-soft/$».nomm_eq : nommOf store table «s6/comp/$/coerce-soft/$».row.c = «s6/comp/$/coerce-soft/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/coerce-soft/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/coerce-soft/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/coerce-soft/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/coerce-soft/$».row.f) = nommG lib gul t x «s6/comp/$/coerce-soft/$».nomm :=
  «s6/comp/$/coerce-soft/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/coerce-soft/$».row_at row9_checked gul t hx

/-- the formula of row 9: s6/comp/$/coerce-soft/$ -/
noncomputable def formula9 : Noun := (C (A 8) (C (C (A 1) (A 0)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x546)))))

@[link_gen] theorem bell9_formula : (bellAt store table 9).fol = formula9 := by kernel_rfl

end Gen.CoerceSoft
end Link
end Formalization
