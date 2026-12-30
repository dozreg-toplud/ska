import proofs.generated.Link.NaryShape.Checked
import proofs.Link.Checker.Attr

/-
The first fact of each arm of this table (`ARM.runs_nomm`): `+mink` on the arm's formula in the pill returns what the
Lean evaluator of nomm returns on the arm's nomm.  It follows from the row's check by the theorem of the checker.
Arms: s6/comp/$/callee-need/$+ s6/comp/$/local-sure/$+ s6/comp/$/nary-shape/$+ s6/edit-val/$+ s6/lay-fits-local/$+ s6/input-shape/$+ s6/input-shape/$/^0/$+ s6/join-val/$+ s6/lay-fits/$+ s6/open-val/$+ s6/use-nomm/$+ s6/use-nomm/$/^0/$+ s6/use-val/$+ s6/shape-to-lay/$+ s6/need-soft/$ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.NaryShape

open Nock

open SkaModel

noncomputable def x509 : Noun := link_no_info% C (C (A 8) (C (C (A 9) (C (A 22390) (C (A 0) (A 511)))) Pill.comp.h4abfa9bc2815)) (C (C (A 0) (A 2)) (C (A 10) (C (C (A 32703) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 33554431)))) (C (A 9) (C (A 340) (C (A 10) (C (C (A 6) (C (A 0) (A 8372159))) (C (A 0) (A 2)))))))) Pill.comp.he4ac14f7d1a1))) (C (A 0) (A 254)))))
noncomputable def x510 : Noun := link_no_info% C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 4194303)))) (C (A 9) (C (A 764) (C (A 10) (C (C (A 6) (C (A 0) (A 1032127))) (C (A 0) (A 2)))))))) Pill.comp.hc5808a113229)) (C (A 6) (C Pill.comp.hea6e60cb1a1d (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C Pill.comp.h08e94153e09a (C (A 7) (C (C (A 10) (C (C (A 32510) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 8) x509))))))))) (C (C (A 0) (A 5)) (C (A 0) (A 62))))))
noncomputable def n2 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 130238) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.get.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7628135) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 17).fol) (some (Prod.mk (bellAt store table 17) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n3 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 8388607) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 15)) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.biff.battery) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 6) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 8388607) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 2042) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.get.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7628135) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 19).fol) (some (Prod.mk (bellAt store table 19) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n4 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 2)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 31) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1) (A 0)) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) x510)) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 62) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 254 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1023) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1701736302) (A 0)) (C (A 1) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 0) (A 13)) (C (A 8) (C (C (A 1) (C (A 6) x108)) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7958231947670516824644134855010) (C (C (A 0) (A 32767)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 6) (Nomm.n0 252)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 20).fol) (some (Prod.mk (bellAt store table 20) (Prod.mk none Sock.dunno)))))) (Nomm.n0 254)))))) (Nomm.cons (Nomm.n0 5) (Nomm.n0 126)))
noncomputable def n5 : Nomm := (Nomm.n7 n3 n4)
noncomputable def n6 : Nomm := (Nomm.n7 n2 n5)
noncomputable def x511 : Noun := link_no_info% C (A 8) (C (C (A 9) (C (A 92) (C (A 0) (A 8388607)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 6)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 8388607)))) (C (A 9) (C (A 764) (C (A 10) (C (C (A 6) (C (A 0) (A 2042))) (C (A 0) (A 2)))))))))))) (C (A 0) (A 2)))))))
noncomputable def x512 : Noun := link_no_info% C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 23934) (C (A 0) (A 31)))) Pill.comp.hde8f0ee2c325)))) (C (A 7) (C (C (A 10) (C (C (A 254) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (C (A 8) (C (C (A 9) (C (A 5596) (C (A 0) (A 1023)))) Pill.nh1e6cf9e973a5)) (C (A 0) (A 254)))))))
noncomputable def x513 : Noun := link_no_info% C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 4194303)))) (C (A 9) (C (A 764) (C (A 10) (C (C (A 6) (C (A 0) (A 130238))) (C (A 0) (A 2)))))))) Pill.comp.hc5808a113229)) (C (A 8) (C x511 (C (A 6) (C Pill.comp.hea6e60cb1a1d (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x512))) (C (C (A 0) (A 5)) (C (A 0) (A 126))))))))
noncomputable def n10 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 516062) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.get.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7628135) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 17).fol) (some (Prod.mk (bellAt store table 17) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n11 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (C (A 1) (A 0)) (C (A 0) (A 0))) (C Pill.nh3d7e99d61f47 Pill.nh41cefb4283cc))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 262143)))) (C (A 9) (C (A 764) (C (A 10) (C (C (A 6) (C (A 0) (A 1918))) (C (A 0) (A 2)))))))) Pill.comp.h9ec1dc9ce37c)) (C (A 6) (C Pill.comp.hea6e60cb1a1d x148))))))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28259022560587369) (C (C (A 0) (A 32767)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 30) (Nomm.cons (Nomm.n0 1020) (Nomm.cons (Nomm.n0 2042) (Nomm.n0 32510)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 21).fol) (some (Prod.mk (bellAt store table 21) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1))
noncomputable def n12 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 511) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C Pill.nh3d7e99d61f47 (C (A 0) (C (C (A 1) (A 0)) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C Pill.nh47ba83b2fcb9 (C (C (A 1) Pill.comp.door) (C (A 0) (A 1)))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 2044) (Nomm.cons (Nomm.n0 4090) (Nomm.n0 62))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 1) Pill.nh88063a7da415))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.comp.door) (Nomm.n0 1)))))) (Nomm.n0 1))
noncomputable def n13 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n0 6) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 6) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 0)) (C (A 1954047342) (C (C (C (A 1701736302) (A 0)) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 1) (C (C (C (A 1701736302) (A 0)) (A 0)) (A 0))) (C (A 8) x75)))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2057427070488564437429031837462371) (C (C (A 0) (A 524287)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 30) (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (C (A 1701736292) (A 0))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 22).fol) (some (Prod.mk (bellAt store table 22) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1))
noncomputable def n14 : Nomm := (Nomm.n7 (Nomm.n10 6 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4095) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (C (A 1701736302) (A 0)) (A 0)) (A 1))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 5598) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) x103) (C (A 0) (A 2))))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 12) (Nomm.n0 2040)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 23).fol) (some (Prod.mk (bellAt store table 23) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n0 2) (Nomm.n10 16350 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 268435455) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 33546206) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.put.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7632240) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 1022) (Nomm.n0 6)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 18).fol) (some (Prod.mk (bellAt store table 18) (Prod.mk none Sock.dunno)))))) (Nomm.n0 2046))))))
noncomputable def n15 : Nomm := (Nomm.n7 n13 n14)
noncomputable def n16 : Nomm := (Nomm.n7 (Nomm.n0 1) n15)
noncomputable def n17 : Nomm := (Nomm.n7 (Nomm.n10 766 (Nomm.n0 130814) (Nomm.n0 1)) n16)
noncomputable def n18 : Nomm := (Nomm.n7 (Nomm.n10 46 (Nomm.n1 (A 1886351972)) (Nomm.n0 1)) n17)
noncomputable def n19 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 1) Pill.nh88063a7da415))) (Nomm.n0 1)) n18)
noncomputable def n20 : Nomm := (Nomm.n7 n12 n19)
noncomputable def n21 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n20)
noncomputable def n22 : Nomm := (Nomm.n7 (Nomm.n10 32510 (Nomm.n0 5) (Nomm.n0 1)) n21)
noncomputable def n23 : Nomm := (Nomm.n7 n11 n22)
noncomputable def n24 : Nomm := (Nomm.n7 (Nomm.n0 1) n23)
noncomputable def n25 : Nomm := (Nomm.n6 (Nomm.n3 (Nomm.n0 28)) n24 (Nomm.n0 0))
noncomputable def n26 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 2)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) n25 (Nomm.cons (Nomm.n0 5) (Nomm.n0 62)))
noncomputable def x514 : Noun := link_no_info% C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 8) (C (C (A 0) (A 6)) (C (A 9) (C (A 765690) (C (A 10) (C (C (A 6) (C (A 0) (A 6))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 30)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (C (A 1701736292) (A 0))))))) (C (A 0) (A 2)))))))))
noncomputable def x515 : Noun := link_no_info% C (C (A 8) (C (C (A 9) (C (A 2794) (C (A 0) (A 4095)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 12)) (C (A 0) (A 2040)))) (C (A 0) (A 2)))))))) (C (C (A 0) (A 2)) (C (A 10) (C (C (A 16350) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 268435455)))) (C (A 9) (C (A 340) (C (A 10) (C (C (A 6) (C (A 0) (A 33546206))) (C (A 0) (A 2)))))))) Pill.nh93b9cc514f8c))) (C (A 0) (A 2046)))))
noncomputable def x516 : Noun := link_no_info% C (C (A 10) (C (C (A 46) (C (A 1) (A 1886351972))) (C (A 0) (A 1)))) (C (A 7) (C (C (A 10) (C (C (A 766) (C (A 0) (A 130814))) (C (A 0) (A 1)))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C x514 (C (A 7) (C (C (A 10) (C (C (A 6) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 8) x515)))))))))))
noncomputable def x517 : Noun := link_no_info% C (C (A 10) (C (C (A 32510) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 348) (C (A 0) (A 511)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 2044)) (C (C (A 0) (A 4090)) (C (A 0) (A 62))))) (C (A 0) (A 2)))))))) (C (A 8) (C Pill.nh47ba83b2fcb9 (C (A 7) x516)))))))
noncomputable def x518 : Noun := link_no_info% C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 4194303)))) (C (A 9) (C (A 764) (C (A 10) (C (C (A 6) (C (A 0) (A 516062))) (C (A 0) (A 2)))))))) Pill.comp.hc5808a113229)) (C (A 6) (C Pill.comp.hea6e60cb1a1d (C (C (A 6) (C (C (A 3) (C (A 0) (A 28))) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C Pill.comp.h08e94153e09a (C (A 7) x517))))) (C (A 0) (A 0))))) (C (C (A 0) (A 5)) (C (A 0) (A 62))))))
noncomputable def x519 : Noun := link_no_info% C (C (A 6) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 4194303)))) (C (A 9) (C (A 381) (C (A 10) (C (C (A 6) (C (A 0) (A 1006))) (C (A 0) (A 2)))))))) Pill.comp.h8db95583458a)) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 6) (C (C (A 6) (C (C (A 8) (C Pill.nh1216f4a0d4cd Pill.comp.hc5808a113229)) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 8) (C Pill.nh3f16d75d913a Pill.comp.hc5808a113229)) (C (C (A 1) (A 0)) (C (A 1) (A 1)))))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1)))
noncomputable def x520 : Noun := link_no_info% C (C (A 1) (C (A 1936287860) (A 0))) (C (A 6) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 4194303)))) (C (A 9) (C (A 381) (C (A 10) (C (C (A 6) (C (A 0) (A 1007))) (C (A 0) (A 2)))))))) Pill.comp.h8db95583458a)) (C (C (A 1) (C (C (A 1936287860) (A 0)) (C (A 1936287860) (A 0)))) (C (A 1) (C (A 1936287860) (A 0))))))
noncomputable def x521 : Noun := link_no_info% C (C (A 8) (C (C (A 9) (C (A 8) (C (A 0) (A 8388607)))) Pill.nhd43a1e73254d)) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 14) (C (A 0) (A 2))) (C (A 10) (C (C (A 6) (C (A 4) (C (A 0) (A 2)))) (C (A 0) (A 3)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 14) (C (A 4) (C (A 0) (A 2)))) (C (A 10) (C (C (A 6) (C (A 0) (A 2))) (C (A 0) (A 3)))))))))
noncomputable def x522 : Noun := link_no_info% C (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 14)))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 6) (C (C (A 6) (C Pill.nh14cab0c9e2d4 (C (C (A 1) (A 0)) (C (A 6) (C (C (A 6) x519) (C (C (A 1) (A 0)) (C (A 1) (A 1)))))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 6) (C Pill.nh14cab0c9e2d4 x520)) (C (A 8) x521))
noncomputable def x523 : Noun := link_no_info% C (C (A 10) (C (C (A 5) (C (A 8) (C (C (A 9) (C (A 11198) (C (A 0) (A 15)))) Pill.nh7258c42e8ce9))) (C (A 0) (A 1)))) (C (A 8) (C (C (A 1) (A 1)) (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 8) (C Pill.nh3f16d75d913a Pill.comp.h8db95583458a)) (C (C (A 6) x522) (C (A 1) (C (A 1936287860) (A 0))))))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))))
noncomputable def n37 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 1032127) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.get.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7628135) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 17).fol) (some (Prod.mk (bellAt store table 17) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n38 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (C (A 1) (A 0)) (C (A 0) (A 0))) (C Pill.nh3d7e99d61f47 Pill.nh41cefb4283cc))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 262143)))) (C (A 9) (C (A 764) (C (A 10) (C (C (A 6) (C (A 0) (A 1918))) (C (A 0) (A 2)))))))) Pill.comp.h9ec1dc9ce37c)) (C (A 6) (C Pill.comp.hea6e60cb1a1d x148))))))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28259022560587369) (C (C (A 0) (A 32767)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 30) (Nomm.cons (Nomm.n0 1020) (Nomm.cons (Nomm.n0 2042) (Nomm.n0 32510)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 21).fol) (some (Prod.mk (bellAt store table 21) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1))
noncomputable def n39 : Nomm := (Nomm.n7 (Nomm.n10 32510 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 511) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 0)) (C (C (A 1) (A 0)) (C (A 0) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 20) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 1)))) (C Pill.nh504f2bd98022 (C (A 0) (A 29)))))) (C (A 0) (A 2)))))))) (C (A 7) x523)))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 6) (Nomm.n0 62)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 5).fol) (some (Prod.mk (bellAt store table 5) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n0 2) (Nomm.n10 32703 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 33554431) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 8372159) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.put.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7632240) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 126) (Nomm.n0 6)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 18).fol) (some (Prod.mk (bellAt store table 18) (Prod.mk none Sock.dunno)))))) (Nomm.n0 254))))))
noncomputable def n40 : Nomm := (Nomm.n7 n38 n39)
noncomputable def n41 : Nomm := (Nomm.n7 (Nomm.n0 1) n40)
noncomputable def n42 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 2)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) n41 (Nomm.cons (Nomm.n0 5) (Nomm.n0 62)))
noncomputable def x524 : Noun := link_no_info% C (C (A 10) (C (C (A 214) (C (A 6) (C (C (A 0) (A 27)) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 262143)))) (C (A 9) (C (A 84) (C (A 10) (C (C (A 6) (C (A 0) (A 470))) (C (A 0) (A 2)))))))) Pill.comp.h9ec1dc9ce37c)) (C (A 0) (A 214)))))) (C (A 0) (A 1)))) (C (C Pill.nhe9e73a5c3ef0 (C (A 4) Pill.nhe9e73a5c3ef0)) (C (A 0) (A 26)))
noncomputable def x525 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) (C (C (C (A 1) (C (A 0) (A 0))) (C (A 0) (A 26))) (C (A 7) (C (C (A 10) (C (C (A 52) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 262143)))) (C (A 9) (C (A 84) (C (A 10) (C (C (A 6) (C (A 0) (A 116))) (C (A 0) (A 2)))))))) Pill.comp.h9ec1dc9ce37c))) (C (A 0) (A 1)))) (C (A 7) x524))))
noncomputable def n45 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (C (A 0) (C (A 0) (A 0)))) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C Pill.nhc636118663aa (C (C (A 6) x525) (C (C (A 0) (A 12)) (C (A 0) (A 26))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 28) (Nomm.cons (Nomm.n0 119) (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 9).fol) (some (Prod.mk (bellAt store table 9) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1))
noncomputable def n46 : Nomm := (Nomm.n5 (Nomm.n1 (A 2)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1048575) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.cap.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7364963) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 122) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 24).fol) (some (Prod.mk (bellAt store table 24) (Prod.mk none Sock.dunno)))))))
noncomputable def n47 : Nomm := (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 26 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1048575) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.mas.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7561581) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 122) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 25).fol) (some (Prod.mk (bellAt store table 25) (Prod.mk none Sock.dunno)))))) (Nomm.n10 12 (Nomm.n0 4) (Nomm.n0 3))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 3).fol) (some (Prod.mk (bellAt store table 3) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 247 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.cons (Nomm.cons (Nomm.n0 2) (Nomm.n0 13)) (Nomm.n0 247))))))
noncomputable def n48 : Nomm := (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 26 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1048575) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.mas.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7561581) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 122) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 25).fol) (some (Prod.mk (bellAt store table 25) (Prod.mk none Sock.dunno)))))) (Nomm.n10 12 (Nomm.n0 5) (Nomm.n0 3))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 3).fol) (some (Prod.mk (bellAt store table 3) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 247 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.cons (Nomm.cons (Nomm.n0 12) (Nomm.n0 2)) (Nomm.n0 247))))))
noncomputable def n49 : Nomm := (Nomm.n6 n46 n47 n48)
noncomputable def n50 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n49)
noncomputable def n51 : Nomm := (Nomm.n7 (Nomm.n10 119 (Nomm.n0 5) (Nomm.n0 1)) n50)
noncomputable def n52 : Nomm := (Nomm.n7 n45 n51)
noncomputable def n53 : Nomm := (Nomm.n7 (Nomm.n0 1) n52)
noncomputable def x526 : Noun := link_no_info% C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C Pill.nh604e45ef87d3 (C (A 10) (C (C (A 12) (C (A 0) (A 4))) (C (A 0) (A 3)))))))))) (C (A 7) (C (C (A 10) (C (C (A 247) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (C (C (A 0) (A 2)) (C (A 0) (A 13))) (C (A 0) (A 247)))))))
noncomputable def x527 : Noun := link_no_info% C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C Pill.nh604e45ef87d3 (C (A 10) (C (C (A 12) (C (A 0) (A 5))) (C (A 0) (A 3)))))))))) (C (A 7) (C (C (A 10) (C (C (A 247) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (C (C (A 0) (A 12)) (C (A 0) (A 2))) (C (A 0) (A 247)))))))
noncomputable def x528 : Noun := link_no_info% C (C (A 10) (C (C (A 119) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 2)) (C (A 8) (C (C (A 9) (C (A 22) (C (A 0) (A 1048575)))) Pill.comp.hfb68a35652b8)))) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x526))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x527))))))))
noncomputable def x529 : Noun := link_no_info% C (C (C (A 0) (A 54)) (C (A 0) (A 55))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 12212) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (C (A 0) (A 119)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0))))))) (C (A 0) (A 2)))))))))) (C (A 7) x528)))))
noncomputable def x530 : Noun := link_no_info% C (C (A 1) (A 0)) (C (A 6) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 5)) (C Pill.nhab2122ffcf65 (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 11) (C (A 0) (A 511)))) (C (A 9) (C (A 47) (C (A 0) (A 1)))))) Pill.comp.hd5a26f548382))))) (C (A 0) (A 3)))))) (C (C (A 1) (A 0)) (C (A 1) (A 1)))))
noncomputable def x531 : Noun := link_no_info% C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 24)))) (C (C (C (A 0) (A 50)) (C (A 0) (A 51))) (C (C (A 0) (A 24)) (C (A 0) (A 25)))))) (C (A 6) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 4)) (C Pill.nh23a1e70d2c50 (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 11) (C (A 0) (A 511)))) (C (A 9) (C (A 686) (C (A 0) (A 1)))))) Pill.comp.hd5a26f548382))))) (C (A 0) (A 3)))))) x530))
noncomputable def x532 : Noun := link_no_info% C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 24)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 24)))) (C (C (A 1) (A 0)) (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 24)))))))))) (C (C (A 1) (A 1)) (C (A 6) (C Pill.nhd37299fa5a7d (C (C (A 8) x531) (C (A 1) (A 0))))))
noncomputable def x533 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 12)))) (C (C (A 1) (C (A 1701736302) (A 0))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 12)))) (C (C (A 0) (A 26)) (C (A 6) (C (C (A 3) (C (A 0) (A 12))) (C (C (A 0) (A 12)) (C (A 11) (C (C (A 1936945012) (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 12))))) (C (A 0) (A 26)))))))))))
noncomputable def x534 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 12)))) (C (C (A 1) (C (A 1701736302) (A 0))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 12)))) (C (C (A 0) (A 27)) (C (A 6) (C (C (A 3) (C (A 0) (A 12))) (C (C (A 0) (A 13)) (C (A 11) (C (C (A 1936945012) (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 12))))) (C (A 0) (A 27)))))))))))
noncomputable def n63 : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1701736302) (A 0)) (C (C (A 1701736302) (A 0)) (C (A 1) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) x532)) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 58) (Nomm.cons (Nomm.n0 118) (Nomm.n0 119))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 14).fol) (some (Prod.mk (bellAt store table 14) (Prod.mk none Sock.dunno)))))) (Nomm.n1 (A 1)) (Nomm.n1 (A 0)))
noncomputable def n64 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 12)))) (C (C (A 1) (C (A 1701736302) (A 0))) (C (A 6) x533))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 118) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 12)) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 12)) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 12)) (Nomm.n0 26) (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n0 12) (Nomm.n11d 1936945012 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 12)) (Nomm.n0 26) (store.env 48)))))))))
noncomputable def n65 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.so.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28531) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.so.hed.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6579560) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 119) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n0 6) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 12)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 13)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))) (Nomm.n1 (C (A 1) (A 0))) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 26)) (Nomm.cons (Nomm.n0 24) (Nomm.n0 26))))))))
noncomputable def n66 : Nomm := (Nomm.cons n64 n65)
noncomputable def n67 : Nomm := (Nomm.cons (Nomm.n0 52) n66)
noncomputable def n68 : Nomm := (Nomm.cons (Nomm.n0 24) n67)
noncomputable def n69 : Nomm := (Nomm.n10 6 n68 (Nomm.n0 1))
noncomputable def n70 : Nomm := (Nomm.n7 n69 (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 4).fol) (some (Prod.mk (bellAt store table 4) (Prod.mk none Sock.dunno)))))
noncomputable def n71 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 12)))) (C (C (A 1) (C (A 1701736302) (A 0))) (C (A 6) x534))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 118) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 12)) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 12)) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 12)) (Nomm.n0 27) (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n0 13) (Nomm.n11d 1936945012 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 12)) (Nomm.n0 27) (store.env 107)))))))))
noncomputable def n72 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.so.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28531) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.so.tel.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7103860) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 119) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n0 6) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 12)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 13)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))) (Nomm.n1 (C (A 1) (A 0))) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 27)) (Nomm.cons (Nomm.n0 25) (Nomm.n0 27))))))))
noncomputable def n73 : Nomm := (Nomm.cons n71 n72)
noncomputable def n74 : Nomm := (Nomm.cons (Nomm.n0 53) n73)
noncomputable def n75 : Nomm := (Nomm.cons (Nomm.n0 25) n74)
noncomputable def n76 : Nomm := (Nomm.n10 6 n75 (Nomm.n0 1))
noncomputable def n77 : Nomm := (Nomm.n7 n76 (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 4).fol) (some (Prod.mk (bellAt store table 4) (Prod.mk none Sock.dunno)))))
noncomputable def n78 : Nomm := (Nomm.n6 n77 (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))
noncomputable def n79 : Nomm := (Nomm.n6 n70 n78 (Nomm.n1 (A 1)))
noncomputable def n80 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) n63 n79)
noncomputable def x535 : Noun := link_no_info% C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 12) (C (A 0) (A 57))) (C (A 0) (A 3)))))))) (C (A 7) (C (C (A 10) (C (C (A 246) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (C (C (A 0) (A 6)) (C (A 0) (A 2))) (C (A 0) (A 246))))))))
noncomputable def x536 : Noun := link_no_info% C (A 10) (C (C (A 122) (C (A 6) (C (C (A 5) (C (C (A 1) (A 2)) (C (A 8) (C (C (A 9) (C (A 22) (C (A 0) (A 4194303)))) Pill.comp.h8db95583458a)))) (C (C (A 0) (A 4)) (C (A 0) (A 5)))))) (C (A 10) (C (C (A 6) (C (A 8) (C (C (A 9) (C (A 47) (C (A 0) (A 4194303)))) Pill.comp.h8db95583458a))) (C (A 0) (A 3)))))
noncomputable def x537 : Noun := link_no_info% C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 12212) (C (A 0) (A 31)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 250)) (C (C (A 0) (A 502)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 1))))))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 10) (C (C (A 502) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 9) (C (A 2) x536))))))
noncomputable def x538 : Noun := link_no_info% C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C (C (C (A 1) (A 0)) (C (A 0) (A 118))) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 6)))) (C (C (C (A 0) (A 122)) (C (A 0) (A 246))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x537))))))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))
noncomputable def x539 : Noun := link_no_info% C Pill.nh79b839f36a69 (C (C (A 8) (C (C (A 0) (A 25)) x538)) (C (A 6) (C Pill.nhcadcf37a4f6d (C (C (C (A 1) (A 0)) (C (A 0) (A 54))) (C (A 6) (C Pill.nh129857482d74 (C Pill.nh99798ebd2701 (C (A 6) (C Pill.nhc0702340ac3a (C Pill.nh99798ebd2701 (C (A 6) (C Pill.nh7dacfe77c04e Pill.nhf9dc53a6e1ab))))))))))))
noncomputable def x540 : Noun := link_no_info% C (A 6) (C Pill.nhf430edaa3c3b (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) Pill.nh2473897a4bd6)) (C (A 7) (C (C (A 10) (C (C (A 118) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) x535)))))))))) (C (A 6) x539)))
noncomputable def x541 : Noun := link_no_info% C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) (C (C (A 0) (A 13)) (C (A 10) (C (C (A 6) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 262143)))) Pill.nhdf7b7df2ca62)) Pill.comp.h9ec1dc9ce37c))) (C (A 0) (A 13))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 25)) Pill.nh2473897a4bd6)) (C (A 0) (A 1))))))
noncomputable def n88 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 250) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.has.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7561576) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 30) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 16).fol) (some (Prod.mk (bellAt store table 16) (Prod.mk none Sock.dunno))))))
noncomputable def n89 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 502) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.has.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7561576) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 30) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 16).fol) (some (Prod.mk (bellAt store table 16) (Prod.mk none Sock.dunno))))))
noncomputable def n90 : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 1006) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.has.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7561576) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 30) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 16).fol) (some (Prod.mk (bellAt store table 16) (Prod.mk none Sock.dunno)))))) (Nomm.n1 (A 1)) (Nomm.n1 (A 0)))
noncomputable def n91 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 502) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.has.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7561576) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 16).fol) (some (Prod.mk (bellAt store table 16) (Prod.mk none Sock.dunno)))))) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 250) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.has.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7561576) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 16).fol) (some (Prod.mk (bellAt store table 16) (Prod.mk none Sock.dunno)))))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))
noncomputable def n92 : Nomm := (Nomm.n6 n90 n91 (Nomm.n1 (A 1)))
noncomputable def n93 : Nomm := (Nomm.n6 n92 (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))
noncomputable def n94 : Nomm := (Nomm.n6 n89 (Nomm.n1 (A 0)) n93)
noncomputable def n95 : Nomm := (Nomm.n6 n94 (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))
noncomputable def n96 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 14)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) n95 (Nomm.n1 (A 1)))
noncomputable def n97 : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 502) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.has.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7561576) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 30) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 16).fol) (some (Prod.mk (bellAt store table 16) (Prod.mk none Sock.dunno)))))) (Nomm.n1 (C (A 1936287860) (A 0))) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 1007) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.has.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7561576) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 30) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 16).fol) (some (Prod.mk (bellAt store table 16) (Prod.mk none Sock.dunno)))))) (Nomm.n1 (C (C (A 1936287860) (A 0)) (C (A 1936287860) (A 0)))) (Nomm.n1 (C (A 1936287860) (A 0)))))
noncomputable def n98 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 8388607) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (A 1))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.mul.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7107949) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 2))) (Nomm.n0 30)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 26).fol) (some (Prod.mk (bellAt store table 26) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n7 (Nomm.n10 14 (Nomm.n0 2) (Nomm.n10 6 (Nomm.n4 (Nomm.n0 2)) (Nomm.n0 3))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 6).fol) (some (Prod.mk (bellAt store table 6) (Prod.mk none Sock.dunno))))) (Nomm.n7 (Nomm.n10 14 (Nomm.n4 (Nomm.n0 2)) (Nomm.n10 6 (Nomm.n0 2) (Nomm.n0 3))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 6).fol) (some (Prod.mk (bellAt store table 6) (Prod.mk none Sock.dunno)))))))
noncomputable def n99 : Nomm := (Nomm.n6 n96 n97 n98)
noncomputable def n100 : Nomm := (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 26 (Nomm.n0 52) (Nomm.n10 12 (Nomm.n0 24) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 7).fol) (some (Prod.mk (bellAt store table 7) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 59 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 26 (Nomm.n0 117) (Nomm.n10 12 (Nomm.n0 57) (Nomm.n0 3))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 7).fol) (some (Prod.mk (bellAt store table 7) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 123 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.cons (Nomm.cons (Nomm.n0 6) (Nomm.n0 2)) (Nomm.n0 123))))))))))
noncomputable def n101 : Nomm := (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C Pill.nhc636118663aa x541))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 28) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C Pill.nhc636118663aa x541))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 58) (Nomm.n0 59)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 12).fol) (some (Prod.mk (bellAt store table 12) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 12).fol) (some (Prod.mk (bellAt store table 12) (Prod.mk none Sock.dunno)))))))
noncomputable def n102 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n6 (Nomm.n3 (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) n100 n101)
noncomputable def x542 : Noun := link_no_info% C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 26) (C (A 0) (A 117))) (C (A 10) (C (C (A 12) (C (A 0) (A 57))) (C (A 0) (A 3)))))))))) (C (A 7) (C (C (A 10) (C (C (A 123) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (C (C (A 0) (A 6)) (C (A 0) (A 2))) (C (A 0) (A 123)))))))
noncomputable def x543 : Noun := link_no_info% C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 26) (C (A 0) (A 52))) (C (A 10) (C (C (A 12) (C (A 0) (A 24))) (C (A 0) (A 1)))))))))) (C (A 7) (C (C (A 10) (C (C (A 59) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x542)))))))
noncomputable def x544 : Noun := link_no_info% C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x543))) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 9) (C (A 11198) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 11198) (C (A 0) (A 7)))) Pill.nh1545b036b4c0)))))) (C (A 0) (A 2)))))))))
noncomputable def n106 : Nomm := (Nomm.n10 52 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 262143) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 116) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.put.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7632240) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 28) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 15).fol) (some (Prod.mk (bellAt store table 15) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n107 : Nomm := (Nomm.n10 214 (Nomm.n6 (Nomm.n0 27) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 262143) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 470) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.put.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7632240) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 28) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 15).fol) (some (Prod.mk (bellAt store table 15) (Prod.mk none Sock.dunno)))))) (Nomm.n0 214)) (Nomm.n0 1))
noncomputable def n108 : Nomm := (Nomm.cons (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 524287) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (A 1))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.mul.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7107949) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 2))) (Nomm.n0 28)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 26).fol) (some (Prod.mk (bellAt store table 26) (Prod.mk none Sock.dunno)))))) (Nomm.n4 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 524287) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (A 1))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.mul.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7107949) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 2))) (Nomm.n0 28)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 26).fol) (some (Prod.mk (bellAt store table 26) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 26))
noncomputable def n109 : Nomm := (Nomm.n7 n107 n108)
noncomputable def n110 : Nomm := (Nomm.n7 n106 n109)
noncomputable def n111 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 12)) (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 26)) n110)
noncomputable def n112 : Nomm := (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 12 (Nomm.n0 24) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 10).fol) (some (Prod.mk (bellAt store table 10) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 118 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 12 (Nomm.n0 57) (Nomm.n0 3)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 10).fol) (some (Prod.mk (bellAt store table 10) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 246 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.cons (Nomm.cons (Nomm.n0 6) (Nomm.n0 2)) (Nomm.n0 246))))))))))
noncomputable def n113 : Nomm := (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 12 (Nomm.n0 25) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 10).fol) (some (Prod.mk (bellAt store table 10) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 118 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C Pill.nhc636118663aa x541))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 6) (Nomm.n0 246)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 12).fol) (some (Prod.mk (bellAt store table 12) (Prod.mk none Sock.dunno)))))))))))
noncomputable def n114 : Nomm := (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 12 (Nomm.n0 25) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 10).fol) (some (Prod.mk (bellAt store table 10) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 118 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C Pill.nhc636118663aa x541))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 6) (Nomm.n0 246)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 12).fol) (some (Prod.mk (bellAt store table 12) (Prod.mk none Sock.dunno)))))))))))
noncomputable def n115 : Nomm := (Nomm.n7 (Nomm.n10 246 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.n7 (Nomm.n10 246 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 31) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C Pill.nhc636118663aa x541))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 6) (Nomm.n0 502)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 12).fol) (some (Prod.mk (bellAt store table 12) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 487)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 3902)) (Nomm.n6 (Nomm.n5 (Nomm.n0 247) (Nomm.n0 1950)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 1)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) x6)) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 27).fol) (some (Prod.mk (bellAt store table 27) (Prod.mk none Sock.dunno)))))))) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 31) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C Pill.nhc636118663aa x541))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 14) (Nomm.n0 502)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 12).fol) (some (Prod.mk (bellAt store table 12) (Prod.mk none Sock.dunno)))))))))))
noncomputable def n116 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 12 (Nomm.n0 230) (Nomm.n0 3)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 10).fol) (some (Prod.mk (bellAt store table 10) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) n115)
noncomputable def n117 : Nomm := (Nomm.n7 (Nomm.n0 1) n116)
noncomputable def n118 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n117)
noncomputable def n119 : Nomm := (Nomm.n7 (Nomm.n10 118 (Nomm.n0 5) (Nomm.n0 1)) n118)
noncomputable def n120 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 12 (Nomm.n0 50) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 10).fol) (some (Prod.mk (bellAt store table 10) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) n119)
noncomputable def n121 : Nomm := (Nomm.n7 (Nomm.n0 1) n120)
noncomputable def n122 : Nomm := (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 12 (Nomm.n0 50) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 10).fol) (some (Prod.mk (bellAt store table 10) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 118 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 12 (Nomm.n0 115) (Nomm.n0 3)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 10).fol) (some (Prod.mk (bellAt store table 10) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 246 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 31) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C Pill.nhc636118663aa x541))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 14) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 31) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C Pill.nhc636118663aa x541))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 6) (Nomm.n0 502)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 12).fol) (some (Prod.mk (bellAt store table 12) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 12).fol) (some (Prod.mk (bellAt store table 12) (Prod.mk none Sock.dunno)))))))))))))))
noncomputable def n123 : Nomm := (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 12 (Nomm.n0 50) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 10).fol) (some (Prod.mk (bellAt store table 10) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 118 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 12 (Nomm.n0 115) (Nomm.n0 3)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 10).fol) (some (Prod.mk (bellAt store table 10) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 246 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 31) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C Pill.nhc636118663aa x541))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 14) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 31) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C Pill.nhc636118663aa x541))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 6) (Nomm.n0 502)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 12).fol) (some (Prod.mk (bellAt store table 12) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 12).fol) (some (Prod.mk (bellAt store table 12) (Prod.mk none Sock.dunno)))))))))))))))
noncomputable def n124 : Nomm := (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 12 (Nomm.n0 230) (Nomm.n0 3)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 10).fol) (some (Prod.mk (bellAt store table 10) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 246 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 12 (Nomm.n0 487) (Nomm.n0 7)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 10).fol) (some (Prod.mk (bellAt store table 10) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 502 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (A 0))))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 0) (A 12)) (C (A 0) (A 26)))) (C (C (C (A 0) (A 12)) (C (A 0) (A 27))) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 12))) Pill.nh4f1984e58be3)) x544)))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 14) (Nomm.cons (Nomm.n0 6) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C Pill.nhc636118663aa x541))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 30) (Nomm.n0 1014)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 12).fol) (some (Prod.mk (bellAt store table 12) (Prod.mk none Sock.dunno))))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 7).fol) (some (Prod.mk (bellAt store table 7) (Prod.mk none Sock.dunno))))))))))))))
noncomputable def n125 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n124)
noncomputable def n126 : Nomm := (Nomm.n7 (Nomm.n10 118 (Nomm.n0 5) (Nomm.n0 1)) n125)
noncomputable def n127 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 12 (Nomm.n0 50) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 10).fol) (some (Prod.mk (bellAt store table 10) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) n126)
noncomputable def n128 : Nomm := (Nomm.n7 (Nomm.n0 1) n127)
noncomputable def n129 : Nomm := (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 12 (Nomm.n0 50) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 10).fol) (some (Prod.mk (bellAt store table 10) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 118 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.n7 (Nomm.n10 26 (Nomm.n0 2) (Nomm.n10 12 (Nomm.n0 115) (Nomm.n0 3))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 10).fol) (some (Prod.mk (bellAt store table 10) (Prod.mk none Sock.dunno)))))))))
noncomputable def n130 : Nomm := (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 12 (Nomm.n0 101) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 10).fol) (some (Prod.mk (bellAt store table 10) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 118 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 12 (Nomm.n0 115) (Nomm.n0 3)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 10).fol) (some (Prod.mk (bellAt store table 10) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 246 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 31) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (A 0)))))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 26)))) x529))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 6) (Nomm.cons (Nomm.n0 996) (Nomm.cons (Nomm.n0 14) (Nomm.n0 502)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 3).fol) (some (Prod.mk (bellAt store table 3) (Prod.mk none Sock.dunno))))))))))))))
noncomputable def n131 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 50)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n7 (Nomm.n10 12 (Nomm.n0 102) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 10).fol) (some (Prod.mk (bellAt store table 10) (Prod.mk none Sock.dunno))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 12 (Nomm.n0 101) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 10).fol) (some (Prod.mk (bellAt store table 10) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 118 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.n7 (Nomm.n10 54 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C Pill.nhc636118663aa x541))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 6) (Nomm.n0 246)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 12).fol) (some (Prod.mk (bellAt store table 12) (Prod.mk none Sock.dunno)))))) (Nomm.n10 12 (Nomm.n0 230) (Nomm.n0 3))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 10).fol) (some (Prod.mk (bellAt store table 10) (Prod.mk none Sock.dunno))))))))))
noncomputable def n132 : Nomm := (Nomm.n11d 1936945012 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n5 (Nomm.n1 (A 1851876717)) (Nomm.n0 24)) (Nomm.n1 (A 1))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 12 (Nomm.n0 50) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 10).fol) (some (Prod.mk (bellAt store table 10) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 118 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.n7 (Nomm.n10 54 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C Pill.nhc636118663aa x541))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 122) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C Pill.nhc636118663aa x541))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 6) (Nomm.n0 246)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 12).fol) (some (Prod.mk (bellAt store table 12) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 12).fol) (some (Prod.mk (bellAt store table 12) (Prod.mk none Sock.dunno)))))) (Nomm.n10 12 (Nomm.n0 462) (Nomm.n0 3))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 10).fol) (some (Prod.mk (bellAt store table 10) (Prod.mk none Sock.dunno))))))))) (store.env 720))
noncomputable def n133 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n5 (Nomm.n1 (A 11)) (Nomm.n0 24)) (Nomm.n1 (A 1))) n131 n132)
noncomputable def n134 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n5 (Nomm.n1 (A 10)) (Nomm.n0 24)) (Nomm.n1 (A 1))) n130 n133)
noncomputable def n135 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n5 (Nomm.n1 (A 7)) (Nomm.n0 24)) (Nomm.n1 (A 1))) n129 n134)
noncomputable def n136 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n5 (Nomm.n1 (A 6)) (Nomm.n0 24)) (Nomm.n1 (A 1))) n128 n135)
noncomputable def n137 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n5 (Nomm.n1 (A 12)) (Nomm.n0 24)) (Nomm.n1 (A 1))) n123 n136)
noncomputable def n138 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n5 (Nomm.n1 (A 5)) (Nomm.n0 24)) (Nomm.n1 (A 1))) n122 n137)
noncomputable def n139 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n5 (Nomm.n1 (A 2)) (Nomm.n0 24)) (Nomm.n1 (A 1))) n121 n138)
noncomputable def n140 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n5 (Nomm.n1 (A 4)) (Nomm.n0 24)) (Nomm.n1 (A 1))) n114 n139)
noncomputable def n141 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n5 (Nomm.n1 (A 3)) (Nomm.n0 24)) (Nomm.n1 (A 1))) n113 n140)
noncomputable def n142 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 24)) (Nomm.n1 (A 1))) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 54)) n141)
noncomputable def n143 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 24)) (Nomm.n1 (A 1))) (Nomm.n7 (Nomm.cons (Nomm.n0 25) (Nomm.n0 1)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 2)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 118)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 6)))) (C (C (C (A 0) (A 122)) (C (A 0) (A 246))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x537))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 11).fol) (some (Prod.mk (bellAt store table 11) (Prod.mk none Sock.dunno)))))))) n142)
noncomputable def n144 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 31) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (C (A 0) (C (A 0) (A 0)))) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C Pill.nhc636118663aa (C (C (A 6) x525) (C (C (A 0) (A 12)) (C (A 0) (A 26))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 250) (Nomm.cons (Nomm.n0 502) (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 1))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 9).fol) (some (Prod.mk (bellAt store table 9) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1))
noncomputable def n145 : Nomm := (Nomm.n7 (Nomm.n10 502 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.n7 (Nomm.n10 122 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 2)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.cap.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7364963) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 30) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 24).fol) (some (Prod.mk (bellAt store table 24) (Prod.mk none Sock.dunno))))))) (Nomm.n0 4) (Nomm.n0 5)) (Nomm.n10 6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.mas.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7561581) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 30) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 25).fol) (some (Prod.mk (bellAt store table 25) (Prod.mk none Sock.dunno)))))) (Nomm.n0 3))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 11).fol) (some (Prod.mk (bellAt store table 11) (Prod.mk none Sock.dunno)))))))
noncomputable def n146 : Nomm := (Nomm.n7 n144 n145)
noncomputable def n147 : Nomm := (Nomm.n7 (Nomm.n0 1) n146)
noncomputable def x545 : Noun := link_no_info% C (C (A 3) (C (A 0) (A 24))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 3) (C (A 0) (A 26))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 26)))) (C (C (A 6) (C (C (A 3) (C (A 0) (A 27))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 1) (A 0)) (C (A 1) (A 1)))))))))
noncomputable def n149 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1701736302) (A 0)) (C (A 1) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 24)))) (C (C (A 1) (A 0)) (C (A 6) x545))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 58) (Nomm.n0 59)) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 24)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n3 (Nomm.n0 24)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n3 (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 26)) (Nomm.n6 (Nomm.n3 (Nomm.n0 27)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))))))))
noncomputable def n150 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 12)))) (C (C (A 1) (C (A 1701736302) (A 0))) (C (A 6) x533))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 122) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 12)) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 12)) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 12)) (Nomm.n0 26) (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n0 12) (Nomm.n11d 1936945012 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 12)) (Nomm.n0 26) (store.env 48)))))))))
noncomputable def n151 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 511) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.so.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28531) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.so.hed.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6579560) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 123) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n0 6) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 12)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 13)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))) (Nomm.n1 (C (A 1) (A 0))) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 26)) (Nomm.cons (Nomm.n0 24) (Nomm.n0 26))))))))
noncomputable def n152 : Nomm := (Nomm.cons n150 n151)
noncomputable def n153 : Nomm := (Nomm.cons (Nomm.n0 4) n152)
noncomputable def n154 : Nomm := (Nomm.n10 6 n153 (Nomm.n0 3))
noncomputable def n155 : Nomm := (Nomm.n7 n154 (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 14).fol) (some (Prod.mk (bellAt store table 14) (Prod.mk none Sock.dunno)))))
noncomputable def n156 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 12)))) (C (C (A 1) (C (A 1701736302) (A 0))) (C (A 6) x534))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 122) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 12)) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 12)) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 12)) (Nomm.n0 27) (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n0 13) (Nomm.n11d 1936945012 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 12)) (Nomm.n0 27) (store.env 107)))))))))
noncomputable def n157 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 511) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.so.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28531) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.so.tel.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7103860) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 123) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n0 6) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 12)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 13)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))) (Nomm.n1 (C (A 1) (A 0))) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 27)) (Nomm.cons (Nomm.n0 25) (Nomm.n0 27))))))))
noncomputable def n158 : Nomm := (Nomm.cons n156 n157)
noncomputable def n159 : Nomm := (Nomm.cons (Nomm.n0 5) n158)
noncomputable def n160 : Nomm := (Nomm.n10 6 n159 (Nomm.n0 3))
noncomputable def n161 : Nomm := (Nomm.n7 n160 (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 14).fol) (some (Prod.mk (bellAt store table 14) (Prod.mk none Sock.dunno)))))
noncomputable def n162 : Nomm := (Nomm.n6 n161 (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))
noncomputable def n163 : Nomm := (Nomm.n6 n155 (Nomm.n1 (A 0)) n162)
noncomputable def n164 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 24)) (Nomm.cons (Nomm.n0 50) (Nomm.n0 51)) (Nomm.cons (Nomm.n0 24) (Nomm.n0 25))) (Nomm.n0 1)) n163)
noncomputable def n165 : Nomm := (Nomm.n6 n149 n164 (Nomm.n1 (A 0)))

attribute [link_gen] n2 n3 n4 n5 n6 n10 n11 n12 n13 n14 n15 n16 n17 n18 n19 n20 n21 n22 n23 n24
attribute [link_gen] n25 n26 n37 n38 n39 n40 n41 n42 n45 n46 n47 n48 n49 n50 n51 n52 n53 n63 n64 n65
attribute [link_gen] n66 n67 n68 n69 n70 n71 n72 n73 n74 n75 n76 n77 n78 n79 n80 n88 n89 n90 n91 n92
attribute [link_gen] n93 n94 n95 n96 n97 n98 n99 n100 n101 n102 n106 n107 n108 n109 n110 n111 n112 n113 n114 n115
attribute [link_gen] n116 n117 n118 n119 n120 n121 n122 n123 n124 n125 n126 n127 n128 n129 n130 n131 n132 n133 n134 n135
attribute [link_gen] n136 n137 n138 n139 n140 n141 n142 n143 n144 n145 n146 n147 n149 n150 n151 n152 n153 n154 n155 n156
attribute [link_gen] n157 n158 n159 n160 n161 n162 n163 n164 n165

/-- The row of `s6/comp/$/callee-need/$`. -/
noncomputable abbrev «s6/comp/$/callee-need/$».row : Row := row0

theorem «s6/comp/$/callee-need/$».row_at : table.get 0 = some «s6/comp/$/callee-need/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/callee-need/$`, as the dump has it. -/
noncomputable def «s6/comp/$/callee-need/$».nomm : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n5 (Nomm.n1 (A 1886351972)) (Nomm.n0 110)))) (Nomm.cons (Nomm.n1 (C (A 1936287860) (A 0))) (Nomm.n0 30)) n6)

theorem «s6/comp/$/callee-need/$».nomm_eq : nommOf store table «s6/comp/$/callee-need/$».row.c = «s6/comp/$/callee-need/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/callee-need/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/callee-need/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/callee-need/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/callee-need/$».row.f) = nommG lib gul t x «s6/comp/$/callee-need/$».nomm :=
  «s6/comp/$/callee-need/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/callee-need/$».row_at row0_checked gul t hx

/-- the formula of row 0: s6/comp/$/callee-need/$ -/
noncomputable def formula0 : Noun := (C (A 6) (C (C (A 9) (C (A 12026) (C (A 0) (A 7)))) (C (C (C (A 1) (C (A 1936287860) (A 0))) (C (A 0) (A 30))) (C (A 8) x513))))

@[link_gen] theorem bell0_formula : (bellAt store table 0).fol = formula0 := by kernel_rfl

/-- the formula of row 2: s6/comp/$/nary-shape/$ -/
noncomputable def formula2 : Noun := (C (A 8) x510)

@[link_gen] theorem bell2_formula : (bellAt store table 2).fol = formula2 := by kernel_rfl

/-- the formula of row 17: None -/
noncomputable def formula17 : Noun := Pill.by.get.battery

@[link_gen] theorem bell17_formula : (bellAt store table 17).fol = formula17 := by kernel_rfl

/-- the formula of row 19: s15/biff/$ -/
noncomputable def formula19 : Noun := Pill.biff.battery

@[link_gen] theorem bell19_formula : (bellAt store table 19).fol = formula19 := by kernel_rfl

/-- the formula of row 20: s6/bake-need-ord/$ -/
noncomputable def formula20 : Noun := (C (A 8) (C (C (A 0) (A 13)) (C (A 8) (C (C (A 1) (C (A 6) x108)) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))

@[link_gen] theorem bell20_formula : (bellAt store table 20).fol = formula20 := by kernel_rfl

/-- The row of `s6/comp/$/local-sure/$`. -/
noncomputable abbrev «s6/comp/$/local-sure/$».row : Row := row1

theorem «s6/comp/$/local-sure/$».row_at : table.get 1 = some «s6/comp/$/local-sure/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/local-sure/$`, as the dump has it. -/
noncomputable def «s6/comp/$/local-sure/$».nomm : Nomm := (Nomm.n7 n10 n26)

theorem «s6/comp/$/local-sure/$».nomm_eq : nommOf store table «s6/comp/$/local-sure/$».row.c = «s6/comp/$/local-sure/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/local-sure/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/local-sure/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/local-sure/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/local-sure/$».row.f) = nommG lib gul t x «s6/comp/$/local-sure/$».nomm :=
  «s6/comp/$/local-sure/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/local-sure/$».row_at row1_checked gul t hx

/-- the formula of row 1: s6/comp/$/local-sure/$ -/
noncomputable def formula1 : Noun := (C (A 8) x518)

@[link_gen] theorem bell1_formula : (bellAt store table 1).fol = formula1 := by kernel_rfl

/-- the formula of row 18: None -/
noncomputable def formula18 : Noun := Pill.by.put.battery

@[link_gen] theorem bell18_formula : (bellAt store table 18).fol = formula18 := by kernel_rfl

/-- the formula of row 21: s6/inlined/$ -/
noncomputable def formula21 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 262143)))) (C (A 9) (C (A 764) (C (A 10) (C (C (A 6) (C (A 0) (A 1918))) (C (A 0) (A 2)))))))) Pill.comp.h9ec1dc9ce37c)) (C (A 6) (C Pill.comp.hea6e60cb1a1d x148))))))

@[link_gen] theorem bell21_formula : (bellAt store table 21).fol = formula21 := by kernel_rfl

/-- the formula of row 22: s6/comp/$/run-shape/$ -/
noncomputable def formula22 : Noun := (C (A 8) (C (C (A 1) (C (C (C (A 1701736302) (A 0)) (A 0)) (A 0))) (C (A 8) x75)))

@[link_gen] theorem bell22_formula : (bellAt store table 22).fol = formula22 := by kernel_rfl

/-- the formula of row 23: s6/sure-of/$ -/
noncomputable def formula23 : Noun := (C (A 8) (C (C (A 9) (C (A 5598) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) x103) (C (A 0) (A 2))))))))

@[link_gen] theorem bell23_formula : (bellAt store table 23).fol = formula23 := by kernel_rfl

/-- The row of `s6/comp/$/nary-shape/$`. -/
noncomputable abbrev «s6/comp/$/nary-shape/$».row : Row := row2

theorem «s6/comp/$/nary-shape/$».row_at : table.get 2 = some «s6/comp/$/nary-shape/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/nary-shape/$`, as the dump has it. -/
noncomputable def «s6/comp/$/nary-shape/$».nomm : Nomm := (Nomm.n7 n37 n42)

theorem «s6/comp/$/nary-shape/$».nomm_eq : nommOf store table «s6/comp/$/nary-shape/$».row.c = «s6/comp/$/nary-shape/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/nary-shape/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/nary-shape/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/nary-shape/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/nary-shape/$».row.f) = nommG lib gul t x «s6/comp/$/nary-shape/$».nomm :=
  «s6/comp/$/nary-shape/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/nary-shape/$».row_at row2_checked gul t hx

/-- the formula of row 5: s6/input-shape/$ -/
noncomputable def formula5 : Noun := (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 20) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 1)))) (C Pill.nh504f2bd98022 (C (A 0) (A 29)))))) (C (A 0) (A 2)))))))) (C (A 7) x523)))

@[link_gen] theorem bell5_formula : (bellAt store table 5).fol = formula5 := by kernel_rfl

/-- The row of `s6/edit-val/$`. -/
noncomputable abbrev «s6/edit-val/$».row : Row := row3

theorem «s6/edit-val/$».row_at : table.get 3 = some «s6/edit-val/$».row := by kernel_rfl

/-- The nomm of `s6/edit-val/$`, as the dump has it. -/
noncomputable def «s6/edit-val/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 26)) (Nomm.cons (Nomm.n0 54) (Nomm.n0 55)) n53)

theorem «s6/edit-val/$».nomm_eq : nommOf store table «s6/edit-val/$».row.c = «s6/edit-val/$».nomm := by kernel_rfl

/-- **The first fact of `s6/edit-val/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/edit-val/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/edit-val/$».row.k x) :
    minkR lib gul t x (store.env «s6/edit-val/$».row.f) = nommG lib gul t x «s6/edit-val/$».nomm :=
  «s6/edit-val/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/edit-val/$».row_at row3_checked gul t hx

/-- the formula of row 3: s6/edit-val/$ -/
noncomputable def formula3 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 26)))) x529))

@[link_gen] theorem bell3_formula : (bellAt store table 3).fol = formula3 := by kernel_rfl

/-- the formula of row 9: s6/open-val/$ -/
noncomputable def formula9 : Noun := (C (A 6) (C Pill.nhc636118663aa (C (C (A 6) x525) (C (C (A 0) (A 12)) (C (A 0) (A 26))))))

@[link_gen] theorem bell9_formula : (bellAt store table 9).fol = formula9 := by kernel_rfl

/-- the formula of row 24: s16/cap/$ -/
noncomputable def formula24 : Noun := Pill.cap.battery

@[link_gen] theorem bell24_formula : (bellAt store table 24).fol = formula24 := by kernel_rfl

/-- the formula of row 25: s16/mas/$ -/
noncomputable def formula25 : Noun := Pill.mas.battery

@[link_gen] theorem bell25_formula : (bellAt store table 25).fol = formula25 := by kernel_rfl

/-- The row of `s6/lay-fits-local/$`. -/
noncomputable abbrev «s6/lay-fits-local/$».row : Row := row4

theorem «s6/lay-fits-local/$».row_at : table.get 4 = some «s6/lay-fits-local/$».row := by kernel_rfl

/-- The nomm of `s6/lay-fits-local/$`, as the dump has it. -/
noncomputable def «s6/lay-fits-local/$».nomm : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 52)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (A 0)) n80)

theorem «s6/lay-fits-local/$».nomm_eq : nommOf store table «s6/lay-fits-local/$».row.c = «s6/lay-fits-local/$».nomm := by kernel_rfl

/-- **The first fact of `s6/lay-fits-local/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/lay-fits-local/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/lay-fits-local/$».row.k x) :
    minkR lib gul t x (store.env «s6/lay-fits-local/$».row.f) = nommG lib gul t x «s6/lay-fits-local/$».nomm :=
  «s6/lay-fits-local/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/lay-fits-local/$».row_at row4_checked gul t hx

/-- the formula of row 4: s6/lay-fits-local/$ -/
noncomputable def formula4 : Noun := (C (A 6) x131)

@[link_gen] theorem bell4_formula : (bellAt store table 4).fol = formula4 := by kernel_rfl

/-- the formula of row 14: s6/need-soft/$ -/
noncomputable def formula14 : Noun := (C (A 6) x532)

@[link_gen] theorem bell14_formula : (bellAt store table 14).fol = formula14 := by kernel_rfl

/-- The row of `s6/input-shape/$`. -/
noncomputable abbrev «s6/input-shape/$».row : Row := row5

theorem «s6/input-shape/$».row_at : table.get 5 = some «s6/input-shape/$».row := by kernel_rfl

/-- The nomm of `s6/input-shape/$`, as the dump has it. -/
noncomputable def «s6/input-shape/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 0)) (C (A 0) (C (C (A 0) (C (A 0) (C (A 0) (A 0)))) (C (C (A 1) (A 0)) (C (A 0) (A 0))))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 x540) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 28) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 1))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (C (A 0) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 29)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 10).fol) (some (Prod.mk (bellAt store table 10) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 5 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C Pill.nhc636118663aa x541))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 12) (Nomm.n0 13)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 12).fol) (some (Prod.mk (bellAt store table 12) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 1)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 8) (C Pill.nh3f16d75d913a Pill.comp.h8db95583458a)) (C (C (A 6) x522) (C (A 1) (C (A 1936287860) (A 0))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 6).fol) (some (Prod.mk (bellAt store table 6) (Prod.mk none Sock.dunno))))))))))

theorem «s6/input-shape/$».nomm_eq : nommOf store table «s6/input-shape/$».row.c = «s6/input-shape/$».nomm := by kernel_rfl

/-- **The first fact of `s6/input-shape/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/input-shape/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/input-shape/$».row.k x) :
    minkR lib gul t x (store.env «s6/input-shape/$».row.f) = nommG lib gul t x «s6/input-shape/$».nomm :=
  «s6/input-shape/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/input-shape/$».row_at row5_checked gul t hx

/-- the formula of row 6: s6/input-shape/$/^0/$ -/
noncomputable def formula6 : Noun := (C (A 6) (C (C (A 8) (C Pill.nh3f16d75d913a Pill.comp.h8db95583458a)) (C (C (A 6) x522) (C (A 1) (C (A 1936287860) (A 0))))))

@[link_gen] theorem bell6_formula : (bellAt store table 6).fol = formula6 := by kernel_rfl

/-- the formula of row 10: s6/use-nomm/$ -/
noncomputable def formula10 : Noun := x540

@[link_gen] theorem bell10_formula : (bellAt store table 10).fol = formula10 := by kernel_rfl

/-- the formula of row 12: s6/use-val/$ -/
noncomputable def formula12 : Noun := (C (A 6) (C Pill.nhc636118663aa x541))

@[link_gen] theorem bell12_formula : (bellAt store table 12).fol = formula12 := by kernel_rfl

/-- The row of `s6/input-shape/$/^0/$`. -/
noncomputable abbrev «s6/input-shape/$/^0/$».row : Row := row6

theorem «s6/input-shape/$/^0/$».row_at : table.get 6 = some «s6/input-shape/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/input-shape/$/^0/$`, as the dump has it. -/
noncomputable def «s6/input-shape/$/^0/$».nomm : Nomm := (Nomm.n6 n88 n99 (Nomm.n1 (C (A 1936287860) (A 0))))

theorem «s6/input-shape/$/^0/$».nomm_eq : nommOf store table «s6/input-shape/$/^0/$».row.c = «s6/input-shape/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/input-shape/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/input-shape/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/input-shape/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/input-shape/$/^0/$».row.f) = nommG lib gul t x «s6/input-shape/$/^0/$».nomm :=
  «s6/input-shape/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/input-shape/$/^0/$».row_at row6_checked gul t hx

/-- the formula of row 16: None -/
noncomputable def formula16 : Noun := Pill.in.has.battery

@[link_gen] theorem bell16_formula : (bellAt store table 16).fol = formula16 := by kernel_rfl

/-- the formula of row 26: s16/mul/$ -/
noncomputable def formula26 : Noun := Pill.mul.battery

@[link_gen] theorem bell26_formula : (bellAt store table 26).fol = formula26 := by kernel_rfl

/-- The row of `s6/join-val/$`. -/
noncomputable abbrev «s6/join-val/$».row : Row := row7

theorem «s6/join-val/$».row_at : table.get 7 = some «s6/join-val/$».row := by kernel_rfl

/-- The nomm of `s6/join-val/$`, as the dump has it. -/
noncomputable def «s6/join-val/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n0 12) (Nomm.n0 26)) (Nomm.cons (Nomm.n0 12) (Nomm.n0 27)) n102)

theorem «s6/join-val/$».nomm_eq : nommOf store table «s6/join-val/$».row.c = «s6/join-val/$».nomm := by kernel_rfl

/-- **The first fact of `s6/join-val/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/join-val/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/join-val/$».row.k x) :
    minkR lib gul t x (store.env «s6/join-val/$».row.f) = nommG lib gul t x «s6/join-val/$».nomm :=
  «s6/join-val/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/join-val/$».row_at row7_checked gul t hx

/-- the formula of row 7: s6/join-val/$ -/
noncomputable def formula7 : Noun := (C (A 6) (C (C (A 5) (C (C (A 0) (A 12)) (C (A 0) (A 26)))) (C (C (C (A 0) (A 12)) (C (A 0) (A 27))) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 12))) Pill.nh4f1984e58be3)) x544)))))

@[link_gen] theorem bell7_formula : (bellAt store table 7).fol = formula7 := by kernel_rfl

/-- The row of `s6/lay-fits/$`. -/
noncomputable abbrev «s6/lay-fits/$».row : Row := row8

theorem «s6/lay-fits/$».row_at : table.get 8 = some «s6/lay-fits/$».row := by kernel_rfl

/-- The nomm of `s6/lay-fits/$`, as the dump has it. -/
noncomputable def «s6/lay-fits/$».nomm : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 26)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (A 1)) (Nomm.n6 (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 24) (Nomm.n0 26)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 8).fol) (some (Prod.mk (bellAt store table 8) (Prod.mk none Sock.dunno))))) (Nomm.n6 (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 25) (Nomm.n0 27)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 8).fol) (some (Prod.mk (bellAt store table 8) (Prod.mk none Sock.dunno))))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))))

theorem «s6/lay-fits/$».nomm_eq : nommOf store table «s6/lay-fits/$».row.c = «s6/lay-fits/$».nomm := by kernel_rfl

/-- **The first fact of `s6/lay-fits/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/lay-fits/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/lay-fits/$».row.k x) :
    minkR lib gul t x (store.env «s6/lay-fits/$».row.f) = nommG lib gul t x «s6/lay-fits/$».nomm :=
  «s6/lay-fits/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/lay-fits/$».row_at row8_checked gul t hx

/-- the formula of row 8: s6/lay-fits/$ -/
noncomputable def formula8 : Noun := (C (A 6) (C Pill.nh2ccd3337bdf2 (C (C (A 1) (A 0)) (C (A 6) (C Pill.nhc636118663aa (C (C (A 1) (A 1)) Pill.nh58aecfc9630f))))))

@[link_gen] theorem bell8_formula : (bellAt store table 8).fol = formula8 := by kernel_rfl

/-- The row of `s6/open-val/$`. -/
noncomputable abbrev «s6/open-val/$».row : Row := row9

theorem «s6/open-val/$».row_at : table.get 9 = some «s6/open-val/$».row := by kernel_rfl

/-- The nomm of `s6/open-val/$`, as the dump has it. -/
noncomputable def «s6/open-val/$».nomm : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) n111 (Nomm.cons (Nomm.n0 12) (Nomm.n0 26)))

theorem «s6/open-val/$».nomm_eq : nommOf store table «s6/open-val/$».row.c = «s6/open-val/$».nomm := by kernel_rfl

/-- **The first fact of `s6/open-val/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/open-val/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/open-val/$».row.k x) :
    minkR lib gul t x (store.env «s6/open-val/$».row.f) = nommG lib gul t x «s6/open-val/$».nomm :=
  «s6/open-val/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/open-val/$».row_at row9_checked gul t hx

/-- the formula of row 15: None -/
noncomputable def formula15 : Noun := Pill.in.put.battery

@[link_gen] theorem bell15_formula : (bellAt store table 15).fol = formula15 := by kernel_rfl

/-- The row of `s6/use-nomm/$`. -/
noncomputable abbrev «s6/use-nomm/$».row : Row := row10

theorem «s6/use-nomm/$».row_at : table.get 10 = some «s6/use-nomm/$».row := by kernel_rfl

/-- The nomm of `s6/use-nomm/$`, as the dump has it. -/
noncomputable def «s6/use-nomm/$».nomm : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n3 (Nomm.n0 24)) (Nomm.n1 (A 1))) n112 n143)

theorem «s6/use-nomm/$».nomm_eq : nommOf store table «s6/use-nomm/$».row.c = «s6/use-nomm/$».nomm := by kernel_rfl

/-- **The first fact of `s6/use-nomm/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/use-nomm/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/use-nomm/$».row.k x) :
    minkR lib gul t x (store.env «s6/use-nomm/$».row.f) = nommG lib gul t x «s6/use-nomm/$».nomm :=
  «s6/use-nomm/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/use-nomm/$».row_at row10_checked gul t hx

/-- the formula of row 11: s6/use-nomm/$/^0/$ -/
noncomputable def formula11 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 6)))) (C (C (C (A 0) (A 122)) (C (A 0) (A 246))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x537))))))

@[link_gen] theorem bell11_formula : (bellAt store table 11).fol = formula11 := by kernel_rfl

/-- the formula of row 27: s6/use-nomm/$/^1/$ -/
noncomputable def formula27 : Noun := (C (A 6) x6)

@[link_gen] theorem bell27_formula : (bellAt store table 27).fol = formula27 := by kernel_rfl

/-- The row of `s6/use-nomm/$/^0/$`. -/
noncomputable abbrev «s6/use-nomm/$/^0/$».row : Row := row11

theorem «s6/use-nomm/$/^0/$».row_at : table.get 11 = some «s6/use-nomm/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/use-nomm/$/^0/$`, as the dump has it. -/
noncomputable def «s6/use-nomm/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 6)) (Nomm.cons (Nomm.n0 122) (Nomm.n0 246)) n147)

theorem «s6/use-nomm/$/^0/$».nomm_eq : nommOf store table «s6/use-nomm/$/^0/$».row.c = «s6/use-nomm/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/use-nomm/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/use-nomm/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/use-nomm/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/use-nomm/$/^0/$».row.f) = nommG lib gul t x «s6/use-nomm/$/^0/$».nomm :=
  «s6/use-nomm/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/use-nomm/$/^0/$».row_at row11_checked gul t hx

/-- The row of `s6/use-val/$`. -/
noncomputable abbrev «s6/use-val/$».row : Row := row12

theorem «s6/use-val/$».row_at : table.get 12 = some «s6/use-val/$».row := by kernel_rfl

/-- The nomm of `s6/use-val/$`, as the dump has it. -/
noncomputable def «s6/use-val/$».nomm : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 12)) (Nomm.n0 13) (Nomm.n10 6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 262143) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 118) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.put.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7632240) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 28) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 15).fol) (some (Prod.mk (bellAt store table 15) (Prod.mk none Sock.dunno)))))) (Nomm.n0 13))) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 25) (Nomm.n7 (Nomm.n10 12 (Nomm.n0 24) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 12).fol) (some (Prod.mk (bellAt store table 12) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 12).fol) (some (Prod.mk (bellAt store table 12) (Prod.mk none Sock.dunno))))))

theorem «s6/use-val/$».nomm_eq : nommOf store table «s6/use-val/$».row.c = «s6/use-val/$».nomm := by kernel_rfl

/-- **The first fact of `s6/use-val/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/use-val/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/use-val/$».row.k x) :
    minkR lib gul t x (store.env «s6/use-val/$».row.f) = nommG lib gul t x «s6/use-val/$».nomm :=
  «s6/use-val/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/use-val/$».row_at row12_checked gul t hx

/-- The row of `s6/shape-to-lay/$`. -/
noncomputable abbrev «s6/shape-to-lay/$».row : Row := row13

theorem «s6/shape-to-lay/$».row_at : table.get 13 = some «s6/shape-to-lay/$».row := by kernel_rfl

/-- The nomm of `s6/shape-to-lay/$`, as the dump has it. -/
noncomputable def «s6/shape-to-lay/$».nomm : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (A 119)) (Nomm.cons (Nomm.n7 (Nomm.n10 6 (Nomm.n0 12) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 13).fol) (some (Prod.mk (bellAt store table 13) (Prod.mk none Sock.dunno))))) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 13) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 13).fol) (some (Prod.mk (bellAt store table 13) (Prod.mk none Sock.dunno)))))))

theorem «s6/shape-to-lay/$».nomm_eq : nommOf store table «s6/shape-to-lay/$».row.c = «s6/shape-to-lay/$».nomm := by kernel_rfl

/-- **The first fact of `s6/shape-to-lay/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/shape-to-lay/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/shape-to-lay/$».row.k x) :
    minkR lib gul t x (store.env «s6/shape-to-lay/$».row.f) = nommG lib gul t x «s6/shape-to-lay/$».nomm :=
  «s6/shape-to-lay/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/shape-to-lay/$».row_at row13_checked gul t hx

/-- the formula of row 13: s6/shape-to-lay/$ -/
noncomputable def formula13 : Noun := (C (A 6) (C Pill.nhc636118663aa (C (C (A 1) (A 119)) Pill.nh5965d0df588d)))

@[link_gen] theorem bell13_formula : (bellAt store table 13).fol = formula13 := by kernel_rfl

/-- The row of `s6/need-soft/$`. -/
noncomputable abbrev «s6/need-soft/$».row : Row := row14

theorem «s6/need-soft/$».row_at : table.get 14 = some «s6/need-soft/$».row := by kernel_rfl

/-- The nomm of `s6/need-soft/$`, as the dump has it. -/
noncomputable def «s6/need-soft/$».nomm : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 24)) (Nomm.n1 (A 0)) (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 24)))) (Nomm.n1 (A 1)) n165)

theorem «s6/need-soft/$».nomm_eq : nommOf store table «s6/need-soft/$».row.c = «s6/need-soft/$».nomm := by kernel_rfl

/-- **The first fact of `s6/need-soft/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/need-soft/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/need-soft/$».row.k x) :
    minkR lib gul t x (store.env «s6/need-soft/$».row.f) = nommG lib gul t x «s6/need-soft/$».nomm :=
  «s6/need-soft/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/need-soft/$».row_at row14_checked gul t hx

end Gen.NaryShape
end Link
end Formalization
