import proofs.generated.Link.Have.Checked
import proofs.Link.Checker.Attr

/-
The first fact of each arm of this table (`ARM.runs_nomm`): `+mink` on the arm's formula in the pill returns what the
Lean evaluator of nomm returns on the arm's nomm.  It follows from the row's check by the theorem of the checker.
Arms: s8/eval-finalized/$/^0/have/$/^0/$ s8/eval-finalized/$/^0/have/$ s8/eval-finalized/$/^0/$ s8/eval-finalized/$ s6/comp/$/mean-konst/$ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.Have

open Nock

open SkaModel

noncomputable def n0 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.cap.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7364963) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 61) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 5).fol) (some (Prod.mk (bellAt store table 5) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n1 : Nomm := (Nomm.n10 14 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 2047) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.so.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28531) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.so.hed.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6579560) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 60) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n0 6) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 12)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 13)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))) (Nomm.n1 (C (A 1) (A 0))) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 26)) (Nomm.cons (Nomm.n0 24) (Nomm.n0 26)))))))) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.mas.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7561581) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 61) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 6).fol) (some (Prod.mk (bellAt store table 6) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1))
noncomputable def n2 : Nomm := (Nomm.n7 n1 (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno)))))
noncomputable def n3 : Nomm := (Nomm.n7 (Nomm.n0 3) n2)
noncomputable def n4 : Nomm := (Nomm.n10 14 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 2047) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.so.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28531) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.so.tel.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7103860) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 60) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n0 6) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 12)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 13)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))) (Nomm.n1 (C (A 1) (A 0))) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 27)) (Nomm.cons (Nomm.n0 25) (Nomm.n0 27)))))))) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.mas.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7561581) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 61) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 6).fol) (some (Prod.mk (bellAt store table 6) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1))
noncomputable def n5 : Nomm := (Nomm.n7 n4 (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno)))))
noncomputable def n6 : Nomm := (Nomm.n7 (Nomm.n0 3) n5)
noncomputable def n7 : Nomm := (Nomm.n11d 1936945012 (Nomm.n5 (Nomm.n1 (A 3)) (Nomm.n0 2)) n6 (store.env 793))
noncomputable def n8 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 2)) (Nomm.n0 2)) n3 n7)
noncomputable def n9 : Nomm := (Nomm.n7 n0 n8)
noncomputable def n10 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 56)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 57)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))) (Nomm.n1 (A 1)) n9)
noncomputable def n11 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 28)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (A 0)) n10)
noncomputable def x467 : Noun := link_no_info% C (C (A 1936945012) (C (A 5) (C (C (A 1) (A 3)) (C (A 0) (A 2))))) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 14) (C (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 11) (C (A 0) (A 2047)))) (C (A 9) (C (A 47) (C (A 0) (A 1)))))) Pill.comp.hfbe169f1d98a)) Pill.nhaa44a9a864b0)) (C (A 0) (A 1))))))))
noncomputable def x468 : Noun := link_no_info% C (C (A 8) (C (C (A 9) (C (A 22) (C (A 0) (A 4194303)))) Pill.comp.h1fb266ca8b2c)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 2)) (C (A 0) (A 2)))) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 14) (C (C (A 8) (C Pill.nha7beb944d7e3 Pill.comp.hfbe169f1d98a)) Pill.nhaa44a9a864b0)) (C (A 0) (A 1)))))))) (C (A 11) x467))))
noncomputable def x469 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 29)))) (C (C (A 1) (A 0)) (C (A 6) (C Pill.comp.h6a0e24f3cfa2 (C (C (A 1) (A 0)) (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 56)))) (C (C (A 1) (A 0)) (C (A 6) (C Pill.nhb218d0cea598 (C (C (A 1) (A 0)) (C (A 1) (A 1)))))))) (C (C (A 1) (A 1)) (C (A 8) x468))))))))
noncomputable def n15 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n10 6 (Nomm.n0 12) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n10 6 (Nomm.n0 29) (Nomm.n0 3)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 1023) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.so.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28531) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1) (A 0)) (C (A 1) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.so.knit_fold.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 28) (Nomm.n0 12)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 7).fol) (some (Prod.mk (bellAt store table 7) (Prod.mk none Sock.dunno)))))) (Nomm.cons (Nomm.n6 (Nomm.n0 26) (Nomm.n6 (Nomm.n0 10) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n6 (Nomm.n0 27) (Nomm.n6 (Nomm.n0 11) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))))))
noncomputable def n16 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 13)) (Nomm.n1 (C (A 1684631414) (C (A 1) (A 1)))) (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.so.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28531) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1) (A 0)) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.so.pull.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1819047280) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 30) (Nomm.n0 29)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 8).fol) (some (Prod.mk (bellAt store table 8) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1) (A 0)) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 13)))) (C (C (A 0) (A 0)) (C (A 8) (C (C (A 1) (C (A 6) x469)) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 30) (Nomm.n0 29)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 1).fol) (some (Prod.mk (bellAt store table 1) (Prod.mk none Sock.dunno)))))) (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)))))
noncomputable def n17 : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.n7 (Nomm.n10 6 (Nomm.n0 26) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno))))) (Nomm.n0 6)) (Nomm.n6 (Nomm.n7 (Nomm.n7 (Nomm.n10 6 (Nomm.n0 54) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno))))) (Nomm.n0 6)) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 55)) (Nomm.n6 (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 262143) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 253) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.got.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 478) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 9).fol) (some (Prod.mk (bellAt store table 9) (Prod.mk none Sock.dunno)))))) (Nomm.n0 6)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))
noncomputable def n18 : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.n7 (Nomm.n10 6 (Nomm.n0 26) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno))))) (Nomm.n0 7)) (Nomm.n6 (Nomm.n7 (Nomm.n7 (Nomm.n10 6 (Nomm.n0 54) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno))))) (Nomm.n0 7)) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 55)) (Nomm.n6 (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 262143) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 253) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.got.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 478) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 9).fol) (some (Prod.mk (bellAt store table 9) (Prod.mk none Sock.dunno)))))) (Nomm.n0 7)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))
noncomputable def n19 : Nomm := (Nomm.cons n17 n18)
noncomputable def n20 : Nomm := (Nomm.cons (Nomm.n1 (C (A 1) (A 0))) n19)
noncomputable def n21 : Nomm := (Nomm.cons (Nomm.n1 (C (A 1) (A 0))) (Nomm.cons (Nomm.n6 (Nomm.n7 (Nomm.n7 (Nomm.n10 6 (Nomm.n0 26) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno))))) (Nomm.n0 6)) (Nomm.n6 (Nomm.n7 (Nomm.n7 (Nomm.n10 6 (Nomm.n0 27) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno))))) (Nomm.n0 6)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n6 (Nomm.n7 (Nomm.n7 (Nomm.n10 6 (Nomm.n0 26) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno))))) (Nomm.n0 7)) (Nomm.n6 (Nomm.n7 (Nomm.n7 (Nomm.n10 6 (Nomm.n0 27) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno))))) (Nomm.n0 7)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))))
noncomputable def n22 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n10 6 (Nomm.n0 54) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n10 6 (Nomm.n0 119) (Nomm.n0 3)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) x420)) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 1023) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.so.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28531) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1) (A 0)) (C (A 1) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.so.purr.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1920103792) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 28) (Nomm.n0 12)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 10).fol) (some (Prod.mk (bellAt store table 10) (Prod.mk none Sock.dunno))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 11).fol) (some (Prod.mk (bellAt store table 11) (Prod.mk none Sock.dunno)))))) (Nomm.n1 (C (A 1) (A 1))))))
noncomputable def n23 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n10 6 (Nomm.n0 26) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n10 14 (Nomm.n0 4) (Nomm.n10 6 (Nomm.n0 59) (Nomm.n0 3))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n0 4) (Nomm.cons (Nomm.n6 (Nomm.n0 26) (Nomm.n6 (Nomm.n0 10) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n6 (Nomm.n0 27) (Nomm.n6 (Nomm.n0 11) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))))))
noncomputable def n24 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 511) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) x420)) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 2047) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.so.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28531) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1) (A 0)) (C (A 0) (C (A 1) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.so.darn.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1852989796) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 28) (Nomm.cons (Nomm.n0 1012) (Nomm.n0 60))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 12).fol) (some (Prod.mk (bellAt store table 12) (Prod.mk none Sock.dunno))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 11).fol) (some (Prod.mk (bellAt store table 11) (Prod.mk none Sock.dunno)))))) (Nomm.cons (Nomm.n6 (Nomm.n0 26) (Nomm.n6 (Nomm.n0 58) (Nomm.n6 (Nomm.n0 2) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n6 (Nomm.n0 27) (Nomm.n6 (Nomm.n0 59) (Nomm.n6 (Nomm.n0 2) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))))
noncomputable def n25 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1) (A 0)) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 13)))) (C (C (A 0) (A 0)) (C (A 8) (C (C (A 1) (C (A 6) x469)) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 12) (Nomm.n0 500)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 1).fol) (some (Prod.mk (bellAt store table 1) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) n24)
noncomputable def n26 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n10 6 (Nomm.n0 59) (Nomm.n0 3)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) n25)
noncomputable def n27 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n10 6 (Nomm.n0 53) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) n26)
noncomputable def n28 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n10 6 (Nomm.n0 53) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n10 6 (Nomm.n0 118) (Nomm.n0 3)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n0 4) (Nomm.cons (Nomm.n6 (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1802401128)) (Nomm.n0 244)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1684955496)) (Nomm.n0 244)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1851876717)) (Nomm.n0 244)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1702063980)) (Nomm.n0 244)) (Nomm.n1 (A 0)) (Nomm.n5 (Nomm.n1 (A 1953460339)) (Nomm.n0 244)))))) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1953718630)) (Nomm.n0 244)) (Nomm.n1 (A 0)) (Nomm.n5 (Nomm.n1 (A 1869440365)) (Nomm.n0 244)))) (Nomm.n6 (Nomm.n0 26) (Nomm.n6 (Nomm.n0 10) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n6 (Nomm.n0 27) (Nomm.n6 (Nomm.n0 11) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))))))
noncomputable def n29 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 26)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n10 6 (Nomm.n0 54) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n0 4) (Nomm.cons (Nomm.n1 (A 1)) (Nomm.n0 11)))) n28)
noncomputable def n30 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n5 (Nomm.n1 (A 1851876717)) (Nomm.n0 12)) (Nomm.n1 (A 1))) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n10 6 (Nomm.n0 26) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n10 6 (Nomm.n0 238) (Nomm.n0 3)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n0 4) (Nomm.cons (Nomm.n6 (Nomm.n0 26) (Nomm.n6 (Nomm.n0 10) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n6 (Nomm.n0 27) (Nomm.n6 (Nomm.n0 11) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))))))) (Nomm.n11d 1936945012 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n5 (Nomm.n1 (A 12)) (Nomm.n0 12)) (Nomm.n1 (A 1))) (Nomm.n1 (C (C (A 1) (A 0)) (C (A 1) (A 1)))) (store.env 917)))
noncomputable def n31 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n5 (Nomm.n1 (A 11)) (Nomm.n0 12)) (Nomm.n1 (A 1))) n29 n30)
noncomputable def n32 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n5 (Nomm.n1 (A 10)) (Nomm.n0 12)) (Nomm.n1 (A 1))) n27 n31)
noncomputable def n33 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n5 (Nomm.n1 (A 7)) (Nomm.n0 12)) (Nomm.n1 (A 1))) n23 n32)
noncomputable def n34 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n5 (Nomm.n1 (A 6)) (Nomm.n0 12)) (Nomm.n1 (A 1))) n22 n33)
noncomputable def n35 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n5 (Nomm.n1 (A 5)) (Nomm.n0 12)) (Nomm.n1 (A 1))) n21 n34)
noncomputable def n36 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n5 (Nomm.n1 (A 4)) (Nomm.n0 12)) (Nomm.n1 (A 1))) (Nomm.n1 (C (C (A 1) (A 0)) (C (A 1) (A 1)))) n35)
noncomputable def n37 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n5 (Nomm.n1 (A 3)) (Nomm.n0 12)) (Nomm.n1 (A 1))) (Nomm.cons (Nomm.n1 (C (A 1) (A 0))) (Nomm.n7 (Nomm.n7 (Nomm.n10 6 (Nomm.n0 13) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno))))) (Nomm.cons (Nomm.n0 6) (Nomm.n0 7)))) n36)
noncomputable def n38 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n5 (Nomm.n1 (A 2)) (Nomm.n0 12)) (Nomm.n1 (A 1))) n20 n37)
noncomputable def n39 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 12)) (Nomm.n1 (A 1))) (Nomm.cons (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 13)) (Nomm.n1 (C (A 0) (A 0)))) n38)
noncomputable def n40 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 12)) (Nomm.n1 (A 1))) n16 n39)
noncomputable def n41 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n3 (Nomm.n0 12)) (Nomm.n1 (A 1))) n15 n40)
noncomputable def x470 : Noun := link_no_info% C (C (A 9) (C (A 5) (C (A 10) (C (C (A 6) (C (A 0) (A 12))) (C (A 0) (A 1)))))) (C (A 8) (C (C (A 9) (C (A 5) (C (A 10) (C (C (A 6) (C (A 0) (A 29))) (C (A 0) (A 3)))))) (C (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 11) (C (A 0) (A 1023)))) (C (A 9) (C (A 687) (C (A 0) (A 1)))))) Pill.nh084b5a4c494a)) Pill.nh0009a912d969)))
noncomputable def x471 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 13)))) (C (C (A 1) (C (A 1684631414) (C (A 1) (A 1)))) (C (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 11) (C (A 0) (A 255)))) (C (A 9) (C (A 342) (C (A 0) (A 1)))))) Pill.nh13ca51b3b700)) (C (A 7) (C (C (A 8) (C (C (A 9) (C (A 4) (C (A 0) (A 1)))) Pill.nh13ca51b3b700)) (C (C (A 0) (A 1)) (C (A 0) (A 1)))))))
noncomputable def x472 : Noun := link_no_info% C (C (A 8) (C (C (A 1) (C (C (A 1) (A 0)) (A 0))) (C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 13)))) (C (C (A 0) (A 0)) (C (A 8) (C (C (A 1) (C (A 6) x469)) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))) (C (A 0) (A 1))))) (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C Pill.nh973050ddd303 (C (C (A 8) x470) (C (A 6) (C Pill.nhefb8398fa752 (C (C (A 6) x471) (C (A 6) (C Pill.nh81492a56dd8f (C (C (C (C (A 1) (A 0)) (C (A 0) (A 13))) (C (A 1) (C (A 0) (A 0)))) (C (A 6) (C Pill.nhc6585c11e5a4 Pill.nh6f949715a81b)))))))))))))
noncomputable def x473 : Noun := link_no_info% C (C (A 0) (A 24)) (C (A 8) (C (C (A 7) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 65535)))) (C (A 9) (C (A 701) (C (A 10) (C (C (A 6) (C (A 0) (A 61))) (C (A 0) (A 2)))))))) Pill.comp.hfbe169f1d98a)) (C (A 0) (A 2)))) (C (A 8) (C (C (A 1) x472) (C (A 9) (C (A 5) (C (A 0) (A 1))))))))
noncomputable def x474 : Noun := link_no_info% C (A 6) (C (C (A 0) (A 10)) (C (C (A 6) (C (C (A 3) (C (A 0) (A 4))) (C (C (A 6) (C (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 20) (C (A 0) (A 8191)))) (C (A 9) (C (A 22) (C (A 0) (A 1)))))) Pill.comp.h83bbe9c9ff01)) (C (C (C (A 1) (A 0)) (C (A 0) (A 9))) (C (A 1) (A 0))))) (C (A 1) (A 0))))) (C (A 1) (A 0))))

attribute [link_gen] n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n15 n16 n17 n18 n19 n20 n21 n22
attribute [link_gen] n23 n24 n25 n26 n27 n28 n29 n30 n31 n32 n33 n34 n35 n36 n37 n38 n39 n40 n41

/-- The row of `s8/eval-finalized/$/^0/have/$/^0/$`. -/
noncomputable abbrev «s8/eval-finalized/$/^0/have/$/^0/$».row : Row := row0

theorem «s8/eval-finalized/$/^0/have/$/^0/$».row_at : table.get 0 = some «s8/eval-finalized/$/^0/have/$/^0/$».row := by kernel_rfl

/-- The nomm of `s8/eval-finalized/$/^0/have/$/^0/$`, as the dump has it. -/
noncomputable def «s8/eval-finalized/$/^0/have/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 29)) (Nomm.n1 (A 0)) n11)

theorem «s8/eval-finalized/$/^0/have/$/^0/$».nomm_eq : nommOf store table «s8/eval-finalized/$/^0/have/$/^0/$».row.c = «s8/eval-finalized/$/^0/have/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s8/eval-finalized/$/^0/have/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/eval-finalized/$/^0/have/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/eval-finalized/$/^0/have/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s8/eval-finalized/$/^0/have/$/^0/$».row.f) = nommG lib gul t x «s8/eval-finalized/$/^0/have/$/^0/$».nomm :=
  «s8/eval-finalized/$/^0/have/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/eval-finalized/$/^0/have/$/^0/$».row_at row0_checked gul t hx

/-- the formula of row 0: s8/eval-finalized/$/^0/have/$/^0/$ -/
noncomputable def formula0 : Noun := (C (A 6) x469)

@[link_gen] theorem bell0_formula : (bellAt store table 0).fol = formula0 := by kernel_rfl

/-- the formula of row 5: s16/cap/$ -/
noncomputable def formula5 : Noun := Pill.cap.battery

@[link_gen] theorem bell5_formula : (bellAt store table 5).fol = formula5 := by kernel_rfl

/-- the formula of row 6: s16/mas/$ -/
noncomputable def formula6 : Noun := Pill.mas.battery

@[link_gen] theorem bell6_formula : (bellAt store table 6).fol = formula6 := by kernel_rfl

/-- The row of `s8/eval-finalized/$/^0/have/$`. -/
noncomputable abbrev «s8/eval-finalized/$/^0/have/$».row : Row := row1

theorem «s8/eval-finalized/$/^0/have/$».row_at : table.get 1 = some «s8/eval-finalized/$/^0/have/$».row := by kernel_rfl

/-- The nomm of `s8/eval-finalized/$/^0/have/$`, as the dump has it. -/
noncomputable def «s8/eval-finalized/$/^0/have/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 13)) (Nomm.n0 0) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) x469)) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno)))))))

theorem «s8/eval-finalized/$/^0/have/$».nomm_eq : nommOf store table «s8/eval-finalized/$/^0/have/$».row.c = «s8/eval-finalized/$/^0/have/$».nomm := by kernel_rfl

/-- **The first fact of `s8/eval-finalized/$/^0/have/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/eval-finalized/$/^0/have/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/eval-finalized/$/^0/have/$».row.k x) :
    minkR lib gul t x (store.env «s8/eval-finalized/$/^0/have/$».row.f) = nommG lib gul t x «s8/eval-finalized/$/^0/have/$».nomm :=
  «s8/eval-finalized/$/^0/have/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/eval-finalized/$/^0/have/$».row_at row1_checked gul t hx

/-- the formula of row 1: s8/eval-finalized/$/^0/have/$ -/
noncomputable def formula1 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 13)))) (C (C (A 0) (A 0)) (C (A 8) (C (C (A 1) (C (A 6) x469)) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))

@[link_gen] theorem bell1_formula : (bellAt store table 1).fol = formula1 := by kernel_rfl

/-- The row of `s8/eval-finalized/$/^0/$`. -/
noncomputable abbrev «s8/eval-finalized/$/^0/$».row : Row := row2

theorem «s8/eval-finalized/$/^0/$».row_at : table.get 2 = some «s8/eval-finalized/$/^0/$».row := by kernel_rfl

/-- The nomm of `s8/eval-finalized/$/^0/$`, as the dump has it. -/
noncomputable def «s8/eval-finalized/$/^0/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) n41)

theorem «s8/eval-finalized/$/^0/$».nomm_eq : nommOf store table «s8/eval-finalized/$/^0/$».row.c = «s8/eval-finalized/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s8/eval-finalized/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/eval-finalized/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/eval-finalized/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s8/eval-finalized/$/^0/$».row.f) = nommG lib gul t x «s8/eval-finalized/$/^0/$».nomm :=
  «s8/eval-finalized/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/eval-finalized/$/^0/$».row_at row2_checked gul t hx

/-- the formula of row 2: s8/eval-finalized/$/^0/$ -/
noncomputable def formula2 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C Pill.nh973050ddd303 (C (C (A 8) x470) (C (A 6) (C Pill.nhefb8398fa752 (C (C (A 6) x471) (C (A 6) (C Pill.nh81492a56dd8f (C (C (C (C (A 1) (A 0)) (C (A 0) (A 13))) (C (A 1) (C (A 0) (A 0)))) (C (A 6) (C Pill.nhc6585c11e5a4 Pill.nh6f949715a81b)))))))))))))

@[link_gen] theorem bell2_formula : (bellAt store table 2).fol = formula2 := by kernel_rfl

/-- the formula of row 7: s10/so/knit-fold/$ -/
noncomputable def formula7 : Noun := Pill.so.knit_fold.battery

@[link_gen] theorem bell7_formula : (bellAt store table 7).fol = formula7 := by kernel_rfl

/-- the formula of row 8: s10/so/pull/$ -/
noncomputable def formula8 : Noun := Pill.so.pull.battery

@[link_gen] theorem bell8_formula : (bellAt store table 8).fol = formula8 := by kernel_rfl

/-- the formula of row 9: None -/
noncomputable def formula9 : Noun := Pill.by.got.battery

@[link_gen] theorem bell9_formula : (bellAt store table 9).fol = formula9 := by kernel_rfl

/-- the formula of row 10: s10/so/purr/$ -/
noncomputable def formula10 : Noun := Pill.so.purr.battery

@[link_gen] theorem bell10_formula : (bellAt store table 10).fol = formula10 := by kernel_rfl

/-- the formula of row 11: s8/fold-dark/$ -/
noncomputable def formula11 : Noun := (C (A 6) x420)

@[link_gen] theorem bell11_formula : (bellAt store table 11).fol = formula11 := by kernel_rfl

/-- the formula of row 12: s10/so/darn/$ -/
noncomputable def formula12 : Noun := Pill.so.darn.battery

@[link_gen] theorem bell12_formula : (bellAt store table 12).fol = formula12 := by kernel_rfl

/-- The row of `s8/eval-finalized/$`. -/
noncomputable abbrev «s8/eval-finalized/$».row : Row := row3

theorem «s8/eval-finalized/$».row_at : table.get 3 = some «s8/eval-finalized/$».row := by kernel_rfl

/-- The nomm of `s8/eval-finalized/$`, as the dump has it. -/
noncomputable def «s8/eval-finalized/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 24) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 65535) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 61) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.got.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 60) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 9).fol) (some (Prod.mk (bellAt store table 9) (Prod.mk none Sock.dunno)))))) (Nomm.n0 2)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 x472) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno))))))))

theorem «s8/eval-finalized/$».nomm_eq : nommOf store table «s8/eval-finalized/$».row.c = «s8/eval-finalized/$».nomm := by kernel_rfl

/-- **The first fact of `s8/eval-finalized/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/eval-finalized/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/eval-finalized/$».row.k x) :
    minkR lib gul t x (store.env «s8/eval-finalized/$».row.f) = nommG lib gul t x «s8/eval-finalized/$».nomm :=
  «s8/eval-finalized/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/eval-finalized/$».row_at row3_checked gul t hx

/-- the formula of row 3: s8/eval-finalized/$ -/
noncomputable def formula3 : Noun := (C (A 8) x473)

@[link_gen] theorem bell3_formula : (bellAt store table 3).fol = formula3 := by kernel_rfl

/-- The row of `s6/comp/$/mean-konst/$`. -/
noncomputable abbrev «s6/comp/$/mean-konst/$».row : Row := row4

theorem «s6/comp/$/mean-konst/$».row_at : table.get 4 = some «s6/comp/$/mean-konst/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/mean-konst/$`, as the dump has it. -/
noncomputable def «s6/comp/$/mean-konst/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1023) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (C (A 1) (A 0)) (C (A 0) (A 0))) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) x473)) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2036280889399329874453754349188709) (C (C (A 0) (A 4095)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 14) (Nomm.n0 2036)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 3).fol) (some (Prod.mk (bellAt store table 3) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n6 (Nomm.n0 10) (Nomm.n6 (Nomm.n3 (Nomm.n0 4)) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 8191) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.ca.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 24931) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 1)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ca.all.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7105633) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 24) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 13).fol) (some (Prod.mk (bellAt store table 13) (Prod.mk none Sock.dunno)))))) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 9)) (Nomm.n1 (A 0))) (Nomm.n1 (A 0))) (Nomm.n1 (A 0))))

theorem «s6/comp/$/mean-konst/$».nomm_eq : nommOf store table «s6/comp/$/mean-konst/$».row.c = «s6/comp/$/mean-konst/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/mean-konst/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/mean-konst/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/mean-konst/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/mean-konst/$».row.f) = nommG lib gul t x «s6/comp/$/mean-konst/$».nomm :=
  «s6/comp/$/mean-konst/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/mean-konst/$».row_at row4_checked gul t hx

/-- the formula of row 4: s6/comp/$/mean-konst/$ -/
noncomputable def formula4 : Noun := (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 22494) (C (A 0) (A 1023)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 14)) (C (A 0) (A 2036)))) (C (A 0) (A 2)))))))) x474))

@[link_gen] theorem bell4_formula : (bellAt store table 4).fol = formula4 := by kernel_rfl

/-- the formula of row 13: s10/ca/all/$ -/
noncomputable def formula13 : Noun := Pill.ca.all.battery

@[link_gen] theorem bell13_formula : (bellAt store table 13).fol = formula13 := by kernel_rfl

end Gen.Have
end Link
end Formalization
