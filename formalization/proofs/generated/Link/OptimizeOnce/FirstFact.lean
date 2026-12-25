import proofs.generated.Link.OptimizeOnce.Checked
import proofs.Link.Checker.Attr

/-
The first fact of each arm of this table (`ARM.runs_nomm`): `+mink` on the arm's formula in the pill returns what the
Lean evaluator of nomm returns on the arm's nomm.  It follows from the row's check by the theorem of the checker.
Arms: s5/bb-topo/$/^0/$/^0/$ s5/bb-topo/$/^0/$ s5/bb-topo/$ s5/rev-cfg/$/^0/$/^0/$ s5/rev-cfg/$/^0/$ s5/rev-cfg/$ s5/remove-hops/$/^0/$/^0/$/^0/$ s5/remove-hops/$/^0/$/^0/$ s5/remove-hops/$/^0/$ s5/remove-hops/$ s5/remove-useless-branching/$/^0/$ s5/remove-useless-branching/$ s5/optimize-once/$/^0/$ s5/optimize-once/$ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.OptimizeOnce

open Nock

open SkaModel

noncomputable def x519 : Noun := link_no_info% C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 33554431)))) Pill.nhbb61044f643b)) Pill.comp.h0a2180086881)) (C (C (C (A 0) (A 26)) (C (A 0) (A 27))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 30) (C (A 0) (A 27))) (C (A 10) (C (C (A 14) (C (A 0) (A 26))) (C (A 10) (C (C (A 6) (C (A 0) (A 25))) (C (A 0) (A 7)))))))))))
noncomputable def x520 : Noun := link_no_info% C (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 1502) (C (A 0) (A 511)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 7) (C (C (A 8) (C Pill.nh8d6b4b8dac3f Pill.comp.hc5808a113229)) (C (A 0) (A 7))))))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (C (A 1) (C (A 0) (A 0))) (C (C (A 0) (A 14)) (C (A 0) (A 30)))) (C (C (A 1) (C (A 6) x519)) (C (A 0) (A 1)))))))
noncomputable def x521 : Noun := link_no_info% C (C (A 10) (C (C (A 30) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 8388607)))) Pill.nh810c843a4618)) Pill.comp.hc5808a113229))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 6)) (C (A 8) (C (C (A 9) (C (A 3128828) (C (A 0) (A 8388607)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) x520) (C (A 0) (A 2))))))))) (C (C (C (A 0) (A 2)) (C (A 0) (A 6))) (C (A 0) (A 7)))))
noncomputable def x522 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 7369578)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 6714218)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7237476)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 11) (C (C (A 1936945012) (C (A 5) (C (C (A 1) (A 7171938)) (C (A 0) (A 2))))) (C (A 1) (A 0)))))))))))
noncomputable def x523 : Noun := link_no_info% C (C (C (A 0) (A 14)) (C (C (A 0) (A 15)) (C (A 1) (A 0)))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7368552)) (C (A 0) (A 2)))) (C (C (C (A 0) (A 3)) (C (A 1) (A 0))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7368042)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 6712682)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 6) x522))))))))))
noncomputable def x524 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 7434597)) (C (A 0) (A 2)))) (C (C (C (A 0) (A 30)) (C (C (A 0) (A 31)) (C (A 1) (A 0)))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7238242)) (C (A 0) (A 2)))) (C (C (C (A 0) (A 14)) (C (C (A 0) (A 15)) (C (A 1) (A 0)))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 8024674)) (C (A 0) (A 2)))) x523))))))
noncomputable def n6 : Nomm := (Nomm.n10 30 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 8388607) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 62) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.put.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7632240) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 49).fol) (some (Prod.mk (bellAt store table 49) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n7 : Nomm := (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 8388607) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 254) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.got.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 30).fol) (some (Prod.mk (bellAt store table 30) (Prod.mk none Sock.dunno)))))) (Nomm.n0 7))) (Nomm.n0 2))
noncomputable def n8 : Nomm := (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 6) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7433315)) (Nomm.n0 2)) (Nomm.cons (Nomm.n0 14) (Nomm.cons (Nomm.n0 15) (Nomm.n1 (A 0)))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7434597)) (Nomm.n0 2)) (Nomm.cons (Nomm.n0 30) (Nomm.cons (Nomm.n0 31) (Nomm.n1 (A 0)))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7238242)) (Nomm.n0 2)) (Nomm.cons (Nomm.n0 14) (Nomm.cons (Nomm.n0 15) (Nomm.n1 (A 0)))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 8024674)) (Nomm.n0 2)) (Nomm.cons (Nomm.n0 14) (Nomm.cons (Nomm.n0 15) (Nomm.n1 (A 0)))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7368552)) (Nomm.n0 2)) (Nomm.cons (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7368042)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6712682)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7369578)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6714218)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7237476)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (Nomm.n11d 1936945012 (Nomm.n5 (Nomm.n1 (A 7171938)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (store.env 0))))))))))))))
noncomputable def n9 : Nomm := (Nomm.n7 n7 n8)
noncomputable def n10 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 511) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 7171938) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 7) (C (C (A 0) (A 6)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7433315)) (C (A 0) (A 2)))) (C (C (C (A 0) (A 14)) (C (C (A 0) (A 15)) (C (A 1) (A 0)))) (C (A 6) x524))))))) (Nomm.n0 1))))) (Nomm.n0 1)) n9)
noncomputable def n11 : Nomm := (Nomm.n7 (Nomm.n0 3) n10)
noncomputable def n12 : Nomm := (Nomm.cons n11 (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.cons (Nomm.n0 14) (Nomm.n0 30))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) x519)) (Nomm.n0 1)))))
noncomputable def n13 : Nomm := (Nomm.n10 6 n12 (Nomm.n0 2))
noncomputable def n14 : Nomm := (Nomm.n7 n13 (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 50).fol) (some (Prod.mk (bellAt store table 50) (Prod.mk none Sock.dunno)))))
noncomputable def n15 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 8388607) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 13)) (C (C (A 0) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.roll.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1819045746) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) n14)
noncomputable def n16 : Nomm := (Nomm.cons (Nomm.n0 6) n15)
noncomputable def n17 : Nomm := (Nomm.n7 n16 (Nomm.cons (Nomm.cons (Nomm.n0 2) (Nomm.n0 6)) (Nomm.n0 7)))
noncomputable def n18 : Nomm := (Nomm.n7 n6 n17)
noncomputable def n19 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 2097151) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 125) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.has.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7561576) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 56) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 48).fol) (some (Prod.mk (bellAt store table 48) (Prod.mk none Sock.dunno))))))
noncomputable def n20 : Nomm := (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 7171938) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 7) (C (C (A 0) (A 6)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7433315)) (C (A 0) (A 2)))) (C (C (C (A 0) (A 14)) (C (C (A 0) (A 15)) (C (A 1) (A 0)))) (C (A 6) x524))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 231) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 6) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7433315)) (Nomm.n0 2)) (Nomm.cons (Nomm.n0 14) (Nomm.cons (Nomm.n0 15) (Nomm.n1 (A 0)))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7434597)) (Nomm.n0 2)) (Nomm.cons (Nomm.n0 30) (Nomm.cons (Nomm.n0 31) (Nomm.n1 (A 0)))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7238242)) (Nomm.n0 2)) (Nomm.cons (Nomm.n0 14) (Nomm.cons (Nomm.n0 15) (Nomm.n1 (A 0)))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 8024674)) (Nomm.n0 2)) (Nomm.cons (Nomm.n0 14) (Nomm.cons (Nomm.n0 15) (Nomm.n1 (A 0)))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7368552)) (Nomm.n0 2)) (Nomm.cons (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7368042)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6712682)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7369578)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6714218)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7237476)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (Nomm.n11d 1936945012 (Nomm.n5 (Nomm.n1 (A 7171938)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (store.env 0)))))))))))))))))
noncomputable def n21 : Nomm := (Nomm.cons n20 (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 13)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 761) (C (A 0) (A 8388607)))) Pill.nh55e64f917d5f)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 57)) (C (A 0) (A 248)))) (C (A 0) (A 2))))))))) (Nomm.n0 1)))))
noncomputable def n22 : Nomm := (Nomm.n10 6 n21 (Nomm.n0 2))
noncomputable def n23 : Nomm := (Nomm.n7 n22 (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 52).fol) (some (Prod.mk (bellAt store table 52) (Prod.mk none Sock.dunno)))))
noncomputable def n24 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 2097151) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 13)) (C (C (A 0) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.roll.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1819045746) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) n23)
noncomputable def x525 : Noun := link_no_info% C (C (A 0) (A 3)) (C (A 8) (C (C (C (A 1) (C (A 0) (A 0))) (C (A 0) (A 13))) (C (C (A 1) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 761) (C (A 0) (A 8388607)))) Pill.nh55e64f917d5f)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 57)) (C (A 0) (A 248)))) (C (A 0) (A 2))))))))) (C (A 0) (A 1)))))
noncomputable def x526 : Noun := link_no_info% C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 2097151)))) (C (A 9) (C (A 381) (C (A 10) (C (C (A 6) (C (A 0) (A 125))) (C (A 0) (A 2)))))))) Pill.comp.hdefe7ce3038e)) (C (C (A 8) (C (C (A 9) (C (A 3128828) (C (A 0) (A 2097151)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 1502) (C (A 0) (A 127)))) Pill.nh5b374585e9c9)))) (C (A 7) x525))) (C (A 0) (A 2)))))))) (C (A 0) (A 13)))
noncomputable def x527 : Noun := link_no_info% C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 524287)))) (C (A 9) (C (A 767) (C (A 10) (C (C (A 6) (C (A 0) (A 28))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 1) (C (C (A 0) (C (A 0) (C (A 0) (C (A 7171938) (A 0))))) (A 0))) (C (C (A 1) (C (A 6) x526)) (C (A 0) (A 1)))))))) (C (A 0) (A 2))))))
noncomputable def x528 : Noun := link_no_info% C (C (A 14) (C (A 0) (A 29))) (C (A 10) (C (C (A 6) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 60)))) (C (C (C (C (A 1) (A 7171433)) (C (C (A 1) (A 0)) (C (A 0) (A 28)))) (C (A 0) (A 6))) (C (C (C (A 1) (A 7761773)) (C (C (A 0) (A 121)) (C (A 0) (A 28)))) (C (A 0) (A 6))))))) (C (A 0) (A 1))))
noncomputable def n29 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 67108863) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ja.battery) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 8186) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ju.get.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 6) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 34).fol) (some (Prod.mk (bellAt store table 34) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n30 : Nomm := (Nomm.n10 2043 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 134217727) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 4091) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.put.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7632240) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 49).fol) (some (Prod.mk (bellAt store table 49) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n31 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 134217727) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 8188) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.got.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 30).fol) (some (Prod.mk (bellAt store table 30) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n0 2030) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 12) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 58) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 30)))) (C (C (A 6) (C Pill.nhf23608b4fd7c (C (C (A 0) (A 6)) (C (A 0) (A 0))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 14)))) (C (C (A 0) (A 0)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 30) (C (A 0) (A 61))) (C (A 10) x528)))))))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 6).fol) (some (Prod.mk (bellAt store table 6) (Prod.mk none Sock.dunno))))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 252 (Nomm.n0 30) (Nomm.n10 59 (Nomm.n0 27) (Nomm.n10 6 (Nomm.cons (Nomm.n0 2) (Nomm.n0 126)) (Nomm.n0 31)))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 7).fol) (some (Prod.mk (bellAt store table 7) (Prod.mk none Sock.dunno)))))))
noncomputable def n32 : Nomm := (Nomm.n7 n30 n31)
noncomputable def n33 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 33554431) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 1018) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.put.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7632240) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1))
noncomputable def n34 : Nomm := (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 62) (Nomm.n7 (Nomm.n0 3) (Nomm.n10 6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 33554431) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.zing.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1735289210) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n0 58) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 33554431) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.flop.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1886350438) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 17).fol) (some (Prod.mk (bellAt store table 17) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 31).fol) (some (Prod.mk (bellAt store table 31) (Prod.mk none Sock.dunno)))))) (Nomm.n0 14)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 44).fol) (some (Prod.mk (bellAt store table 44) (Prod.mk none Sock.dunno)))))
noncomputable def n35 : Nomm := (Nomm.n7 n33 n34)
noncomputable def n36 : Nomm := (Nomm.n10 2 n35 (Nomm.n0 253))
noncomputable def n37 : Nomm := (Nomm.n7 (Nomm.n0 7) n36)
noncomputable def n38 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n0 2) (Nomm.cons (Nomm.n0 1020) (Nomm.n1 (A 0)))) n32 n37)
noncomputable def n39 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 2)) (Nomm.n0 0) n38)
noncomputable def n40 : Nomm := (Nomm.n7 n29 n39)
noncomputable def n41 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 239) (Nomm.n0 1)) n40)
noncomputable def n42 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 33554431) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 1018) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.put.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7632240) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1))
noncomputable def n43 : Nomm := (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 62) (Nomm.n7 (Nomm.n0 3) (Nomm.n10 6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 33554431) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.zing.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1735289210) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n0 58) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 33554431) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.flop.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1886350438) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 17).fol) (some (Prod.mk (bellAt store table 17) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 31).fol) (some (Prod.mk (bellAt store table 31) (Prod.mk none Sock.dunno)))))) (Nomm.n0 14)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 44).fol) (some (Prod.mk (bellAt store table 44) (Prod.mk none Sock.dunno)))))
noncomputable def n44 : Nomm := (Nomm.n7 n42 n43)
noncomputable def n45 : Nomm := (Nomm.n10 2 n44 (Nomm.n0 253))
noncomputable def n46 : Nomm := (Nomm.n7 (Nomm.n0 1) n45)
noncomputable def n47 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7368552)) (Nomm.n0 118)) n41 n46)
noncomputable def x529 : Noun := link_no_info% C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 30)))) (C (C (A 6) (C Pill.nhf23608b4fd7c (C (C (A 0) (A 6)) (C (A 0) (A 0))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 14)))) (C (C (A 0) (A 0)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 30) (C (A 0) (A 61))) (C (A 10) x528)))))))))))
noncomputable def x530 : Noun := link_no_info% C (C (A 8) (C (C (A 0) (A 2030)) (C (A 8) (C (C (A 0) (A 12)) (C (A 8) (C (C (A 0) (A 58)) (C (A 8) (C x529 (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 252) (C (A 0) (A 30))) (C (A 10) (C (C (A 59) (C (A 0) (A 27))) (C (A 10) (C (C (A 6) (C (C (A 0) (A 2)) (C (A 0) (A 126)))) (C (A 0) (A 31))))))))))
noncomputable def x531 : Noun := link_no_info% C (C (A 10) (C (C (A 2043) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 134217727)))) (C (A 9) (C (A 84) (C (A 10) (C (C (A 6) (C (A 0) (A 4091))) (C (A 0) (A 2)))))))) Pill.comp.hc5808a113229))) (C (A 0) (A 1)))) (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 134217727)))) (C (A 9) (C (A 701) (C (A 10) (C (C (A 6) (C (A 0) (A 8188))) (C (A 0) (A 2)))))))) Pill.comp.hc5808a113229)) (C (A 8) x530)))
noncomputable def x532 : Noun := link_no_info% C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 761) (C (A 0) (A 67108863)))) (C (A 9) (C (A 10) (C (A 10) (C (C (A 6) (C (A 0) (A 8186))) (C (A 0) (A 2)))))))) Pill.comp.hfccb6ab58cc1)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C (C (A 0) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 0) (A 2)) (C (C (A 0) (A 1020)) (C (A 1) (A 0))))) (C (C (A 7) x531) (C (A 7) (C (C (A 0) (A 7)) Pill.nh1eb1d339e2c6))))))))
noncomputable def n52 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 2097151) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 59) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.has.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7561576) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 28) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 48).fol) (some (Prod.mk (bellAt store table 48) (Prod.mk none Sock.dunno))))))
noncomputable def n53 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 12) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 252) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.got.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 60) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 30).fol) (some (Prod.mk (bellAt store table 30) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7368552)) (C (A 0) (A 118)))) (C (C (A 8) (C (C (A 0) (A 239)) (C (A 8) x532))) (C (A 7) (C (C (A 0) (A 1)) Pill.nh1eb1d339e2c6)))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 7).fol) (some (Prod.mk (bellAt store table 7) (Prod.mk none Sock.dunno)))))))))
noncomputable def x533 : Noun := link_no_info% C (C (A 8) (C Pill.nhc0dff7d8e9b7 Pill.comp.hfbe169f1d98a)) (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7368552)) (C (A 0) (A 118)))) (C (C (A 8) (C (C (A 0) (A 239)) (C (A 8) x532))) (C (A 7) (C (C (A 0) (A 1)) Pill.nh1eb1d339e2c6)))))))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))
noncomputable def x534 : Noun := link_no_info% C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 1) (C (A 0) (C (A 0) (A 0)))) (C (C (A 1) (C (A 6) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 2097151)))) Pill.nhbb61044f643b)) Pill.comp.h9ec1dc9ce37c)) (C (C (A 0) (A 13)) (C (A 8) (C (C (A 0) (A 12)) (C (A 8) x533))))))) (C (A 0) (A 1))))))
noncomputable def x535 : Noun := link_no_info% C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 3128828) (C (A 0) (A 524287)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 59)) x534)) (C (A 0) (A 2)))))))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 5)))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (A 0) (A 4))))))
noncomputable def n57 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 1662)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 2097151) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 62) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.got.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 3709) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 30).fol) (some (Prod.mk (bellAt store table 30) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 126) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.got.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 7807) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 30).fol) (some (Prod.mk (bellAt store table 30) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n6 (Nomm.n5 (Nomm.n0 6) (Nomm.n0 2)) (Nomm.cons (Nomm.n1 (A 7368552)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 7805))) (Nomm.n0 487)))) (Nomm.n0 0))
noncomputable def n58 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 1660)) n57 (Nomm.n0 0))
noncomputable def n59 : Nomm := (Nomm.cons (Nomm.n1 (A 0)) n58)
noncomputable def n60 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 2097151) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 62) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.got.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 7421) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 30).fol) (some (Prod.mk (bellAt store table 30) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n61 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 126) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.got.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 15615) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 30).fol) (some (Prod.mk (bellAt store table 30) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n6 (Nomm.n5 (Nomm.n0 6) (Nomm.n0 2)) (Nomm.cons (Nomm.cons (Nomm.cons (Nomm.n1 (A 7696741)) (Nomm.cons (Nomm.n0 1950) (Nomm.n0 3902))) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n1 (A 7368552)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 15613)))) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 487))))
noncomputable def n62 : Nomm := (Nomm.n7 n60 n61)
noncomputable def n63 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 3326)) n62 (Nomm.n0 0))
noncomputable def n64 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 3324)) n63 (Nomm.n0 0))
noncomputable def n65 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 1662)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 2097151) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 62) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.got.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 3709) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 30).fol) (some (Prod.mk (bellAt store table 30) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 126) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.got.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 7807) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 30).fol) (some (Prod.mk (bellAt store table 30) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n6 (Nomm.n5 (Nomm.n0 6) (Nomm.n0 2)) (Nomm.cons (Nomm.n1 (A 7368552)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 7805))) (Nomm.n0 487)))) (Nomm.n0 0))
noncomputable def n66 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 1660)) n65 (Nomm.n0 0))
noncomputable def n67 : Nomm := (Nomm.cons (Nomm.n1 (A 0)) n66)
noncomputable def n68 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 2097151) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 62) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.got.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 3709) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 30).fol) (some (Prod.mk (bellAt store table 30) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n69 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 126) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.got.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 7807) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 30).fol) (some (Prod.mk (bellAt store table 30) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n6 (Nomm.n5 (Nomm.n0 6) (Nomm.n0 2)) (Nomm.cons (Nomm.cons (Nomm.cons (Nomm.n1 (A 6451052)) (Nomm.n0 1950)) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n1 (A 7368552)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 7805)))) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 487))))
noncomputable def n70 : Nomm := (Nomm.n7 n68 n69)
noncomputable def n71 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 1662)) n70 (Nomm.n0 0))
noncomputable def n72 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 1660)) n71 (Nomm.n0 0))
noncomputable def n73 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7238242)) (Nomm.n0 206)) n72 (Nomm.n11d 1936945012 (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 103)) (store.env 2195)))
noncomputable def n74 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 8024674)) (Nomm.n0 206)) n67 n73)
noncomputable def n75 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7434597)) (Nomm.n0 206)) n64 n74)
noncomputable def n76 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7433315)) (Nomm.n0 206)) n59 n75)
noncomputable def n77 : Nomm := (Nomm.cons n76 (Nomm.n0 1))
noncomputable def n78 : Nomm := (Nomm.cons (Nomm.n6 (Nomm.n0 58) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n0 5) (Nomm.n0 231)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 123) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.put.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7632240) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 120) (Nomm.n7 (Nomm.n0 3) (Nomm.n10 3 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.weld.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1684825463) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 486) (Nomm.n0 12)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 55).fol) (some (Prod.mk (bellAt store table 55) (Prod.mk none Sock.dunno)))))) (Nomm.n0 5)) (Nomm.n0 57)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 44).fol) (some (Prod.mk (bellAt store table 44) (Prod.mk none Sock.dunno)))))))
noncomputable def x536 : Noun := link_no_info% C (C (A 8) (C Pill.nh5432a717c098 (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 15615))) (C (A 0) (A 2)))))))) (C (A 6) (C (C (A 5) (C (C (A 0) (A 6)) (C (A 0) (A 2)))) (C (C (C (C (C (A 1) (A 7696741)) (C (C (A 0) (A 1950)) (C (A 0) (A 3902)))) (C (A 1) (A 0))) (C (C (A 1) (A 7368552)) (C (C (A 1) (A 0)) (C (A 0) (A 15613))))) (C (C (A 1) (A 0)) (C (A 0) (A 487))))))
noncomputable def x537 : Noun := link_no_info% C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 3324)))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 3326)))) (C (C (A 8) (C (C (A 8) (C Pill.nhe5a0ee1c3c3f (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 7421))) (C (A 0) (A 2)))))))) (C (A 8) x536))) (C (A 0) (A 0))))) (C (A 0) (A 0))))
noncomputable def x538 : Noun := link_no_info% C (A 8) (C Pill.nh1e6f1bae4abf (C (A 8) (C Pill.nh7e6c2ddfaf82 (C (A 6) (C (C (A 5) (C (C (A 0) (A 6)) (C (A 0) (A 2)))) (C (C (C (C (C (A 1) (A 6451052)) (C (A 0) (A 1950))) (C (A 1) (A 0))) (C (C (A 1) (A 7368552)) (C (C (A 1) (A 0)) (C (A 0) (A 7805))))) (C (C (A 1) (A 0)) (C (A 0) (A 487)))))))))
noncomputable def x539 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 7238242)) (C (A 0) (A 206)))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 1660)))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 1662)))) (C x538 (C (A 0) (A 0))))) (C (A 0) (A 0))))) (C (A 11) (C (C (A 1936945012) (C (A 1) (A 0))) (C (C (A 1) (A 0)) (C (A 0) (A 103))))))
noncomputable def x540 : Noun := link_no_info% C (C (A 6) (C (C (A 0) (A 120)) (C (A 7) (C (C (A 0) (A 3)) (C (A 10) (C (C (A 3) (C (C (A 8) (C (C (A 9) (C (A 12515316) (C (A 0) (A 4194303)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 486)) (C (A 0) (A 12)))) (C (A 0) (A 2)))))))) (C (A 0) (A 5)))) (C (A 0) (A 57)))))))) (C (A 0) (A 2))
noncomputable def x541 : Noun := link_no_info% C (C (A 6) (C (C (A 0) (A 58)) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 0) (A 5)) (C (A 0) (A 231)))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 1) (A 0)) (C (A 1) (A 1)))))))) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 4194303)))) Pill.nhda338e12add7)) (C (A 9) (C (A 2) (C (A 10) x540)))))
noncomputable def x542 : Noun := link_no_info% C (A 1) (C (A 8) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 7433315)) (C (A 0) (A 206)))) (C Pill.nh30a1d6daa3dd (C (A 6) (C (C (A 5) (C (C (A 1) (A 7434597)) (C (A 0) (A 206)))) (C x537 (C (A 6) (C (C (A 5) (C (C (A 1) (A 8024674)) (C (A 0) (A 206)))) (C Pill.nh30a1d6daa3dd (C (A 6) x539)))))))))) x541))
noncomputable def x543 : Noun := link_no_info% C (C (A 1) (C (A 0) (C (A 0) (C (A 7171938) (A 0))))) (C (C (A 1) (C (A 6) (C (C (A 3) (C (A 0) (A 12))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 26)))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 7368552)) (C (A 0) (A 54)))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1)))))) (C (A 0) (A 1)))
noncomputable def x544 : Noun := link_no_info% C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 524287)))) (C (A 9) (C (A 20) (C (A 10) (C (C (A 6) (C (A 0) (A 14))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) x543)))) (C (A 0) (A 2)))))))) (C (C (A 8) (C Pill.nhc923b6b80865 (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 1) (C (C (A 0) (C (A 0) (C (A 0) (C (A 7171938) (A 0))))) (A 0))) (C (C (A 1) (C (A 8) x40)) (C (A 0) (A 1)))))))) (C (A 0) (A 2)))))))) (C (A 1) (A 0)))
noncomputable def n88 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 x535) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 139557429397123650361845106) (C (C (A 0) (A 65535)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 507) (Nomm.cons (Nomm.n0 14) (Nomm.n0 30))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 9).fol) (some (Prod.mk (bellAt store table 9) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1))
noncomputable def n89 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C Pill.nhc923b6b80865 (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C Pill.nhc21f965a4520 (C x542 (C (A 0) (A 1)))))))) (C (A 0) (A 2))))))))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2536127995918271218657938374527741617616674315242673366386) (C (C (A 0) (A 65535)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 1019) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 11).fol) (some (Prod.mk (bellAt store table 11) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1))
noncomputable def n90 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 6) x544) (C (A 8) (C (C (A 1) Pill.nhf6f9711e7401) (C (A 9) (C (A 10) (C (A 0) (A 1))))))))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2261817553639120271919597135982141984608183666) (C (C (A 0) (A 65535)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 2043) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 16).fol) (some (Prod.mk (bellAt store table 16) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1))
noncomputable def n91 : Nomm := (Nomm.n7 (Nomm.n10 126 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 511) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (A 0)) (C (A 7) (C (C (A 8) (C (C (A 1) (C (A 7) (C (C (A 0) (A 1)) (C (A 7) x521)))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) (C (A 0) (A 2))))))))))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31367346407694946) (C (C (A 0) (A 65535)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 4091) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 62 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 511) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) x527)) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 29104498751726962) (C (C (A 0) (A 65535)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 4091) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 33554431) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 15).fol) (some (Prod.mk (bellAt store table 15) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 254) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 14).fol) (some (Prod.mk (bellAt store table 14) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 5).fol) (some (Prod.mk (bellAt store table 5) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 15) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 12).fol) (some (Prod.mk (bellAt store table 12) (Prod.mk none Sock.dunno)))))))
noncomputable def n92 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n0 14) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n0 6) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n0 2) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))))) n91 (Nomm.cons (Nomm.cons (Nomm.n0 126) (Nomm.n0 62)) (Nomm.n0 2043)))
noncomputable def n93 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n92)
noncomputable def n94 : Nomm := (Nomm.n7 (Nomm.n10 2043 (Nomm.n0 5) (Nomm.n0 1)) n93)
noncomputable def n95 : Nomm := (Nomm.n7 n90 n94)
noncomputable def n96 : Nomm := (Nomm.n7 (Nomm.n0 1) n95)
noncomputable def n97 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n96)
noncomputable def n98 : Nomm := (Nomm.n7 (Nomm.n10 1019 (Nomm.n0 5) (Nomm.n0 1)) n97)
noncomputable def n99 : Nomm := (Nomm.n7 n89 n98)
noncomputable def n100 : Nomm := (Nomm.n7 (Nomm.n0 1) n99)
noncomputable def n101 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n100)
noncomputable def n102 : Nomm := (Nomm.n7 (Nomm.n10 507 (Nomm.n0 5) (Nomm.n0 1)) n101)
noncomputable def n103 : Nomm := (Nomm.n7 n88 n102)
noncomputable def x545 : Noun := link_no_info% C (C (A 10) (C (C (A 62) (C (A 8) (C (C (A 9) (C (A 732) (C (A 0) (A 511)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 4091)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 42) (C (A 0) (A 33554431)))) Pill.nh824206378f87)))))) (C (A 0) (A 2))))))))) (C (A 0) (A 1)))) (C (A 9) (C (A 2) (C (A 0) (A 15))))
noncomputable def x546 : Noun := link_no_info% C (C (A 10) (C (C (A 2043) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 6) (C Pill.nhf54c3159f88e (C (C (A 7) (C (C (A 10) (C (C (A 126) (C (A 8) (C (C (A 9) (C (A 2942) (C (A 0) (A 511)))) Pill.nh8258f3540f76))) (C (A 0) (A 1)))) (C (A 7) x545))) (C (C (C (A 0) (A 126)) (C (A 0) (A 62))) (C (A 0) (A 2043))))))))
noncomputable def x547 : Noun := link_no_info% C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 363) (C (A 0) (A 127)))) Pill.comp.h47dda269512b)))) (C (A 7) (C (C (A 10) (C (C (A 1019) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 2940) (C (A 0) (A 255)))) Pill.nh3127f12a6875)))) (C (A 7) x546)))))))))
noncomputable def x548 : Noun := link_no_info% C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 4) (C (A 0) (A 63)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 507)) (C (C (A 0) (A 14)) (C (A 0) (A 30))))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 10) (C (C (A 507) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x547)))))))
noncomputable def x549 : Noun := link_no_info% C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 1) (C (C (A 0) (C (A 0) (C (A 0) (C (A 7171938) (A 0))))) (A 0))) (C (C (A 1) (C (A 8) (C (C (A 9) (C (A 3128828) (C (A 0) (A 8388607)))) (C (A 9) (C (A 2) (C (A 10) x60)))))) (C (A 0) (A 1)))))))) (C (A 0) (A 2)))))
noncomputable def x550 : Noun := link_no_info% C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 2097151)))) (C (A 9) (C (A 767) (C (A 10) (C (C (A 6) (C (A 0) (A 124))) (C (A 0) (A 2)))))))) x549)) (C (A 8) (C (C (A 8) (C (C (A 1) (C (A 500152823659) (C (A 0) (A 0)))) (C (C (A 1) (C (A 6) x61)) (C (A 0) (A 1))))) (C (A 8) Pill.nh1babb58bc009)))
noncomputable def x551 : Noun := link_no_info% C (A 8) (C (C (A 8) (C (C (A 1) (C (A 0) (A 0))) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 250)))) (C (C (A 0) (A 12)) (C (A 8) (C (C (A 8) (C Pill.nhc0dff7d8e9b7 Pill.nh2df1222b8a79)) (C (A 8) Pill.nh2af545f01982))))))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))) (C (A 8) x550))
noncomputable def n111 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (A 0)) (C (A 7) (C (C (A 8) (C (C (A 1) (C (A 7) (C (C (A 0) (A 1)) (C (A 7) x521)))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) (C (A 0) (A 2))))))))))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31367346407694946) (C (C (A 0) (A 65535)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 59) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n112 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) x527)) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 29104498751726962) (C (C (A 0) (A 65535)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 123) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1048575) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 15).fol) (some (Prod.mk (bellAt store table 15) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 6) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 14).fol) (some (Prod.mk (bellAt store table 14) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 5).fol) (some (Prod.mk (bellAt store table 5) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n113 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 0) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 1) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (A 1))))))))) (C (A 7) Pill.nhbdcf8f5cf723)))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 495555538017) (C (C (A 0) (A 65535)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 506) (Nomm.cons (Nomm.n0 507) (Nomm.cons (Nomm.n0 13) (Nomm.n0 12)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 20).fol) (some (Prod.mk (bellAt store table 20) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1))
noncomputable def n114 : Nomm := (Nomm.n10 12 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 8388607) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 15)) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.skim.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1835625331) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 28) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 8388607) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 1019) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.has.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7561576) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 19).fol) (some (Prod.mk (bellAt store table 19) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n115 : Nomm := (Nomm.n10 13 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) x527)) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 29104498751726962) (C (C (A 0) (A 65535)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 1019) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 8388607) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 15).fol) (some (Prod.mk (bellAt store table 15) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 28) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 14).fol) (some (Prod.mk (bellAt store table 14) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 5).fol) (some (Prod.mk (bellAt store table 5) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n116 : Nomm := (Nomm.n10 507 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 8) (C Pill.comp.hd6e6363b4320 (C (C (A 1) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 7365736)) (C (A 0) (A 12)))) Pill.nh397dab186dbb)) (C (A 1) (A 1))))) x58))) (C (A 0) (A 1))))) x551))))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 153465765367110152545916212125318607476) (C (C (A 0) (A 65535)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 1019) (Nomm.cons (Nomm.n0 28) (Nomm.n0 29))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 18).fol) (some (Prod.mk (bellAt store table 18) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n117 : Nomm := (Nomm.n10 507 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 125)))) (C (C (A 0) (A 14)) (C (A 8) (C Pill.nh834737d229d3 (C (A 8) (C (C (A 8) x5) (C (A 7) x6))))))))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 134773516465232258137534560774411609458) (C (C (A 0) (A 65535)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 1019) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 8388607) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.flop.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1886350438) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 28) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 17).fol) (some (Prod.mk (bellAt store table 17) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 21).fol) (some (Prod.mk (bellAt store table 21) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n118 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 x535) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 139557429397123650361845106) (C (C (A 0) (A 65535)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 1019) (Nomm.cons (Nomm.n0 29) (Nomm.n0 28))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 9).fol) (some (Prod.mk (bellAt store table 9) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1))
noncomputable def n119 : Nomm := (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C Pill.nhc923b6b80865 (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C Pill.nhc21f965a4520 (C x542 (C (A 0) (A 1)))))))) (C (A 0) (A 2))))))))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2536127995918271218657938374527741617616674315242673366386) (C (C (A 0) (A 65535)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 2043) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 11).fol) (some (Prod.mk (bellAt store table 11) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 2043 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 511) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 6) x544) (C (A 8) (C (C (A 1) Pill.nhf6f9711e7401) (C (A 9) (C (A 10) (C (A 0) (A 1))))))))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2261817553639120271919597135982141984608183666) (C (C (A 0) (A 65535)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 4091) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 16).fol) (some (Prod.mk (bellAt store table 16) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 4091 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.cons (Nomm.n6 (Nomm.n0 30) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n0 14) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n0 6) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n0 2) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))))) (Nomm.n0 1022))))))))))
noncomputable def n120 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n119)
noncomputable def n121 : Nomm := (Nomm.n7 (Nomm.n10 1019 (Nomm.n0 5) (Nomm.n0 1)) n120)
noncomputable def n122 : Nomm := (Nomm.n7 n118 n121)
noncomputable def n123 : Nomm := (Nomm.n7 (Nomm.n0 1) n122)
noncomputable def n124 : Nomm := (Nomm.n7 n117 n123)
noncomputable def n125 : Nomm := (Nomm.n7 n116 n124)
noncomputable def n126 : Nomm := (Nomm.n7 n115 n125)
noncomputable def n127 : Nomm := (Nomm.n7 n114 n126)
noncomputable def n128 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n127)
noncomputable def n129 : Nomm := (Nomm.n7 (Nomm.n10 507 (Nomm.n0 5) (Nomm.n0 1)) n128)
noncomputable def n130 : Nomm := (Nomm.n7 n113 n129)
noncomputable def n131 : Nomm := (Nomm.n7 (Nomm.n0 1) n130)
noncomputable def n132 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n131)
noncomputable def n133 : Nomm := (Nomm.n7 (Nomm.n10 251 (Nomm.n0 5) (Nomm.n0 1)) n132)
noncomputable def n134 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x548)))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 12).fol) (some (Prod.mk (bellAt store table 12) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1)) n133)
noncomputable def n135 : Nomm := (Nomm.n7 (Nomm.n0 1) n134)
noncomputable def n136 : Nomm := (Nomm.n7 n112 n135)

attribute [link_gen] n6 n7 n8 n9 n10 n11 n12 n13 n14 n15 n16 n17 n18 n19 n20 n21 n22 n23 n24 n29
attribute [link_gen] n30 n31 n32 n33 n34 n35 n36 n37 n38 n39 n40 n41 n42 n43 n44 n45 n46 n47 n52 n53
attribute [link_gen] n57 n58 n59 n60 n61 n62 n63 n64 n65 n66 n67 n68 n69 n70 n71 n72 n73 n74 n75 n76
attribute [link_gen] n77 n78 n88 n89 n90 n91 n92 n93 n94 n95 n96 n97 n98 n99 n100 n101 n102 n103 n111 n112
attribute [link_gen] n113 n114 n115 n116 n117 n118 n119 n120 n121 n122 n123 n124 n125 n126 n127 n128 n129 n130 n131 n132
attribute [link_gen] n133 n134 n135 n136

/-- The row of `s5/bb-topo/$/^0/$/^0/$`. -/
noncomputable abbrev «s5/bb-topo/$/^0/$/^0/$».row : Row := row0

theorem «s5/bb-topo/$/^0/$/^0/$».row_at : table.get 0 = some «s5/bb-topo/$/^0/$/^0/$».row := by kernel_rfl

/-- The nomm of `s5/bb-topo/$/^0/$/^0/$`, as the dump has it. -/
noncomputable def «s5/bb-topo/$/^0/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 33554431) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 59) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.has.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7561576) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 57) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 48).fol) (some (Prod.mk (bellAt store table 48) (Prod.mk none Sock.dunno)))))) (Nomm.cons (Nomm.n0 26) (Nomm.n0 27)) (Nomm.n7 (Nomm.n10 30 (Nomm.n0 27) (Nomm.n10 14 (Nomm.n0 26) (Nomm.n10 6 (Nomm.n0 25) (Nomm.n0 7)))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 1).fol) (some (Prod.mk (bellAt store table 1) (Prod.mk none Sock.dunno))))))

theorem «s5/bb-topo/$/^0/$/^0/$».nomm_eq : nommOf store table «s5/bb-topo/$/^0/$/^0/$».row.c = «s5/bb-topo/$/^0/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s5/bb-topo/$/^0/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/bb-topo/$/^0/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/bb-topo/$/^0/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s5/bb-topo/$/^0/$/^0/$».row.f) = nommG lib gul t x «s5/bb-topo/$/^0/$/^0/$».nomm :=
  «s5/bb-topo/$/^0/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/bb-topo/$/^0/$/^0/$».row_at row0_checked gul t hx

/-- the formula of row 0: s5/bb-topo/$/^0/$/^0/$ -/
noncomputable def formula0 : Noun := (C (A 6) x519)

@[link_gen] theorem bell0_formula : (bellAt store table 0).fol = formula0 := by kernel_rfl

/-- the formula of row 1: s5/bb-topo/$/^0/$ -/
noncomputable def formula1 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 7) x521)))

@[link_gen] theorem bell1_formula : (bellAt store table 1).fol = formula1 := by kernel_rfl

/-- the formula of row 48: None -/
noncomputable def formula48 : Noun := Pill.in.has.battery

@[link_gen] theorem bell48_formula : (bellAt store table 48).fol = formula48 := by kernel_rfl

/-- The row of `s5/bb-topo/$/^0/$`. -/
noncomputable abbrev «s5/bb-topo/$/^0/$».row : Row := row1

theorem «s5/bb-topo/$/^0/$».row_at : table.get 1 = some «s5/bb-topo/$/^0/$».row := by kernel_rfl

/-- The nomm of `s5/bb-topo/$/^0/$`, as the dump has it. -/
noncomputable def «s5/bb-topo/$/^0/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) n18)

theorem «s5/bb-topo/$/^0/$».nomm_eq : nommOf store table «s5/bb-topo/$/^0/$».row.c = «s5/bb-topo/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s5/bb-topo/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/bb-topo/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/bb-topo/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s5/bb-topo/$/^0/$».row.f) = nommG lib gul t x «s5/bb-topo/$/^0/$».nomm :=
  «s5/bb-topo/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/bb-topo/$/^0/$».row_at row1_checked gul t hx

/-- the formula of row 30: None -/
noncomputable def formula30 : Noun := Pill.by.got.battery

@[link_gen] theorem bell30_formula : (bellAt store table 30).fol = formula30 := by kernel_rfl

/-- the formula of row 49: None -/
noncomputable def formula49 : Noun := Pill.in.put.battery

@[link_gen] theorem bell49_formula : (bellAt store table 49).fol = formula49 := by kernel_rfl

/-- the formula of row 50: s15/roll/$ -/
noncomputable def formula50 : Noun := Pill.roll.battery

@[link_gen] theorem bell50_formula : (bellAt store table 50).fol = formula50 := by kernel_rfl

/-- The row of `s5/bb-topo/$`. -/
noncomputable abbrev «s5/bb-topo/$».row : Row := row2

theorem «s5/bb-topo/$».row_at : table.get 2 = some «s5/bb-topo/$».row := by kernel_rfl

/-- The nomm of `s5/bb-topo/$`, as the dump has it. -/
noncomputable def «s5/bb-topo/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 7) (C (C (A 0) (A 1)) (C (A 7) x521)))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 1).fol) (some (Prod.mk (bellAt store table 1) (Prod.mk none Sock.dunno)))))) (Nomm.n0 2)))))

theorem «s5/bb-topo/$».nomm_eq : nommOf store table «s5/bb-topo/$».row.c = «s5/bb-topo/$».nomm := by kernel_rfl

/-- **The first fact of `s5/bb-topo/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/bb-topo/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/bb-topo/$».row.k x) :
    minkR lib gul t x (store.env «s5/bb-topo/$».row.f) = nommG lib gul t x «s5/bb-topo/$».nomm :=
  «s5/bb-topo/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/bb-topo/$».row_at row2_checked gul t hx

/-- the formula of row 2: s5/bb-topo/$ -/
noncomputable def formula2 : Noun := (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (A 0)) (C (A 7) (C (C (A 8) (C (C (A 1) (C (A 7) (C (C (A 0) (A 1)) (C (A 7) x521)))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) (C (A 0) (A 2))))))))))

@[link_gen] theorem bell2_formula : (bellAt store table 2).fol = formula2 := by kernel_rfl

/-- The row of `s5/rev-cfg/$/^0/$/^0/$`. -/
noncomputable abbrev «s5/rev-cfg/$/^0/$/^0/$».row : Row := row3

theorem «s5/rev-cfg/$/^0/$/^0/$».row_at : table.get 3 = some «s5/rev-cfg/$/^0/$/^0/$».row := by kernel_rfl

/-- The nomm of `s5/rev-cfg/$/^0/$/^0/$`, as the dump has it. -/
noncomputable def «s5/rev-cfg/$/^0/$/^0/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 8388607) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ja.battery) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 29) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ja.add.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 57) (Nomm.n0 248)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 51).fol) (some (Prod.mk (bellAt store table 51) (Prod.mk none Sock.dunno))))))

theorem «s5/rev-cfg/$/^0/$/^0/$».nomm_eq : nommOf store table «s5/rev-cfg/$/^0/$/^0/$».row.c = «s5/rev-cfg/$/^0/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s5/rev-cfg/$/^0/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/rev-cfg/$/^0/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/rev-cfg/$/^0/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s5/rev-cfg/$/^0/$/^0/$».row.f) = nommG lib gul t x «s5/rev-cfg/$/^0/$/^0/$».nomm :=
  «s5/rev-cfg/$/^0/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/rev-cfg/$/^0/$/^0/$».row_at row3_checked gul t hx

/-- the formula of row 3: s5/rev-cfg/$/^0/$/^0/$ -/
noncomputable def formula3 : Noun := (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 761) (C (A 0) (A 8388607)))) Pill.nh55e64f917d5f)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 57)) (C (A 0) (A 248)))) (C (A 0) (A 2))))))))

@[link_gen] theorem bell3_formula : (bellAt store table 3).fol = formula3 := by kernel_rfl

/-- the formula of row 51: None -/
noncomputable def formula51 : Noun := Pill.ja.add.battery

@[link_gen] theorem bell51_formula : (bellAt store table 51).fol = formula51 := by kernel_rfl

/-- The row of `s5/rev-cfg/$/^0/$`. -/
noncomputable abbrev «s5/rev-cfg/$/^0/$».row : Row := row4

theorem «s5/rev-cfg/$/^0/$».row_at : table.get 4 = some «s5/rev-cfg/$/^0/$».row := by kernel_rfl

/-- The nomm of `s5/rev-cfg/$/^0/$`, as the dump has it. -/
noncomputable def «s5/rev-cfg/$/^0/$».nomm : Nomm := (Nomm.n6 n19 n24 (Nomm.n0 13))

theorem «s5/rev-cfg/$/^0/$».nomm_eq : nommOf store table «s5/rev-cfg/$/^0/$».row.c = «s5/rev-cfg/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s5/rev-cfg/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/rev-cfg/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/rev-cfg/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s5/rev-cfg/$/^0/$».row.f) = nommG lib gul t x «s5/rev-cfg/$/^0/$».nomm :=
  «s5/rev-cfg/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/rev-cfg/$/^0/$».row_at row4_checked gul t hx

/-- the formula of row 4: s5/rev-cfg/$/^0/$ -/
noncomputable def formula4 : Noun := (C (A 6) x526)

@[link_gen] theorem bell4_formula : (bellAt store table 4).fol = formula4 := by kernel_rfl

/-- the formula of row 52: s15/roll/$ -/
noncomputable def formula52 : Noun := Pill.roll.battery

@[link_gen] theorem bell52_formula : (bellAt store table 52).fol = formula52 := by kernel_rfl

/-- The row of `s5/rev-cfg/$`. -/
noncomputable abbrev «s5/rev-cfg/$».row : Row := row5

theorem «s5/rev-cfg/$».row_at : table.get 5 = some «s5/rev-cfg/$».row := by kernel_rfl

/-- The nomm of `s5/rev-cfg/$`, as the dump has it. -/
noncomputable def «s5/rev-cfg/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 524287) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 28) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 13)) (C (C (A 0) (A 0)) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.rep.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7366002) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (C (A 0) (C (A 0) (C (A 7171938) (A 0))))) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) x526)) (Nomm.n0 1)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 53).fol) (some (Prod.mk (bellAt store table 53) (Prod.mk none Sock.dunno))))))

theorem «s5/rev-cfg/$».nomm_eq : nommOf store table «s5/rev-cfg/$».row.c = «s5/rev-cfg/$».nomm := by kernel_rfl

/-- **The first fact of `s5/rev-cfg/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/rev-cfg/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/rev-cfg/$».row.k x) :
    minkR lib gul t x (store.env «s5/rev-cfg/$».row.f) = nommG lib gul t x «s5/rev-cfg/$».nomm :=
  «s5/rev-cfg/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/rev-cfg/$».row_at row5_checked gul t hx

/-- the formula of row 5: s5/rev-cfg/$ -/
noncomputable def formula5 : Noun := (C (A 8) x527)

@[link_gen] theorem bell5_formula : (bellAt store table 5).fol = formula5 := by kernel_rfl

/-- the formula of row 53: None -/
noncomputable def formula53 : Noun := Pill.by.rep.battery

@[link_gen] theorem bell53_formula : (bellAt store table 53).fol = formula53 := by kernel_rfl

/-- The row of `s5/remove-hops/$/^0/$/^0/$/^0/$`. -/
noncomputable abbrev «s5/remove-hops/$/^0/$/^0/$/^0/$».row : Row := row6

theorem «s5/remove-hops/$/^0/$/^0/$/^0/$».row_at : table.get 6 = some «s5/remove-hops/$/^0/$/^0/$/^0/$».row := by kernel_rfl

/-- The nomm of `s5/remove-hops/$/^0/$/^0/$/^0/$`, as the dump has it. -/
noncomputable def «s5/remove-hops/$/^0/$/^0/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 30)) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 14)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n0 6) (Nomm.n0 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 14)) (Nomm.n0 0) (Nomm.n7 (Nomm.n10 30 (Nomm.n0 61) (Nomm.n10 14 (Nomm.n0 29) (Nomm.n10 6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 60)) (Nomm.cons (Nomm.cons (Nomm.n1 (A 7171433)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 28))) (Nomm.n0 6)) (Nomm.cons (Nomm.cons (Nomm.n1 (A 7761773)) (Nomm.cons (Nomm.n0 121) (Nomm.n0 28))) (Nomm.n0 6))) (Nomm.n0 1)))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 6).fol) (some (Prod.mk (bellAt store table 6) (Prod.mk none Sock.dunno)))))))

theorem «s5/remove-hops/$/^0/$/^0/$/^0/$».nomm_eq : nommOf store table «s5/remove-hops/$/^0/$/^0/$/^0/$».row.c = «s5/remove-hops/$/^0/$/^0/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s5/remove-hops/$/^0/$/^0/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/remove-hops/$/^0/$/^0/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/remove-hops/$/^0/$/^0/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s5/remove-hops/$/^0/$/^0/$/^0/$».row.f) = nommG lib gul t x «s5/remove-hops/$/^0/$/^0/$/^0/$».nomm :=
  «s5/remove-hops/$/^0/$/^0/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/remove-hops/$/^0/$/^0/$/^0/$».row_at row6_checked gul t hx

/-- the formula of row 6: s5/remove-hops/$/^0/$/^0/$/^0/$ -/
noncomputable def formula6 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 30)))) (C (C (A 6) (C Pill.nhf23608b4fd7c (C (C (A 0) (A 6)) (C (A 0) (A 0))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 14)))) (C (C (A 0) (A 0)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 30) (C (A 0) (A 61))) (C (A 10) x528)))))))))))

@[link_gen] theorem bell6_formula : (bellAt store table 6).fol = formula6 := by kernel_rfl

/-- The row of `s5/remove-hops/$/^0/$/^0/$`. -/
noncomputable abbrev «s5/remove-hops/$/^0/$/^0/$».row : Row := row7

theorem «s5/remove-hops/$/^0/$/^0/$».row_at : table.get 7 = some «s5/remove-hops/$/^0/$/^0/$».row := by kernel_rfl

/-- The nomm of `s5/remove-hops/$/^0/$/^0/$`, as the dump has it. -/
noncomputable def «s5/remove-hops/$/^0/$/^0/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) n47)

theorem «s5/remove-hops/$/^0/$/^0/$».nomm_eq : nommOf store table «s5/remove-hops/$/^0/$/^0/$».row.c = «s5/remove-hops/$/^0/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s5/remove-hops/$/^0/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/remove-hops/$/^0/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/remove-hops/$/^0/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s5/remove-hops/$/^0/$/^0/$».row.f) = nommG lib gul t x «s5/remove-hops/$/^0/$/^0/$».nomm :=
  «s5/remove-hops/$/^0/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/remove-hops/$/^0/$/^0/$».row_at row7_checked gul t hx

/-- the formula of row 7: s5/remove-hops/$/^0/$/^0/$ -/
noncomputable def formula7 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7368552)) (C (A 0) (A 118)))) (C (C (A 8) (C (C (A 0) (A 239)) (C (A 8) x532))) (C (A 7) (C (C (A 0) (A 1)) Pill.nh1eb1d339e2c6)))))))

@[link_gen] theorem bell7_formula : (bellAt store table 7).fol = formula7 := by kernel_rfl

/-- the formula of row 17: s15/flop/$ -/
noncomputable def formula17 : Noun := Pill.flop.battery

@[link_gen] theorem bell17_formula : (bellAt store table 17).fol = formula17 := by kernel_rfl

/-- the formula of row 31: s15/zing/$ -/
noncomputable def formula31 : Noun := Pill.zing.battery

@[link_gen] theorem bell31_formula : (bellAt store table 31).fol = formula31 := by kernel_rfl

/-- the formula of row 34: None -/
noncomputable def formula34 : Noun := Pill.ju.get.battery

@[link_gen] theorem bell34_formula : (bellAt store table 34).fol = formula34 := by kernel_rfl

/-- the formula of row 44: None -/
noncomputable def formula44 : Noun := Pill.by.put.battery

@[link_gen] theorem bell44_formula : (bellAt store table 44).fol = formula44 := by kernel_rfl

/-- The row of `s5/remove-hops/$/^0/$`. -/
noncomputable abbrev «s5/remove-hops/$/^0/$».row : Row := row8

theorem «s5/remove-hops/$/^0/$».row_at : table.get 8 = some «s5/remove-hops/$/^0/$».row := by kernel_rfl

/-- The nomm of `s5/remove-hops/$/^0/$`, as the dump has it. -/
noncomputable def «s5/remove-hops/$/^0/$».nomm : Nomm := (Nomm.n6 n52 (Nomm.n0 13) n53)

theorem «s5/remove-hops/$/^0/$».nomm_eq : nommOf store table «s5/remove-hops/$/^0/$».row.c = «s5/remove-hops/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s5/remove-hops/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/remove-hops/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/remove-hops/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s5/remove-hops/$/^0/$».row.f) = nommG lib gul t x «s5/remove-hops/$/^0/$».nomm :=
  «s5/remove-hops/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/remove-hops/$/^0/$».row_at row8_checked gul t hx

/-- the formula of row 8: s5/remove-hops/$/^0/$ -/
noncomputable def formula8 : Noun := (C (A 6) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 2097151)))) Pill.nhbb61044f643b)) Pill.comp.h9ec1dc9ce37c)) (C (C (A 0) (A 13)) (C (A 8) (C (C (A 0) (A 12)) (C (A 8) x533))))))

@[link_gen] theorem bell8_formula : (bellAt store table 8).fol = formula8 := by kernel_rfl

/-- The row of `s5/remove-hops/$`. -/
noncomputable abbrev «s5/remove-hops/$».row : Row := row9

theorem «s5/remove-hops/$».row_at : table.get 9 = some «s5/remove-hops/$».row := by kernel_rfl

/-- The nomm of `s5/remove-hops/$`, as the dump has it. -/
noncomputable def «s5/remove-hops/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 524287) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 13)) (C (C (A 0) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.roll.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1819045746) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 59) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 2097151)))) Pill.nhbb61044f643b)) Pill.comp.h9ec1dc9ce37c)) (C (C (A 0) (A 13)) (C (A 8) (C (C (A 0) (A 12)) (C (A 8) x533))))))) (Nomm.n0 1))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 54).fol) (some (Prod.mk (bellAt store table 54) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 5)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n0 4))))

theorem «s5/remove-hops/$».nomm_eq : nommOf store table «s5/remove-hops/$».row.c = «s5/remove-hops/$».nomm := by kernel_rfl

/-- **The first fact of `s5/remove-hops/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/remove-hops/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/remove-hops/$».row.k x) :
    minkR lib gul t x (store.env «s5/remove-hops/$».row.f) = nommG lib gul t x «s5/remove-hops/$».nomm :=
  «s5/remove-hops/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/remove-hops/$».row_at row9_checked gul t hx

/-- the formula of row 9: s5/remove-hops/$ -/
noncomputable def formula9 : Noun := x535

@[link_gen] theorem bell9_formula : (bellAt store table 9).fol = formula9 := by kernel_rfl

/-- the formula of row 54: s15/roll/$ -/
noncomputable def formula54 : Noun := Pill.roll.battery

@[link_gen] theorem bell54_formula : (bellAt store table 54).fol = formula54 := by kernel_rfl

/-- The row of `s5/remove-useless-branching/$/^0/$`. -/
noncomputable abbrev «s5/remove-useless-branching/$/^0/$».row : Row := row10

theorem «s5/remove-useless-branching/$/^0/$».row_at : table.get 10 = some «s5/remove-useless-branching/$/^0/$».row := by kernel_rfl

/-- The nomm of `s5/remove-useless-branching/$/^0/$`, as the dump has it. -/
noncomputable def «s5/remove-useless-branching/$/^0/$».nomm : Nomm := (Nomm.n7 n77 n78)

theorem «s5/remove-useless-branching/$/^0/$».nomm_eq : nommOf store table «s5/remove-useless-branching/$/^0/$».row.c = «s5/remove-useless-branching/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s5/remove-useless-branching/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/remove-useless-branching/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/remove-useless-branching/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s5/remove-useless-branching/$/^0/$».row.f) = nommG lib gul t x «s5/remove-useless-branching/$/^0/$».nomm :=
  «s5/remove-useless-branching/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/remove-useless-branching/$/^0/$».row_at row10_checked gul t hx

/-- the formula of row 10: s5/remove-useless-branching/$/^0/$ -/
noncomputable def formula10 : Noun := (C (A 8) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 7433315)) (C (A 0) (A 206)))) (C Pill.nh30a1d6daa3dd (C (A 6) (C (C (A 5) (C (C (A 1) (A 7434597)) (C (A 0) (A 206)))) (C x537 (C (A 6) (C (C (A 5) (C (C (A 1) (A 8024674)) (C (A 0) (A 206)))) (C Pill.nh30a1d6daa3dd (C (A 6) x539)))))))))) x541))

@[link_gen] theorem bell10_formula : (bellAt store table 10).fol = formula10 := by kernel_rfl

/-- the formula of row 55: s15/weld/$ -/
noncomputable def formula55 : Noun := Pill.weld.battery

@[link_gen] theorem bell55_formula : (bellAt store table 55).fol = formula55 := by kernel_rfl

/-- The row of `s5/remove-useless-branching/$`. -/
noncomputable abbrev «s5/remove-useless-branching/$».row : Row := row11

theorem «s5/remove-useless-branching/$».row_at : table.get 11 = some «s5/remove-useless-branching/$».row := by kernel_rfl

/-- The nomm of `s5/remove-useless-branching/$`, as the dump has it. -/
noncomputable def «s5/remove-useless-branching/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 524287) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 13)) (C (C (A 0) (A 0)) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.rep.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7366002) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (C (A 0) (C (A 0) (C (A 7171938) (A 0))))) (C (A 1) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 7433315)) (C (A 0) (A 206)))) (C Pill.nh30a1d6daa3dd (C (A 6) (C (C (A 5) (C (C (A 1) (A 7434597)) (C (A 0) (A 206)))) (C x537 (C (A 6) (C (C (A 5) (C (C (A 1) (A 8024674)) (C (A 0) (A 206)))) (C Pill.nh30a1d6daa3dd (C (A 6) x539)))))))))) x541))) (Nomm.n0 1)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 56).fol) (some (Prod.mk (bellAt store table 56) (Prod.mk none Sock.dunno))))))

theorem «s5/remove-useless-branching/$».nomm_eq : nommOf store table «s5/remove-useless-branching/$».row.c = «s5/remove-useless-branching/$».nomm := by kernel_rfl

/-- **The first fact of `s5/remove-useless-branching/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/remove-useless-branching/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/remove-useless-branching/$».row.k x) :
    minkR lib gul t x (store.env «s5/remove-useless-branching/$».row.f) = nommG lib gul t x «s5/remove-useless-branching/$».nomm :=
  «s5/remove-useless-branching/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/remove-useless-branching/$».row_at row11_checked gul t hx

/-- the formula of row 11: s5/remove-useless-branching/$ -/
noncomputable def formula11 : Noun := (C (A 8) (C Pill.nhc923b6b80865 (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C Pill.nhc21f965a4520 (C x542 (C (A 0) (A 1)))))))) (C (A 0) (A 2))))))))

@[link_gen] theorem bell11_formula : (bellAt store table 11).fol = formula11 := by kernel_rfl

/-- the formula of row 56: None -/
noncomputable def formula56 : Noun := Pill.by.rep.battery

@[link_gen] theorem bell56_formula : (bellAt store table 56).fol = formula56 := by kernel_rfl

/-- The row of `s5/optimize-once/$/^0/$`. -/
noncomputable abbrev «s5/optimize-once/$/^0/$».row : Row := row12

theorem «s5/optimize-once/$/^0/$».row_at : table.get 12 = some «s5/optimize-once/$/^0/$».row := by kernel_rfl

/-- The nomm of `s5/optimize-once/$/^0/$`, as the dump has it. -/
noncomputable def «s5/optimize-once/$/^0/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) n103)

theorem «s5/optimize-once/$/^0/$».nomm_eq : nommOf store table «s5/optimize-once/$/^0/$».row.c = «s5/optimize-once/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s5/optimize-once/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/optimize-once/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/optimize-once/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s5/optimize-once/$/^0/$».row.f) = nommG lib gul t x «s5/optimize-once/$/^0/$».nomm :=
  «s5/optimize-once/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/optimize-once/$/^0/$».row_at row12_checked gul t hx

/-- the formula of row 12: s5/optimize-once/$/^0/$ -/
noncomputable def formula12 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x548)))

@[link_gen] theorem bell12_formula : (bellAt store table 12).fol = formula12 := by kernel_rfl

/-- the formula of row 14: s15/sy/$ -/
noncomputable def formula14 : Noun := (C (A 7) (C (C (A 10) (C (C (A 6) (C (A 0) (A 6))) (C (A 0) (A 1)))) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 15)))) Pill.nh2f957d2c0088)) Pill.comp.hc5808a113229))))

@[link_gen] theorem bell14_formula : (bellAt store table 14).fol = formula14 := by kernel_rfl

/-- the formula of row 15: s15/sy -/
noncomputable def formula15 : Noun := (C (A 7) (C (C (A 9) (C (A 175) (C (A 0) (A 1)))) (C (A 9) (C (A 10) (C (A 0) (A 1))))))

@[link_gen] theorem bell15_formula : (bellAt store table 15).fol = formula15 := by kernel_rfl

/-- the formula of row 16: s5/remove-empty-middle/$ -/
noncomputable def formula16 : Noun := (C (A 8) (C (C (A 6) x544) (C (A 8) (C (C (A 1) Pill.nhf6f9711e7401) (C (A 9) (C (A 10) (C (A 0) (A 1))))))))

@[link_gen] theorem bell16_formula : (bellAt store table 16).fol = formula16 := by kernel_rfl

/-- The row of `s5/optimize-once/$`. -/
noncomputable abbrev «s5/optimize-once/$».row : Row := row13

theorem «s5/optimize-once/$».row_at : table.get 13 = some «s5/optimize-once/$».row := by kernel_rfl

/-- The nomm of `s5/optimize-once/$`, as the dump has it. -/
noncomputable def «s5/optimize-once/$».nomm : Nomm := (Nomm.n7 n111 n136)

theorem «s5/optimize-once/$».nomm_eq : nommOf store table «s5/optimize-once/$».row.c = «s5/optimize-once/$».nomm := by kernel_rfl

/-- **The first fact of `s5/optimize-once/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/optimize-once/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/optimize-once/$».row.k x) :
    minkR lib gul t x (store.env «s5/optimize-once/$».row.f) = nommG lib gul t x «s5/optimize-once/$».nomm :=
  «s5/optimize-once/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/optimize-once/$».row_at row13_checked gul t hx

/-- the formula of row 13: s5/optimize-once/$ -/
noncomputable def formula13 : Noun := (C (A 8) x0)

@[link_gen] theorem bell13_formula : (bellAt store table 13).fol = formula13 := by kernel_rfl

/-- the formula of row 18: s5/trim-trace-hints/$ -/
noncomputable def formula18 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 8) (C Pill.comp.hd6e6363b4320 (C (C (A 1) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 7365736)) (C (A 0) (A 12)))) Pill.nh397dab186dbb)) (C (A 1) (A 1))))) x58))) (C (A 0) (A 1))))) x551))))

@[link_gen] theorem bell18_formula : (bellAt store table 18).fol = formula18 := by kernel_rfl

/-- the formula of row 19: s15/skim/$ -/
noncomputable def formula19 : Noun := Pill.skim.battery

@[link_gen] theorem bell19_formula : (bellAt store table 19).fol = formula19 := by kernel_rfl

/-- the formula of row 20: s5/alias/$ -/
noncomputable def formula20 : Noun := (C (A 8) (C (C (A 1) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (A 1))))))))) (C (A 7) Pill.nhbdcf8f5cf723)))

@[link_gen] theorem bell20_formula : (bellAt store table 20).fol = formula20 := by kernel_rfl

/-- the formula of row 21: s5/remove-dead-code/$ -/
noncomputable def formula21 : Noun := (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 125)))) (C (C (A 0) (A 14)) (C (A 8) (C Pill.nh834737d229d3 (C (A 8) (C (C (A 8) x5) (C (A 7) x6))))))))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))))

@[link_gen] theorem bell21_formula : (bellAt store table 21).fol = formula21 := by kernel_rfl

/-- The row of `row32/`. -/
noncomputable abbrev «row32/».row : Row := row32

theorem «row32/».row_at : table.get 32 = some «row32/».row := by kernel_rfl

/-- The nomm of `row32/`, as the dump has it. -/
noncomputable def «row32/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row32/».nomm_eq : nommOf store table «row32/».row.c = «row32/».nomm := by kernel_rfl

/-- **The first fact of `row32/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row32/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row32/».row.k x) :
    minkR lib gul t x (store.env «row32/».row.f) = nommG lib gul t x «row32/».nomm :=
  «row32/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row32/».row_at row32_checked gul t hx

/-- the formula of row 32: None -/
noncomputable def formula32 : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell32_formula : (bellAt store table 32).fol = formula32 := by kernel_rfl

end Gen.OptimizeOnce
end Link
end Formalization
