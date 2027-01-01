import proofs.generated.Link.SwitchChains.Checked
import proofs.Link.Checker.Attr

/-
The first fact of each arm of this table (`ARM.runs_nomm`): `+mink` on the arm's formula in the pill returns what the
Lean evaluator of nomm returns on the arm's nomm.  It follows from the row's check by the theorem of the checker.
Arms: s5/bb-topo/$/^0/$/^0/$ s5/bb-topo/$/^0/$ s5/bb-topo/$ s5/rev-cfg/$/^0/$/^0/$ s5/rev-cfg/$/^0/$ s5/rev-cfg/$ s7/jmp-regs/$+ s7/get-regs/$ s7/pole/$+ s5/switch-chains/$/^0/$ s5/switch-chains/$/^1/$/^0/$ s5/switch-chains/$/^1/$ s5/switch-chains/$/^8/$ s5/switch-chains/$/^6/$/^0/$/^0/$ s5/switch-chains/$/^4/$/^0/$ s5/switch-chains/$/^2/$ s5/switch-chains/$/^4/$ s5/switch-chains/$/^3/$ s5/switch-chains/$/^5/$ s5/switch-chains/$/^6/$/^0/$ s5/switch-chains/$/^6/$ s5/switch-chains/$/^7/$ s5/switch-chains/$/^9/$/^2/$ s5/switch-chains/$/^9/$/^5/$ s5/switch-chains/$/^9/$/^7/$ s5/switch-chains/$/^9/$ s5/switch-chains/$ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.SwitchChains

open Nock

open SkaModel

noncomputable def x494 : Noun := link_no_info% C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 33554431)))) Pill.nhbb61044f643b)) Pill.comp.h0a2180086881)) (C (C (C (A 0) (A 26)) (C (A 0) (A 27))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 30) (C (A 0) (A 27))) (C (A 10) (C (C (A 14) (C (A 0) (A 26))) (C (A 10) (C (C (A 6) (C (A 0) (A 25))) (C (A 0) (A 7)))))))))))
noncomputable def x495 : Noun := link_no_info% C (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 1502) (C (A 0) (A 511)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 7) (C (C (A 8) (C Pill.nh8d6b4b8dac3f Pill.comp.hc5808a113229)) (C (A 0) (A 7))))))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (C (A 1) (C (A 0) (A 0))) (C (C (A 0) (A 14)) (C (A 0) (A 30)))) (C (C (A 1) (C (A 6) x494)) (C (A 0) (A 1)))))))
noncomputable def x496 : Noun := link_no_info% C (C (A 10) (C (C (A 30) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 8388607)))) Pill.nh810c843a4618)) Pill.comp.hc5808a113229))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 6)) (C (A 8) (C (C (A 9) (C (A 3128828) (C (A 0) (A 8388607)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) x495) (C (A 0) (A 2))))))))) (C (C (C (A 0) (A 2)) (C (A 0) (A 6))) (C (A 0) (A 7)))))
noncomputable def x497 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 6714218)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7237476)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7892836)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 11) (C (C (A 1936945012) (C (A 5) (C (C (A 1) (A 7171938)) (C (A 0) (A 2))))) (C (A 1) (A 0)))))))))))
noncomputable def x498 : Noun := link_no_info% C (C (C (A 0) (A 3)) (C (A 1) (A 0))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7368042)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 6712682)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7369578)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 6) x497))))))))))
noncomputable def x499 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 7238242)) (C (A 0) (A 2)))) (C (C (C (A 0) (A 14)) (C (C (A 0) (A 15)) (C (A 1) (A 0)))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 8024674)) (C (A 0) (A 2)))) (C (C (C (A 0) (A 14)) (C (C (A 0) (A 15)) (C (A 1) (A 0)))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7368552)) (C (A 0) (A 2)))) x498))))))
noncomputable def n6 : Nomm := (Nomm.n10 30 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 8388607) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 62) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.put.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7632240) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 34).fol) (some (Prod.mk (bellAt store table 34) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n7 : Nomm := (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 8388607) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 254) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.got.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 35).fol) (some (Prod.mk (bellAt store table 35) (Prod.mk none Sock.dunno)))))) (Nomm.n0 7))) (Nomm.n0 2))
noncomputable def n8 : Nomm := (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 6) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7433315)) (Nomm.n0 2)) (Nomm.cons (Nomm.n0 14) (Nomm.cons (Nomm.n0 15) (Nomm.n1 (A 0)))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7434597)) (Nomm.n0 2)) (Nomm.cons (Nomm.n0 30) (Nomm.cons (Nomm.n0 31) (Nomm.n1 (A 0)))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7238242)) (Nomm.n0 2)) (Nomm.cons (Nomm.n0 14) (Nomm.cons (Nomm.n0 15) (Nomm.n1 (A 0)))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 8024674)) (Nomm.n0 2)) (Nomm.cons (Nomm.n0 14) (Nomm.cons (Nomm.n0 15) (Nomm.n1 (A 0)))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7368552)) (Nomm.n0 2)) (Nomm.cons (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7368042)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6712682)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7369578)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6714218)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7237476)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7892836)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (Nomm.n11d 1936945012 (Nomm.n5 (Nomm.n1 (A 7171938)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (store.env 0)))))))))))))))
noncomputable def n9 : Nomm := (Nomm.n7 n7 n8)
noncomputable def n10 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 511) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 7171938) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 7) (C (C (A 0) (A 6)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7433315)) (C (A 0) (A 2)))) (C (C (C (A 0) (A 14)) (C (C (A 0) (A 15)) (C (A 1) (A 0)))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7434597)) (C (A 0) (A 2)))) (C (C (C (A 0) (A 30)) (C (C (A 0) (A 31)) (C (A 1) (A 0)))) (C (A 6) x499)))))))))) (Nomm.n0 1))))) (Nomm.n0 1)) n9)
noncomputable def n11 : Nomm := (Nomm.n7 (Nomm.n0 3) n10)
noncomputable def n12 : Nomm := (Nomm.cons n11 (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.cons (Nomm.n0 14) (Nomm.n0 30))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) x494)) (Nomm.n0 1)))))
noncomputable def n13 : Nomm := (Nomm.n10 6 n12 (Nomm.n0 2))
noncomputable def n14 : Nomm := (Nomm.n7 n13 (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 36).fol) (some (Prod.mk (bellAt store table 36) (Prod.mk none Sock.dunno)))))
noncomputable def n15 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 8388607) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 13)) (C (C (A 0) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.roll.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1819045746) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) n14)
noncomputable def n16 : Nomm := (Nomm.cons (Nomm.n0 6) n15)
noncomputable def n17 : Nomm := (Nomm.n7 n16 (Nomm.cons (Nomm.cons (Nomm.n0 2) (Nomm.n0 6)) (Nomm.n0 7)))
noncomputable def n18 : Nomm := (Nomm.n7 n6 n17)
noncomputable def n19 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 2097151) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 125) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.has.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7561576) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 56) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 33).fol) (some (Prod.mk (bellAt store table 33) (Prod.mk none Sock.dunno))))))
noncomputable def n20 : Nomm := (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 7171938) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 7) (C (C (A 0) (A 6)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7433315)) (C (A 0) (A 2)))) (C (C (C (A 0) (A 14)) (C (C (A 0) (A 15)) (C (A 1) (A 0)))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7434597)) (C (A 0) (A 2)))) (C (C (C (A 0) (A 30)) (C (C (A 0) (A 31)) (C (A 1) (A 0)))) (C (A 6) x499)))))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 231) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 6) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7433315)) (Nomm.n0 2)) (Nomm.cons (Nomm.n0 14) (Nomm.cons (Nomm.n0 15) (Nomm.n1 (A 0)))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7434597)) (Nomm.n0 2)) (Nomm.cons (Nomm.n0 30) (Nomm.cons (Nomm.n0 31) (Nomm.n1 (A 0)))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7238242)) (Nomm.n0 2)) (Nomm.cons (Nomm.n0 14) (Nomm.cons (Nomm.n0 15) (Nomm.n1 (A 0)))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 8024674)) (Nomm.n0 2)) (Nomm.cons (Nomm.n0 14) (Nomm.cons (Nomm.n0 15) (Nomm.n1 (A 0)))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7368552)) (Nomm.n0 2)) (Nomm.cons (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7368042)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6712682)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7369578)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6714218)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7237476)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7892836)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (Nomm.n11d 1936945012 (Nomm.n5 (Nomm.n1 (A 7171938)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (store.env 0))))))))))))))))))
noncomputable def n21 : Nomm := (Nomm.cons n20 (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 13)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 761) (C (A 0) (A 8388607)))) Pill.nh55e64f917d5f)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 57)) (C (A 0) (A 248)))) (C (A 0) (A 2))))))))) (Nomm.n0 1)))))
noncomputable def n22 : Nomm := (Nomm.n10 6 n21 (Nomm.n0 2))
noncomputable def n23 : Nomm := (Nomm.n7 n22 (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 38).fol) (some (Prod.mk (bellAt store table 38) (Prod.mk none Sock.dunno)))))
noncomputable def n24 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 2097151) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 13)) (C (C (A 0) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.roll.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1819045746) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) n23)
noncomputable def x500 : Noun := link_no_info% C (C (A 0) (A 3)) (C (A 8) (C (C (C (A 1) (C (A 0) (A 0))) (C (A 0) (A 13))) (C (C (A 1) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 761) (C (A 0) (A 8388607)))) Pill.nh55e64f917d5f)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 57)) (C (A 0) (A 248)))) (C (A 0) (A 2))))))))) (C (A 0) (A 1)))))
noncomputable def x501 : Noun := link_no_info% C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 2097151)))) (C (A 9) (C (A 381) (C (A 10) (C (C (A 6) (C (A 0) (A 125))) (C (A 0) (A 2)))))))) Pill.comp.hdefe7ce3038e)) (C (C (A 8) (C (C (A 9) (C (A 3128828) (C (A 0) (A 2097151)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 1502) (C (A 0) (A 127)))) Pill.nh5b374585e9c9)))) (C (A 7) x500))) (C (A 0) (A 2)))))))) (C (A 0) (A 13)))
noncomputable def x502 : Noun := link_no_info% C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 524287)))) (C (A 9) (C (A 767) (C (A 10) (C (C (A 6) (C (A 0) (A 28))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 1) (C (C (A 0) (C (A 0) (C (A 0) (C (A 7171938) (A 0))))) (A 0))) (C (C (A 1) (C (A 6) x501)) (C (A 0) (A 1)))))))) (C (A 0) (A 2))))))
noncomputable def n28 : Nomm := (Nomm.cons (Nomm.n0 26) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 131071) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.weld.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1684825463) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 25030634) (C (A 0) (A 131071)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 97710) (C (A 0) (A 131071)))))))) (C (A 0) (A 2))))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 118) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 6).fol) (some (Prod.mk (bellAt store table 6) (Prod.mk none Sock.dunno))))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 25030634) (C (A 0) (A 131071)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 97710) (C (A 0) (A 131071)))))))) (C (A 0) (A 2))))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 119) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 6).fol) (some (Prod.mk (bellAt store table 6) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 41).fol) (some (Prod.mk (bellAt store table 41) (Prod.mk none Sock.dunno)))))))
noncomputable def n29 : Nomm := (Nomm.cons (Nomm.n0 26) (Nomm.cons (Nomm.n0 54) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 131071) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.weld.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1684825463) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 25030634) (C (A 0) (A 131071)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 97710) (C (A 0) (A 131071)))))))) (C (A 0) (A 2))))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 238) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 6).fol) (some (Prod.mk (bellAt store table 6) (Prod.mk none Sock.dunno))))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 25030634) (C (A 0) (A 131071)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 97710) (C (A 0) (A 131071)))))))) (C (A 0) (A 2))))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 239) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 6).fol) (some (Prod.mk (bellAt store table 6) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 41).fol) (some (Prod.mk (bellAt store table 41) (Prod.mk none Sock.dunno))))))))
noncomputable def n30 : Nomm := (Nomm.cons (Nomm.n0 26) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 131071) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.weld.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1684825463) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 25030634) (C (A 0) (A 131071)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 97710) (C (A 0) (A 131071)))))))) (C (A 0) (A 2))))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 118) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 6).fol) (some (Prod.mk (bellAt store table 6) (Prod.mk none Sock.dunno))))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 25030634) (C (A 0) (A 131071)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 97710) (C (A 0) (A 131071)))))))) (C (A 0) (A 2))))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 119) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 6).fol) (some (Prod.mk (bellAt store table 6) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 41).fol) (some (Prod.mk (bellAt store table 41) (Prod.mk none Sock.dunno)))))))
noncomputable def n31 : Nomm := (Nomm.cons (Nomm.n0 26) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 131071) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.weld.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1684825463) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 25030634) (C (A 0) (A 131071)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 97710) (C (A 0) (A 131071)))))))) (C (A 0) (A 2))))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 118) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 6).fol) (some (Prod.mk (bellAt store table 6) (Prod.mk none Sock.dunno))))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 25030634) (C (A 0) (A 131071)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 97710) (C (A 0) (A 131071)))))))) (C (A 0) (A 2))))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 119) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 6).fol) (some (Prod.mk (bellAt store table 6) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 41).fol) (some (Prod.mk (bellAt store table 41) (Prod.mk none Sock.dunno)))))))
noncomputable def n32 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7368552)) (Nomm.n0 12)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 25030634) (C (A 0) (A 131071)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 97710) (C (A 0) (A 131071)))))))) (C (A 0) (A 2))))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 29) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 6).fol) (some (Prod.mk (bellAt store table 6) (Prod.mk none Sock.dunno)))))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7368042)) (Nomm.n0 12)) (Nomm.n0 27) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6712682)) (Nomm.n0 12)) (Nomm.n0 54) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7369578)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 7) (Nomm.n1 (A 0)))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6714218)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 14) (Nomm.n1 (A 0)))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7237476)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 3) (Nomm.n1 (A 0)))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7892836)) (Nomm.n0 12)) (Nomm.n0 26) (Nomm.n11d 1936945012 (Nomm.n5 (Nomm.n1 (A 7171938)) (Nomm.n0 12)) (Nomm.n1 (A 0)) (store.env 0)))))))))
noncomputable def n33 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 8024674)) (Nomm.n0 12)) n31 n32)
noncomputable def n34 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7238242)) (Nomm.n0 12)) n30 n33)
noncomputable def n35 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7434597)) (Nomm.n0 12)) n29 n34)
noncomputable def n36 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7433315)) (Nomm.n0 12)) n28 n35)
noncomputable def n37 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7107698)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 7) (Nomm.n1 (A 0)))) n36)
noncomputable def n38 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7172963)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 14) (Nomm.cons (Nomm.n0 30) (Nomm.n1 (A 0))))) n37)
noncomputable def n39 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6714211)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 14) (Nomm.cons (Nomm.n0 30) (Nomm.n1 (A 0))))) n38)
noncomputable def n40 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7107427)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 14) (Nomm.cons (Nomm.n0 15) (Nomm.n1 (A 0))))) n39)
noncomputable def n41 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7168355)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 30) (Nomm.n0 14))) n40)
noncomputable def n42 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6709603)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 30) (Nomm.n0 14))) n41)
noncomputable def n43 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7102819)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 15) (Nomm.n0 14))) n42)
noncomputable def n44 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7040878)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 6) (Nomm.cons (Nomm.n0 14) (Nomm.cons (Nomm.n0 15) (Nomm.n1 (A 0)))))) n43)
noncomputable def n45 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7958643)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 6) (Nomm.cons (Nomm.n0 14) (Nomm.cons (Nomm.n0 15) (Nomm.n1 (A 0)))))) n44)
noncomputable def n46 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6648936)) (Nomm.n0 12)) (Nomm.n1 (A 0)) n45)
noncomputable def n47 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7365480)) (Nomm.n0 12)) (Nomm.n1 (A 0)) n46)
noncomputable def n48 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7368040)) (Nomm.n0 12)) (Nomm.n0 54) n47)
noncomputable def n49 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7369832)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 14) (Nomm.n1 (A 0)))) n48)
noncomputable def n50 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6644840)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 14) (Nomm.n1 (A 0)))) n49)
noncomputable def n51 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7365736)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 14) (Nomm.n1 (A 0)))) n50)
noncomputable def n52 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6648680)) (Nomm.n0 12)) (Nomm.n1 (A 0)) n51)
noncomputable def n53 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7369576)) (Nomm.n0 12)) (Nomm.n1 (A 0)) n52)
noncomputable def n54 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7696741)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 6) (Nomm.cons (Nomm.n0 7) (Nomm.n1 (A 0))))) n53)
noncomputable def n55 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6451052)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 3) (Nomm.n1 (A 0)))) n54)
noncomputable def n56 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7103843)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 3) (Nomm.n1 (A 0)))) n55)
noncomputable def n57 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7102836)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 6) (Nomm.cons (Nomm.n0 7) (Nomm.n1 (A 0))))) n56)
noncomputable def n58 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6579560)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 6) (Nomm.cons (Nomm.n0 7) (Nomm.n1 (A 0))))) n57)
noncomputable def n59 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7237475)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 6) (Nomm.cons (Nomm.n0 14) (Nomm.cons (Nomm.n0 15) (Nomm.n1 (A 0)))))) n58)
noncomputable def n60 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6516329)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 6) (Nomm.cons (Nomm.n0 7) (Nomm.n1 (A 0))))) n59)
noncomputable def n61 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7761773)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 6) (Nomm.cons (Nomm.n0 7) (Nomm.n1 (A 0))))) n60)
noncomputable def x503 : Noun := link_no_info% C (C (A 9) (C (A 12515316) (C (A 0) (A 131071)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 687) (C (A 0) (A 7)))) Pill.nh69fcae1317ce)))) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 687) (C (A 0) (A 7)))) Pill.comp.hee3f3036228f)))))) (C (A 0) (A 2))))))
noncomputable def x504 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 7237476)) (C (A 0) (A 12)))) (C (C (A 7) (C (C (A 0) (A 6)) (C (C (A 0) (A 3)) (C (A 1) (A 0))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7892836)) (C (A 0) (A 12)))) (C (C (A 0) (A 26)) (C (A 11) (C (C (A 1936945012) (C (A 5) (C (C (A 1) (A 7171938)) (C (A 0) (A 12))))) (C (A 1) (A 0))))))))
noncomputable def x505 : Noun := link_no_info% C (C (A 0) (A 54)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7369578)) (C (A 0) (A 12)))) (C (C (A 7) (C (C (A 0) (A 6)) (C (C (A 0) (A 7)) (C (A 1) (A 0))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 6714218)) (C (A 0) (A 12)))) (C (C (A 7) (C (C (A 0) (A 6)) (C (C (A 0) (A 14)) (C (A 1) (A 0))))) (C (A 6) x504)))))))
noncomputable def x506 : Noun := link_no_info% C (A 6) (C (C (A 5) (C (C (A 1) (A 7368552)) (C (A 0) (A 12)))) (C (C (A 8) (C (C (A 9) (C (A 687) (C (A 0) (A 7)))) Pill.comp.h71fd9e0501bb)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7368042)) (C (A 0) (A 12)))) (C (C (A 0) (A 27)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 6712682)) (C (A 0) (A 12)))) x505)))))))
noncomputable def x507 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 7434597)) (C (A 0) (A 12)))) (C (C (C (A 0) (A 26)) (C (C (A 0) (A 54)) (C (A 8) x503))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7238242)) (C (A 0) (A 12)))) (C Pill.nheb4dc3d3f6f1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 8024674)) (C (A 0) (A 12)))) (C Pill.nheb4dc3d3f6f1 x506)))))))
noncomputable def x508 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 7172963)) (C (A 0) (A 12)))) (C Pill.nhef2dd7692e98 (C (A 6) (C (C (A 5) (C (C (A 1) (A 7107698)) (C (A 0) (A 12)))) (C (C (A 7) (C (C (A 0) (A 6)) (C (C (A 0) (A 7)) (C (A 1) (A 0))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7433315)) (C (A 0) (A 12)))) (C Pill.nheb4dc3d3f6f1 (C (A 6) x507))))))))
noncomputable def x509 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 7168355)) (C (A 0) (A 12)))) (C (C (A 7) (C (C (A 0) (A 6)) (C (C (A 0) (A 30)) (C (A 0) (A 14))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7107427)) (C (A 0) (A 12)))) (C (C (A 7) Pill.nh4f1561d443fc) (C (A 6) (C (C (A 5) (C (C (A 1) (A 6714211)) (C (A 0) (A 12)))) (C Pill.nhef2dd7692e98 (C (A 6) x508))))))))
noncomputable def x510 : Noun := link_no_info% C Pill.nh0c5efa8504fd (C (A 6) (C (C (A 5) (C (C (A 1) (A 7102819)) (C (A 0) (A 12)))) (C (C (A 7) (C (C (A 0) (A 6)) (C (C (A 0) (A 15)) (C (A 0) (A 14))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 6709603)) (C (A 0) (A 12)))) (C (C (A 7) (C (C (A 0) (A 6)) (C (C (A 0) (A 30)) (C (A 0) (A 14))))) (C (A 6) x509)))))))
noncomputable def x511 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 7365480)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 6648936)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7958643)) (C (A 0) (A 12)))) (C Pill.nh0c5efa8504fd (C (A 6) (C (C (A 5) (C (C (A 1) (A 7040878)) (C (A 0) (A 12)))) x510)))))))))
noncomputable def x512 : Noun := link_no_info% C (C (A 7) (C (C (A 0) (A 6)) (C (C (A 0) (A 14)) (C (A 1) (A 0))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7369832)) (C (A 0) (A 12)))) (C (C (A 7) (C (C (A 0) (A 6)) (C (C (A 0) (A 14)) (C (A 1) (A 0))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7368040)) (C (A 0) (A 12)))) (C (C (A 0) (A 54)) (C (A 6) x511)))))))
noncomputable def x513 : Noun := link_no_info% C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 6648680)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7365736)) (C (A 0) (A 12)))) (C (C (A 7) (C (C (A 0) (A 6)) (C (C (A 0) (A 14)) (C (A 1) (A 0))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 6644840)) (C (A 0) (A 12)))) x512))))))))
noncomputable def x514 : Noun := link_no_info% C (C (A 7) (C (C (A 0) (A 6)) (C (C (A 0) (A 3)) (C (A 1) (A 0))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 6451052)) (C (A 0) (A 12)))) (C (C (A 7) (C (C (A 0) (A 6)) (C (C (A 0) (A 3)) (C (A 1) (A 0))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7696741)) (C (A 0) (A 12)))) (C Pill.nha0a2b259d3d1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 7369576)) (C (A 0) (A 12)))) x513))))))))
noncomputable def x515 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 7237475)) (C (A 0) (A 12)))) (C Pill.nh0c5efa8504fd (C (A 6) (C (C (A 5) (C (C (A 1) (A 6579560)) (C (A 0) (A 12)))) (C Pill.nha0a2b259d3d1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 7102836)) (C (A 0) (A 12)))) (C Pill.nha0a2b259d3d1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 7103843)) (C (A 0) (A 12)))) x514)))))))))
noncomputable def x516 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 7171433)) (C (A 0) (A 12)))) (C (C (A 7) (C (C (A 0) (A 6)) (C (C (A 0) (A 7)) (C (A 1) (A 0))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7761773)) (C (A 0) (A 12)))) (C Pill.nha0a2b259d3d1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 6516329)) (C (A 0) (A 12)))) (C Pill.nha0a2b259d3d1 (C (A 6) x515))))))))
noncomputable def x517 : Noun := link_no_info% C (C (C (A 6) (C (C (A 5) (C (C (A 0) (A 12)) (C (A 1) (A 7237475)))) (C (C (A 1) (A 7237475)) (C (A 0) (A 0))))) Pill.nh83896fc1c63d) (C (A 6) (C (C (A 5) (C (C (A 1) (A 6579560)) (C (A 0) (A 12)))) (C (C (C (A 6) (C (C (A 5) (C (C (A 0) (A 12)) (C (A 1) (A 6579560)))) (C (C (A 1) (A 6579560)) (C (A 0) (A 0))))) Pill.nhb2971c449483) Pill.nh5c53c5890e64)))
noncomputable def x518 : Noun := link_no_info% C (C (C (A 6) (C (C (A 5) (C (C (A 0) (A 12)) (C (A 1) (A 7761773)))) (C (C (A 1) (A 7761773)) (C (A 0) (A 0))))) Pill.nhb2971c449483) (C (A 6) (C (C (A 5) (C (C (A 1) (A 6516329)) (C (A 0) (A 12)))) (C (C (C (A 6) (C (C (A 5) (C (C (A 0) (A 12)) (C (A 1) (A 6516329)))) (C (C (A 1) (A 6516329)) (C (A 0) (A 0))))) Pill.nhb2971c449483) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7237475)) (C (A 0) (A 12)))) x517)))))
noncomputable def x519 : Noun := link_no_info% C (C (A 6) (C (C (A 5) (C (C (A 1) (A 7171433)) (C (A 0) (A 12)))) (C (C (C (A 6) (C (C (A 5) (C (C (A 0) (A 12)) (C (A 1) (A 7171433)))) (C (C (A 1) (A 7171433)) (C (A 0) (A 0))))) (C (C (A 0) (A 26)) Pill.nh0d0d3c160c95)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7761773)) (C (A 0) (A 12)))) x518))))) Pill.comp.hbc3df32630ef
noncomputable def n79 : Nomm := (Nomm.n10 13 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 16777215) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 13)) (C (C (A 0) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.roll.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1819045746) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 114) (Nomm.n7 (Nomm.n0 3) (Nomm.n10 13 (Nomm.n0 13) (Nomm.n0 14)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 44).fol) (some (Prod.mk (bellAt store table 44) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n80 : Nomm := (Nomm.n10 13 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 16777215) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 13)) (C (C (A 0) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.roll.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1819045746) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1023) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 7171938) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) x516)) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 231) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 7).fol) (some (Prod.mk (bellAt store table 7) (Prod.mk none Sock.dunno))))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n10 13 (Nomm.n0 13) (Nomm.n0 14)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 44).fol) (some (Prod.mk (bellAt store table 44) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n81 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 16777215) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 13)) (C (C (A 0) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.roll.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1819045746) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 230) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 1023) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 7107698) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) x519)) (Nomm.n0 1))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 8).fol) (some (Prod.mk (bellAt store table 8) (Prod.mk none Sock.dunno)))))) (Nomm.n0 13)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) x10)) (Nomm.n0 1))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 45).fol) (some (Prod.mk (bellAt store table 45) (Prod.mk none Sock.dunno))))))
noncomputable def n82 : Nomm := (Nomm.n7 n80 n81)
noncomputable def x520 : Noun := link_no_info% C (C (A 6) (C Pill.nh6a14f0a5e2f6 (C (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 0) (A 51)) (C (A 0) (A 238)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 0) (A 51)) (C (A 0) (A 478)))) (C (C (A 1) (A 0)) (C (A 1) (A 1)))))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C Pill.nh84645fb4d2be Pill.comp.h07541e01ff6d)
noncomputable def n84 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 16777215) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 510) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.got.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 35).fol) (some (Prod.mk (bellAt store table 35) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n85 : Nomm := (Nomm.n6 (Nomm.n3 (Nomm.n0 11)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7433315)) (Nomm.n0 22)) (Nomm.n6 (Nomm.n3 (Nomm.n0 23)) (Nomm.n6 (Nomm.n3 (Nomm.n0 47)) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 94)) (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 188)) (Nomm.n1 (A 1))) (Nomm.n6 (Nomm.n3 (Nomm.n0 95)) (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 190)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))
noncomputable def n86 : Nomm := (Nomm.n5 (Nomm.cons (Nomm.n0 62) (Nomm.n1 (A 0))) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 134217727) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ja.battery) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 510) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ju.get.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 48).fol) (some (Prod.mk (bellAt store table 48) (Prod.mk none Sock.dunno)))))))
noncomputable def n87 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 134217727) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 4094) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.got.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 35).fol) (some (Prod.mk (bellAt store table 35) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n88 : Nomm := (Nomm.n6 (Nomm.n3 (Nomm.n0 11)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7434597)) (Nomm.n0 22)) (Nomm.n6 (Nomm.n3 (Nomm.n0 23)) (Nomm.n6 (Nomm.n3 (Nomm.n0 47)) (Nomm.n6 (Nomm.n3 (Nomm.n0 95)) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 190)) (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 380)) (Nomm.n1 (A 1))) (Nomm.n6 (Nomm.n3 (Nomm.n0 191)) (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 382)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))
noncomputable def n89 : Nomm := (Nomm.cons (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 4)) (Nomm.n5 (Nomm.n1 (A 6579560)) (Nomm.n0 8)) (Nomm.n1 (A 1))) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n7 (Nomm.n0 4) (Nomm.cons (Nomm.n0 6) (Nomm.n0 7)))) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 10)) (Nomm.n5 (Nomm.n1 (A 6579560)) (Nomm.n0 20)) (Nomm.n1 (A 1))) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n7 (Nomm.n0 10) (Nomm.cons (Nomm.n0 6) (Nomm.n0 7)))) (Nomm.n1 (A 0)))) (Nomm.n0 1))
noncomputable def n90 : Nomm := (Nomm.cons (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n5 (Nomm.n1 (A 7171433)) (Nomm.n0 24)) (Nomm.n1 (A 1))) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n7 (Nomm.n0 12) (Nomm.cons (Nomm.n0 6) (Nomm.n0 7)))) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 26)) (Nomm.n5 (Nomm.n1 (A 7171433)) (Nomm.n0 52)) (Nomm.n1 (A 1))) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n7 (Nomm.n0 26) (Nomm.cons (Nomm.n0 6) (Nomm.n0 7)))) (Nomm.n1 (A 0)))) (Nomm.n0 1))
noncomputable def n91 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 8589934591) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.lth.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6845548) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 6) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4294967295) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.bex.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7890274) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 31))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 49).fol) (some (Prod.mk (bellAt store table 49) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 47).fol) (some (Prod.mk (bellAt store table 47) (Prod.mk none Sock.dunno))))))
noncomputable def n92 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 2)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4294967295) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 8190) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.gut.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 123) (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 42).fol) (some (Prod.mk (bellAt store table 42) (Prod.mk none Sock.dunno))))))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 2)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4294967295) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 8190) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.gut.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 59) (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 42).fol) (some (Prod.mk (bellAt store table 42) (Prod.mk none Sock.dunno))))))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))
noncomputable def n93 : Nomm := (Nomm.n6 n92 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n0 8174) (Nomm.cons (Nomm.n0 2) (Nomm.cons (Nomm.n0 8061) (Nomm.cons (Nomm.n0 126) (Nomm.cons (Nomm.n0 254) (Nomm.cons (Nomm.n0 59) (Nomm.n0 27)))))))) (Nomm.n1 (A 0)))
noncomputable def n94 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n7 (Nomm.n0 251) (Nomm.cons (Nomm.n0 6) (Nomm.n0 14))) (Nomm.cons (Nomm.n0 59) (Nomm.n0 27))) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n7 (Nomm.n0 251) (Nomm.cons (Nomm.n0 6) (Nomm.n0 14))) (Nomm.cons (Nomm.n0 27) (Nomm.n0 59))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))) n93 (Nomm.n1 (A 0)))
noncomputable def n95 : Nomm := (Nomm.n6 n91 n94 (Nomm.n1 (A 0)))
noncomputable def n96 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 2)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) n95 (Nomm.n1 (A 0)))
noncomputable def n97 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 10) (Nomm.n0 1)) n96)
noncomputable def n98 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n0 26) (Nomm.n0 4078)) n97 (Nomm.n1 (A 0)))
noncomputable def n99 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 2)) (Nomm.n1 (A 0)) n98)
noncomputable def n100 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 6)) (Nomm.n1 (A 0)) n99)
noncomputable def n101 : Nomm := (Nomm.n7 n90 n100)
noncomputable def n102 : Nomm := (Nomm.n7 n89 n101)
noncomputable def n103 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 2)) (Nomm.n6 (Nomm.n3 (Nomm.n0 5)) (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 11)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) n102 (Nomm.n1 (A 0)))
noncomputable def n104 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 10) (Nomm.n0 1)) n103)
noncomputable def n105 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n0 6) (Nomm.n0 383)) n104 (Nomm.n1 (A 0)))
noncomputable def n106 : Nomm := (Nomm.n6 n88 n105 (Nomm.n1 (A 0)))
noncomputable def n107 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 4)) n106 (Nomm.n1 (A 0)))
noncomputable def n108 : Nomm := (Nomm.n7 n87 n107)
noncomputable def n109 : Nomm := (Nomm.n6 n86 n108 (Nomm.n1 (A 0)))
noncomputable def n110 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 447) (Nomm.n0 1)) n109)
noncomputable def n111 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 189) (Nomm.n0 1)) n110)
noncomputable def n112 : Nomm := (Nomm.n6 n85 n111 (Nomm.n1 (A 0)))
noncomputable def x521 : Noun := link_no_info% C (C (A 3) (C (A 0) (A 47))) (C (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 94))) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 188)))) (C (A 1) (A 1))))) (C (C (A 6) (C (C (A 3) (C (A 0) (A 95))) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 190)))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1)))
noncomputable def x522 : Noun := link_no_info% C (C (C (A 1) (A 0)) (C (A 7) (C (C (A 0) (A 4)) (C (C (A 0) (A 6)) (C (A 0) (A 7)))))) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 10))) (C (C (A 5) (C (C (A 1) (A 6579560)) (C (A 0) (A 20)))) (C (A 1) (A 1))))) (C (C (C (A 1) (A 0)) (C (A 7) (C (C (A 0) (A 10)) (C (C (A 0) (A 6)) (C (A 0) (A 7)))))) (C (A 1) (A 0)))))
noncomputable def x523 : Noun := link_no_info% C (C (A 5) (C (C (A 7) (C (C (A 0) (A 251)) (C (C (A 0) (A 6)) (C (A 0) (A 14))))) (C (C (A 0) (A 59)) (C (A 0) (A 27))))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 7) (C (C (A 0) (A 251)) (C (C (A 0) (A 6)) (C (A 0) (A 14))))) (C (C (A 0) (A 27)) (C (A 0) (A 59))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))))
noncomputable def x524 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 2)) (C (A 8) (C Pill.nhb1c236334ee8 (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 123)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))))) (C (A 0) (A 2)))))))))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 2)) (C (A 8) (C Pill.nhb1c236334ee8 Pill.nh23e1669894a4)))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1)))
noncomputable def x525 : Noun := link_no_info% C (C (A 8) (C (C (A 9) (C (A 2399) (C (A 0) (A 8589934591)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 6)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 2676) (C (A 0) (A 4294967295)))) Pill.nh3b4126ae1d53)))))) (C (A 0) (A 2)))))))) (C (C (A 6) (C (C (A 6) x523) (C (C (A 6) (C (C (A 6) x524) (C (C (C (A 1) (A 0)) (C (C (A 0) (A 8174)) (C (C (A 0) (A 2)) (C (C (A 0) (A 8061)) (C (C (A 0) (A 126)) (C (C (A 0) (A 254)) (C (C (A 0) (A 59)) (C (A 0) (A 27))))))))) (C (A 1) (A 0))))) (C (A 1) (A 0))))) (C (A 1) (A 0)))
noncomputable def x526 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 0) (A 26)) (C (A 0) (A 4078)))) (C (C (A 8) (C (C (A 0) (A 10)) (C (A 6) (C Pill.comp.hea6e60cb1a1d (C (C (A 6) x525) (C (A 1) (A 0))))))) (C (A 1) (A 0)))))))))
noncomputable def x527 : Noun := link_no_info% C (C (A 6) (C Pill.nh6a14f0a5e2f6 (C Pill.nh84645fb4d2be (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 26))) (C (C (A 5) (C (C (A 1) (A 7171433)) (C (A 0) (A 52)))) (C (A 1) (A 1))))) (C (C (C (A 1) (A 0)) (C (A 7) (C (C (A 0) (A 26)) (C (C (A 0) (A 6)) (C (A 0) (A 7)))))) (C (A 1) (A 0)))))))) (C (A 6) x526)
noncomputable def x528 : Noun := link_no_info% C (C (A 5) (C (C (A 0) (A 6)) (C (A 0) (A 383)))) (C (C (A 8) (C (C (A 0) (A 10)) (C (A 6) (C Pill.nh52967c3051ff (C (C (A 8) (C (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 4))) (C (C (A 5) (C (C (A 1) (A 6579560)) (C (A 0) (A 8)))) (C (A 1) (A 1))))) x522)) (C (A 8) x527))) (C (A 1) (A 0))))))) (C (A 1) (A 0)))
noncomputable def x529 : Noun := link_no_info% C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 134217727)))) (C (A 9) (C (A 701) (C (A 10) (C (C (A 6) (C (A 0) (A 4094))) (C (A 0) (A 2)))))))) Pill.comp.hc5808a113229)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 4)))) (C (C (A 6) (C Pill.nh6335d9bbe393 (C (C (A 6) x528) (C (A 1) (A 0))))) (C (A 1) (A 0)))))
noncomputable def x530 : Noun := link_no_info% C (C (A 6) (C (C (A 3) (C (A 0) (A 11))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 7433315)) (C (A 0) (A 22)))) (C (C (A 6) (C (C (A 3) (C (A 0) (A 23))) (C (C (A 6) x521) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 8) (C (C (A 0) (A 189)) (C (A 8) (C (C (A 0) (A 447)) (C (A 6) (C (C (A 5) (C (C (C (A 0) (A 62)) (C (A 1) (A 0))) (C (A 8) (C Pill.nhf60166cb8ad1 Pill.comp.hc5808a113229)))) (C (C (A 8) x529) (C (A 1) (A 0))))))))) (C (A 1) (A 0)))
noncomputable def n123 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 67108863) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 2046) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.got.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 35).fol) (some (Prod.mk (bellAt store table 35) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n124 : Nomm := (Nomm.n6 (Nomm.n3 (Nomm.n0 11)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7434597)) (Nomm.n0 22)) (Nomm.n6 (Nomm.n3 (Nomm.n0 23)) (Nomm.n6 (Nomm.n3 (Nomm.n0 47)) (Nomm.n6 (Nomm.n3 (Nomm.n0 95)) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 190)) (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 380)) (Nomm.n1 (A 1))) (Nomm.n6 (Nomm.n3 (Nomm.n0 191)) (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 382)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))
noncomputable def n125 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1073741823) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.lth.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6845548) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 6) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 536870911) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.bex.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7890274) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 31))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 49).fol) (some (Prod.mk (bellAt store table 49) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 47).fol) (some (Prod.mk (bellAt store table 47) (Prod.mk none Sock.dunno))))))
noncomputable def n126 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n0 238) (Nomm.n0 478)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 2)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 536870911) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 1022) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.gut.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 59) (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 42).fol) (some (Prod.mk (bellAt store table 42) (Prod.mk none Sock.dunno))))))) (Nomm.n7 (Nomm.cons (Nomm.n6 (Nomm.n5 (Nomm.n0 27) (Nomm.n0 238)) (Nomm.n0 478) (Nomm.n0 238)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n0 2) (Nomm.cons (Nomm.n0 6) (Nomm.cons (Nomm.n0 3965) (Nomm.cons (Nomm.n0 3967) (Nomm.n0 59))))))) (Nomm.n1 (A 0))))
noncomputable def n127 : Nomm := (Nomm.n6 n125 n126 (Nomm.n1 (A 0)))
noncomputable def n128 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 2)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) n127 (Nomm.n1 (A 0)))
noncomputable def n129 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 10) (Nomm.n0 1)) n128)
noncomputable def n130 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 2)) (Nomm.n1 (A 0)) n129)
noncomputable def n131 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n0 10) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 1) (A 0)) (C (A 6) x520))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 14).fol) (some (Prod.mk (bellAt store table 14) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1)) n130)
noncomputable def n132 : Nomm := (Nomm.n6 n124 n131 (Nomm.n1 (A 0)))
noncomputable def x531 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 2)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 536870911)))) (C (A 9) (C (A 1531) (C (A 10) (C (C (A 6) (C (A 0) (A 1022))) (C (A 0) (A 2)))))))) Pill.nh23e1669894a4)))) (C (C (A 8) (C (C (A 6) (C (C (A 5) (C (C (A 0) (A 27)) (C (A 0) (A 238)))) (C (C (A 0) (A 478)) (C (A 0) (A 238))))) (C (C (A 1) (A 0)) (C (C (A 0) (A 2)) (C (C (A 0) (A 6)) (C (C (A 0) (A 3965)) (C (C (A 0) (A 3967)) (C (A 0) (A 59))))))))) (C (A 1) (A 0)))
noncomputable def x532 : Noun := link_no_info% C (C (A 8) (C (C (A 9) (C (A 2399) (C (A 0) (A 1073741823)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 6)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 2676) (C (A 0) (A 536870911)))) Pill.nh3b4126ae1d53)))))) (C (A 0) (A 2)))))))) (C (C (A 6) (C (C (A 5) (C (C (A 0) (A 238)) (C (A 0) (A 478)))) (C (C (A 1) (A 0)) (C (A 6) x531)))) (C (A 1) (A 0)))
noncomputable def x533 : Noun := link_no_info% C (C (A 8) (C (C (A 0) (A 10)) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 1) (A 0)) (C (A 6) x520))))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 0) (A 10)) (C (A 6) (C Pill.comp.hea6e60cb1a1d (C (C (A 6) x532) (C (A 1) (A 0))))))))))
noncomputable def n136 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 67108863) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 2046) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.got.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 222) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 35).fol) (some (Prod.mk (bellAt store table 35) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n137 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 134217727) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ja.battery) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 510) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ju.get.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 478) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 48).fol) (some (Prod.mk (bellAt store table 48) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n0 2) (Nomm.cons (Nomm.n0 62) (Nomm.cons (Nomm.n0 958) (Nomm.n1 (A 0))))) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n0 2) (Nomm.cons (Nomm.n0 958) (Nomm.cons (Nomm.n0 62) (Nomm.n1 (A 0))))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n0 126) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 990) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 15).fol) (some (Prod.mk (bellAt store table 15) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n0 10) (Nomm.n0 122)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 990) (Nomm.n0 31)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 17).fol) (some (Prod.mk (bellAt store table 17) (Prod.mk none Sock.dunno))))) (Nomm.n1 (A 0))))) (Nomm.n1 (A 0))))
noncomputable def n138 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 4)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 10)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) n137 (Nomm.n1 (A 0)))
noncomputable def n139 : Nomm := (Nomm.n7 n136 n138)
noncomputable def n140 : Nomm := (Nomm.cons (Nomm.n0 5) n139)
noncomputable def n141 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 2)) (Nomm.n1 (A 0)) n140)
noncomputable def x534 : Noun := link_no_info% C (A 8) (C (C (A 8) (C (C (A 0) (A 126)) Pill.nh9034c2b32684)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 0) (A 10)) (C (A 0) (A 122)))) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 990))) (C (A 0) (A 31)))))) (C (A 1) (A 0)))))))))
noncomputable def x535 : Noun := link_no_info% C (C (A 8) (C Pill.nhf60166cb8ad1 Pill.comp.h739c3c2c8e79)) (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 0) (A 2)) (C (C (A 0) (A 62)) (C (C (A 0) (A 958)) (C (A 1) (A 0)))))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 0) (A 2)) (C (C (A 0) (A 958)) (C (C (A 0) (A 62)) (C (A 1) (A 0)))))) (C (C (A 1) (A 0)) (C (A 1) (A 1)))))))) (C x534 (C (A 1) (A 0)))))
noncomputable def x536 : Noun := link_no_info% C (C (A 0) (A 5)) (C (A 8) (C (C (A 8) (C Pill.nh2575761ea409 Pill.nh5cad9dbcb434)) (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 4)))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 10)))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 8) x535) (C (A 1) (A 0)))))))
noncomputable def n145 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 268435455) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 8190) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.got.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 222) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 35).fol) (some (Prod.mk (bellAt store table 35) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n146 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 4)) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 10)) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 20)) (Nomm.n5 (Nomm.n1 (A 7171433)) (Nomm.n0 40)) (Nomm.n1 (A 1))) (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 21)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n6 (Nomm.n5 (Nomm.cons (Nomm.n0 30) (Nomm.n1 (A 0))) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 536870911) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ja.battery) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 2046) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ju.get.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 478) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 48).fol) (some (Prod.mk (bellAt store table 48) (Prod.mk none Sock.dunno))))))) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n0 62) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 478) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 16).fol) (some (Prod.mk (bellAt store table 16) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n0 10) (Nomm.n0 58)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 478) (Nomm.n0 15)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 18).fol) (some (Prod.mk (bellAt store table 18) (Prod.mk none Sock.dunno))))) (Nomm.n1 (A 0))))) (Nomm.n1 (A 0))) (Nomm.n1 (A 0))) (Nomm.n1 (A 0)))
noncomputable def n147 : Nomm := (Nomm.n7 n145 n146)
noncomputable def n148 : Nomm := (Nomm.cons (Nomm.cons (Nomm.n0 14) (Nomm.n0 5)) n147)
noncomputable def n149 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 2)) (Nomm.n1 (A 0)) n148)
noncomputable def x537 : Noun := link_no_info% C (A 8) (C (C (A 8) (C (C (A 0) (A 62)) Pill.comp.h739c3c2c8e79)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 0) (A 10)) (C (A 0) (A 58)))) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 478))) (C (A 0) (A 15)))))) (C (A 1) (A 0)))))))))
noncomputable def x538 : Noun := link_no_info% C (C (A 6) (C (C (A 3) (C (A 0) (A 10))) (C (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 20))) (C (C (A 5) (C (C (A 1) (A 7171433)) (C (A 0) (A 40)))) (C (A 1) (A 1))))) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 21)))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 6) (C (C (A 5) (C (C (C (A 0) (A 30)) (C (A 1) (A 0))) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 761) (C (A 0) (A 536870911)))) (C (A 9) (C (A 10) (C (A 10) (C (C (A 6) (C (A 0) (A 2046))) (C (A 0) (A 2)))))))) Pill.comp.h739c3c2c8e79)))) (C x537 (C (A 1) (A 0))))) (C (A 1) (A 0)))
noncomputable def x539 : Noun := link_no_info% C (C (C (A 0) (A 14)) (C (A 0) (A 5))) (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 268435455)))) (C (A 9) (C (A 701) (C (A 10) (C (C (A 6) (C (A 0) (A 8190))) (C (A 0) (A 2)))))))) Pill.nh5cad9dbcb434)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 4)))) (C (C (A 6) x538) (C (A 1) (A 0)))))))
noncomputable def n153 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1073741823) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 15)) (C (C (A 0) (A 0)) (C (C (A 0) (A 0)) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.sort.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1953656691) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 29) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 0)) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 2399) (C (A 0) (A 8589934591)))) Pill.nh17080235d4b7))) (Nomm.n0 1))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 50).fol) (some (Prod.mk (bellAt store table 50) (Prod.mk none Sock.dunno))))))
noncomputable def n154 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1073741823) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 28) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.has.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7561576) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 248) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 33).fol) (some (Prod.mk (bellAt store table 33) (Prod.mk none Sock.dunno))))))
noncomputable def n155 : Nomm := (Nomm.n7 (Nomm.n10 30 (Nomm.n0 61) (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1073741823) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 28) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.put.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7632240) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 248) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 34).fol) (some (Prod.mk (bellAt store table 34) (Prod.mk none Sock.dunno)))))) (Nomm.cons (Nomm.n0 60) (Nomm.n0 13))) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 19).fol) (some (Prod.mk (bellAt store table 19) (Prod.mk none Sock.dunno)))))
noncomputable def n156 : Nomm := (Nomm.n6 n154 (Nomm.n7 (Nomm.n10 30 (Nomm.n0 61) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 19).fol) (some (Prod.mk (bellAt store table 19) (Prod.mk none Sock.dunno))))) n155)
noncomputable def x540 : Noun := link_no_info% C (C (A 9) (C (A 6257662) (C (A 0) (A 1073741823)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 29)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 1) (C (C (A 0) (A 0)) (C (A 0) (A 0)))) (C (C (A 1) (C (A 8) (C (C (A 9) (C (A 2399) (C (A 0) (A 8589934591)))) Pill.nh17080235d4b7))) (C (A 0) (A 1))))))))) (C (A 0) (A 2))))))
noncomputable def x541 : Noun := link_no_info% C (A 2) (C (A 10) (C (C (A 30) (C (A 0) (A 61))) (C (A 10) (C (C (A 6) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 1073741823)))) (C (A 9) (C (A 84) (C (A 10) (C (C (A 6) (C (A 0) (A 28))) (C (A 0) (A 2)))))))) Pill.nh15ba0d1e01f8)) (C (C (A 0) (A 60)) (C (A 0) (A 13))))) (C (A 0) (A 1))))))
noncomputable def x542 : Noun := link_no_info% C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 30)))) (C (C (A 8) x540) (C (A 6) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 1073741823)))) (C (A 9) (C (A 381) (C (A 10) (C (C (A 6) (C (A 0) (A 28))) (C (A 0) (A 2)))))))) Pill.nh15ba0d1e01f8)) (C Pill.nh047c3d9f4b53 (C (A 9) x541))))))
noncomputable def n160 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 2147483647) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (A 1))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.div.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7760228) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1073741823) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.lent.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1953391980) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 6) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 51).fol) (some (Prod.mk (bellAt store table 51) (Prod.mk none Sock.dunno))))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 2)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 52).fol) (some (Prod.mk (bellAt store table 52) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n161 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 2147483647) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.slag.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1734438003) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 6) (Nomm.n0 14)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 53).fol) (some (Prod.mk (bellAt store table 53) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n162 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.n10 110 (Nomm.n0 8123) (Nomm.n10 12 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 8589934591) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.scag.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1734435699) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 30) (Nomm.n0 62)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 54).fol) (some (Prod.mk (bellAt store table 54) (Prod.mk none Sock.dunno)))))) (Nomm.n0 31))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 21).fol) (some (Prod.mk (bellAt store table 21) (Prod.mk none Sock.dunno))))) (Nomm.n0 1))
noncomputable def n163 : Nomm := (Nomm.n10 23 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 17179869183) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 55) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.put.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7632240) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 28) (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n0 4) (Nomm.n0 10))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 43).fol) (some (Prod.mk (bellAt store table 43) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n164 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n10 55 (Nomm.cons (Nomm.n0 22) (Nomm.n0 23)) (Nomm.n10 12 (Nomm.n0 14) (Nomm.n0 63))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 21).fol) (some (Prod.mk (bellAt store table 21) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 23 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 34359738367) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 55) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.put.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7632240) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 61) (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n0 4) (Nomm.n0 10))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 43).fol) (some (Prod.mk (bellAt store table 43) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.cons (Nomm.n1 (A 6911084)) (Nomm.cons (Nomm.n0 120) (Nomm.cons (Nomm.n0 2042) (Nomm.cons (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 28)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 29)))))) (Nomm.cons (Nomm.n0 22) (Nomm.n0 23))))))
noncomputable def n165 : Nomm := (Nomm.n7 n163 n164)
noncomputable def n166 : Nomm := (Nomm.n7 n162 n165)
noncomputable def n167 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.cons (Nomm.n0 2012) (Nomm.n0 4026)) (Nomm.n0 1)) n166)
noncomputable def n168 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 1006)) (Nomm.n3 (Nomm.n0 2013)) (Nomm.n1 (A 1))) n167 (Nomm.n0 0))
noncomputable def n169 : Nomm := (Nomm.n6 (Nomm.n3 (Nomm.n0 2)) n168 (Nomm.n0 0))
noncomputable def n170 : Nomm := (Nomm.n7 n161 n169)
noncomputable def n171 : Nomm := (Nomm.n7 n160 n170)
noncomputable def n172 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 12) (Nomm.n0 1)) n171)
noncomputable def n173 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 25)) (Nomm.cons (Nomm.cons (Nomm.cons (Nomm.n1 (A 7171433)) (Nomm.cons (Nomm.n0 48) (Nomm.n0 99))) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.cons (Nomm.n1 (A 7434597)) (Nomm.cons (Nomm.n0 26) (Nomm.cons (Nomm.n0 99) (Nomm.cons (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 98)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 54)))))) (Nomm.cons (Nomm.n0 110) (Nomm.n0 111)))) n172)
noncomputable def x543 : Noun := link_no_info% C (C (A 10) (C (C (A 23) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 34359738367)))) Pill.nh2439c440709f)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 61)) Pill.nh50234140a1a6)) (C (A 0) (A 2))))))))) (C (A 0) (A 1)))) (C (C (A 1) (A 0)) (C (C (C (A 1) (A 6911084)) (C (C (A 0) (A 120)) (C (C (A 0) (A 2042)) (C (C (C (A 1) (A 0)) (C (A 0) (A 28))) (C (C (A 1) (A 0)) (C (A 0) (A 29))))))) (C (C (A 0) (A 22)) (C (A 0) (A 23)))))
noncomputable def x544 : Noun := link_no_info% C (C (A 10) (C (C (A 23) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 17179869183)))) Pill.nh2439c440709f)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) Pill.nh50234140a1a6)) (C (A 0) (A 2))))))))) (C (A 0) (A 1)))) (C (A 8) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 55) (C (C (A 0) (A 22)) (C (A 0) (A 23)))) (C (A 10) (C (C (A 12) (C (A 0) (A 14))) (C (A 0) (A 63)))))))) (C (A 7) x543)))
noncomputable def x545 : Noun := link_no_info% C (A 8) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 110) (C (A 0) (A 8123))) (C (A 10) (C (C (A 12) (C (A 8) (C (C (A 9) (C (A 50061270) (C (A 0) (A 8589934591)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 30)) (C (A 0) (A 62)))) (C (A 0) (A 2))))))))) (C (A 0) (A 31)))))))) (C (A 7) x544))
noncomputable def x546 : Noun := link_no_info% C (C (A 8) (C (C (A 9) (C (A 782174) (C (A 0) (A 2147483647)))) Pill.comp.h0cec1da81978)) (C (A 6) (C (C (A 3) (C (A 0) (A 2))) (C (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 1006))) (C (C (A 3) (C (A 0) (A 2013))) (C (A 1) (A 1))))) (C (C (A 8) (C (C (C (A 0) (A 2012)) (C (A 0) (A 4026))) x545)) (C (A 0) (A 0))))) (C (A 0) (A 0)))))
noncomputable def x547 : Noun := link_no_info% C (C (A 8) (C (C (A 9) (C (A 1198) (C (A 0) (A 2147483647)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 195541) (C (A 0) (A 1073741823)))) Pill.comp.hfccb6ab58cc1)))) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 2)))))) (C (A 0) (A 2)))))))) (C (A 8) x546)
noncomputable def x548 : Noun := link_no_info% C (C (C (C (C (A 1) (A 7171433)) (C (C (A 0) (A 48)) (C (A 0) (A 99)))) (C (A 1) (A 0))) (C (C (C (A 1) (A 7434597)) (C (C (A 0) (A 26)) (C (C (A 0) (A 99)) (C (C (C (A 1) (A 0)) (C (A 0) (A 98))) (C (C (A 1) (A 0)) (C (A 0) (A 54))))))) (C (C (A 0) (A 110)) (C (A 0) (A 111))))) (C (A 8) (C (C (A 0) (A 12)) (C (A 8) x547)))
noncomputable def x549 : Noun := link_no_info% C (C (A 8) (C (C (A 9) (C (A 38) (C (A 0) (A 4398046511103)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 195541) (C (A 0) (A 2199023255551)))) Pill.comp.hc5808a113229)))) (C (A 0) (A 30)))) (C (A 0) (A 2)))))))) (C (C (C (A 0) (A 6)) (C (A 0) (A 4094))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 4094) (C (A 4) (C (A 0) (A 4094)))) (C (A 10) (C (C (A 6) (C (C (A 0) (A 4094)) (C (A 0) (A 6)))) (C (A 0) (A 1)))))))))
noncomputable def n181 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4294967295) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 30) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.has.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7561576) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 65532) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 33).fol) (some (Prod.mk (bellAt store table 33) (Prod.mk none Sock.dunno))))))
noncomputable def n182 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 17179869183) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.gte.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6648935) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 8589934591) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.lent.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1953391980) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 6) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 51).fol) (some (Prod.mk (bellAt store table 51) (Prod.mk none Sock.dunno))))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 4)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 46).fol) (some (Prod.mk (bellAt store table 46) (Prod.mk none Sock.dunno))))))
noncomputable def n183 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 68719476735) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.rear.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1918985586) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 62) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 56).fol) (some (Prod.mk (bellAt store table 56) (Prod.mk none Sock.dunno)))))) (Nomm.n0 30)) (Nomm.n0 1))
noncomputable def n184 : Nomm := (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 137438953471) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 15)) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.turn.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1852994932) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 253) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (A 0)))))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 0) (A 222))) (Nomm.n0 1))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 57).fol) (some (Prod.mk (bellAt store table 57) (Prod.mk none Sock.dunno)))))))
noncomputable def n185 : Nomm := (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 137438953471) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 15)) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.turn.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1852994932) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 137438953471) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.snip.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1885957747) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 126) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 58).fol) (some (Prod.mk (bellAt store table 58) (Prod.mk none Sock.dunno))))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (A 0)))))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 0) (A 110))) (Nomm.n0 1))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 59).fol) (some (Prod.mk (bellAt store table 59) (Prod.mk none Sock.dunno)))))))
noncomputable def n186 : Nomm := (Nomm.cons n184 n185)
noncomputable def n187 : Nomm := (Nomm.n10 6 n186 (Nomm.n0 2))
noncomputable def n188 : Nomm := (Nomm.n7 n187 (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 41).fol) (some (Prod.mk (bellAt store table 41) (Prod.mk none Sock.dunno)))))
noncomputable def n189 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 137438953471) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.weld.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1684825463) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) n188)
noncomputable def n190 : Nomm := (Nomm.cons n189 (Nomm.n0 1))
noncomputable def n191 : Nomm := (Nomm.n10 1022 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 274877906943) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 2046) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.gas.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7561575) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 6) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 60).fol) (some (Prod.mk (bellAt store table 60) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n192 : Nomm := (Nomm.n10 2046 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 274877906943) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 13)) (C (C (A 0) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.roll.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1819045746) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 6) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 2046)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 1099511627775)))) Pill.nh06452539a15f)) Pill.comp.h9ec1dc9ce37c))) (Nomm.n0 1))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 61).fol) (some (Prod.mk (bellAt store table 61) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n193 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n0 8190) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 274877906943) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 15)) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.turn.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1852994932) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 254) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (A 0)))))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 7) (C (C (A 0) (A 6)) (C (C (A 0) (A 6)) (C (C (A 0) (A 14)) (C (A 0) (A 127))))))) (Nomm.n0 1))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 62).fol) (some (Prod.mk (bellAt store table 62) (Prod.mk none Sock.dunno))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 20).fol) (some (Prod.mk (bellAt store table 20) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n194 : Nomm := (Nomm.n10 8190 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1099511627775) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 16382) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.put.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7632240) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 126) (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.cons (Nomm.cons (Nomm.n1 (A 6579560)) (Nomm.cons (Nomm.n0 254) (Nomm.n0 126))) (Nomm.n0 4)) (Nomm.n0 10))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 43).fol) (some (Prod.mk (bellAt store table 43) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n195 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1099511627775) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 33554430) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.got.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 16777212) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 35).fol) (some (Prod.mk (bellAt store table 35) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n196 : Nomm := (Nomm.n7 (Nomm.n10 16382 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 2199023255551) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 32766) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.put.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7632240) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 33554428) (Nomm.n7 (Nomm.n0 3) (Nomm.n10 7 (Nomm.cons (Nomm.n1 (A 7433315)) (Nomm.cons (Nomm.n0 510) (Nomm.cons (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 126)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 62))))) (Nomm.n0 2)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 43).fol) (some (Prod.mk (bellAt store table 43) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 16382 (Nomm.n0 16777213) (Nomm.n0 1023)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 25).fol) (some (Prod.mk (bellAt store table 25) (Prod.mk none Sock.dunno))))))
noncomputable def n197 : Nomm := (Nomm.n7 n195 n196)
noncomputable def n198 : Nomm := (Nomm.n7 n194 n197)
noncomputable def n199 : Nomm := (Nomm.n7 (Nomm.n10 8190 (Nomm.n0 23) (Nomm.n0 1)) n198)
noncomputable def n200 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n0 8190) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 6) (Nomm.cons (Nomm.n0 126) (Nomm.cons (Nomm.n0 30) (Nomm.cons (Nomm.n0 14) (Nomm.n0 8190))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 21).fol) (some (Prod.mk (bellAt store table 21) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) n199)
noncomputable def n201 : Nomm := (Nomm.n7 n193 n200)
noncomputable def n202 : Nomm := (Nomm.n7 n192 n201)
noncomputable def n203 : Nomm := (Nomm.n7 n191 n202)
noncomputable def n204 : Nomm := (Nomm.n7 n190 n203)
noncomputable def n205 : Nomm := (Nomm.n7 n183 n204)
noncomputable def n206 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 926) (Nomm.n0 1)) n205)
noncomputable def n207 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 830) (Nomm.n0 1)) n206)
noncomputable def n208 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 8) (Nomm.n0 1)) n207)
noncomputable def n209 : Nomm := (Nomm.n6 (Nomm.n3 (Nomm.n0 2)) n208 (Nomm.n0 0))
noncomputable def n210 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 34359738367) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.lth.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6845548) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 17179869183) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.lent.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1953391980) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 6) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 51).fol) (some (Prod.mk (bellAt store table 51) (Prod.mk none Sock.dunno))))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 4)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 47).fol) (some (Prod.mk (bellAt store table 47) (Prod.mk none Sock.dunno))))))
noncomputable def n211 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 34359738367) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.rear.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1918985586) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 56).fol) (some (Prod.mk (bellAt store table 56) (Prod.mk none Sock.dunno)))))) (Nomm.n0 62)) (Nomm.n0 1))
noncomputable def n212 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 68719476735) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 15)) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.turn.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1852994932) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 61) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 0) (A 12))) (Nomm.n0 1))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 63).fol) (some (Prod.mk (bellAt store table 63) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n213 : Nomm := (Nomm.n10 510 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 137438953471) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 1022) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.gas.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7561575) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 6) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 60).fol) (some (Prod.mk (bellAt store table 60) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n214 : Nomm := (Nomm.n10 1022 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 137438953471) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 13)) (C (C (A 0) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.roll.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1819045746) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 6) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1022)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 549755813887)))) Pill.nh06452539a15f)) Pill.comp.h9ec1dc9ce37c))) (Nomm.n0 1))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 64).fol) (some (Prod.mk (bellAt store table 64) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n215 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n0 4094) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 137438953471) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 15)) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.turn.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1852994932) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 62) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (A 0))))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 7) (C (C (A 0) (A 13)) (C (C (A 0) (A 6)) (C (C (A 0) (A 14)) (C (A 0) (A 31))))))) (Nomm.n0 1))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 65).fol) (some (Prod.mk (bellAt store table 65) (Prod.mk none Sock.dunno))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 20).fol) (some (Prod.mk (bellAt store table 20) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n216 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 549755813887) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.sub.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6452595) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 549755813887) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (A 1))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.mul.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7107949) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 2))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 274877906943) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.lent.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1953391980) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 6) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 51).fol) (some (Prod.mk (bellAt store table 51) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 66).fol) (some (Prod.mk (bellAt store table 66) (Prod.mk none Sock.dunno))))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 2)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 67).fol) (some (Prod.mk (bellAt store table 67) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n217 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 549755813887) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.scag.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1734435699) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 6) (Nomm.n0 30)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 54).fol) (some (Prod.mk (bellAt store table 54) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) x549)) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 24).fol) (some (Prod.mk (bellAt store table 24) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 1))
noncomputable def n218 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 2199023255551) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 67108862) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.got.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 33554428) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 35).fol) (some (Prod.mk (bellAt store table 35) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n219 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4398046511103) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 15)) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.skip.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1885956979) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 26) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 7107698) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C (A 5) (C (C (A 1) (A 7171433)) (C (A 0) (A 12)))) (C (A 1) (A 1))))) (C (C (A 6) (C (C (A 5) (C (C (A 0) (A 27)) (C (A 0) (A 262047)))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1)))))) (Nomm.n0 1))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 68).fol) (some (Prod.mk (bellAt store table 68) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n220 : Nomm := (Nomm.n7 (Nomm.n10 65534 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 8796093022207) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 131070) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.put.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7632240) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 134217724) (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n0 12) (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 8796093022207) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.weld.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1684825463) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 6) (Nomm.n0 60)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 41).fol) (some (Prod.mk (bellAt store table 41) (Prod.mk none Sock.dunno)))))) (Nomm.n0 58))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 43).fol) (some (Prod.mk (bellAt store table 43) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 16382 (Nomm.n0 67108861) (Nomm.n0 4095)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 25).fol) (some (Prod.mk (bellAt store table 25) (Prod.mk none Sock.dunno))))))
noncomputable def n221 : Nomm := (Nomm.n7 n219 n220)
noncomputable def n222 : Nomm := (Nomm.n7 n218 n221)
noncomputable def n223 : Nomm := (Nomm.n7 (Nomm.n10 16382 (Nomm.n0 23) (Nomm.n0 1)) n222)
noncomputable def n224 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n0 16382) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 30) (Nomm.cons (Nomm.n0 254) (Nomm.cons (Nomm.n0 126) (Nomm.cons (Nomm.n0 6) (Nomm.n0 16382))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 21).fol) (some (Prod.mk (bellAt store table 21) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) n223)
noncomputable def n225 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n224)
noncomputable def n226 : Nomm := (Nomm.n7 (Nomm.n10 2046 (Nomm.n0 5) (Nomm.n0 1)) n225)
noncomputable def n227 : Nomm := (Nomm.n7 n217 n226)
noncomputable def n228 : Nomm := (Nomm.n7 (Nomm.n0 1) n227)
noncomputable def n229 : Nomm := (Nomm.n7 n216 n228)
noncomputable def n230 : Nomm := (Nomm.n7 n215 n229)
noncomputable def n231 : Nomm := (Nomm.n7 n214 n230)
noncomputable def n232 : Nomm := (Nomm.n7 n213 n231)
noncomputable def n233 : Nomm := (Nomm.n7 n212 n232)
noncomputable def n234 : Nomm := (Nomm.n7 n211 n233)
noncomputable def n235 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 18) (Nomm.n0 1)) n234)
noncomputable def n236 : Nomm := (Nomm.n6 (Nomm.n3 (Nomm.n0 2)) n235 (Nomm.n0 0))
noncomputable def n237 : Nomm := (Nomm.n6 n210 (Nomm.n7 (Nomm.n10 16382 (Nomm.n0 131069) (Nomm.n0 7)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 25).fol) (some (Prod.mk (bellAt store table 25) (Prod.mk none Sock.dunno))))) n236)
noncomputable def n238 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n0 510) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 131068) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 18).fol) (some (Prod.mk (bellAt store table 18) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) n237)
noncomputable def n239 : Nomm := (Nomm.n6 n182 n209 n238)
noncomputable def n240 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n0 1022) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 65532) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 17).fol) (some (Prod.mk (bellAt store table 17) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) n239)
noncomputable def n241 : Nomm := (Nomm.n6 n181 (Nomm.n7 (Nomm.n10 16382 (Nomm.n0 32765) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 25).fol) (some (Prod.mk (bellAt store table 25) (Prod.mk none Sock.dunno))))) n240)
noncomputable def x550 : Noun := link_no_info% C (C (A 3) (C (A 0) (A 2))) (C (C (A 8) (C (C (A 0) (A 8)) (C (A 8) (C (C (A 0) (A 830)) (C (A 8) (C (C (A 0) (A 926)) (C (A 8) (C (C (A 7) (C (C (A 8) (C (C (A 9) (C (A 782204) (C (A 0) (A 68719476735)))) Pill.comp.hde8f0ee2c325)) (C (A 0) (A 30)))) (C (A 8) Pill.nh9bbb757687d5))))))))) (C (A 0) (A 0)))
noncomputable def x551 : Noun := link_no_info% C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 6)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (C (A 1) (A 0)) (C (A 0) (A 1022))) (C (C (A 1) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 549755813887)))) Pill.nh06452539a15f)) Pill.comp.h9ec1dc9ce37c))) (C (A 0) (A 1))))))))) (C (A 0) (A 2))))
noncomputable def x552 : Noun := link_no_info% C (C (A 10) (C (C (A 510) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 137438953471)))) (C (A 9) (C (A 187) (C (A 10) (C (C (A 6) (C (A 0) (A 1022))) (C (A 0) (A 2)))))))) Pill.comp.hfccb6ab58cc1))) (C (A 0) (A 1)))) (C (A 7) (C (C (A 10) (C (C (A 1022) (C (A 8) (C (C (A 9) (C (A 3128828) (C (A 0) (A 137438953471)))) (C (A 9) x551)))) (C (A 0) (A 1)))) (C (A 8) Pill.nh8154eff66123)))
noncomputable def x553 : Noun := link_no_info% C (C (A 7) (C (C (A 8) (C (C (A 9) (C (A 782204) (C (A 0) (A 34359738367)))) Pill.comp.hc5808a113229)) (C (A 0) (A 62)))) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 782206) (C (A 0) (A 68719476735)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 61)) Pill.nhf9c0a3505009)) (C (A 0) (A 2)))))))) (C (A 7) x552)))
noncomputable def x554 : Noun := link_no_info% C (C (A 8) (C (C (A 9) (C (A 2399) (C (A 0) (A 34359738367)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 195541) (C (A 0) (A 17179869183)))) Pill.comp.hfccb6ab58cc1)))) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 4)))))) (C (A 0) (A 2)))))))) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 16382) (C (A 0) (A 131069))) (C (A 0) (A 7)))))) (C (A 6) (C (C (A 3) (C (A 0) (A 2))) (C (C (A 8) (C (C (A 0) (A 18)) (C (A 8) x553))) (C (A 0) (A 0))))))
noncomputable def x555 : Noun := link_no_info% C (C (A 8) (C (C (A 9) (C (A 38) (C (A 0) (A 17179869183)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 195541) (C (A 0) (A 8589934591)))) Pill.comp.hfccb6ab58cc1)))) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 4)))))) (C (A 0) (A 2)))))))) (C (C (A 6) x550) (C (A 8) (C (C (A 8) (C (C (A 0) (A 510)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 131068))) (C (A 0) (A 2)))))))) (C (A 6) x554))))
noncomputable def x556 : Noun := link_no_info% C (A 6) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 4294967295)))) Pill.comp.h2af26b89c90a)) Pill.nha9ef590fbfeb)) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 16382) (C (A 0) (A 32765))) (C (A 0) (A 1)))))) (C (A 8) (C (C (A 8) (C (C (A 0) (A 1022)) Pill.nha9ef590fbfeb)) (C (A 6) x555)))))
noncomputable def n249 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (A 0)) (C (A 7) (C (C (A 8) (C (C (A 1) (C (A 7) (C (C (A 0) (A 1)) (C (A 7) x496)))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) (C (A 0) (A 2))))))))))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31367346407694946) (C (C (A 0) (A 65535)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n250 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) x502)) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 29104498751726962) (C (C (A 0) (A 65535)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 30) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1048575) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 30).fol) (some (Prod.mk (bellAt store table 30) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 6) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 29).fol) (some (Prod.mk (bellAt store table 29) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 5).fol) (some (Prod.mk (bellAt store table 5) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n251 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) x9)) (Nomm.n0 1))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 126) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 13)) (C (C (A 0) (A 0)) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.rep.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7366002) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (C (A 0) (C (A 0) (C (A 7171938) (A 0))))) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 7) (C (C (A 10) (C (C (A 13) (C (A 8) (C (C (A 9) (C (A 3128828) (C (A 0) (A 16777215)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 114)) Pill.nh335f16895584)) (C (A 0) (A 2))))))))) (C (A 0) (A 1)))) (C (A 7) x12)))) (Nomm.n0 1)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 27).fol) (some (Prod.mk (bellAt store table 27) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1))
noncomputable def n252 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1073741823) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 13)) (C (C (A 0) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.roll.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1819045746) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1073741823) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1073741823) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 32766) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 32).fol) (some (Prod.mk (bellAt store table 32) (Prod.mk none Sock.dunno))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 28).fol) (some (Prod.mk (bellAt store table 28) (Prod.mk none Sock.dunno))))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 38) (C (A 0) (A 8589934591)))) Pill.nh1435e945cb2f)) (C (C (A 4) (C (A 0) (A 12))) (C (A 0) (A 13)))))) (Nomm.n0 1))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 31).fol) (some (Prod.mk (bellAt store table 31) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n253 : Nomm := (Nomm.n7 n252 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 16382)))) (C (C (A 0) (A 30)) x556)))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 25).fol) (some (Prod.mk (bellAt store table 25) (Prod.mk none Sock.dunno)))))))
noncomputable def n254 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) n253)
noncomputable def n255 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4094) (Nomm.n0 1)) n254)
noncomputable def n256 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 3) (C (A 0) (A 12))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 25)))) x548)) (C (A 0) (A 0)))))) (Nomm.n0 1))) (Nomm.n0 1)) n255)
noncomputable def n257 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 1) (C (A 0) (A 0))) (C (A 8) (C (C (A 1) x542) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))) (Nomm.n0 1))) (Nomm.n0 1)) n256)
noncomputable def n258 : Nomm := (Nomm.n7 (Nomm.n0 1) n257)
noncomputable def n259 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C Pill.nh194d7371d45e (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) x539)))))) (Nomm.n0 1))) (Nomm.n0 1)) n258)
noncomputable def n260 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 8) (C Pill.nh2575761ea409 Pill.comp.hc5808a113229)) (C (A 6) (C Pill.nh6335d9bbe393 (C (C (A 8) x533) (C (A 1) (A 0)))))))) (Nomm.n0 1))) (Nomm.n0 1)) n259)
noncomputable def n261 : Nomm := (Nomm.n7 (Nomm.n0 1) n260)
noncomputable def n262 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C Pill.nh194d7371d45e (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) x536)))))) (Nomm.n0 1))) (Nomm.n0 1)) n261)
noncomputable def n263 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 16777215)))) Pill.nh9ed34f33cdf3)) Pill.comp.hc5808a113229)) (C (A 6) x530)))) (Nomm.n0 1))) (Nomm.n0 1)) n262)
noncomputable def n264 : Nomm := (Nomm.n7 (Nomm.n0 1) n263)
noncomputable def n265 : Nomm := (Nomm.n7 n251 n264)
noncomputable def n266 : Nomm := (Nomm.n7 n250 n265)

attribute [link_gen] n6 n7 n8 n9 n10 n11 n12 n13 n14 n15 n16 n17 n18 n19 n20 n21 n22 n23 n24 n28
attribute [link_gen] n29 n30 n31 n32 n33 n34 n35 n36 n37 n38 n39 n40 n41 n42 n43 n44 n45 n46 n47 n48
attribute [link_gen] n49 n50 n51 n52 n53 n54 n55 n56 n57 n58 n59 n60 n61 n79 n80 n81 n82 n84 n85 n86
attribute [link_gen] n87 n88 n89 n90 n91 n92 n93 n94 n95 n96 n97 n98 n99 n100 n101 n102 n103 n104 n105 n106
attribute [link_gen] n107 n108 n109 n110 n111 n112 n123 n124 n125 n126 n127 n128 n129 n130 n131 n132 n136 n137 n138 n139
attribute [link_gen] n140 n141 n145 n146 n147 n148 n149 n153 n154 n155 n156 n160 n161 n162 n163 n164 n165 n166 n167 n168
attribute [link_gen] n169 n170 n171 n172 n173 n181 n182 n183 n184 n185 n186 n187 n188 n189 n190 n191 n192 n193 n194 n195
attribute [link_gen] n196 n197 n198 n199 n200 n201 n202 n203 n204 n205 n206 n207 n208 n209 n210 n211 n212 n213 n214 n215
attribute [link_gen] n216 n217 n218 n219 n220 n221 n222 n223 n224 n225 n226 n227 n228 n229 n230 n231 n232 n233 n234 n235
attribute [link_gen] n236 n237 n238 n239 n240 n241 n249 n250 n251 n252 n253 n254 n255 n256 n257 n258 n259 n260 n261 n262
attribute [link_gen] n263 n264 n265 n266

/-- The row of `s5/bb-topo/$/^0/$/^0/$`. -/
noncomputable abbrev «s5/bb-topo/$/^0/$/^0/$».row : Row := row0

theorem «s5/bb-topo/$/^0/$/^0/$».row_at : table.get 0 = some «s5/bb-topo/$/^0/$/^0/$».row := by kernel_rfl

/-- The nomm of `s5/bb-topo/$/^0/$/^0/$`, as the dump has it. -/
noncomputable def «s5/bb-topo/$/^0/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 33554431) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 59) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.has.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7561576) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 57) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 33).fol) (some (Prod.mk (bellAt store table 33) (Prod.mk none Sock.dunno)))))) (Nomm.cons (Nomm.n0 26) (Nomm.n0 27)) (Nomm.n7 (Nomm.n10 30 (Nomm.n0 27) (Nomm.n10 14 (Nomm.n0 26) (Nomm.n10 6 (Nomm.n0 25) (Nomm.n0 7)))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 1).fol) (some (Prod.mk (bellAt store table 1) (Prod.mk none Sock.dunno))))))

theorem «s5/bb-topo/$/^0/$/^0/$».nomm_eq : nommOf store table «s5/bb-topo/$/^0/$/^0/$».row.c = «s5/bb-topo/$/^0/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s5/bb-topo/$/^0/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/bb-topo/$/^0/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/bb-topo/$/^0/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s5/bb-topo/$/^0/$/^0/$».row.f) = nommG lib gul t x «s5/bb-topo/$/^0/$/^0/$».nomm :=
  «s5/bb-topo/$/^0/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/bb-topo/$/^0/$/^0/$».row_at row0_checked gul t hx

/-- the formula of row 0: s5/bb-topo/$/^0/$/^0/$ -/
noncomputable def formula0 : Noun := (C (A 6) x494)

@[link_gen] theorem bell0_formula : (bellAt store table 0).fol = formula0 := by kernel_rfl

/-- the formula of row 1: s5/bb-topo/$/^0/$ -/
noncomputable def formula1 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 7) x496)))

@[link_gen] theorem bell1_formula : (bellAt store table 1).fol = formula1 := by kernel_rfl

/-- the formula of row 33: None -/
noncomputable def formula33 : Noun := Pill.in.has.battery

@[link_gen] theorem bell33_formula : (bellAt store table 33).fol = formula33 := by kernel_rfl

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

/-- the formula of row 34: None -/
noncomputable def formula34 : Noun := Pill.in.put.battery

@[link_gen] theorem bell34_formula : (bellAt store table 34).fol = formula34 := by kernel_rfl

/-- the formula of row 35: None -/
noncomputable def formula35 : Noun := Pill.by.got.battery

@[link_gen] theorem bell35_formula : (bellAt store table 35).fol = formula35 := by kernel_rfl

/-- the formula of row 36: s15/roll/$ -/
noncomputable def formula36 : Noun := Pill.roll.battery

@[link_gen] theorem bell36_formula : (bellAt store table 36).fol = formula36 := by kernel_rfl

/-- The row of `s5/bb-topo/$`. -/
noncomputable abbrev «s5/bb-topo/$».row : Row := row2

theorem «s5/bb-topo/$».row_at : table.get 2 = some «s5/bb-topo/$».row := by kernel_rfl

/-- The nomm of `s5/bb-topo/$`, as the dump has it. -/
noncomputable def «s5/bb-topo/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 7) (C (C (A 0) (A 1)) (C (A 7) x496)))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 1).fol) (some (Prod.mk (bellAt store table 1) (Prod.mk none Sock.dunno)))))) (Nomm.n0 2)))))

theorem «s5/bb-topo/$».nomm_eq : nommOf store table «s5/bb-topo/$».row.c = «s5/bb-topo/$».nomm := by kernel_rfl

/-- **The first fact of `s5/bb-topo/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/bb-topo/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/bb-topo/$».row.k x) :
    minkR lib gul t x (store.env «s5/bb-topo/$».row.f) = nommG lib gul t x «s5/bb-topo/$».nomm :=
  «s5/bb-topo/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/bb-topo/$».row_at row2_checked gul t hx

/-- the formula of row 2: s5/bb-topo/$ -/
noncomputable def formula2 : Noun := (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (A 0)) (C (A 7) (C (C (A 8) (C (C (A 1) (C (A 7) (C (C (A 0) (A 1)) (C (A 7) x496)))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) (C (A 0) (A 2))))))))))

@[link_gen] theorem bell2_formula : (bellAt store table 2).fol = formula2 := by kernel_rfl

/-- The row of `s5/rev-cfg/$/^0/$/^0/$`. -/
noncomputable abbrev «s5/rev-cfg/$/^0/$/^0/$».row : Row := row3

theorem «s5/rev-cfg/$/^0/$/^0/$».row_at : table.get 3 = some «s5/rev-cfg/$/^0/$/^0/$».row := by kernel_rfl

/-- The nomm of `s5/rev-cfg/$/^0/$/^0/$`, as the dump has it. -/
noncomputable def «s5/rev-cfg/$/^0/$/^0/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 8388607) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ja.battery) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 29) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ja.add.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 57) (Nomm.n0 248)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 37).fol) (some (Prod.mk (bellAt store table 37) (Prod.mk none Sock.dunno))))))

theorem «s5/rev-cfg/$/^0/$/^0/$».nomm_eq : nommOf store table «s5/rev-cfg/$/^0/$/^0/$».row.c = «s5/rev-cfg/$/^0/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s5/rev-cfg/$/^0/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/rev-cfg/$/^0/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/rev-cfg/$/^0/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s5/rev-cfg/$/^0/$/^0/$».row.f) = nommG lib gul t x «s5/rev-cfg/$/^0/$/^0/$».nomm :=
  «s5/rev-cfg/$/^0/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/rev-cfg/$/^0/$/^0/$».row_at row3_checked gul t hx

/-- the formula of row 3: s5/rev-cfg/$/^0/$/^0/$ -/
noncomputable def formula3 : Noun := (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 761) (C (A 0) (A 8388607)))) Pill.nh55e64f917d5f)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 57)) (C (A 0) (A 248)))) (C (A 0) (A 2))))))))

@[link_gen] theorem bell3_formula : (bellAt store table 3).fol = formula3 := by kernel_rfl

/-- the formula of row 37: None -/
noncomputable def formula37 : Noun := Pill.ja.add.battery

@[link_gen] theorem bell37_formula : (bellAt store table 37).fol = formula37 := by kernel_rfl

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
noncomputable def formula4 : Noun := (C (A 6) x501)

@[link_gen] theorem bell4_formula : (bellAt store table 4).fol = formula4 := by kernel_rfl

/-- the formula of row 38: s15/roll/$ -/
noncomputable def formula38 : Noun := Pill.roll.battery

@[link_gen] theorem bell38_formula : (bellAt store table 38).fol = formula38 := by kernel_rfl

/-- The row of `s5/rev-cfg/$`. -/
noncomputable abbrev «s5/rev-cfg/$».row : Row := row5

theorem «s5/rev-cfg/$».row_at : table.get 5 = some «s5/rev-cfg/$».row := by kernel_rfl

/-- The nomm of `s5/rev-cfg/$`, as the dump has it. -/
noncomputable def «s5/rev-cfg/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 524287) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 28) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 13)) (C (C (A 0) (A 0)) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.rep.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7366002) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (C (A 0) (C (A 0) (C (A 7171938) (A 0))))) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) x501)) (Nomm.n0 1)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 39).fol) (some (Prod.mk (bellAt store table 39) (Prod.mk none Sock.dunno))))))

theorem «s5/rev-cfg/$».nomm_eq : nommOf store table «s5/rev-cfg/$».row.c = «s5/rev-cfg/$».nomm := by kernel_rfl

/-- **The first fact of `s5/rev-cfg/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/rev-cfg/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/rev-cfg/$».row.k x) :
    minkR lib gul t x (store.env «s5/rev-cfg/$».row.f) = nommG lib gul t x «s5/rev-cfg/$».nomm :=
  «s5/rev-cfg/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/rev-cfg/$».row_at row5_checked gul t hx

/-- the formula of row 5: s5/rev-cfg/$ -/
noncomputable def formula5 : Noun := (C (A 8) x502)

@[link_gen] theorem bell5_formula : (bellAt store table 5).fol = formula5 := by kernel_rfl

/-- the formula of row 39: None -/
noncomputable def formula39 : Noun := Pill.by.rep.battery

@[link_gen] theorem bell39_formula : (bellAt store table 39).fol = formula39 := by kernel_rfl

/-- The row of `s7/jmp-regs/$`. -/
noncomputable abbrev «s7/jmp-regs/$».row : Row := row6

theorem «s7/jmp-regs/$».row_at : table.get 6 = some «s7/jmp-regs/$».row := by kernel_rfl

/-- The nomm of `s7/jmp-regs/$`, as the dump has it. -/
noncomputable def «s7/jmp-regs/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 131071) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 15)) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.murn.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1852994925) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 28) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n0 131071) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 0) (A 6))) (Nomm.n0 1))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 40).fol) (some (Prod.mk (bellAt store table 40) (Prod.mk none Sock.dunno))))))

theorem «s7/jmp-regs/$».nomm_eq : nommOf store table «s7/jmp-regs/$».row.c = «s7/jmp-regs/$».nomm := by kernel_rfl

/-- **The first fact of `s7/jmp-regs/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s7/jmp-regs/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s7/jmp-regs/$».row.k x) :
    minkR lib gul t x (store.env «s7/jmp-regs/$».row.f) = nommG lib gul t x «s7/jmp-regs/$».nomm :=
  «s7/jmp-regs/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s7/jmp-regs/$».row_at row6_checked gul t hx

/-- the formula of row 6: s7/jmp-regs/$ -/
noncomputable def formula6 : Noun := (C (A 8) (C (C (A 9) (C (A 25030634) (C (A 0) (A 131071)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 97710) (C (A 0) (A 131071)))))))) (C (A 0) (A 2))))))))

@[link_gen] theorem bell6_formula : (bellAt store table 6).fol = formula6 := by kernel_rfl

/-- the formula of row 40: s15/murn/$ -/
noncomputable def formula40 : Noun := Pill.murn.battery

@[link_gen] theorem bell40_formula : (bellAt store table 40).fol = formula40 := by kernel_rfl

/-- The row of `s7/get-regs/$`. -/
noncomputable abbrev «s7/get-regs/$».row : Row := row7

theorem «s7/get-regs/$».row_at : table.get 7 = some «s7/get-regs/$».row := by kernel_rfl

/-- The nomm of `s7/get-regs/$`, as the dump has it. -/
noncomputable def «s7/get-regs/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7171433)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 7) (Nomm.n1 (A 0)))) n61)

theorem «s7/get-regs/$».nomm_eq : nommOf store table «s7/get-regs/$».row.c = «s7/get-regs/$».nomm := by kernel_rfl

/-- **The first fact of `s7/get-regs/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s7/get-regs/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s7/get-regs/$».row.k x) :
    minkR lib gul t x (store.env «s7/get-regs/$».row.f) = nommG lib gul t x «s7/get-regs/$».nomm :=
  «s7/get-regs/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s7/get-regs/$».row_at row7_checked gul t hx

/-- the formula of row 7: s7/get-regs/$ -/
noncomputable def formula7 : Noun := (C (A 6) x516)

@[link_gen] theorem bell7_formula : (bellAt store table 7).fol = formula7 := by kernel_rfl

/-- the formula of row 41: s15/weld/$ -/
noncomputable def formula41 : Noun := Pill.weld.battery

@[link_gen] theorem bell41_formula : (bellAt store table 41).fol = formula41 := by kernel_rfl

/-- The row of `s7/pole/$`. -/
noncomputable abbrev «s7/pole/$».row : Row := row8

theorem «s7/pole/$».row_at : table.get 8 = some «s7/pole/$».row := by kernel_rfl

/-- The nomm of `s7/pole/$`, as the dump has it. -/
noncomputable def «s7/pole/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.cons (Nomm.n1 (A 7107698)) (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 32767) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.nhb302757eb34e) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 25717))) (Nomm.n1 (A 0))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n1 (A 0))))) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 32767) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.nhb302757eb34e) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 1702000245))) (Nomm.n1 (A 0))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n1 (A 0))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (C (A 7107698) (C (A 0) (A 0))))))

theorem «s7/pole/$».nomm_eq : nommOf store table «s7/pole/$».row.c = «s7/pole/$».nomm := by kernel_rfl

/-- **The first fact of `s7/pole/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s7/pole/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s7/pole/$».row.k x) :
    minkR lib gul t x (store.env «s7/pole/$».row.f) = nommG lib gul t x «s7/pole/$».nomm :=
  «s7/pole/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s7/pole/$».row_at row8_checked gul t hx

/-- the formula of row 8: s7/pole/$ -/
noncomputable def formula8 : Noun := (C (A 8) x519)

@[link_gen] theorem bell8_formula : (bellAt store table 8).fol = formula8 := by kernel_rfl

/-- The row of `s5/switch-chains/$/^0/$`. -/
noncomputable abbrev «s5/switch-chains/$/^0/$».row : Row := row9

theorem «s5/switch-chains/$/^0/$».row_at : table.get 9 = some «s5/switch-chains/$/^0/$».row := by kernel_rfl

/-- The nomm of `s5/switch-chains/$/^0/$`, as the dump has it. -/
noncomputable def «s5/switch-chains/$/^0/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 8388607) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 29) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.put.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7632240) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 28) (Nomm.n7 (Nomm.n0 3) (Nomm.n4 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 8388607) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 29) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.gut.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 28) (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 42).fol) (some (Prod.mk (bellAt store table 42) (Prod.mk none Sock.dunno))))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 43).fol) (some (Prod.mk (bellAt store table 43) (Prod.mk none Sock.dunno))))))

theorem «s5/switch-chains/$/^0/$».nomm_eq : nommOf store table «s5/switch-chains/$/^0/$».row.c = «s5/switch-chains/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s5/switch-chains/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/switch-chains/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/switch-chains/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s5/switch-chains/$/^0/$».row.f) = nommG lib gul t x «s5/switch-chains/$/^0/$».nomm :=
  «s5/switch-chains/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/switch-chains/$/^0/$».row_at row9_checked gul t hx

/-- the formula of row 9: s5/switch-chains/$/^0/$ -/
noncomputable def formula9 : Noun := (C (A 8) x9)

@[link_gen] theorem bell9_formula : (bellAt store table 9).fol = formula9 := by kernel_rfl

/-- the formula of row 42: None -/
noncomputable def formula42 : Noun := Pill.by.gut.battery

@[link_gen] theorem bell42_formula : (bellAt store table 42).fol = formula42 := by kernel_rfl

/-- the formula of row 43: None -/
noncomputable def formula43 : Noun := Pill.by.put.battery

@[link_gen] theorem bell43_formula : (bellAt store table 43).fol = formula43 := by kernel_rfl

/-- The row of `s5/switch-chains/$/^1/$/^0/$`. -/
noncomputable abbrev «s5/switch-chains/$/^1/$/^0/$».row : Row := row10

theorem «s5/switch-chains/$/^1/$/^0/$».row_at : table.get 10 = some «s5/switch-chains/$/^1/$/^0/$».row := by kernel_rfl

/-- The nomm of `s5/switch-chains/$/^1/$/^0/$`, as the dump has it. -/
noncomputable def «s5/switch-chains/$/^1/$/^0/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 67108863) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 13)) (C (C (A 0) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.roll.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1819045746) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4095) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 7171938) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) x516)) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 28) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 7).fol) (some (Prod.mk (bellAt store table 7) (Prod.mk none Sock.dunno))))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n10 13 (Nomm.n0 13) (Nomm.n0 62)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 44).fol) (some (Prod.mk (bellAt store table 44) (Prod.mk none Sock.dunno))))))

theorem «s5/switch-chains/$/^1/$/^0/$».nomm_eq : nommOf store table «s5/switch-chains/$/^1/$/^0/$».row.c = «s5/switch-chains/$/^1/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s5/switch-chains/$/^1/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/switch-chains/$/^1/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/switch-chains/$/^1/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s5/switch-chains/$/^1/$/^0/$».row.f) = nommG lib gul t x «s5/switch-chains/$/^1/$/^0/$».nomm :=
  «s5/switch-chains/$/^1/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/switch-chains/$/^1/$/^0/$».row_at row10_checked gul t hx

/-- the formula of row 10: s5/switch-chains/$/^1/$/^0/$ -/
noncomputable def formula10 : Noun := (C (A 8) x10)

@[link_gen] theorem bell10_formula : (bellAt store table 10).fol = formula10 := by kernel_rfl

/-- the formula of row 44: s15/roll/$ -/
noncomputable def formula44 : Noun := Pill.roll.battery

@[link_gen] theorem bell44_formula : (bellAt store table 44).fol = formula44 := by kernel_rfl

/-- The row of `s5/switch-chains/$/^1/$`. -/
noncomputable abbrev «s5/switch-chains/$/^1/$».row : Row := row11

theorem «s5/switch-chains/$/^1/$».row_at : table.get 11 = some «s5/switch-chains/$/^1/$».row := by kernel_rfl

/-- The nomm of `s5/switch-chains/$/^1/$`, as the dump has it. -/
noncomputable def «s5/switch-chains/$/^1/$».nomm : Nomm := (Nomm.n7 n79 n82)

theorem «s5/switch-chains/$/^1/$».nomm_eq : nommOf store table «s5/switch-chains/$/^1/$».row.c = «s5/switch-chains/$/^1/$».nomm := by kernel_rfl

/-- **The first fact of `s5/switch-chains/$/^1/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/switch-chains/$/^1/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/switch-chains/$/^1/$».row.k x) :
    minkR lib gul t x (store.env «s5/switch-chains/$/^1/$».row.f) = nommG lib gul t x «s5/switch-chains/$/^1/$».nomm :=
  «s5/switch-chains/$/^1/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/switch-chains/$/^1/$».row_at row11_checked gul t hx

/-- the formula of row 11: s5/switch-chains/$/^1/$ -/
noncomputable def formula11 : Noun := (C (A 7) (C (C (A 10) (C (C (A 13) (C (A 8) (C (C (A 9) (C (A 3128828) (C (A 0) (A 16777215)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 114)) Pill.nh335f16895584)) (C (A 0) (A 2))))))))) (C (A 0) (A 1)))) (C (A 7) x12)))

@[link_gen] theorem bell11_formula : (bellAt store table 11).fol = formula11 := by kernel_rfl

/-- the formula of row 45: s15/roll/$ -/
noncomputable def formula45 : Noun := Pill.roll.battery

@[link_gen] theorem bell45_formula : (bellAt store table 45).fol = formula45 := by kernel_rfl

/-- The row of `s5/switch-chains/$/^8/$`. -/
noncomputable abbrev «s5/switch-chains/$/^8/$».row : Row := row12

theorem «s5/switch-chains/$/^8/$».row_at : table.get 12 = some «s5/switch-chains/$/^8/$».row := by kernel_rfl

/-- The nomm of `s5/switch-chains/$/^8/$`, as the dump has it. -/
noncomputable def «s5/switch-chains/$/^8/$».nomm : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 8589934591) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.gte.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6648935) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 28) (Nomm.n0 29)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 46).fol) (some (Prod.mk (bellAt store table 46) (Prod.mk none Sock.dunno)))))) (Nomm.n4 (Nomm.n0 12)) (Nomm.n0 13))

theorem «s5/switch-chains/$/^8/$».nomm_eq : nommOf store table «s5/switch-chains/$/^8/$».row.c = «s5/switch-chains/$/^8/$».nomm := by kernel_rfl

/-- **The first fact of `s5/switch-chains/$/^8/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/switch-chains/$/^8/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/switch-chains/$/^8/$».row.k x) :
    minkR lib gul t x (store.env «s5/switch-chains/$/^8/$».row.f) = nommG lib gul t x «s5/switch-chains/$/^8/$».nomm :=
  «s5/switch-chains/$/^8/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/switch-chains/$/^8/$».row_at row12_checked gul t hx

/-- the formula of row 12: s5/switch-chains/$/^8/$ -/
noncomputable def formula12 : Noun := (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 38) (C (A 0) (A 8589934591)))) Pill.nh1435e945cb2f)) (C (C (A 4) (C (A 0) (A 12))) (C (A 0) (A 13)))))

@[link_gen] theorem bell12_formula : (bellAt store table 12).fol = formula12 := by kernel_rfl

/-- the formula of row 46: s16/gte/$ -/
noncomputable def formula46 : Noun := Pill.gte.battery

@[link_gen] theorem bell46_formula : (bellAt store table 46).fol = formula46 := by kernel_rfl

/-- The row of `s5/switch-chains/$/^6/$/^0/$/^0/$`. -/
noncomputable abbrev «s5/switch-chains/$/^6/$/^0/$/^0/$».row : Row := row13

theorem «s5/switch-chains/$/^6/$/^0/$/^0/$».row_at : table.get 13 = some «s5/switch-chains/$/^6/$/^0/$/^0/$».row := by kernel_rfl

/-- The nomm of `s5/switch-chains/$/^6/$/^0/$/^0/$`, as the dump has it. -/
noncomputable def «s5/switch-chains/$/^6/$/^0/$/^0/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 8589934591) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.lth.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6845548) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 56) (Nomm.n0 58)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 47).fol) (some (Prod.mk (bellAt store table 47) (Prod.mk none Sock.dunno))))))

theorem «s5/switch-chains/$/^6/$/^0/$/^0/$».nomm_eq : nommOf store table «s5/switch-chains/$/^6/$/^0/$/^0/$».row.c = «s5/switch-chains/$/^6/$/^0/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s5/switch-chains/$/^6/$/^0/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/switch-chains/$/^6/$/^0/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/switch-chains/$/^6/$/^0/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s5/switch-chains/$/^6/$/^0/$/^0/$».row.f) = nommG lib gul t x «s5/switch-chains/$/^6/$/^0/$/^0/$».nomm :=
  «s5/switch-chains/$/^6/$/^0/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/switch-chains/$/^6/$/^0/$/^0/$».row_at row13_checked gul t hx

/-- the formula of row 13: s5/switch-chains/$/^6/$/^0/$/^0/$ -/
noncomputable def formula13 : Noun := (C (A 8) (C (C (A 9) (C (A 2399) (C (A 0) (A 8589934591)))) Pill.nh17080235d4b7))

@[link_gen] theorem bell13_formula : (bellAt store table 13).fol = formula13 := by kernel_rfl

/-- the formula of row 47: s16/lth/$ -/
noncomputable def formula47 : Noun := Pill.lth.battery

@[link_gen] theorem bell47_formula : (bellAt store table 47).fol = formula47 := by kernel_rfl

/-- The row of `s5/switch-chains/$/^4/$/^0/$`. -/
noncomputable abbrev «s5/switch-chains/$/^4/$/^0/$».row : Row := row14

theorem «s5/switch-chains/$/^4/$/^0/$».row_at : table.get 14 = some «s5/switch-chains/$/^4/$/^0/$».row := by kernel_rfl

/-- The nomm of `s5/switch-chains/$/^4/$/^0/$`, as the dump has it. -/
noncomputable def «s5/switch-chains/$/^4/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 6)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n5 (Nomm.n1 (A 7171433)) (Nomm.n0 24)) (Nomm.n1 (A 1))) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n0 51) (Nomm.n0 238)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n0 51) (Nomm.n0 478)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n7 (Nomm.n0 12) (Nomm.cons (Nomm.n0 6) (Nomm.n0 7)))) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 13) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 14).fol) (some (Prod.mk (bellAt store table 14) (Prod.mk none Sock.dunno)))))))

theorem «s5/switch-chains/$/^4/$/^0/$».nomm_eq : nommOf store table «s5/switch-chains/$/^4/$/^0/$».row.c = «s5/switch-chains/$/^4/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s5/switch-chains/$/^4/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/switch-chains/$/^4/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/switch-chains/$/^4/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s5/switch-chains/$/^4/$/^0/$».row.f) = nommG lib gul t x «s5/switch-chains/$/^4/$/^0/$».nomm :=
  «s5/switch-chains/$/^4/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/switch-chains/$/^4/$/^0/$».row_at row14_checked gul t hx

/-- the formula of row 14: s5/switch-chains/$/^4/$/^0/$ -/
noncomputable def formula14 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 1) (A 0)) (C (A 6) x520))))

@[link_gen] theorem bell14_formula : (bellAt store table 14).fol = formula14 := by kernel_rfl

/-- The row of `s5/switch-chains/$/^2/$`. -/
noncomputable abbrev «s5/switch-chains/$/^2/$».row : Row := row15

theorem «s5/switch-chains/$/^2/$».row_at : table.get 15 = some «s5/switch-chains/$/^2/$».row := by kernel_rfl

/-- The nomm of `s5/switch-chains/$/^2/$`, as the dump has it. -/
noncomputable def «s5/switch-chains/$/^2/$».nomm : Nomm := (Nomm.n7 n84 n112)

theorem «s5/switch-chains/$/^2/$».nomm_eq : nommOf store table «s5/switch-chains/$/^2/$».row.c = «s5/switch-chains/$/^2/$».nomm := by kernel_rfl

/-- **The first fact of `s5/switch-chains/$/^2/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/switch-chains/$/^2/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/switch-chains/$/^2/$».row.k x) :
    minkR lib gul t x (store.env «s5/switch-chains/$/^2/$».row.f) = nommG lib gul t x «s5/switch-chains/$/^2/$».nomm :=
  «s5/switch-chains/$/^2/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/switch-chains/$/^2/$».row_at row15_checked gul t hx

/-- the formula of row 15: s5/switch-chains/$/^2/$ -/
noncomputable def formula15 : Noun := (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 16777215)))) Pill.nh9ed34f33cdf3)) Pill.comp.hc5808a113229)) (C (A 6) x530)))

@[link_gen] theorem bell15_formula : (bellAt store table 15).fol = formula15 := by kernel_rfl

/-- the formula of row 48: None -/
noncomputable def formula48 : Noun := Pill.ju.get.battery

@[link_gen] theorem bell48_formula : (bellAt store table 48).fol = formula48 := by kernel_rfl

/-- the formula of row 49: s15/bex/$ -/
noncomputable def formula49 : Noun := Pill.bex.battery

@[link_gen] theorem bell49_formula : (bellAt store table 49).fol = formula49 := by kernel_rfl

/-- The row of `s5/switch-chains/$/^4/$`. -/
noncomputable abbrev «s5/switch-chains/$/^4/$».row : Row := row16

theorem «s5/switch-chains/$/^4/$».row_at : table.get 16 = some «s5/switch-chains/$/^4/$».row := by kernel_rfl

/-- The nomm of `s5/switch-chains/$/^4/$`, as the dump has it. -/
noncomputable def «s5/switch-chains/$/^4/$».nomm : Nomm := (Nomm.n7 n123 n132)

theorem «s5/switch-chains/$/^4/$».nomm_eq : nommOf store table «s5/switch-chains/$/^4/$».row.c = «s5/switch-chains/$/^4/$».nomm := by kernel_rfl

/-- **The first fact of `s5/switch-chains/$/^4/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/switch-chains/$/^4/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/switch-chains/$/^4/$».row.k x) :
    minkR lib gul t x (store.env «s5/switch-chains/$/^4/$».row.f) = nommG lib gul t x «s5/switch-chains/$/^4/$».nomm :=
  «s5/switch-chains/$/^4/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/switch-chains/$/^4/$».row_at row16_checked gul t hx

/-- the formula of row 16: s5/switch-chains/$/^4/$ -/
noncomputable def formula16 : Noun := (C (A 8) (C (C (A 8) (C Pill.nh2575761ea409 Pill.comp.hc5808a113229)) (C (A 6) (C Pill.nh6335d9bbe393 (C (C (A 8) x533) (C (A 1) (A 0)))))))

@[link_gen] theorem bell16_formula : (bellAt store table 16).fol = formula16 := by kernel_rfl

/-- The row of `s5/switch-chains/$/^3/$`. -/
noncomputable abbrev «s5/switch-chains/$/^3/$».row : Row := row17

theorem «s5/switch-chains/$/^3/$».row_at : table.get 17 = some «s5/switch-chains/$/^3/$».row := by kernel_rfl

/-- The nomm of `s5/switch-chains/$/^3/$`, as the dump has it. -/
noncomputable def «s5/switch-chains/$/^3/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n0 14) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 15).fol) (some (Prod.mk (bellAt store table 15) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) n141)

theorem «s5/switch-chains/$/^3/$».nomm_eq : nommOf store table «s5/switch-chains/$/^3/$».row.c = «s5/switch-chains/$/^3/$».nomm := by kernel_rfl

/-- **The first fact of `s5/switch-chains/$/^3/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/switch-chains/$/^3/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/switch-chains/$/^3/$».row.k x) :
    minkR lib gul t x (store.env «s5/switch-chains/$/^3/$».row.f) = nommG lib gul t x «s5/switch-chains/$/^3/$».nomm :=
  «s5/switch-chains/$/^3/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/switch-chains/$/^3/$».row_at row17_checked gul t hx

/-- the formula of row 17: s5/switch-chains/$/^3/$ -/
noncomputable def formula17 : Noun := (C (A 8) (C Pill.nh194d7371d45e (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) x536)))))

@[link_gen] theorem bell17_formula : (bellAt store table 17).fol = formula17 := by kernel_rfl

/-- The row of `s5/switch-chains/$/^5/$`. -/
noncomputable abbrev «s5/switch-chains/$/^5/$».row : Row := row18

theorem «s5/switch-chains/$/^5/$».row_at : table.get 18 = some «s5/switch-chains/$/^5/$».row := by kernel_rfl

/-- The nomm of `s5/switch-chains/$/^5/$`, as the dump has it. -/
noncomputable def «s5/switch-chains/$/^5/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n0 14) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 16).fol) (some (Prod.mk (bellAt store table 16) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) n149)

theorem «s5/switch-chains/$/^5/$».nomm_eq : nommOf store table «s5/switch-chains/$/^5/$».row.c = «s5/switch-chains/$/^5/$».nomm := by kernel_rfl

/-- **The first fact of `s5/switch-chains/$/^5/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/switch-chains/$/^5/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/switch-chains/$/^5/$».row.k x) :
    minkR lib gul t x (store.env «s5/switch-chains/$/^5/$».row.f) = nommG lib gul t x «s5/switch-chains/$/^5/$».nomm :=
  «s5/switch-chains/$/^5/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/switch-chains/$/^5/$».row_at row18_checked gul t hx

/-- the formula of row 18: s5/switch-chains/$/^5/$ -/
noncomputable def formula18 : Noun := (C (A 8) (C Pill.nh194d7371d45e (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) x539)))))

@[link_gen] theorem bell18_formula : (bellAt store table 18).fol = formula18 := by kernel_rfl

/-- The row of `s5/switch-chains/$/^6/$/^0/$`. -/
noncomputable abbrev «s5/switch-chains/$/^6/$/^0/$».row : Row := row19

theorem «s5/switch-chains/$/^6/$/^0/$».row_at : table.get 19 = some «s5/switch-chains/$/^6/$/^0/$».row := by kernel_rfl

/-- The nomm of `s5/switch-chains/$/^6/$/^0/$`, as the dump has it. -/
noncomputable def «s5/switch-chains/$/^6/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 30)) n153 n156)

theorem «s5/switch-chains/$/^6/$/^0/$».nomm_eq : nommOf store table «s5/switch-chains/$/^6/$/^0/$».row.c = «s5/switch-chains/$/^6/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s5/switch-chains/$/^6/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/switch-chains/$/^6/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/switch-chains/$/^6/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s5/switch-chains/$/^6/$/^0/$».row.f) = nommG lib gul t x «s5/switch-chains/$/^6/$/^0/$».nomm :=
  «s5/switch-chains/$/^6/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/switch-chains/$/^6/$/^0/$».row_at row19_checked gul t hx

/-- the formula of row 19: s5/switch-chains/$/^6/$/^0/$ -/
noncomputable def formula19 : Noun := x542

@[link_gen] theorem bell19_formula : (bellAt store table 19).fol = formula19 := by kernel_rfl

/-- the formula of row 50: s15/sort/$ -/
noncomputable def formula50 : Noun := Pill.sort.battery

@[link_gen] theorem bell50_formula : (bellAt store table 50).fol = formula50 := by kernel_rfl

/-- The row of `s5/switch-chains/$/^6/$`. -/
noncomputable abbrev «s5/switch-chains/$/^6/$».row : Row := row20

theorem «s5/switch-chains/$/^6/$».row_at : table.get 20 = some «s5/switch-chains/$/^6/$».row := by kernel_rfl

/-- The nomm of `s5/switch-chains/$/^6/$`, as the dump has it. -/
noncomputable def «s5/switch-chains/$/^6/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 x542) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 19).fol) (some (Prod.mk (bellAt store table 19) (Prod.mk none Sock.dunno)))))))

theorem «s5/switch-chains/$/^6/$».nomm_eq : nommOf store table «s5/switch-chains/$/^6/$».row.c = «s5/switch-chains/$/^6/$».nomm := by kernel_rfl

/-- **The first fact of `s5/switch-chains/$/^6/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/switch-chains/$/^6/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/switch-chains/$/^6/$».row.k x) :
    minkR lib gul t x (store.env «s5/switch-chains/$/^6/$».row.f) = nommG lib gul t x «s5/switch-chains/$/^6/$».nomm :=
  «s5/switch-chains/$/^6/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/switch-chains/$/^6/$».row_at row20_checked gul t hx

/-- the formula of row 20: s5/switch-chains/$/^6/$ -/
noncomputable def formula20 : Noun := (C (A 8) (C (C (A 1) (C (A 0) (A 0))) (C (A 8) (C (C (A 1) x542) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))

@[link_gen] theorem bell20_formula : (bellAt store table 20).fol = formula20 := by kernel_rfl

/-- The row of `s5/switch-chains/$/^7/$`. -/
noncomputable abbrev «s5/switch-chains/$/^7/$».row : Row := row21

theorem «s5/switch-chains/$/^7/$».row_at : table.get 21 = some «s5/switch-chains/$/^7/$».row := by kernel_rfl

/-- The nomm of `s5/switch-chains/$/^7/$`, as the dump has it. -/
noncomputable def «s5/switch-chains/$/^7/$».nomm : Nomm := (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) n173 (Nomm.n0 0))

theorem «s5/switch-chains/$/^7/$».nomm_eq : nommOf store table «s5/switch-chains/$/^7/$».row.c = «s5/switch-chains/$/^7/$».nomm := by kernel_rfl

/-- **The first fact of `s5/switch-chains/$/^7/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/switch-chains/$/^7/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/switch-chains/$/^7/$».row.k x) :
    minkR lib gul t x (store.env «s5/switch-chains/$/^7/$».row.f) = nommG lib gul t x «s5/switch-chains/$/^7/$».nomm :=
  «s5/switch-chains/$/^7/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/switch-chains/$/^7/$».row_at row21_checked gul t hx

/-- the formula of row 21: s5/switch-chains/$/^7/$ -/
noncomputable def formula21 : Noun := (C (A 6) (C (C (A 3) (C (A 0) (A 12))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 25)))) x548)) (C (A 0) (A 0)))))

@[link_gen] theorem bell21_formula : (bellAt store table 21).fol = formula21 := by kernel_rfl

/-- the formula of row 51: s15/lent/$ -/
noncomputable def formula51 : Noun := Pill.lent.battery

@[link_gen] theorem bell51_formula : (bellAt store table 51).fol = formula51 := by kernel_rfl

/-- the formula of row 52: s16/div/$ -/
noncomputable def formula52 : Noun := Pill.div.battery

@[link_gen] theorem bell52_formula : (bellAt store table 52).fol = formula52 := by kernel_rfl

/-- the formula of row 53: s15/slag/$ -/
noncomputable def formula53 : Noun := Pill.slag.battery

@[link_gen] theorem bell53_formula : (bellAt store table 53).fol = formula53 := by kernel_rfl

/-- the formula of row 54: s15/scag/$ -/
noncomputable def formula54 : Noun := Pill.scag.battery

@[link_gen] theorem bell54_formula : (bellAt store table 54).fol = formula54 := by kernel_rfl

/-- The row of `s5/switch-chains/$/^9/$/^2/$`. -/
noncomputable abbrev «s5/switch-chains/$/^9/$/^2/$».row : Row := row22

theorem «s5/switch-chains/$/^9/$/^2/$».row_at : table.get 22 = some «s5/switch-chains/$/^9/$/^2/$».row := by kernel_rfl

/-- The nomm of `s5/switch-chains/$/^9/$/^2/$`, as the dump has it. -/
noncomputable def «s5/switch-chains/$/^9/$/^2/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1099511627775) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 29) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.del.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7103844) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 28) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 55).fol) (some (Prod.mk (bellAt store table 55) (Prod.mk none Sock.dunno))))))

theorem «s5/switch-chains/$/^9/$/^2/$».nomm_eq : nommOf store table «s5/switch-chains/$/^9/$/^2/$».row.c = «s5/switch-chains/$/^9/$/^2/$».nomm := by kernel_rfl

/-- **The first fact of `s5/switch-chains/$/^9/$/^2/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/switch-chains/$/^9/$/^2/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/switch-chains/$/^9/$/^2/$».row.k x) :
    minkR lib gul t x (store.env «s5/switch-chains/$/^9/$/^2/$».row.f) = nommG lib gul t x «s5/switch-chains/$/^9/$/^2/$».nomm :=
  «s5/switch-chains/$/^9/$/^2/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/switch-chains/$/^9/$/^2/$».row_at row22_checked gul t hx

/-- the formula of row 22: s5/switch-chains/$/^9/$/^2/$ -/
noncomputable def formula22 : Noun := (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 1099511627775)))) Pill.nh06452539a15f)) Pill.comp.h9ec1dc9ce37c))

@[link_gen] theorem bell22_formula : (bellAt store table 22).fol = formula22 := by kernel_rfl

/-- the formula of row 55: None -/
noncomputable def formula55 : Noun := Pill.by.del.battery

@[link_gen] theorem bell55_formula : (bellAt store table 55).fol = formula55 := by kernel_rfl

/-- The row of `s5/switch-chains/$/^9/$/^5/$`. -/
noncomputable abbrev «s5/switch-chains/$/^9/$/^5/$».row : Row := row23

theorem «s5/switch-chains/$/^9/$/^5/$».row_at : table.get 23 = some «s5/switch-chains/$/^9/$/^5/$».row := by kernel_rfl

/-- The nomm of `s5/switch-chains/$/^9/$/^5/$`, as the dump has it. -/
noncomputable def «s5/switch-chains/$/^9/$/^5/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 549755813887) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 29) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.del.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7103844) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 28) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 55).fol) (some (Prod.mk (bellAt store table 55) (Prod.mk none Sock.dunno))))))

theorem «s5/switch-chains/$/^9/$/^5/$».nomm_eq : nommOf store table «s5/switch-chains/$/^9/$/^5/$».row.c = «s5/switch-chains/$/^9/$/^5/$».nomm := by kernel_rfl

/-- **The first fact of `s5/switch-chains/$/^9/$/^5/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/switch-chains/$/^9/$/^5/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/switch-chains/$/^9/$/^5/$».row.k x) :
    minkR lib gul t x (store.env «s5/switch-chains/$/^9/$/^5/$».row.f) = nommG lib gul t x «s5/switch-chains/$/^9/$/^5/$».nomm :=
  «s5/switch-chains/$/^9/$/^5/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/switch-chains/$/^9/$/^5/$».row_at row23_checked gul t hx

/-- the formula of row 23: s5/switch-chains/$/^9/$/^5/$ -/
noncomputable def formula23 : Noun := (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 549755813887)))) Pill.nh06452539a15f)) Pill.comp.h9ec1dc9ce37c))

@[link_gen] theorem bell23_formula : (bellAt store table 23).fol = formula23 := by kernel_rfl

/-- The row of `s5/switch-chains/$/^9/$/^7/$`. -/
noncomputable abbrev «s5/switch-chains/$/^9/$/^7/$».row : Row := row24

theorem «s5/switch-chains/$/^9/$/^7/$».row_at : table.get 24 = some «s5/switch-chains/$/^9/$/^7/$».row := by kernel_rfl

/-- The nomm of `s5/switch-chains/$/^9/$/^7/$`, as the dump has it. -/
noncomputable def «s5/switch-chains/$/^9/$/^7/$».nomm : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4398046511103) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.gte.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6648935) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 2199023255551) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.lent.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1953391980) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 51).fol) (some (Prod.mk (bellAt store table 51) (Prod.mk none Sock.dunno))))))) (Nomm.n0 30)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 46).fol) (some (Prod.mk (bellAt store table 46) (Prod.mk none Sock.dunno)))))) (Nomm.cons (Nomm.n0 6) (Nomm.n0 4094)) (Nomm.n7 (Nomm.n10 4094 (Nomm.n4 (Nomm.n0 4094)) (Nomm.n10 6 (Nomm.cons (Nomm.n0 4094) (Nomm.n0 6)) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 24).fol) (some (Prod.mk (bellAt store table 24) (Prod.mk none Sock.dunno))))))

theorem «s5/switch-chains/$/^9/$/^7/$».nomm_eq : nommOf store table «s5/switch-chains/$/^9/$/^7/$».row.c = «s5/switch-chains/$/^9/$/^7/$».nomm := by kernel_rfl

/-- **The first fact of `s5/switch-chains/$/^9/$/^7/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/switch-chains/$/^9/$/^7/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/switch-chains/$/^9/$/^7/$».row.k x) :
    minkR lib gul t x (store.env «s5/switch-chains/$/^9/$/^7/$».row.f) = nommG lib gul t x «s5/switch-chains/$/^9/$/^7/$».nomm :=
  «s5/switch-chains/$/^9/$/^7/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/switch-chains/$/^9/$/^7/$».row_at row24_checked gul t hx

/-- the formula of row 24: s5/switch-chains/$/^9/$/^7/$ -/
noncomputable def formula24 : Noun := (C (A 6) x549)

@[link_gen] theorem bell24_formula : (bellAt store table 24).fol = formula24 := by kernel_rfl

/-- The row of `s5/switch-chains/$/^9/$`. -/
noncomputable abbrev «s5/switch-chains/$/^9/$».row : Row := row25

theorem «s5/switch-chains/$/^9/$».row_at : table.get 25 = some «s5/switch-chains/$/^9/$».row := by kernel_rfl

/-- The nomm of `s5/switch-chains/$/^9/$`, as the dump has it. -/
noncomputable def «s5/switch-chains/$/^9/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 16382)) (Nomm.n0 30) n241)

theorem «s5/switch-chains/$/^9/$».nomm_eq : nommOf store table «s5/switch-chains/$/^9/$».row.c = «s5/switch-chains/$/^9/$».nomm := by kernel_rfl

/-- **The first fact of `s5/switch-chains/$/^9/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/switch-chains/$/^9/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/switch-chains/$/^9/$».row.k x) :
    minkR lib gul t x (store.env «s5/switch-chains/$/^9/$».row.f) = nommG lib gul t x «s5/switch-chains/$/^9/$».nomm :=
  «s5/switch-chains/$/^9/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/switch-chains/$/^9/$».row_at row25_checked gul t hx

/-- the formula of row 25: s5/switch-chains/$/^9/$ -/
noncomputable def formula25 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 16382)))) (C (C (A 0) (A 30)) x556)))

@[link_gen] theorem bell25_formula : (bellAt store table 25).fol = formula25 := by kernel_rfl

/-- the formula of row 56: s15/rear/$ -/
noncomputable def formula56 : Noun := Pill.rear.battery

@[link_gen] theorem bell56_formula : (bellAt store table 56).fol = formula56 := by kernel_rfl

/-- the formula of row 57: s15/turn/$ -/
noncomputable def formula57 : Noun := Pill.turn.battery

@[link_gen] theorem bell57_formula : (bellAt store table 57).fol = formula57 := by kernel_rfl

/-- the formula of row 58: s15/snip/$ -/
noncomputable def formula58 : Noun := Pill.snip.battery

@[link_gen] theorem bell58_formula : (bellAt store table 58).fol = formula58 := by kernel_rfl

/-- the formula of row 59: s15/turn/$ -/
noncomputable def formula59 : Noun := Pill.turn.battery

@[link_gen] theorem bell59_formula : (bellAt store table 59).fol = formula59 := by kernel_rfl

/-- the formula of row 60: None -/
noncomputable def formula60 : Noun := Pill.in.gas.battery

@[link_gen] theorem bell60_formula : (bellAt store table 60).fol = formula60 := by kernel_rfl

/-- the formula of row 61: s15/roll/$ -/
noncomputable def formula61 : Noun := Pill.roll.battery

@[link_gen] theorem bell61_formula : (bellAt store table 61).fol = formula61 := by kernel_rfl

/-- the formula of row 62: s15/turn/$ -/
noncomputable def formula62 : Noun := Pill.turn.battery

@[link_gen] theorem bell62_formula : (bellAt store table 62).fol = formula62 := by kernel_rfl

/-- the formula of row 63: s15/turn/$ -/
noncomputable def formula63 : Noun := Pill.turn.battery

@[link_gen] theorem bell63_formula : (bellAt store table 63).fol = formula63 := by kernel_rfl

/-- the formula of row 64: s15/roll/$ -/
noncomputable def formula64 : Noun := Pill.roll.battery

@[link_gen] theorem bell64_formula : (bellAt store table 64).fol = formula64 := by kernel_rfl

/-- the formula of row 65: s15/turn/$ -/
noncomputable def formula65 : Noun := Pill.turn.battery

@[link_gen] theorem bell65_formula : (bellAt store table 65).fol = formula65 := by kernel_rfl

/-- the formula of row 66: s16/mul/$ -/
noncomputable def formula66 : Noun := Pill.mul.battery

@[link_gen] theorem bell66_formula : (bellAt store table 66).fol = formula66 := by kernel_rfl

/-- the formula of row 67: s16/sub/$ -/
noncomputable def formula67 : Noun := Pill.sub.battery

@[link_gen] theorem bell67_formula : (bellAt store table 67).fol = formula67 := by kernel_rfl

/-- the formula of row 68: s15/skip/$ -/
noncomputable def formula68 : Noun := Pill.skip.battery

@[link_gen] theorem bell68_formula : (bellAt store table 68).fol = formula68 := by kernel_rfl

/-- The row of `s5/switch-chains/$`. -/
noncomputable abbrev «s5/switch-chains/$».row : Row := row26

theorem «s5/switch-chains/$».row_at : table.get 26 = some «s5/switch-chains/$».row := by kernel_rfl

/-- The nomm of `s5/switch-chains/$`, as the dump has it. -/
noncomputable def «s5/switch-chains/$».nomm : Nomm := (Nomm.n7 n249 n266)

theorem «s5/switch-chains/$».nomm_eq : nommOf store table «s5/switch-chains/$».row.c = «s5/switch-chains/$».nomm := by kernel_rfl

/-- **The first fact of `s5/switch-chains/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/switch-chains/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/switch-chains/$».row.k x) :
    minkR lib gul t x (store.env «s5/switch-chains/$».row.f) = nommG lib gul t x «s5/switch-chains/$».nomm :=
  «s5/switch-chains/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/switch-chains/$».row_at row26_checked gul t hx

/-- the formula of row 26: s5/switch-chains/$ -/
noncomputable def formula26 : Noun := (C (A 8) x15)

@[link_gen] theorem bell26_formula : (bellAt store table 26).fol = formula26 := by kernel_rfl

/-- the formula of row 27: None -/
noncomputable def formula27 : Noun := Pill.by.rep.battery

@[link_gen] theorem bell27_formula : (bellAt store table 27).fol = formula27 := by kernel_rfl

/-- the formula of row 28: s15/by/tap -/
noncomputable def formula28 : Noun := Pill.by.tap.arm

@[link_gen] theorem bell28_formula : (bellAt store table 28).fol = formula28 := by kernel_rfl

/-- the formula of row 29: s15/sy/$ -/
noncomputable def formula29 : Noun := (C (A 7) (C (C (A 10) (C (C (A 6) (C (A 0) (A 6))) (C (A 0) (A 1)))) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 15)))) Pill.nh2f957d2c0088)) Pill.comp.hc5808a113229))))

@[link_gen] theorem bell29_formula : (bellAt store table 29).fol = formula29 := by kernel_rfl

/-- the formula of row 30: s15/sy -/
noncomputable def formula30 : Noun := (C (A 7) (C (C (A 9) (C (A 175) (C (A 0) (A 1)))) (C (A 9) (C (A 10) (C (A 0) (A 1))))))

@[link_gen] theorem bell30_formula : (bellAt store table 30).fol = formula30 := by kernel_rfl

/-- the formula of row 31: s15/roll/$ -/
noncomputable def formula31 : Noun := Pill.roll.battery

@[link_gen] theorem bell31_formula : (bellAt store table 31).fol = formula31 := by kernel_rfl

/-- the formula of row 32: s15/by/key -/
noncomputable def formula32 : Noun := Pill.by.key.arm

@[link_gen] theorem bell32_formula : (bellAt store table 32).fol = formula32 := by kernel_rfl

end Gen.SwitchChains
end Link
end Formalization
