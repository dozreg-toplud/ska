import proofs.generated.Link.TrimWorker.Checked
import proofs.Link.Checker.Attr

/-
The first fact of each arm of this table (`ARM.runs_nomm`): `+mink` on the arm's formula in the pill returns what the
Lean evaluator of nomm returns on the arm's nomm.  It follows from the row's check by the theorem of the checker.
Arms: s5/cut-input/$+ s5/cut-input/$/^0/$+ s5/kept-by/$+ s5/trim-worker/$+ s5/trim-worker/$/^0/$+ s5/trim-worker/$/^0/$/^0/$+ s5/trim-worker/$/^1/$+ s5/trim-worker/$/^1/$/^0/$+ s5/trim-worker/$/^1/$/^1/$+ s5/trim-worker/$/^1/$/^2/$+ s5/worker-edges/$+ s5/worker-edges/$/^0/$+ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.TrimWorker

open Nock

open SkaModel

noncomputable def x481 : Noun := link_no_info% C (C (C (A 0) (A 60)) (C (C (A 4) (C (A 0) (A 12))) (C (C (A 4) (C (A 0) (A 26))) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 2097151)))) Pill.nhb79a9f4cb77a)) Pill.comp.h45709c436243))))) (C (C (A 1) (C (A 1701736302) (A 0))) (C (C (A 4) (C (A 0) (A 12))) (C (C (A 0) (A 26)) (C (A 0) (A 27)))))
noncomputable def x482 : Noun := link_no_info% C (C (A 9) (C (A 2) (C (A 10) (C (C (A 60) (C (A 0) (A 249))) (C (A 10) (C (C (A 26) (C (A 0) (A 11))) (C (A 10) (C (C (A 12) (C (A 0) (A 10))) (C (A 0) (A 3)))))))))) (C (C (A 8) (C (C (A 9) (C (A 86) (C (A 0) (A 255)))) Pill.nh084b5a4c494a)) (C (C (A 0) (A 10)) (C (C (A 0) (A 22)) (C (A 0) (A 23)))))
noncomputable def x483 : Noun := link_no_info% C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C Pill.nhade6bfbee1b8 (C (C (C (A 0) (A 4)) (C (C (A 0) (A 10)) (C (A 0) (A 22)))) (C (A 0) (A 23))))))) (C (A 7) (C (C (A 10) (C (C (A 59) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 8) x482)))))))
noncomputable def x484 : Noun := link_no_info% C (C (C (A 0) (A 60)) (C (C (A 0) (A 12)) (C (C (A 0) (A 26)) (C (A 0) (A 27))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 120)))) (C (C (A 6) (C (C (A 8) (C Pill.nh4f31db595694 Pill.comp.h9ec1dc9ce37c)) x481)) (C (A 6) (C (C (A 3) (C (A 0) (A 120))) (C (C (A 7) x483) (C (A 0) (A 0))))))))
noncomputable def n4 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 2097151) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 125) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.has.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7561576) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 28) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 12).fol) (some (Prod.mk (bellAt store table 12) (Prod.mk none Sock.dunno))))))
noncomputable def n5 : Nomm := (Nomm.cons (Nomm.n0 60) (Nomm.cons (Nomm.n4 (Nomm.n0 12)) (Nomm.cons (Nomm.n4 (Nomm.n0 26)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 2097151) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 59) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.put.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7632240) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 28) (Nomm.n0 58)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 15).fol) (some (Prod.mk (bellAt store table 15) (Prod.mk none Sock.dunno)))))))))
noncomputable def n6 : Nomm := (Nomm.n6 n4 n5 (Nomm.cons (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.cons (Nomm.n4 (Nomm.n0 12)) (Nomm.cons (Nomm.n0 26) (Nomm.n0 27)))))
noncomputable def n7 : Nomm := (Nomm.n6 (Nomm.n3 (Nomm.n0 120)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n10 60 (Nomm.n0 120) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 1).fol) (some (Prod.mk (bellAt store table 1) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.cons (Nomm.cons (Nomm.n0 4) (Nomm.cons (Nomm.n0 10) (Nomm.n0 22))) (Nomm.n0 23)))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 59 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n10 60 (Nomm.n0 249) (Nomm.n10 26 (Nomm.n0 11) (Nomm.n10 12 (Nomm.n0 10) (Nomm.n0 3)))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 1).fol) (some (Prod.mk (bellAt store table 1) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 0)) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 24)))) (C Pill.nhc0c1273e0a1d (C (A 1) (A 1))))) (C (C (A 1) (C (A 1701736302) (A 0))) (C (C (A 0) (A 12)) (C (A 0) (A 13))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 28) (Nomm.n0 12)) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.cons (Nomm.n0 12) (Nomm.n0 13)))))) (Nomm.cons (Nomm.n0 10) (Nomm.cons (Nomm.n0 22) (Nomm.n0 23))))))))) (Nomm.n0 0))
noncomputable def n8 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 120)) n6 n7)
noncomputable def x485 : Noun := link_no_info% C (C (A 9) (C (A 2) (C (A 10) (C (C (A 26) (C (A 0) (A 53))) (C (A 10) (C (C (A 12) (C (A 0) (A 25))) (C (A 0) (A 1)))))))) (C (A 6) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 1048575)))) Pill.nha31747e42a3c)) Pill.nh464a7f14220f)) (C (C (C (A 0) (A 56)) (C (A 0) (A 2))) (C (A 0) (A 2)))))
noncomputable def x486 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 6709603)) (C (A 0) (A 12)))) (C Pill.nh64e1b3445f88 (C (A 6) (C (C (A 5) (C (C (A 1) (A 7368040)) (C (A 0) (A 12)))) (C Pill.nh64e1b3445f88 (C (A 6) (C (C (A 5) (C (C (A 1) (A 6647144)) (C (A 0) (A 12)))) (C Pill.nh64e1b3445f88 (C (A 11) (C (C (A 1936945012) (C (A 1) (A 0))) (C (A 0) (A 6)))))))))))
noncomputable def x487 : Noun := link_no_info% C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 2147483647)))) (C (A 9) (C (A 187) (C (A 10) (C (C (A 6) (C (A 0) (A 4094))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 340) (C (A 0) (A 131071)))) Pill.comp.hc5808a113229))))) (C (A 0) (A 2))))))
noncomputable def x488 : Noun := link_no_info% C (C (A 10) (C (C (A 6) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7102819)) (C (A 0) (A 12)))) (C Pill.nh64e1b3445f88 (C (A 6) (C (C (A 5) (C (C (A 1) (A 7168355)) (C (A 0) (A 12)))) (C Pill.nh64e1b3445f88 (C (A 6) x486)))))))) (C (A 0) (A 1)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 510) (C (A 8) x487)) (C (A 10) (C (C (A 14) (C (A 0) (A 125))) (C (A 10) (C (C (A 6) (C (C (A 0) (A 6)) (C (A 0) (A 30)))) (C (A 0) (A 7))))))))))
noncomputable def x489 : Noun := link_no_info% C (C (A 6) (C (C (A 3) (C (A 0) (A 2))) (C (C (A 6) (C (C (A 6) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 2147483647)))) Pill.nhf51ac902dbfb)) Pill.comp.h8316933028a2)) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C Pill.nhd42de06caca0 (C (A 7) x488))
noncomputable def n14 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 67108863) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 119) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 20).fol) (some (Prod.mk (bellAt store table 20) (Prod.mk none Sock.dunno))))))
noncomputable def n15 : Nomm := (Nomm.cons (Nomm.n0 12) (Nomm.cons (Nomm.n0 54) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 67108863) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 62) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 15)) (C (A 0) (C (A 0) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.run.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7239026) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4095) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 15)) (C (A 0) (C (A 0) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 7) (C (C (A 8) (C (C (A 1) (C (A 0) (C (A 0) (C (A 7171938) (A 0))))) (C (C (A 1) (C (A 8) Pill.nhe8bc36bd3bb4)) (C (A 0) (A 1))))) (C (A 11) (C (C (A 1953718630) (C (A 1) (C (A 8315726778025927021) (C (C (A 0) (A 65535)) (A 0))))) (C (A 0) (A 1))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 6) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 7171938) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) Pill.nhe8bc36bd3bb4)) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 8315726778025927021) (C (C (A 0) (A 65535)) (A 0)))) (Nomm.n0 1) (store.env 4))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 16).fol) (some (Prod.mk (bellAt store table 16) (Prod.mk none Sock.dunno))))))))
noncomputable def n16 : Nomm := (Nomm.cons n14 n15)
noncomputable def n17 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) x10)) (Nomm.n0 1))) (Nomm.n0 1)) n16)
noncomputable def n18 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n0 10) (Nomm.n0 4082)) n17 (Nomm.n0 0))
noncomputable def n19 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1701736302) (A 0)) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 1) (C (A 0) (C (A 0) (A 0)))) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 120)))) x484))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 2040) (Nomm.n0 30)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) n18)
noncomputable def n20 : Nomm := (Nomm.n6 (Nomm.n0 1019) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n10 7 (Nomm.n0 6) (Nomm.n0 508))) n19)
noncomputable def n21 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 16777215) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 4083) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.got.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 124) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 14).fol) (some (Prod.mk (bellAt store table 14) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n22 : Nomm := (Nomm.n10 15 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n0 6) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 110) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 8).fol) (some (Prod.mk (bellAt store table 8) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.cons (Nomm.n0 6) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 111) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 8).fol) (some (Prod.mk (bellAt store table 8) (Prod.mk none Sock.dunno))))))) (Nomm.n0 2))
noncomputable def n23 : Nomm := (Nomm.n10 7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n0 6) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 54) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 8).fol) (some (Prod.mk (bellAt store table 8) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.cons (Nomm.n0 6) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 55) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 8).fol) (some (Prod.mk (bellAt store table 8) (Prod.mk none Sock.dunno))))))) (Nomm.n0 2))
noncomputable def n24 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 8024674)) (Nomm.n0 4)) (Nomm.n10 7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n0 6) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 54) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 8).fol) (some (Prod.mk (bellAt store table 8) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.cons (Nomm.n0 6) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 55) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 8).fol) (some (Prod.mk (bellAt store table 8) (Prod.mk none Sock.dunno))))))) (Nomm.n0 2)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7238242)) (Nomm.n0 4)) (Nomm.n10 7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n0 6) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 54) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 8).fol) (some (Prod.mk (bellAt store table 8) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.cons (Nomm.n0 6) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 55) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 8).fol) (some (Prod.mk (bellAt store table 8) (Prod.mk none Sock.dunno))))))) (Nomm.n0 2)) (Nomm.n11d 1936945012 (Nomm.n1 (A 0)) (Nomm.n0 2) (store.env 10))))
noncomputable def n25 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7433315)) (Nomm.n0 4)) n23 n24)
noncomputable def n26 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7434597)) (Nomm.n0 4)) n22 n25)
noncomputable def n27 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7368552)) (Nomm.n0 4)) (Nomm.n10 3 (Nomm.n7 (Nomm.cons (Nomm.n0 6) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 13) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 8).fol) (some (Prod.mk (bellAt store table 8) (Prod.mk none Sock.dunno)))))) (Nomm.n0 2)) n26)
noncomputable def n28 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6712682)) (Nomm.n0 4)) (Nomm.n10 14 (Nomm.n7 (Nomm.cons (Nomm.n0 510) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 26) (Nomm.n0 54)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 4).fol) (some (Prod.mk (bellAt store table 4) (Prod.mk none Sock.dunno)))))) (Nomm.n0 2)) n27)
noncomputable def n29 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7368042)) (Nomm.n0 4)) (Nomm.n10 7 (Nomm.n7 (Nomm.cons (Nomm.n0 510) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 26) (Nomm.n0 27)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 4).fol) (some (Prod.mk (bellAt store table 4) (Prod.mk none Sock.dunno)))))) (Nomm.n0 2)) n28)
noncomputable def n30 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 27) (Nomm.n0 1)) n29)
noncomputable def n31 : Nomm := (Nomm.n10 27 n30 (Nomm.n0 1))
noncomputable def n32 : Nomm := (Nomm.n10 62 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 67108863) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 126) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.gas.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7561575) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4095) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 7171938) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) x148)) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 59) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 21).fol) (some (Prod.mk (bellAt store table 21) (Prod.mk none Sock.dunno))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 13).fol) (some (Prod.mk (bellAt store table 13) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n33 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 67108863) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.flop.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1886350438) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 58) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 19).fol) (some (Prod.mk (bellAt store table 19) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 14)))) (C (C (C (A 0) (A 6)) (C (A 0) (A 510))) (C (A 8) (C (C (A 0) (A 28)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 750) (C (A 0) (A 65535)))) Pill.comp.hfccb6ab58cc1)) (C (A 6) x489))))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 9).fol) (some (Prod.mk (bellAt store table 9) (Prod.mk none Sock.dunno))))))))) (Nomm.n0 1))
noncomputable def n34 : Nomm := (Nomm.n10 28 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 134217727) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 15)) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.skim.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1835625331) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 60) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 134217727) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 254) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.has.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7561576) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 22).fol) (some (Prod.mk (bellAt store table 22) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n35 : Nomm := (Nomm.n7 (Nomm.n10 30 (Nomm.n0 509) (Nomm.n10 6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 134217727) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 126) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.put.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7632240) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 1020) (Nomm.n0 30)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 15).fol) (some (Prod.mk (bellAt store table 15) (Prod.mk none Sock.dunno)))))) (Nomm.n0 15))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 6).fol) (some (Prod.mk (bellAt store table 6) (Prod.mk none Sock.dunno)))))
noncomputable def n36 : Nomm := (Nomm.n7 n34 n35)
noncomputable def n37 : Nomm := (Nomm.n7 (Nomm.n10 58 (Nomm.n0 2) (Nomm.n0 1)) n36)
noncomputable def n38 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n37)
noncomputable def n39 : Nomm := (Nomm.n7 (Nomm.n10 126 (Nomm.n0 5) (Nomm.n0 1)) n38)
noncomputable def n40 : Nomm := (Nomm.n7 n33 n39)
noncomputable def n41 : Nomm := (Nomm.n7 (Nomm.n0 1) n40)
noncomputable def n42 : Nomm := (Nomm.n7 n32 n41)
noncomputable def n43 : Nomm := (Nomm.n7 n31 n42)
noncomputable def n44 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) x14)) (Nomm.n0 1))) (Nomm.n0 1)) n43)
noncomputable def n45 : Nomm := (Nomm.n7 n21 n44)
noncomputable def x490 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 7168355)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7107427)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 6714211)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 11) (C (C (A 1936945012) (C (A 5) (C (C (A 1) (A 7172963)) (C (A 0) (A 2))))) (C (A 1) (A 0)))))))))))
noncomputable def x491 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 7958643)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7040878)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7102819)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 6709603)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 6) x490)))))))))))
noncomputable def x492 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 7368040)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 6647144)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7365480)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 6644584)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 6) x491)))))))))))
noncomputable def x493 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 7369576)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 6648680)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7365736)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 6644840)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 6) x492)))))))))))
noncomputable def x494 : Noun := link_no_info% C (C (C (A 1) (A 0)) (C (A 0) (A 7))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7103843)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 6451052)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7696741)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 6) x493))))))))))
noncomputable def x495 : Noun := link_no_info% C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7237475)) (C (A 0) (A 2)))) (C (C (C (A 1) (A 0)) (C (A 0) (A 15))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 6579560)) (C (A 0) (A 2)))) (C (C (C (A 1) (A 0)) (C (A 0) (A 7))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7102836)) (C (A 0) (A 2)))) x494))))))))
noncomputable def x496 : Noun := link_no_info% C (C (A 0) (A 6)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7171433)) (C (A 0) (A 2)))) (C (C (C (A 1) (A 0)) (C (A 0) (A 7))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7761773)) (C (A 0) (A 2)))) (C (C (C (A 1) (A 0)) (C (A 0) (A 7))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 6516329)) (C (A 0) (A 2)))) x495))))))))
noncomputable def n53 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7103843)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6451052)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7696741)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7369576)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6648680)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7365736)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6644840)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7368040)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6647144)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7365480)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6644584)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7958643)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7040878)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7102819)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6709603)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7168355)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7107427)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6714211)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (Nomm.n11d 1936945012 (Nomm.n5 (Nomm.n1 (A 7172963)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (store.env 0))))))))))))))))))))
noncomputable def n54 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7102836)) (Nomm.n0 2)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 7)) n53)
noncomputable def n55 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6579560)) (Nomm.n0 2)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 7)) n54)
noncomputable def n56 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7237475)) (Nomm.n0 2)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 15)) n55)
noncomputable def n57 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6516329)) (Nomm.n0 2)) (Nomm.n1 (A 0)) n56)
noncomputable def n58 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7761773)) (Nomm.n0 2)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 7)) n57)
noncomputable def n59 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7171433)) (Nomm.n0 2)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 7)) n58)
noncomputable def n60 : Nomm := (Nomm.n7 (Nomm.n0 6) n59)
noncomputable def n61 : Nomm := (Nomm.n7 (Nomm.n0 1) n60)
noncomputable def n62 : Nomm := (Nomm.n7 (Nomm.n10 6 (Nomm.n0 6) (Nomm.n0 2)) n61)
noncomputable def n63 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 65535) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 7172963) (C (C (C (A 1) (A 0)) (C (A 0) (A 0))) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 7) x496)) (Nomm.n0 1))))) (Nomm.n0 1)) n62)
noncomputable def n64 : Nomm := (Nomm.cons n63 (Nomm.n0 1))
noncomputable def n65 : Nomm := (Nomm.n6 (Nomm.n3 (Nomm.n0 2)) (Nomm.n6 (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 2147483647) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 4094) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.has.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7561576) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 13) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 12).fol) (some (Prod.mk (bellAt store table 12) (Prod.mk none Sock.dunno)))))) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))
noncomputable def n66 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7168355)) (Nomm.n0 12)) (Nomm.n10 14 (Nomm.n7 (Nomm.cons (Nomm.n0 8190) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 58) (Nomm.n0 118)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 4).fol) (some (Prod.mk (bellAt store table 4) (Prod.mk none Sock.dunno)))))) (Nomm.n0 6)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6709603)) (Nomm.n0 12)) (Nomm.n10 14 (Nomm.n7 (Nomm.cons (Nomm.n0 8190) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 58) (Nomm.n0 118)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 4).fol) (some (Prod.mk (bellAt store table 4) (Prod.mk none Sock.dunno)))))) (Nomm.n0 6)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7368040)) (Nomm.n0 12)) (Nomm.n10 14 (Nomm.n7 (Nomm.cons (Nomm.n0 8190) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 58) (Nomm.n0 118)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 4).fol) (some (Prod.mk (bellAt store table 4) (Prod.mk none Sock.dunno)))))) (Nomm.n0 6)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6647144)) (Nomm.n0 12)) (Nomm.n10 14 (Nomm.n7 (Nomm.cons (Nomm.n0 8190) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 58) (Nomm.n0 118)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 4).fol) (some (Prod.mk (bellAt store table 4) (Prod.mk none Sock.dunno)))))) (Nomm.n0 6)) (Nomm.n11d 1936945012 (Nomm.n1 (A 0)) (Nomm.n0 6) (store.env 30))))))
noncomputable def n67 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7102819)) (Nomm.n0 12)) (Nomm.n10 14 (Nomm.n7 (Nomm.cons (Nomm.n0 8190) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 58) (Nomm.n0 118)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 4).fol) (some (Prod.mk (bellAt store table 4) (Prod.mk none Sock.dunno)))))) (Nomm.n0 6)) n66)
noncomputable def n68 : Nomm := (Nomm.n10 6 n67 (Nomm.n0 1))
noncomputable def n69 : Nomm := (Nomm.n7 (Nomm.n10 510 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 2147483647) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 4094) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.gas.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7561575) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 131071) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 7171938) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) x148)) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 21).fol) (some (Prod.mk (bellAt store table 21) (Prod.mk none Sock.dunno))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 13).fol) (some (Prod.mk (bellAt store table 13) (Prod.mk none Sock.dunno)))))) (Nomm.n10 14 (Nomm.n0 125) (Nomm.n10 6 (Nomm.cons (Nomm.n0 6) (Nomm.n0 30)) (Nomm.n0 7)))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 9).fol) (some (Prod.mk (bellAt store table 9) (Prod.mk none Sock.dunno)))))
noncomputable def n70 : Nomm := (Nomm.n7 n68 n69)
noncomputable def n71 : Nomm := (Nomm.n6 n65 (Nomm.n7 (Nomm.n10 14 (Nomm.n0 125) (Nomm.n0 7)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 9).fol) (some (Prod.mk (bellAt store table 9) (Prod.mk none Sock.dunno))))) n70)
noncomputable def n72 : Nomm := (Nomm.n7 n64 n71)
noncomputable def n73 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 28) (Nomm.n0 1)) n72)
noncomputable def x497 : Noun := link_no_info% C (C (A 6) (C (C (A 0) (A 58)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C Pill.comp.hd6e6363b4320 (C (C (A 1) (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 7368040)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 6) x29)))) (C (C (C (A 1) (A 0)) (C (A 0) (A 26))) (C (A 1) (A 0)))))) (C (A 0) (A 1))))))))) (C (A 0) (A 2))
noncomputable def x498 : Noun := link_no_info% C (C (A 8) (C (C (A 9) (C (A 25030634) (C (A 0) (A 2097151)))) (C (A 9) (C (A 2) (C (A 10) x497))))) (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 6712682)) (C (A 0) (A 118)))) (C (C (A 1) (A 0)) (C (A 5) (C (C (A 1) (A 7368042)) (C (A 0) (A 118))))))) (C (C (C (A 0) (A 238)) (C (A 0) (A 2))) (C (A 0) (A 2)))))
noncomputable def x499 : Noun := link_no_info% C (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 524287)))) (C (A 9) (C (A 702) (C (A 10) (C (C (A 6) (C (A 0) (A 59))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 1) (C (A 0) (C (A 0) (C (A 7171938) (A 0))))) (C (C (A 1) (C (A 8) x498)) (C (A 0) (A 1)))))))

attribute [link_gen] n4 n5 n6 n7 n8 n14 n15 n16 n17 n18 n19 n20 n21 n22 n23 n24 n25 n26 n27 n28
attribute [link_gen] n29 n30 n31 n32 n33 n34 n35 n36 n37 n38 n39 n40 n41 n42 n43 n44 n45 n53 n54 n55
attribute [link_gen] n56 n57 n58 n59 n60 n61 n62 n63 n64 n65 n66 n67 n68 n69 n70 n71 n72 n73

/-- The row of `s5/cut-input/$`. -/
noncomputable abbrev «s5/cut-input/$».row : Row := row0

theorem «s5/cut-input/$».row_at : table.get 0 = some «s5/cut-input/$».row := by kernel_rfl

/-- The nomm of `s5/cut-input/$`, as the dump has it. -/
noncomputable def «s5/cut-input/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 120)))) x484))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 1).fol) (some (Prod.mk (bellAt store table 1) (Prod.mk none Sock.dunno)))))))

theorem «s5/cut-input/$».nomm_eq : nommOf store table «s5/cut-input/$».row.c = «s5/cut-input/$».nomm := by kernel_rfl

/-- **The first fact of `s5/cut-input/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/cut-input/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/cut-input/$».row.k x) :
    minkR lib gul t x (store.env «s5/cut-input/$».row.f) = nommG lib gul t x «s5/cut-input/$».nomm :=
  «s5/cut-input/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/cut-input/$».row_at row0_checked gul t hx

/-- the formula of row 0: s5/cut-input/$ -/
noncomputable def formula0 : Noun := (C (A 8) (C (C (A 1) (C (A 0) (C (A 0) (A 0)))) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 120)))) x484))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))

@[link_gen] theorem bell0_formula : (bellAt store table 0).fol = formula0 := by kernel_rfl

/-- the formula of row 1: s5/cut-input/$/^0/$ -/
noncomputable def formula1 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 120)))) x484))

@[link_gen] theorem bell1_formula : (bellAt store table 1).fol = formula1 := by kernel_rfl

/-- The row of `s5/cut-input/$/^0/$`. -/
noncomputable abbrev «s5/cut-input/$/^0/$».row : Row := row1

theorem «s5/cut-input/$/^0/$».row_at : table.get 1 = some «s5/cut-input/$/^0/$».row := by kernel_rfl

/-- The nomm of `s5/cut-input/$/^0/$`, as the dump has it. -/
noncomputable def «s5/cut-input/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 120)) (Nomm.cons (Nomm.n0 60) (Nomm.cons (Nomm.n0 12) (Nomm.cons (Nomm.n0 26) (Nomm.n0 27)))) n8)

theorem «s5/cut-input/$/^0/$».nomm_eq : nommOf store table «s5/cut-input/$/^0/$».row.c = «s5/cut-input/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s5/cut-input/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/cut-input/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/cut-input/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s5/cut-input/$/^0/$».row.f) = nommG lib gul t x «s5/cut-input/$/^0/$».nomm :=
  «s5/cut-input/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/cut-input/$/^0/$».row_at row1_checked gul t hx

/-- the formula of row 12: None -/
noncomputable def formula12 : Noun := Pill.in.has.battery

@[link_gen] theorem bell12_formula : (bellAt store table 12).fol = formula12 := by kernel_rfl

/-- the formula of row 15: None -/
noncomputable def formula15 : Noun := Pill.by.put.battery

@[link_gen] theorem bell15_formula : (bellAt store table 15).fol = formula15 := by kernel_rfl

/-- The row of `s5/kept-by/$`. -/
noncomputable abbrev «s5/kept-by/$».row : Row := row2

theorem «s5/kept-by/$».row_at : table.get 2 = some «s5/kept-by/$».row := by kernel_rfl

/-- The nomm of `s5/kept-by/$`, as the dump has it. -/
noncomputable def «s5/kept-by/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 12)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 26)) (Nomm.n0 12) (Nomm.n0 0)) (Nomm.n6 (Nomm.n3 (Nomm.n0 26)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n10 26 (Nomm.n0 53) (Nomm.n10 12 (Nomm.n0 25) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1048575) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 123) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.has.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7561576) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 244) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 12).fol) (some (Prod.mk (bellAt store table 12) (Prod.mk none Sock.dunno)))))) (Nomm.cons (Nomm.n0 56) (Nomm.n0 2)) (Nomm.n0 2))) (Nomm.n0 0)))

theorem «s5/kept-by/$».nomm_eq : nommOf store table «s5/kept-by/$».row.c = «s5/kept-by/$».nomm := by kernel_rfl

/-- **The first fact of `s5/kept-by/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/kept-by/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/kept-by/$».row.k x) :
    minkR lib gul t x (store.env «s5/kept-by/$».row.f) = nommG lib gul t x «s5/kept-by/$».nomm :=
  «s5/kept-by/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/kept-by/$».row_at row2_checked gul t hx

/-- the formula of row 2: s5/kept-by/$ -/
noncomputable def formula2 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 26)))) (C (C (A 0) (A 12)) (C (A 0) (A 0))))) (C (A 6) (C (C (A 3) (C (A 0) (A 26))) (C (C (A 8) x485) (C (A 0) (A 0))))))))

@[link_gen] theorem bell2_formula : (bellAt store table 2).fol = formula2 := by kernel_rfl

/-- The row of `s5/trim-worker/$`. -/
noncomputable abbrev «s5/trim-worker/$».row : Row := row3

theorem «s5/trim-worker/$».row_at : table.get 3 = some «s5/trim-worker/$».row := by kernel_rfl

/-- The nomm of `s5/trim-worker/$`, as the dump has it. -/
noncomputable def «s5/trim-worker/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (C (A 1) (A 0)) (C (A 0) (A 0))) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) x9)) (Nomm.n0 1))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1048575) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.flop.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1886350438) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (A 0)) (C (A 7) (C (C (A 8) (C (C (A 1) (C (A 7) (C (C (A 0) (A 1)) (C (A 7) x32)))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) (C (A 0) (A 2))))))))))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31367346407694946) (C (C (A 0) (A 65535)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 243) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 18).fol) (some (Prod.mk (bellAt store table 18) (Prod.mk none Sock.dunno))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 19).fol) (some (Prod.mk (bellAt store table 19) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 30)))) (C (C (A 6) (C (C (A 0) (A 1019)) x13)) (C (A 8) x15))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 6).fol) (some (Prod.mk (bellAt store table 6) (Prod.mk none Sock.dunno))))))))))

theorem «s5/trim-worker/$».nomm_eq : nommOf store table «s5/trim-worker/$».row.c = «s5/trim-worker/$».nomm := by kernel_rfl

/-- **The first fact of `s5/trim-worker/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/trim-worker/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/trim-worker/$».row.k x) :
    minkR lib gul t x (store.env «s5/trim-worker/$».row.f) = nommG lib gul t x «s5/trim-worker/$».nomm :=
  «s5/trim-worker/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/trim-worker/$».row_at row3_checked gul t hx

/-- the formula of row 3: s5/trim-worker/$ -/
noncomputable def formula3 : Noun := (C (A 8) (C (C (A 8) (C (C (A 1) (C (C (C (A 1) (A 0)) (C (A 0) (A 0))) (A 0))) (C (C (A 1) (C (A 8) x9)) (C (A 0) (A 1))))) (C (A 8) x16)))

@[link_gen] theorem bell3_formula : (bellAt store table 3).fol = formula3 := by kernel_rfl

/-- the formula of row 6: s5/trim-worker/$/^1/$ -/
noncomputable def formula6 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 30)))) (C (C (A 6) (C (C (A 0) (A 1019)) x13)) (C (A 8) x15))))

@[link_gen] theorem bell6_formula : (bellAt store table 6).fol = formula6 := by kernel_rfl

/-- the formula of row 18: s5/bb-topo/$ -/
noncomputable def formula18 : Noun := (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (A 0)) (C (A 7) (C (C (A 8) (C (C (A 1) (C (A 7) (C (C (A 0) (A 1)) (C (A 7) x32)))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) (C (A 0) (A 2))))))))))

@[link_gen] theorem bell18_formula : (bellAt store table 18).fol = formula18 := by kernel_rfl

/-- the formula of row 19: s15/flop/$ -/
noncomputable def formula19 : Noun := Pill.flop.battery

@[link_gen] theorem bell19_formula : (bellAt store table 19).fol = formula19 := by kernel_rfl

/-- The row of `s5/trim-worker/$/^0/$`. -/
noncomputable abbrev «s5/trim-worker/$/^0/$».row : Row := row4

theorem «s5/trim-worker/$/^0/$».row_at : table.get 4 = some «s5/trim-worker/$/^0/$».row := by kernel_rfl

/-- The nomm of `s5/trim-worker/$/^0/$`, as the dump has it. -/
noncomputable def «s5/trim-worker/$/^0/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 2097151) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 250) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.get.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7628135) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 28) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 17).fol) (some (Prod.mk (bellAt store table 17) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 2)) (Nomm.n0 29) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 x8) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 5).fol) (some (Prod.mk (bellAt store table 5) (Prod.mk none Sock.dunno)))))))))

theorem «s5/trim-worker/$/^0/$».nomm_eq : nommOf store table «s5/trim-worker/$/^0/$».row.c = «s5/trim-worker/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s5/trim-worker/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/trim-worker/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/trim-worker/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s5/trim-worker/$/^0/$».row.f) = nommG lib gul t x «s5/trim-worker/$/^0/$».nomm :=
  «s5/trim-worker/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/trim-worker/$/^0/$».row_at row4_checked gul t hx

/-- the formula of row 4: s5/trim-worker/$/^0/$ -/
noncomputable def formula4 : Noun := (C (A 8) x9)

@[link_gen] theorem bell4_formula : (bellAt store table 4).fol = formula4 := by kernel_rfl

/-- the formula of row 5: s5/trim-worker/$/^0/$/^0/$ -/
noncomputable def formula5 : Noun := x8

@[link_gen] theorem bell5_formula : (bellAt store table 5).fol = formula5 := by kernel_rfl

/-- the formula of row 17: None -/
noncomputable def formula17 : Noun := Pill.by.get.battery

@[link_gen] theorem bell17_formula : (bellAt store table 17).fol = formula17 := by kernel_rfl

/-- The row of `s5/trim-worker/$/^0/$/^0/$`. -/
noncomputable abbrev «s5/trim-worker/$/^0/$/^0/$».row : Row := row5

theorem «s5/trim-worker/$/^0/$/^0/$».row_at : table.get 5 = some «s5/trim-worker/$/^0/$/^0/$».row := by kernel_rfl

/-- The nomm of `s5/trim-worker/$/^0/$/^0/$`, as the dump has it. -/
noncomputable def «s5/trim-worker/$/^0/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 125)) (Nomm.n1 (A 0)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n10 125 (Nomm.n0 251) (Nomm.n10 6 (Nomm.n4 (Nomm.n0 6)) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 5).fol) (some (Prod.mk (bellAt store table 5) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 33554431) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 125) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.has.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7561576) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 30) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 12).fol) (some (Prod.mk (bellAt store table 12) (Prod.mk none Sock.dunno)))))) (Nomm.cons (Nomm.n0 506) (Nomm.n0 2)) (Nomm.n0 2))))

theorem «s5/trim-worker/$/^0/$/^0/$».nomm_eq : nommOf store table «s5/trim-worker/$/^0/$/^0/$».row.c = «s5/trim-worker/$/^0/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s5/trim-worker/$/^0/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/trim-worker/$/^0/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/trim-worker/$/^0/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s5/trim-worker/$/^0/$/^0/$».row.f) = nommG lib gul t x «s5/trim-worker/$/^0/$/^0/$».nomm :=
  «s5/trim-worker/$/^0/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/trim-worker/$/^0/$/^0/$».row_at row5_checked gul t hx

/-- The row of `s5/trim-worker/$/^1/$`. -/
noncomputable abbrev «s5/trim-worker/$/^1/$».row : Row := row6

theorem «s5/trim-worker/$/^1/$».row_at : table.get 6 = some «s5/trim-worker/$/^1/$».row := by kernel_rfl

/-- The nomm of `s5/trim-worker/$/^1/$`, as the dump has it. -/
noncomputable def «s5/trim-worker/$/^1/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 30)) n20 n45)

theorem «s5/trim-worker/$/^1/$».nomm_eq : nommOf store table «s5/trim-worker/$/^1/$».row.c = «s5/trim-worker/$/^1/$».nomm := by kernel_rfl

/-- **The first fact of `s5/trim-worker/$/^1/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/trim-worker/$/^1/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/trim-worker/$/^1/$».row.k x) :
    minkR lib gul t x (store.env «s5/trim-worker/$/^1/$».row.f) = nommG lib gul t x «s5/trim-worker/$/^1/$».nomm :=
  «s5/trim-worker/$/^1/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/trim-worker/$/^1/$».row_at row6_checked gul t hx

/-- the formula of row 8: s5/trim-worker/$/^1/$/^1/$ -/
noncomputable def formula8 : Noun := (C (A 8) x14)

@[link_gen] theorem bell8_formula : (bellAt store table 8).fol = formula8 := by kernel_rfl

/-- the formula of row 9: s5/trim-worker/$/^1/$/^2/$ -/
noncomputable def formula9 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 14)))) (C (C (C (A 0) (A 6)) (C (A 0) (A 510))) (C (A 8) (C (C (A 0) (A 28)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 750) (C (A 0) (A 65535)))) Pill.comp.hfccb6ab58cc1)) (C (A 6) x489))))))))

@[link_gen] theorem bell9_formula : (bellAt store table 9).fol = formula9 := by kernel_rfl

/-- the formula of row 13: None -/
noncomputable def formula13 : Noun := Pill.in.gas.battery

@[link_gen] theorem bell13_formula : (bellAt store table 13).fol = formula13 := by kernel_rfl

/-- the formula of row 14: None -/
noncomputable def formula14 : Noun := Pill.by.got.battery

@[link_gen] theorem bell14_formula : (bellAt store table 14).fol = formula14 := by kernel_rfl

/-- the formula of row 16: None -/
noncomputable def formula16 : Noun := Pill.by.run.battery

@[link_gen] theorem bell16_formula : (bellAt store table 16).fol = formula16 := by kernel_rfl

/-- the formula of row 20: s15/by/key -/
noncomputable def formula20 : Noun := Pill.by.key.arm

@[link_gen] theorem bell20_formula : (bellAt store table 20).fol = formula20 := by kernel_rfl

/-- the formula of row 21: s7/get-regs/$ -/
noncomputable def formula21 : Noun := (C (A 6) x148)

@[link_gen] theorem bell21_formula : (bellAt store table 21).fol = formula21 := by kernel_rfl

/-- the formula of row 22: s15/skim/$ -/
noncomputable def formula22 : Noun := Pill.skim.battery

@[link_gen] theorem bell22_formula : (bellAt store table 22).fol = formula22 := by kernel_rfl

/-- The row of `s5/trim-worker/$/^1/$/^0/$`. -/
noncomputable abbrev «s5/trim-worker/$/^1/$/^0/$».row : Row := row7

theorem «s5/trim-worker/$/^1/$/^0/$».row_at : table.get 7 = some «s5/trim-worker/$/^1/$/^0/$».row := by kernel_rfl

/-- The nomm of `s5/trim-worker/$/^1/$/^0/$`, as the dump has it. -/
noncomputable def «s5/trim-worker/$/^1/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 268435455) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.lth.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6845548) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 14) (Nomm.n0 122)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 23).fol) (some (Prod.mk (bellAt store table 23) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 134217727) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 247) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.got.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 14).fol) (some (Prod.mk (bellAt store table 14) (Prod.mk none Sock.dunno)))))) (Nomm.n0 6))

theorem «s5/trim-worker/$/^1/$/^0/$».nomm_eq : nommOf store table «s5/trim-worker/$/^1/$/^0/$».row.c = «s5/trim-worker/$/^1/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s5/trim-worker/$/^1/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/trim-worker/$/^1/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/trim-worker/$/^1/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s5/trim-worker/$/^1/$/^0/$».row.f) = nommG lib gul t x «s5/trim-worker/$/^1/$/^0/$».nomm :=
  «s5/trim-worker/$/^1/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/trim-worker/$/^1/$/^0/$».row_at row7_checked gul t hx

/-- the formula of row 7: s5/trim-worker/$/^1/$/^0/$ -/
noncomputable def formula7 : Noun := (C (A 6) x10)

@[link_gen] theorem bell7_formula : (bellAt store table 7).fol = formula7 := by kernel_rfl

/-- the formula of row 23: s16/lth/$ -/
noncomputable def formula23 : Noun := Pill.lth.battery

@[link_gen] theorem bell23_formula : (bellAt store table 23).fol = formula23 := by kernel_rfl

/-- The row of `s5/trim-worker/$/^1/$/^1/$`. -/
noncomputable abbrev «s5/trim-worker/$/^1/$/^1/$».row : Row := row8

theorem «s5/trim-worker/$/^1/$/^1/$».row_at : table.get 8 = some «s5/trim-worker/$/^1/$/^1/$».row := by kernel_rfl

/-- The nomm of `s5/trim-worker/$/^1/$/^1/$`, as the dump has it. -/
noncomputable def «s5/trim-worker/$/^1/$/^1/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 134217727) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 32755) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.got.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 29) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 14).fol) (some (Prod.mk (bellAt store table 14) (Prod.mk none Sock.dunno)))))) (Nomm.n0 2)) (Nomm.n0 1)) (Nomm.n10 2 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4095) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 26)))) (C (C (A 0) (A 12)) (C (A 0) (A 0))))) (C (A 6) (C (C (A 3) (C (A 0) (A 26))) (C (C (A 8) x485) (C (A 0) (A 0))))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 60) (Nomm.cons (Nomm.n0 6) (Nomm.n0 510))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno)))))) (Nomm.n0 14)))

theorem «s5/trim-worker/$/^1/$/^1/$».nomm_eq : nommOf store table «s5/trim-worker/$/^1/$/^1/$».row.c = «s5/trim-worker/$/^1/$/^1/$».nomm := by kernel_rfl

/-- **The first fact of `s5/trim-worker/$/^1/$/^1/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/trim-worker/$/^1/$/^1/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/trim-worker/$/^1/$/^1/$».row.k x) :
    minkR lib gul t x (store.env «s5/trim-worker/$/^1/$/^1/$».row.f) = nommG lib gul t x «s5/trim-worker/$/^1/$/^1/$».nomm :=
  «s5/trim-worker/$/^1/$/^1/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/trim-worker/$/^1/$/^1/$».row_at row8_checked gul t hx

/-- The row of `s5/trim-worker/$/^1/$/^2/$`. -/
noncomputable abbrev «s5/trim-worker/$/^1/$/^2/$».row : Row := row9

theorem «s5/trim-worker/$/^1/$/^2/$».row_at : table.get 9 = some «s5/trim-worker/$/^1/$/^2/$».row := by kernel_rfl

/-- The nomm of `s5/trim-worker/$/^1/$/^2/$`, as the dump has it. -/
noncomputable def «s5/trim-worker/$/^1/$/^2/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 14)) (Nomm.cons (Nomm.n0 6) (Nomm.n0 510)) n73)

theorem «s5/trim-worker/$/^1/$/^2/$».nomm_eq : nommOf store table «s5/trim-worker/$/^1/$/^2/$».row.c = «s5/trim-worker/$/^1/$/^2/$».nomm := by kernel_rfl

/-- **The first fact of `s5/trim-worker/$/^1/$/^2/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/trim-worker/$/^1/$/^2/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/trim-worker/$/^1/$/^2/$».row.k x) :
    minkR lib gul t x (store.env «s5/trim-worker/$/^1/$/^2/$».row.f) = nommG lib gul t x «s5/trim-worker/$/^1/$/^2/$».nomm :=
  «s5/trim-worker/$/^1/$/^2/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/trim-worker/$/^1/$/^2/$».row_at row9_checked gul t hx

/-- The row of `s5/worker-edges/$`. -/
noncomputable abbrev «s5/worker-edges/$».row : Row := row10

theorem «s5/worker-edges/$».row_at : table.get 10 = some «s5/worker-edges/$».row := by kernel_rfl

/-- The nomm of `s5/worker-edges/$`, as the dump has it. -/
noncomputable def «s5/worker-edges/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 524287) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.zing.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1735289210) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 524287) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 15)) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.turn.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1852994932) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 524287) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 59) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 24).fol) (some (Prod.mk (bellAt store table 24) (Prod.mk none Sock.dunno))))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 7171938) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) x498)) (Nomm.n0 1))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 25).fol) (some (Prod.mk (bellAt store table 25) (Prod.mk none Sock.dunno))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 26).fol) (some (Prod.mk (bellAt store table 26) (Prod.mk none Sock.dunno))))))

theorem «s5/worker-edges/$».nomm_eq : nommOf store table «s5/worker-edges/$».row.c = «s5/worker-edges/$».nomm := by kernel_rfl

/-- **The first fact of `s5/worker-edges/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/worker-edges/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/worker-edges/$».row.k x) :
    minkR lib gul t x (store.env «s5/worker-edges/$».row.f) = nommG lib gul t x «s5/worker-edges/$».nomm :=
  «s5/worker-edges/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/worker-edges/$».row_at row10_checked gul t hx

/-- the formula of row 10: s5/worker-edges/$ -/
noncomputable def formula10 : Noun := (C (A 8) (C (C (A 9) (C (A 1564410) (C (A 0) (A 524287)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 782206) (C (A 0) (A 524287)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) x499) (C (A 0) (A 2))))))))))) (C (A 0) (A 2))))))))

@[link_gen] theorem bell10_formula : (bellAt store table 10).fol = formula10 := by kernel_rfl

/-- the formula of row 24: s15/by/val -/
noncomputable def formula24 : Noun := (C (A 8) x230)

@[link_gen] theorem bell24_formula : (bellAt store table 24).fol = formula24 := by kernel_rfl

/-- the formula of row 25: s15/turn/$ -/
noncomputable def formula25 : Noun := Pill.turn.battery

@[link_gen] theorem bell25_formula : (bellAt store table 25).fol = formula25 := by kernel_rfl

/-- the formula of row 26: s15/zing/$ -/
noncomputable def formula26 : Noun := Pill.zing.battery

@[link_gen] theorem bell26_formula : (bellAt store table 26).fol = formula26 := by kernel_rfl

/-- The row of `s5/worker-edges/$/^0/$`. -/
noncomputable abbrev «s5/worker-edges/$/^0/$».row : Row := row11

theorem «s5/worker-edges/$/^0/$».row_at : table.get 11 = some «s5/worker-edges/$/^0/$».row := by kernel_rfl

/-- The nomm of `s5/worker-edges/$/^0/$`, as the dump has it. -/
noncomputable def «s5/worker-edges/$/^0/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 2097151) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 15)) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.murn.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1852994925) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 58) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 7172963) (C (C (C (A 1) (A 0)) (C (A 0) (A 0))) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 7368040)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 6) x29)))) (C (C (C (A 1) (A 0)) (C (A 0) (A 26))) (C (A 1) (A 0)))))) (Nomm.n0 1))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 27).fol) (some (Prod.mk (bellAt store table 27) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6712682)) (Nomm.n0 118)) (Nomm.n1 (A 0)) (Nomm.n5 (Nomm.n1 (A 7368042)) (Nomm.n0 118))) (Nomm.cons (Nomm.n0 238) (Nomm.n0 2)) (Nomm.n0 2)))

theorem «s5/worker-edges/$/^0/$».nomm_eq : nommOf store table «s5/worker-edges/$/^0/$».row.c = «s5/worker-edges/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s5/worker-edges/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/worker-edges/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/worker-edges/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s5/worker-edges/$/^0/$».row.f) = nommG lib gul t x «s5/worker-edges/$/^0/$».nomm :=
  «s5/worker-edges/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/worker-edges/$/^0/$».row_at row11_checked gul t hx

/-- the formula of row 11: s5/worker-edges/$/^0/$ -/
noncomputable def formula11 : Noun := (C (A 8) x498)

@[link_gen] theorem bell11_formula : (bellAt store table 11).fol = formula11 := by kernel_rfl

/-- the formula of row 27: s15/murn/$ -/
noncomputable def formula27 : Noun := Pill.murn.battery

@[link_gen] theorem bell27_formula : (bellAt store table 27).fol = formula27 := by kernel_rfl

end Gen.TrimWorker
end Link
end Formalization
