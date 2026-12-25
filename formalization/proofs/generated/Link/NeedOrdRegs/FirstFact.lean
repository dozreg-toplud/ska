import proofs.generated.Link.NeedOrdRegs.Checked
import proofs.Link.Checker.Attr

/-
The first fact of each arm of this table (`ARM.runs_nomm`): `+mink` on the arm's formula in the pill returns what the
Lean evaluator of nomm returns on the arm's nomm.  It follows from the row's check by the theorem of the checker.
Arms: s6/need-ord-regs/$/^0/$ s6/need-ord-regs/$ s6/uni-need-ord/$+ s6/msg-need-ord/$+ s6/msg-need-ord-fix-aware/$+ s6/msg-need-ord-kept/$+ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.NeedOrdRegs

open Nock

open SkaModel

noncomputable def n0 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 2097151) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.gth.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6845543) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 14) (Nomm.n1 (A 6))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 13).fol) (some (Prod.mk (bellAt store table 13) (Prod.mk none Sock.dunno))))))
noncomputable def n1 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 120)) (Nomm.n0 6) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 120)) (Nomm.n4 (Nomm.n0 6)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 120)) (Nomm.n7 (Nomm.n10 60 (Nomm.n0 243) (Nomm.n10 6 (Nomm.n7 (Nomm.n10 60 (Nomm.n0 242) (Nomm.n10 6 (Nomm.n4 (Nomm.n0 6)) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno))))) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno))))) (Nomm.n6 (Nomm.n3 (Nomm.n0 120)) (Nomm.n7 (Nomm.n10 60 (Nomm.n0 121) (Nomm.n10 6 (Nomm.n7 (Nomm.n10 60 (Nomm.n0 120) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno))))) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno))))) (Nomm.n11d 1936945012 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 120)) (Nomm.n7 (Nomm.n10 60 (Nomm.n0 243) (Nomm.n10 6 (Nomm.n7 (Nomm.n10 60 (Nomm.n0 242) (Nomm.n10 6 (Nomm.n4 (Nomm.n0 6)) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno))))) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno))))) (store.env 552))))))
noncomputable def x407 : Noun := link_no_info% C (C (A 3) (C (A 0) (A 120))) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 60) (C (A 0) (A 121))) (C (A 10) (C (C (A 6) (C (A 9) (C (A 2) (C (A 10) (C (C (A 60) (C (A 0) (A 120))) (C (A 0) (A 1))))))) (C (A 0) (A 1)))))))) (C (A 11) (C (C (A 1936945012) (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 120))))) Pill.nh8d528f5da0f4)))
noncomputable def x408 : Noun := link_no_info% C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 120)))) (C (C (A 0) (A 6)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 120)))) (C (C (A 4) (C (A 0) (A 6))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 120)))) (C Pill.nh8d528f5da0f4 (C (A 6) x407)))))))))
noncomputable def x409 : Noun := link_no_info% C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 12)) (C (A 0) (A 4)))) (C (A 0) (A 7)))))))) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 13)) (C (A 0) (A 5)))) (C (A 0) (A 7)))))))))) (C (A 0) (A 2))))
noncomputable def n5 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 24)) (Nomm.n6 (Nomm.n3 (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 86) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) Pill.nh1039f6d1c8a4)) (C (A 7) (C (C (A 0) (A 3)) Pill.nhb7de75ab941a)))) (C (A 0) (A 2))))))))) (some (Prod.mk (bellAt store table 11) (Prod.mk (some (A 0)) Sock.dunno)))) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 24)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))) (Nomm.n7 (Nomm.cons (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 24)) (Nomm.n7 (Nomm.n0 12) (Nomm.cons (Nomm.n0 6) (Nomm.n0 7))) (Nomm.n11d 1936945012 (Nomm.n3 (Nomm.n0 24)) (Nomm.n0 12) (store.env 31))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 58)) (Nomm.n7 (Nomm.n0 29) (Nomm.cons (Nomm.n0 6) (Nomm.n0 7))) (Nomm.n11d 1936945012 (Nomm.n3 (Nomm.n0 58)) (Nomm.n0 29) (store.env 21))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 86) (C (A 0) (A 31)))) (C (A 9) x409)))) (some (Prod.mk (bellAt store table 9) (Prod.mk (some (A 0)) Sock.dunno)))) (Nomm.n0 1)) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 4)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 4)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))) (Nomm.n1 (C (A 1936287860) (A 0))) (Nomm.cons (Nomm.n1 (A 1752461154)) (Nomm.n6 (Nomm.n3 (Nomm.n0 4)) (Nomm.n0 2) (Nomm.n7 (Nomm.n0 2) (Nomm.cons (Nomm.n0 6) (Nomm.n0 7))))))))) (Nomm.n0 0)))
noncomputable def n6 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 26)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 24)) (Nomm.n0 12) (Nomm.n11d 1936945012 (Nomm.n3 (Nomm.n0 24)) (Nomm.cons (Nomm.n1 (A 1752461154)) (Nomm.n0 12)) (store.env 671))) n5)
noncomputable def n7 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 24)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 26)) (Nomm.n0 13) (Nomm.n6 (Nomm.n3 (Nomm.n0 26)) (Nomm.cons (Nomm.n1 (A 1752461154)) (Nomm.n0 13)) (Nomm.n0 0))) n6)
noncomputable def n8 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 24)) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 26))) (Nomm.n0 13) (Nomm.n11d 1936945012 (Nomm.n3 (Nomm.n0 26)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 86) (C (A 0) (A 7)))) Pill.nh2bc75d7e5a60))) (some (Prod.mk (bellAt store table 12) (Prod.mk (some (A 0)) Sock.dunno)))) (store.env 656))) n7)
noncomputable def n9 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 26)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 24)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (C (C (A 1) (A 7889260)) (C Pill.nheacabe13a494 Pill.nha0ed403a9f57))) (some (Prod.mk (bellAt store table 10) (Prod.mk (some (A 0)) Sock.dunno)))) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 13) (Nomm.n0 12)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno)))))) n8)
noncomputable def n10 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 26)) (Nomm.n0 12) n9)
noncomputable def n11 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n0 13) n10)
noncomputable def x410 : Noun := link_no_info% C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 26)))) (C (C (A 1) (A 0)) (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 26))))))) (C (C (A 0) (A 13)) (C (A 11) (C (C (A 1936945012) (C (A 3) (C (A 0) (A 26)))) (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) (C (A 8) (C (C (A 9) (C (A 86) (C (A 0) (A 7)))) Pill.nh2bc75d7e5a60)))))))
noncomputable def x411 : Noun := link_no_info% C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 4)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 4)))) (C (C (A 1) (A 0)) (C (A 1) (A 1)))))))) (C (C (A 1) (C (A 1936287860) (A 0))) (C (C (A 1) (A 1752461154)) (C (A 6) (C (C (A 3) (C (A 0) (A 4))) (C (C (A 0) (A 2)) (C (A 7) (C (C (A 0) (A 2)) (C (C (A 0) (A 6)) (C (A 0) (A 7))))))))))
noncomputable def x412 : Noun := link_no_info% C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 58)))) (C (C (A 7) (C (C (A 0) (A 29)) (C (C (A 0) (A 6)) (C (A 0) (A 7))))) (C (A 11) (C (C (A 1936945012) (C (A 3) (C (A 0) (A 58)))) (C (A 0) (A 29))))))) (C (A 8) (C (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) (C (A 8) (C (C (A 9) (C (A 86) (C (A 0) (A 31)))) (C (A 9) x409))))) (C (A 6) x411)))
noncomputable def x413 : Noun := link_no_info% C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 24)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 26)))) (C (C (A 1) (A 0)) (C (A 1) (A 1)))))))) (C (C (A 8) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 24)))) (C (C (A 7) (C (C (A 0) (A 12)) (C (C (A 0) (A 6)) (C (A 0) (A 7))))) (C (A 11) (C (C (A 1936945012) (C (A 3) (C (A 0) (A 24)))) (C (A 0) (A 12))))))) (C (A 8) x412))) (C (A 0) (A 0)))
noncomputable def x414 : Noun := link_no_info% C (C (A 6) (C (C (A 3) (C (A 0) (A 24))) (C (C (A 6) (C (C (A 3) (C (A 0) (A 26))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) (C (A 8) (C (C (A 9) (C (A 86) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) Pill.nh1039f6d1c8a4)) (C (A 7) (C (C (A 0) (A 3)) Pill.nhb7de75ab941a)))) (C (A 0) (A 2)))))))))) (C (A 6) x413))
noncomputable def x415 : Noun := link_no_info% C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 26)))) (C (C (A 0) (A 13)) (C (A 6) (C (C (A 3) (C (A 0) (A 26))) (C (C (C (A 1) (A 1752461154)) (C (A 0) (A 13))) (C (A 0) (A 0)))))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 26)))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 24)))) (C (C (A 0) (A 12)) (C (A 11) (C (C (A 1936945012) (C (A 3) (C (A 0) (A 24)))) (C (C (A 1) (A 1752461154)) (C (A 0) (A 12)))))))) (C (A 6) x414))))
noncomputable def x416 : Noun := link_no_info% C (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 24)))) (C (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) (C (C (A 1) (A 7889260)) (C Pill.nheacabe13a494 Pill.nha0ed403a9f57)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 13)) (C (A 0) (A 12)))) (C (A 0) (A 1))))))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 24)))) (C (C (A 6) x410) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 24)))) x415)))))
noncomputable def x417 : Noun := link_no_info% C (C (A 5) (C (C (A 0) (A 12)) (C (A 0) (A 13)))) (C (C (A 0) (A 12)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 24)))) (C (C (A 0) (A 13)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 26)))) (C (C (A 0) (A 12)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 26)))) x416)))))))))
noncomputable def x418 : Noun := link_no_info% C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (C (A 1701736302) (A 0))))) (C (C (A 0) (A 58)) (C (A 0) (A 59))))) (C (A 0) (A 2)))))))))) (C (A 0) (A 28)))) (C (A 0) (A 2)))))
noncomputable def x419 : Noun := link_no_info% C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (C (A 1701736302) (A 0))))) (C (C (A 0) (A 28)) (C (A 0) (A 59))))) (C (A 0) (A 2)))))))))) (C (A 0) (A 58)))) (C (A 0) (A 2)))))
noncomputable def x420 : Noun := link_no_info% C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 24)))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 52)))) (C (C (C (A 1) (A 7889260)) Pill.nh9acbb8645f24) (C (A 8) (C (C (A 9) (C (A 1396) (C (A 0) (A 7)))) x418))))) (C (A 8) (C (C (A 9) (C (A 1396) (C (A 0) (A 7)))) x419))))
noncomputable def x421 : Noun := link_no_info% C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 248)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 250)))) (C (C (A 1) (A 0)) (C (A 1) (A 1)))))))) (C (C (C (A 1) (A 1752461154)) (C (C (A 0) (A 6)) (C (A 0) (A 2)))) (C (A 8) (C (C (A 9) (C (A 86) (C (A 0) (A 255)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (C (A 0) (A 6)) (C (A 0) (A 2)))))) (C (A 0) (A 2)))))))))
noncomputable def x422 : Noun := link_no_info% C (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 348) (C (A 0) (A 511)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 6)) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 24406) (C (A 0) (A 511)))))))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 24406) (C (A 0) (A 511))))))
noncomputable def x423 : Noun := link_no_info% C (C (A 8) (C (C (A 0) (A 31)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (C (A 1701736302) (A 0))))) (C (C (A 0) (A 14)) (C (A 0) (A 2039))))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 6) x421) (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 75) (C (A 0) (A 33554431)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) x422) (C (A 0) (A 2)))))))) (C (C (A 1) (C (A 1936287860) (A 0))) (C (A 0) (A 2)))))))
noncomputable def x424 : Noun := link_no_info% C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 26)))) (C (C (A 0) (A 55)) (C (A 6) (C (C (A 3) (C (A 0) (A 26))) (C (C (A 0) (A 27)) (C (A 0) (A 0)))))))) (C (A 8) (C (C (A 8) (C (C (A 0) (A 15)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (C (A 1701736302) (A 0))))) (C (C (A 0) (A 14)) (C (A 0) (A 1014))))) (C (A 0) (A 2)))))))) (C (A 8) x423)))
noncomputable def x425 : Noun := link_no_info% C (C (A 6) (C Pill.nh87558aa0e3e1 (C (C (C (A 0) (A 12)) (C (A 0) (A 26))) (C (C (A 0) (A 26)) (C (A 0) (A 12)))))) (C (A 8) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 10)))) (C (C (A 0) (A 22)) (C (A 6) (C (C (A 3) (C (A 0) (A 10))) (C (C (A 0) (A 10)) (C (A 0) (A 0)))))))) (C (A 8) x424)))
noncomputable def x426 : Noun := link_no_info% C (C (A 6) (C Pill.nh87558aa0e3e1 (C (C (A 6) (C Pill.nhf03fc1503e0a (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 1) (C (A 1936287860) (A 0))) (C (A 6) (C (C (A 6) (C Pill.nh1864067e8004 (C (C (A 6) (C Pill.nh7e2345d7b353 (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 1) (C (A 1936287860) (A 0))) (C (A 6) (C Pill.nh7e2345d7b353 (C (C (A 8) x425) Pill.nh9633b01e5f36)))))))
noncomputable def n29 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 114) (Nomm.cons (Nomm.n0 234) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.ca.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 24931) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 1)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ca.hed.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6579560) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 59) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n0 6) (Nomm.n0 12)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 5).fol) (some (Prod.mk (bellAt store table 5) (Prod.mk none Sock.dunno))))))
noncomputable def n30 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 115) (Nomm.cons (Nomm.n0 235) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.ca.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 24931) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 1)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ca.tel.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7103860) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 59) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n0 6) (Nomm.n0 13)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 5).fol) (some (Prod.mk (bellAt store table 5) (Prod.mk none Sock.dunno))))))
noncomputable def n31 : Nomm := (Nomm.cons n29 n30)
noncomputable def n32 : Nomm := (Nomm.cons (Nomm.n1 (A 1752461154)) n31)
noncomputable def n33 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 114) (Nomm.cons (Nomm.n0 116) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.ca.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 24931) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 1)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ca.hed.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6579560) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 59) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n0 6) (Nomm.n0 12)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 5).fol) (some (Prod.mk (bellAt store table 5) (Prod.mk none Sock.dunno))))))
noncomputable def n34 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 115) (Nomm.cons (Nomm.n0 117) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.ca.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 24931) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 1)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ca.tel.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7103860) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 59) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n0 6) (Nomm.n0 13)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 5).fol) (some (Prod.mk (bellAt store table 5) (Prod.mk none Sock.dunno))))))
noncomputable def n35 : Nomm := (Nomm.cons n33 n34)
noncomputable def n36 : Nomm := (Nomm.cons (Nomm.n1 (A 1752461154)) n35)
noncomputable def n37 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 52)) n32 n36)
noncomputable def n38 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 56) (Nomm.cons (Nomm.n0 234) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.ca.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 24931) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 1)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ca.hed.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6579560) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 59) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n0 6) (Nomm.n0 12)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 5).fol) (some (Prod.mk (bellAt store table 5) (Prod.mk none Sock.dunno))))))
noncomputable def n39 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 57) (Nomm.cons (Nomm.n0 235) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.ca.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 24931) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 1)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ca.tel.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7103860) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 59) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n0 6) (Nomm.n0 13)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 5).fol) (some (Prod.mk (bellAt store table 5) (Prod.mk none Sock.dunno))))))
noncomputable def n40 : Nomm := (Nomm.cons n38 n39)
noncomputable def n41 : Nomm := (Nomm.cons (Nomm.n1 (A 1752461154)) n40)
noncomputable def n42 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 56) (Nomm.cons (Nomm.n0 116) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.ca.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 24931) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 1)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ca.hed.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6579560) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 59) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n0 6) (Nomm.n0 12)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 5).fol) (some (Prod.mk (bellAt store table 5) (Prod.mk none Sock.dunno))))))
noncomputable def n43 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 57) (Nomm.cons (Nomm.n0 117) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.ca.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 24931) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 1)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ca.tel.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7103860) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 59) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n0 6) (Nomm.n0 13)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 5).fol) (some (Prod.mk (bellAt store table 5) (Prod.mk none Sock.dunno))))))
noncomputable def n44 : Nomm := (Nomm.cons n42 n43)
noncomputable def n45 : Nomm := (Nomm.n7 (Nomm.n0 3) n44)
noncomputable def n46 : Nomm := (Nomm.n10 6 n45 (Nomm.n0 2))
noncomputable def n47 : Nomm := (Nomm.n7 n46 (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.cons (Nomm.n0 12) (Nomm.n0 13)))))
noncomputable def n48 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 0)) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 24)))) (C Pill.nhc0c1273e0a1d (C (A 1) (A 1))))) (C (C (A 1) (C (A 1701736302) (A 0))) (C (C (A 0) (A 12)) (C (A 0) (A 13))))))) (Nomm.n0 1))))) (Nomm.n0 1)) n47)
noncomputable def n49 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 52)) n41 n48)
noncomputable def x427 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 12)))) (C (C (A 1) (C (A 1701736302) (A 0))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 12)))) (C (C (A 0) (A 26)) (C (A 6) (C (C (A 3) (C (A 0) (A 12))) (C (C (A 0) (A 12)) (C (A 11) (C (C (A 1936945012) (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 12))))) (C (A 0) (A 26)))))))))))
noncomputable def x428 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 12)))) (C (C (A 1) (C (A 1701736302) (A 0))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 12)))) (C (C (A 0) (A 27)) (C (A 6) (C (C (A 3) (C (A 0) (A 12))) (C (C (A 0) (A 13)) (C (A 11) (C (C (A 1936945012) (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 12))))) (C (A 0) (A 27)))))))))))
noncomputable def n52 : Nomm := (Nomm.n10 6 (Nomm.cons (Nomm.n0 114) (Nomm.cons (Nomm.n0 234) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 12)))) (C (C (A 1) (C (A 1701736302) (A 0))) (C (A 6) x427))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 118) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 12)) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 12)) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 12)) (Nomm.n0 26) (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n0 12) (Nomm.n11d 1936945012 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 12)) (Nomm.n0 26) (store.env 23)))))))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.ca.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 24931) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 1)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ca.hed.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6579560) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 119) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n0 6) (Nomm.n0 12))))))))) (Nomm.n0 2))
noncomputable def n53 : Nomm := (Nomm.n7 n52 (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 4).fol) (some (Prod.mk (bellAt store table 4) (Prod.mk none Sock.dunno)))))
noncomputable def n54 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) n53)
noncomputable def n55 : Nomm := (Nomm.n10 6 (Nomm.cons (Nomm.n0 115) (Nomm.cons (Nomm.n0 235) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 12)))) (C (C (A 1) (C (A 1701736302) (A 0))) (C (A 6) x428))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 118) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 12)) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 12)) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 12)) (Nomm.n0 27) (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n0 13) (Nomm.n11d 1936945012 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 12)) (Nomm.n0 27) (store.env 37)))))))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.ca.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 24931) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 1)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ca.tel.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7103860) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 119) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n0 6) (Nomm.n0 13))))))))) (Nomm.n0 2))
noncomputable def n56 : Nomm := (Nomm.n7 n55 (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 4).fol) (some (Prod.mk (bellAt store table 4) (Prod.mk none Sock.dunno)))))
noncomputable def n57 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) n56)
noncomputable def n58 : Nomm := (Nomm.cons n54 n57)
noncomputable def n59 : Nomm := (Nomm.cons (Nomm.n1 (A 7889260)) n58)
noncomputable def n60 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1701736302) (A 0)) (C (A 1701736302) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) x417)) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31086843545587956346266414709) (C (C (A 0) (A 32767)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (C (A 1701736302) (A 0)))) (Nomm.cons (Nomm.n0 58) (Nomm.cons (Nomm.n0 118) (Nomm.n0 119)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 4).fol) (some (Prod.mk (bellAt store table 4) (Prod.mk none Sock.dunno))))))) (Nomm.n0 28)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno))))))
noncomputable def n61 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 52)) n59 n60)
noncomputable def n62 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1701736302) (A 0)) (C (A 1701736302) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) x417)) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31086843545587956346266414709) (C (C (A 0) (A 32767)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (C (A 1701736302) (A 0)))) (Nomm.cons (Nomm.n0 28) (Nomm.cons (Nomm.n0 118) (Nomm.n0 119)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 4).fol) (some (Prod.mk (bellAt store table 4) (Prod.mk none Sock.dunno))))))) (Nomm.n0 58)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno))))))
noncomputable def n63 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 24)) n61 n62)
noncomputable def n64 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1701736302) (A 0)) (C (C (A 1701736302) (A 0)) (A 1)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 0) (A 12)) (C (A 0) (A 26)))) (C (C (A 0) (A 12)) (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) (C (A 6) (C Pill.nh83189edbb534 (C x420 (C (A 6) x426)))))))))))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31086843545587956346266284909) (C (C (A 0) (A 32767)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 28) (Nomm.cons (Nomm.n0 58) (Nomm.n0 119))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 3).fol) (some (Prod.mk (bellAt store table 3) (Prod.mk none Sock.dunno))))))
noncomputable def n65 : Nomm := (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 12)))) (C (C (A 1) (C (A 1701736302) (A 0))) (C (A 6) x427))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 60) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 12)) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 12)) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 12)) (Nomm.n0 26) (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n0 12) (Nomm.n11d 1936945012 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 12)) (Nomm.n0 26) (store.env 23))))))))))
noncomputable def n66 : Nomm := (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 12)))) (C (C (A 1) (C (A 1701736302) (A 0))) (C (A 6) x427))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 122) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 12)) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 12)) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 12)) (Nomm.n0 26) (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n0 12) (Nomm.n11d 1936945012 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 12)) (Nomm.n0 26) (store.env 23))))))))))
noncomputable def n67 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 12)))) (C (C (A 1) (C (A 1701736302) (A 0))) (C (A 6) x427))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 246) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 12)) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 12)) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 12)) (Nomm.n0 26) (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n0 12) (Nomm.n11d 1936945012 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 12)) (Nomm.n0 26) (store.env 23)))))))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 511) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.ca.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 24931) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 1)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ca.hed.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6579560) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 247) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n0 6) (Nomm.n0 12)))))))
noncomputable def n68 : Nomm := (Nomm.cons n66 n67)
noncomputable def n69 : Nomm := (Nomm.cons n65 n68)
noncomputable def n70 : Nomm := (Nomm.n10 6 n69 (Nomm.n0 2))
noncomputable def n71 : Nomm := (Nomm.n7 n70 (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 4).fol) (some (Prod.mk (bellAt store table 4) (Prod.mk none Sock.dunno)))))
noncomputable def n72 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 3) (Nomm.n0 1)) n71)
noncomputable def n73 : Nomm := (Nomm.n7 (Nomm.n0 3) n72)
noncomputable def n74 : Nomm := (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 12)))) (C (C (A 1) (C (A 1701736302) (A 0))) (C (A 6) x428))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 60) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 12)) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 12)) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 12)) (Nomm.n0 27) (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n0 13) (Nomm.n11d 1936945012 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 12)) (Nomm.n0 27) (store.env 37))))))))))
noncomputable def n75 : Nomm := (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 12)))) (C (C (A 1) (C (A 1701736302) (A 0))) (C (A 6) x428))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 122) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 12)) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 12)) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 12)) (Nomm.n0 27) (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n0 13) (Nomm.n11d 1936945012 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 12)) (Nomm.n0 27) (store.env 37))))))))))
noncomputable def n76 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 12)))) (C (C (A 1) (C (A 1701736302) (A 0))) (C (A 6) x428))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 246) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 12)) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 12)) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 12)) (Nomm.n0 27) (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n0 13) (Nomm.n11d 1936945012 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 12)) (Nomm.n0 27) (store.env 37)))))))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 511) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.ca.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 24931) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 1)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ca.tel.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7103860) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 247) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n0 6) (Nomm.n0 13)))))))
noncomputable def n77 : Nomm := (Nomm.cons n75 n76)
noncomputable def n78 : Nomm := (Nomm.cons n74 n77)
noncomputable def n79 : Nomm := (Nomm.n10 6 n78 (Nomm.n0 2))
noncomputable def n80 : Nomm := (Nomm.n7 n79 (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 4).fol) (some (Prod.mk (bellAt store table 4) (Prod.mk none Sock.dunno)))))
noncomputable def n81 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 3) (Nomm.n0 1)) n80)
noncomputable def n82 : Nomm := (Nomm.n7 (Nomm.n0 3) n81)
noncomputable def n83 : Nomm := (Nomm.cons n73 n82)
noncomputable def n84 : Nomm := (Nomm.n10 6 n83 (Nomm.n0 2))
noncomputable def n85 : Nomm := (Nomm.n7 n84 (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.cons (Nomm.n0 12) (Nomm.n0 13)))))
noncomputable def n86 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 0)) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 24)))) (C Pill.nhc0c1273e0a1d (C (A 1) (A 1))))) (C (C (A 1) (C (A 1701736302) (A 0))) (C (C (A 0) (A 12)) (C (A 0) (A 13))))))) (Nomm.n0 1))))) (Nomm.n0 1)) n85)
noncomputable def n87 : Nomm := (Nomm.cons n86 (Nomm.n0 1))
noncomputable def n88 : Nomm := (Nomm.n7 n87 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 4)) (Nomm.n6 (Nomm.n0 6) (Nomm.n1 (C (A 1936287860) (A 0))) (Nomm.n1 (C (A 1701736302) (A 0)))) (Nomm.n11d 1936945012 (Nomm.n3 (Nomm.n0 4)) (Nomm.n6 (Nomm.n0 6) (Nomm.cons (Nomm.n1 (A 1752461154)) (Nomm.n0 2)) (Nomm.n0 2)) (store.env 1126))))
noncomputable def n89 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 24)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 52)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 24)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 52)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))))) (Nomm.n0 1)) n88)
noncomputable def n90 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 52)) (Nomm.n6 (Nomm.n5 (Nomm.n0 12) (Nomm.n0 54)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n0 12) n89)
noncomputable def n91 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n6 (Nomm.n5 (Nomm.n0 26) (Nomm.n0 54)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n0 26) n90)
noncomputable def n92 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 108)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 108)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 108)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))))) n64 n91)
noncomputable def n93 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 24)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 52)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))) n63 n92)
noncomputable def n94 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n0 12) (Nomm.n0 26)) (Nomm.n0 12) n93)
noncomputable def n95 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 114) (Nomm.cons (Nomm.n0 234) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.ca.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 24931) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 1)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ca.hed.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6579560) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 59) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n0 6) (Nomm.n0 12)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 3).fol) (some (Prod.mk (bellAt store table 3) (Prod.mk none Sock.dunno))))))
noncomputable def n96 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 115) (Nomm.cons (Nomm.n0 235) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.ca.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 24931) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 1)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ca.tel.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7103860) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 59) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n0 6) (Nomm.n0 13)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 3).fol) (some (Prod.mk (bellAt store table 3) (Prod.mk none Sock.dunno))))))
noncomputable def n97 : Nomm := (Nomm.cons n95 n96)
noncomputable def n98 : Nomm := (Nomm.cons (Nomm.n1 (A 7889260)) n97)
noncomputable def n99 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1701736302) (A 0)) (C (A 1701736302) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) x417)) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31086843545587956346266414709) (C (C (A 0) (A 32767)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (C (A 1701736302) (A 0)))) (Nomm.cons (Nomm.n0 58) (Nomm.n0 59))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 3).fol) (some (Prod.mk (bellAt store table 3) (Prod.mk none Sock.dunno))))))) (Nomm.n0 28)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno))))))
noncomputable def n100 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 52)) n98 n99)
noncomputable def n101 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1701736302) (A 0)) (C (A 1701736302) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) x417)) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31086843545587956346266414709) (C (C (A 0) (A 32767)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (C (A 1701736302) (A 0)))) (Nomm.cons (Nomm.n0 28) (Nomm.n0 59))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 3).fol) (some (Prod.mk (bellAt store table 3) (Prod.mk none Sock.dunno))))))) (Nomm.n0 58)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno))))))
noncomputable def n102 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 24)) n100 n101)
noncomputable def n103 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 24)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 52)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 52)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))
noncomputable def n104 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 27)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 24)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 52)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 52)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))
noncomputable def n105 : Nomm := (Nomm.cons (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 248)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 250)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))) (Nomm.cons (Nomm.n1 (A 1752461154)) (Nomm.cons (Nomm.n0 6) (Nomm.n0 2))) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 0)) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 24)))) (C Pill.nhc0c1273e0a1d (C (A 1) (A 1))))) (C (C (A 1) (C (A 1701736302) (A 0))) (C (C (A 0) (A 12)) (C (A 0) (A 13))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n0 6) (Nomm.n0 2))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.cons (Nomm.n0 12) (Nomm.n0 13))))))) (Nomm.n0 1))
noncomputable def n106 : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 33554431) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.gth.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6845543) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 511) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1701736302) (A 0)) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 75) (C (A 0) (A 2097151)))) Pill.nhbb4dccd22cce)) (C (C (A 0) (A 6)) x408)))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 6) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n0 511) (Nomm.n7 (Nomm.n0 1) (Nomm.n1 (A 6)))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 1).fol) (some (Prod.mk (bellAt store table 1) (Prod.mk none Sock.dunno))))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n0 511) (Nomm.n7 (Nomm.n0 1) (Nomm.n1 (A 6)))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 13).fol) (some (Prod.mk (bellAt store table 13) (Prod.mk none Sock.dunno)))))) (Nomm.n1 (C (A 1936287860) (A 0))) (Nomm.n0 2))
noncomputable def n107 : Nomm := (Nomm.n7 n105 n106)
noncomputable def n108 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n0 31) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (C (A 1701736302) (A 0)))) (Nomm.cons (Nomm.n0 14) (Nomm.n0 2039))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 3).fol) (some (Prod.mk (bellAt store table 3) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) n107)
noncomputable def n109 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n0 15) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (C (A 1701736302) (A 0)))) (Nomm.cons (Nomm.n0 14) (Nomm.n0 1014))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 3).fol) (some (Prod.mk (bellAt store table 3) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) n108)
noncomputable def n110 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 26)) (Nomm.n0 55) (Nomm.n6 (Nomm.n3 (Nomm.n0 26)) (Nomm.n0 27) (Nomm.n0 0))) (Nomm.n0 1)) n109)
noncomputable def n111 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 10)) (Nomm.n0 22) (Nomm.n6 (Nomm.n3 (Nomm.n0 10)) (Nomm.n0 10) (Nomm.n0 0))) (Nomm.n0 1)) n110)
noncomputable def n112 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 24)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))) (Nomm.cons (Nomm.n0 12) (Nomm.n0 26)) (Nomm.cons (Nomm.n0 26) (Nomm.n0 12))) (Nomm.n0 1)) n111)
noncomputable def n113 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 114) (Nomm.cons (Nomm.n0 234) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.ca.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 24931) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 1)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ca.hed.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6579560) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 59) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n0 6) (Nomm.n0 12)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 3).fol) (some (Prod.mk (bellAt store table 3) (Prod.mk none Sock.dunno))))))
noncomputable def n114 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 115) (Nomm.cons (Nomm.n0 235) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.ca.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 24931) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 1)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ca.tel.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7103860) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 59) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n0 6) (Nomm.n0 13)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 3).fol) (some (Prod.mk (bellAt store table 3) (Prod.mk none Sock.dunno))))))
noncomputable def n115 : Nomm := (Nomm.cons n113 n114)
noncomputable def n116 : Nomm := (Nomm.cons (Nomm.n1 (A 1752461154)) n115)
noncomputable def n117 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 114) (Nomm.cons (Nomm.n0 116) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.ca.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 24931) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 1)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ca.hed.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6579560) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 59) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n0 6) (Nomm.n0 12)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 3).fol) (some (Prod.mk (bellAt store table 3) (Prod.mk none Sock.dunno))))))
noncomputable def n118 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 115) (Nomm.cons (Nomm.n0 117) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.ca.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 24931) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 1)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ca.tel.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7103860) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 59) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n0 6) (Nomm.n0 13)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 3).fol) (some (Prod.mk (bellAt store table 3) (Prod.mk none Sock.dunno))))))
noncomputable def n119 : Nomm := (Nomm.cons n117 n118)
noncomputable def n120 : Nomm := (Nomm.cons (Nomm.n1 (A 1752461154)) n119)
noncomputable def n121 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 52)) n116 n120)
noncomputable def n122 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 56) (Nomm.cons (Nomm.n0 234) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.ca.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 24931) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 1)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ca.hed.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6579560) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 59) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n0 6) (Nomm.n0 12)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 3).fol) (some (Prod.mk (bellAt store table 3) (Prod.mk none Sock.dunno))))))
noncomputable def n123 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 57) (Nomm.cons (Nomm.n0 235) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.ca.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 24931) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 1)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ca.tel.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7103860) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 59) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n0 6) (Nomm.n0 13)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 3).fol) (some (Prod.mk (bellAt store table 3) (Prod.mk none Sock.dunno))))))
noncomputable def n124 : Nomm := (Nomm.cons n122 n123)
noncomputable def n125 : Nomm := (Nomm.cons (Nomm.n1 (A 1752461154)) n124)
noncomputable def n126 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 56) (Nomm.cons (Nomm.n0 116) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.ca.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 24931) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 1)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ca.hed.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6579560) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 59) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n0 6) (Nomm.n0 12)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 3).fol) (some (Prod.mk (bellAt store table 3) (Prod.mk none Sock.dunno))))))
noncomputable def n127 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 57) (Nomm.cons (Nomm.n0 117) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.ca.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 24931) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 1)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ca.tel.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7103860) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 59) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n0 6) (Nomm.n0 13)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 3).fol) (some (Prod.mk (bellAt store table 3) (Prod.mk none Sock.dunno))))))
noncomputable def n128 : Nomm := (Nomm.cons n126 n127)
noncomputable def n129 : Nomm := (Nomm.n7 (Nomm.n0 3) n128)
noncomputable def n130 : Nomm := (Nomm.n10 6 n129 (Nomm.n0 2))
noncomputable def n131 : Nomm := (Nomm.n7 n130 (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.cons (Nomm.n0 12) (Nomm.n0 13)))))
noncomputable def n132 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 0)) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 24)))) (C Pill.nhc0c1273e0a1d (C (A 1) (A 1))))) (C (C (A 1) (C (A 1701736302) (A 0))) (C (C (A 0) (A 12)) (C (A 0) (A 13))))))) (Nomm.n0 1))))) (Nomm.n0 1)) n131)
noncomputable def n133 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 52)) n125 n132)
noncomputable def n134 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 24)) n121 n133)
noncomputable def n135 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 24)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 52)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 52)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))))) n112 n134)
noncomputable def n136 : Nomm := (Nomm.n6 n104 (Nomm.n1 (C (A 1936287860) (A 0))) n135)
noncomputable def n137 : Nomm := (Nomm.n6 n103 (Nomm.n1 (C (A 1936287860) (A 0))) n136)

attribute [link_gen] n0 n1 n5 n6 n7 n8 n9 n10 n11 n29 n30 n31 n32 n33 n34 n35 n36 n37 n38 n39
attribute [link_gen] n40 n41 n42 n43 n44 n45 n46 n47 n48 n49 n52 n53 n54 n55 n56 n57 n58 n59 n60 n61
attribute [link_gen] n62 n63 n64 n65 n66 n67 n68 n69 n70 n71 n72 n73 n74 n75 n76 n77 n78 n79 n80 n81
attribute [link_gen] n82 n83 n84 n85 n86 n87 n88 n89 n90 n91 n92 n93 n94 n95 n96 n97 n98 n99 n100 n101
attribute [link_gen] n102 n103 n104 n105 n106 n107 n108 n109 n110 n111 n112 n113 n114 n115 n116 n117 n118 n119 n120 n121
attribute [link_gen] n122 n123 n124 n125 n126 n127 n128 n129 n130 n131 n132 n133 n134 n135 n136 n137

/-- The row of `s6/need-ord-regs/$/^0/$`. -/
noncomputable abbrev «s6/need-ord-regs/$/^0/$».row : Row := row0

theorem «s6/need-ord-regs/$/^0/$».row_at : table.get 0 = some «s6/need-ord-regs/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/need-ord-regs/$/^0/$`, as the dump has it. -/
noncomputable def «s6/need-ord-regs/$/^0/$».nomm : Nomm := (Nomm.n6 n0 (Nomm.n0 6) n1)

theorem «s6/need-ord-regs/$/^0/$».nomm_eq : nommOf store table «s6/need-ord-regs/$/^0/$».row.c = «s6/need-ord-regs/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/need-ord-regs/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/need-ord-regs/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/need-ord-regs/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/need-ord-regs/$/^0/$».row.f) = nommG lib gul t x «s6/need-ord-regs/$/^0/$».nomm :=
  «s6/need-ord-regs/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/need-ord-regs/$/^0/$».row_at row0_checked gul t hx

/-- the formula of row 0: s6/need-ord-regs/$/^0/$ -/
noncomputable def formula0 : Noun := (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 75) (C (A 0) (A 2097151)))) Pill.nhbb4dccd22cce)) (C (C (A 0) (A 6)) x408)))

@[link_gen] theorem bell0_formula : (bellAt store table 0).fol = formula0 := by kernel_rfl

/-- the formula of row 13: s16/gth/$ -/
noncomputable def formula13 : Noun := Pill.gth.battery

@[link_gen] theorem bell13_formula : (bellAt store table 13).fol = formula13 := by kernel_rfl

/-- The row of `s6/need-ord-regs/$`. -/
noncomputable abbrev «s6/need-ord-regs/$».row : Row := row1

theorem «s6/need-ord-regs/$».row_at : table.get 1 = some «s6/need-ord-regs/$».row := by kernel_rfl

/-- The nomm of `s6/need-ord-regs/$`, as the dump has it. -/
noncomputable def «s6/need-ord-regs/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 75) (C (A 0) (A 2097151)))) Pill.nhbb4dccd22cce)) (C (C (A 0) (A 6)) x408)))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno)))))))

theorem «s6/need-ord-regs/$».nomm_eq : nommOf store table «s6/need-ord-regs/$».row.c = «s6/need-ord-regs/$».nomm := by kernel_rfl

/-- **The first fact of `s6/need-ord-regs/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/need-ord-regs/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/need-ord-regs/$».row.k x) :
    minkR lib gul t x (store.env «s6/need-ord-regs/$».row.f) = nommG lib gul t x «s6/need-ord-regs/$».nomm :=
  «s6/need-ord-regs/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/need-ord-regs/$».row_at row1_checked gul t hx

/-- the formula of row 1: s6/need-ord-regs/$ -/
noncomputable def formula1 : Noun := (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 75) (C (A 0) (A 2097151)))) Pill.nhbb4dccd22cce)) (C (C (A 0) (A 6)) x408)))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))

@[link_gen] theorem bell1_formula : (bellAt store table 1).fol = formula1 := by kernel_rfl

/-- The row of `s6/uni-need-ord/$`. -/
noncomputable abbrev «s6/uni-need-ord/$».row : Row := row2

theorem «s6/uni-need-ord/$».row_at : table.get 2 = some «s6/uni-need-ord/$».row := by kernel_rfl

/-- The nomm of `s6/uni-need-ord/$`, as the dump has it. -/
noncomputable def «s6/uni-need-ord/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n0 12) (Nomm.n0 13)) (Nomm.n0 12) n11)

theorem «s6/uni-need-ord/$».nomm_eq : nommOf store table «s6/uni-need-ord/$».row.c = «s6/uni-need-ord/$».nomm := by kernel_rfl

/-- **The first fact of `s6/uni-need-ord/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/uni-need-ord/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/uni-need-ord/$».row.k x) :
    minkR lib gul t x (store.env «s6/uni-need-ord/$».row.f) = nommG lib gul t x «s6/uni-need-ord/$».nomm :=
  «s6/uni-need-ord/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/uni-need-ord/$».row_at row2_checked gul t hx

/-- the formula of row 2: s6/uni-need-ord/$ -/
noncomputable def formula2 : Noun := (C (A 6) x417)

@[link_gen] theorem bell2_formula : (bellAt store table 2).fol = formula2 := by kernel_rfl

/-- the formula of row 9: None -/
noncomputable def formula9 : Noun := (C (A 8) (C (C (A 9) (C (A 86) (C (A 0) (A 31)))) (C (A 9) x409)))

@[link_gen] theorem bell9_formula : (bellAt store table 9).fol = formula9 := by kernel_rfl

/-- the formula of row 10: None -/
noncomputable def formula10 : Noun := (C (C (A 1) (A 7889260)) (C Pill.nheacabe13a494 Pill.nha0ed403a9f57))

@[link_gen] theorem bell10_formula : (bellAt store table 10).fol = formula10 := by kernel_rfl

/-- the formula of row 11: None -/
noncomputable def formula11 : Noun := (C (A 8) (C (C (A 9) (C (A 86) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) Pill.nh1039f6d1c8a4)) (C (A 7) (C (C (A 0) (A 3)) Pill.nhb7de75ab941a)))) (C (A 0) (A 2))))))))

@[link_gen] theorem bell11_formula : (bellAt store table 11).fol = formula11 := by kernel_rfl

/-- the formula of row 12: None -/
noncomputable def formula12 : Noun := (C (A 8) (C (C (A 9) (C (A 86) (C (A 0) (A 7)))) Pill.nh2bc75d7e5a60))

@[link_gen] theorem bell12_formula : (bellAt store table 12).fol = formula12 := by kernel_rfl

/-- The row of `s6/msg-need-ord/$`. -/
noncomputable abbrev «s6/msg-need-ord/$».row : Row := row3

theorem «s6/msg-need-ord/$».row_at : table.get 3 = some «s6/msg-need-ord/$».row := by kernel_rfl

/-- The nomm of `s6/msg-need-ord/$`, as the dump has it. -/
noncomputable def «s6/msg-need-ord/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n5 (Nomm.n0 12) (Nomm.n0 26)) (Nomm.n0 12) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (C (A 6) (C Pill.nh83189edbb534 (C x420 (C (A 6) x426))))) (some (Prod.mk (bellAt store table 8) (Prod.mk (some (A 0)) Sock.dunno))))))

theorem «s6/msg-need-ord/$».nomm_eq : nommOf store table «s6/msg-need-ord/$».row.c = «s6/msg-need-ord/$».nomm := by kernel_rfl

/-- **The first fact of `s6/msg-need-ord/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/msg-need-ord/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/msg-need-ord/$».row.k x) :
    minkR lib gul t x (store.env «s6/msg-need-ord/$».row.f) = nommG lib gul t x «s6/msg-need-ord/$».nomm :=
  «s6/msg-need-ord/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/msg-need-ord/$».row_at row3_checked gul t hx

/-- the formula of row 3: s6/msg-need-ord/$ -/
noncomputable def formula3 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 0) (A 12)) (C (A 0) (A 26)))) (C (C (A 0) (A 12)) (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) (C (A 6) (C Pill.nh83189edbb534 (C x420 (C (A 6) x426)))))))))))

@[link_gen] theorem bell3_formula : (bellAt store table 3).fol = formula3 := by kernel_rfl

/-- the formula of row 8: None -/
noncomputable def formula8 : Noun := (C (A 6) (C Pill.nh83189edbb534 (C x420 (C (A 6) x426))))

@[link_gen] theorem bell8_formula : (bellAt store table 8).fol = formula8 := by kernel_rfl

/-- The row of `s6/msg-need-ord-fix-aware/$`. -/
noncomputable abbrev «s6/msg-need-ord-fix-aware/$».row : Row := row4

theorem «s6/msg-need-ord-fix-aware/$».row_at : table.get 4 = some «s6/msg-need-ord-fix-aware/$».row := by kernel_rfl

/-- The nomm of `s6/msg-need-ord-fix-aware/$`, as the dump has it. -/
noncomputable def «s6/msg-need-ord-fix-aware/$».nomm : Nomm := (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 0) (A 12)) (C (A 0) (A 26)))) (C (C (A 0) (A 12)) (C (A 6) (C Pill.nh83189edbb534 Pill.nh99d4c1afc9f8)))))))) (some (Prod.mk (bellAt store table 7) (Prod.mk (some (A 0)) Sock.dunno))))

theorem «s6/msg-need-ord-fix-aware/$».nomm_eq : nommOf store table «s6/msg-need-ord-fix-aware/$».row.c = «s6/msg-need-ord-fix-aware/$».nomm := by kernel_rfl

/-- **The first fact of `s6/msg-need-ord-fix-aware/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/msg-need-ord-fix-aware/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/msg-need-ord-fix-aware/$».row.k x) :
    minkR lib gul t x (store.env «s6/msg-need-ord-fix-aware/$».row.f) = nommG lib gul t x «s6/msg-need-ord-fix-aware/$».nomm :=
  «s6/msg-need-ord-fix-aware/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/msg-need-ord-fix-aware/$».row_at row4_checked gul t hx

/-- the formula of row 4: s6/msg-need-ord-fix-aware/$ -/
noncomputable def formula4 : Noun := (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 0) (A 12)) (C (A 0) (A 26)))) (C (C (A 0) (A 12)) (C (A 6) (C Pill.nh83189edbb534 Pill.nh99d4c1afc9f8)))))))))

@[link_gen] theorem bell4_formula : (bellAt store table 4).fol = formula4 := by kernel_rfl

/-- the formula of row 7: None -/
noncomputable def formula7 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 0) (A 12)) (C (A 0) (A 26)))) (C (C (A 0) (A 12)) (C (A 6) (C Pill.nh83189edbb534 Pill.nh99d4c1afc9f8)))))))

@[link_gen] theorem bell7_formula : (bellAt store table 7).fol = formula7 := by kernel_rfl

/-- The row of `s6/msg-need-ord-kept/$`. -/
noncomputable abbrev «s6/msg-need-ord-kept/$».row : Row := row5

theorem «s6/msg-need-ord-kept/$».row_at : table.get 5 = some «s6/msg-need-ord-kept/$».row := by kernel_rfl

/-- The nomm of `s6/msg-need-ord-kept/$`, as the dump has it. -/
noncomputable def «s6/msg-need-ord-kept/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n5 (Nomm.n0 12) (Nomm.n0 26)) (Nomm.n0 12) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 24)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 52)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))) (Nomm.n11d 1851876717 (Nomm.n1 (A 2057427070488563480409969549402476)) (Nomm.n0 0) (store.env 1)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 52)) (Nomm.n0 26) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 52)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 24)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))))) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1701736302) (A 0)) (C (C (A 1701736302) (A 0)) (A 1)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 0) (A 12)) (C (A 0) (A 26)))) (C (C (A 0) (A 12)) (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) (C (A 6) (C Pill.nh83189edbb534 (C x420 (C (A 6) x426)))))))))))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31086843545587956346266284909) (C (C (A 0) (A 32767)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 28) (Nomm.cons (Nomm.n0 58) (Nomm.n0 59))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 3).fol) (some (Prod.mk (bellAt store table 3) (Prod.mk none Sock.dunno)))))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 Pill.nh9633b01e5f36) (some (Prod.mk (bellAt store table 6) (Prod.mk (some (A 0)) Sock.dunno)))))))))

theorem «s6/msg-need-ord-kept/$».nomm_eq : nommOf store table «s6/msg-need-ord-kept/$».row.c = «s6/msg-need-ord-kept/$».nomm := by kernel_rfl

/-- **The first fact of `s6/msg-need-ord-kept/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/msg-need-ord-kept/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/msg-need-ord-kept/$».row.k x) :
    minkR lib gul t x (store.env «s6/msg-need-ord-kept/$».row.f) = nommG lib gul t x «s6/msg-need-ord-kept/$».nomm :=
  «s6/msg-need-ord-kept/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/msg-need-ord-kept/$».row_at row5_checked gul t hx

/-- the formula of row 5: s6/msg-need-ord-kept/$ -/
noncomputable def formula5 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 6) x29)))

@[link_gen] theorem bell5_formula : (bellAt store table 5).fol = formula5 := by kernel_rfl

/-- the formula of row 6: None -/
noncomputable def formula6 : Noun := Pill.nh9633b01e5f36

@[link_gen] theorem bell6_formula : (bellAt store table 6).fol = formula6 := by kernel_rfl

/-- The row of `row6/`. -/
noncomputable abbrev «row6/».row : Row := row6

theorem «row6/».row_at : table.get 6 = some «row6/».row := by kernel_rfl

/-- The nomm of `row6/`, as the dump has it. -/
noncomputable def «row6/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 24)) n37 n49)

theorem «row6/».nomm_eq : nommOf store table «row6/».row.c = «row6/».nomm := by kernel_rfl

/-- **The first fact of `row6/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row6/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row6/».row.k x) :
    minkR lib gul t x (store.env «row6/».row.f) = nommG lib gul t x «row6/».nomm :=
  «row6/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row6/».row_at row6_checked gul t hx

/-- The row of `row7/`. -/
noncomputable abbrev «row7/».row : Row := row7

theorem «row7/».row_at : table.get 7 = some «row7/».row := by kernel_rfl

/-- The nomm of `row7/`, as the dump has it. -/
noncomputable def «row7/».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) n94)

theorem «row7/».nomm_eq : nommOf store table «row7/».row.c = «row7/».nomm := by kernel_rfl

/-- **The first fact of `row7/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row7/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row7/».row.k x) :
    minkR lib gul t x (store.env «row7/».row.f) = nommG lib gul t x «row7/».nomm :=
  «row7/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row7/».row_at row7_checked gul t hx

/-- The row of `row8/`. -/
noncomputable abbrev «row8/».row : Row := row8

theorem «row8/».row_at : table.get 8 = some «row8/».row := by kernel_rfl

/-- The nomm of `row8/`, as the dump has it. -/
noncomputable def «row8/».nomm : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 24)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 52)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))) n102 n137)

theorem «row8/».nomm_eq : nommOf store table «row8/».row.c = «row8/».nomm := by kernel_rfl

/-- **The first fact of `row8/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row8/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row8/».row.k x) :
    minkR lib gul t x (store.env «row8/».row.f) = nommG lib gul t x «row8/».nomm :=
  «row8/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row8/».row_at row8_checked gul t hx

/-- The row of `row9/`. -/
noncomputable abbrev «row9/».row : Row := row9

theorem «row9/».row_at : table.get 9 = some «row9/».row := by kernel_rfl

/-- The nomm of `row9/`, as the dump has it. -/
noncomputable def «row9/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 31) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 0)) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 24)))) (C Pill.nhc0c1273e0a1d (C (A 1) (A 1))))) (C (C (A 1) (C (A 1701736302) (A 0))) (C (C (A 0) (A 12)) (C (A 0) (A 13))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 12) (Nomm.n0 4)) (Nomm.n0 7)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 13) (Nomm.n0 5)) (Nomm.n0 7)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno))))))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.cons (Nomm.n0 12) (Nomm.n0 13))))))

theorem «row9/».nomm_eq : nommOf store table «row9/».row.c = «row9/».nomm := by kernel_rfl

/-- **The first fact of `row9/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row9/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row9/».row.k x) :
    minkR lib gul t x (store.env «row9/».row.f) = nommG lib gul t x «row9/».nomm :=
  «row9/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row9/».row_at row9_checked gul t hx

/-- The row of `row10/`. -/
noncomputable abbrev «row10/».row : Row := row10

theorem «row10/».row_at : table.get 10 = some «row10/».row := by kernel_rfl

/-- The nomm of `row10/`, as the dump has it. -/
noncomputable def «row10/».nomm : Nomm := (Nomm.cons (Nomm.n1 (A 7889260)) (Nomm.cons (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 50) (Nomm.n0 54)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno))))) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 51) (Nomm.n0 55)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno)))))))

theorem «row10/».nomm_eq : nommOf store table «row10/».row.c = «row10/».nomm := by kernel_rfl

/-- **The first fact of `row10/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row10/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row10/».row.k x) :
    minkR lib gul t x (store.env «row10/».row.f) = nommG lib gul t x «row10/».nomm :=
  «row10/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row10/».row_at row10_checked gul t hx

/-- The row of `row11/`. -/
noncomputable abbrev «row11/».row : Row := row11

theorem «row11/».row_at : table.get 11 = some «row11/».row := by kernel_rfl

/-- The nomm of `row11/`, as the dump has it. -/
noncomputable def «row11/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 0)) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 24)))) (C Pill.nhc0c1273e0a1d (C (A 1) (A 1))))) (C (C (A 1) (C (A 1701736302) (A 0))) (C (C (A 0) (A 12)) (C (A 0) (A 13))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 24) (Nomm.n0 26)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 25) (Nomm.n0 27)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno))))))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.cons (Nomm.n0 12) (Nomm.n0 13))))))

theorem «row11/».nomm_eq : nommOf store table «row11/».row.c = «row11/».nomm := by kernel_rfl

/-- **The first fact of `row11/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row11/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row11/».row.k x) :
    minkR lib gul t x (store.env «row11/».row.f) = nommG lib gul t x «row11/».nomm :=
  «row11/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row11/».row_at row11_checked gul t hx

/-- The row of `row12/`. -/
noncomputable abbrev «row12/».row : Row := row12

theorem «row12/».row_at : table.get 12 = some «row12/».row := by kernel_rfl

/-- The nomm of `row12/`, as the dump has it. -/
noncomputable def «row12/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 0)) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 24)))) (C Pill.nhc0c1273e0a1d (C (A 1) (A 1))))) (C (C (A 1) (C (A 1701736302) (A 0))) (C (C (A 0) (A 12)) (C (A 0) (A 13))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 50) (Nomm.n0 26)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 51) (Nomm.n0 27)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno))))))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.cons (Nomm.n0 12) (Nomm.n0 13))))))

theorem «row12/».nomm_eq : nommOf store table «row12/».row.c = «row12/».nomm := by kernel_rfl

/-- **The first fact of `row12/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row12/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row12/».row.k x) :
    minkR lib gul t x (store.env «row12/».row.f) = nommG lib gul t x «row12/».nomm :=
  «row12/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row12/».row_at row12_checked gul t hx

end Gen.NeedOrdRegs
end Link
end Formalization
