import proofs.generated.Link.NeedOrdRegs.Checked
import proofs.Link.Checker.Attr

/-
The first fact of each arm of this table (`ARM.runs_nomm`): `+mink` on the arm's formula in the pill returns what the
Lean evaluator of nomm returns on the arm's nomm.  It follows from the row's check by the theorem of the checker.
Arms: s6/hed-lore/$ s6/tel-lore/$ s6/uni-need-ord/$+ s6/msg-need-ord/$+ s6/msg-need-ord-fix-aware/$+ s6/msg-need-ord-kept/$+ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.NeedOrdRegs

open Nock

open SkaModel

noncomputable def x473 : Noun := link_no_info% C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 12)) (C (A 0) (A 4)))) (C (A 0) (A 7)))))))) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 13)) (C (A 0) (A 5)))) (C (A 0) (A 7)))))))))) (C (A 0) (A 2))))
noncomputable def n1 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 24)) (Nomm.n6 (Nomm.n3 (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 1406) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) Pill.nh1039f6d1c8a4)) (C (A 7) (C (C (A 0) (A 3)) Pill.comp.hb7de75ab941a)))) (C (A 0) (A 2))))))))) (some (Prod.mk (bellAt store table 11) (Prod.mk (some (A 0)) Sock.dunno)))) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 24)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))) (Nomm.n7 (Nomm.cons (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 24)) (Nomm.n7 (Nomm.n0 12) (Nomm.cons (Nomm.n0 6) (Nomm.n0 7))) (Nomm.n11d 1936945012 (Nomm.n3 (Nomm.n0 24)) (Nomm.n0 12) (store.env 36))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 58)) (Nomm.n7 (Nomm.n0 29) (Nomm.cons (Nomm.n0 6) (Nomm.n0 7))) (Nomm.n11d 1936945012 (Nomm.n3 (Nomm.n0 58)) (Nomm.n0 29) (store.env 17))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 1406) (C (A 0) (A 31)))) (C (A 9) x473)))) (some (Prod.mk (bellAt store table 12) (Prod.mk (some (A 0)) Sock.dunno)))) (Nomm.n0 1)) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 4)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 4)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))) (Nomm.n1 (C (A 1936287860) (A 0))) (Nomm.cons (Nomm.n1 (A 1752461154)) (Nomm.n6 (Nomm.n3 (Nomm.n0 4)) (Nomm.n0 2) (Nomm.n7 (Nomm.n0 2) (Nomm.cons (Nomm.n0 6) (Nomm.n0 7))))))))) (Nomm.n0 0)))
noncomputable def n2 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 26)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 24)) (Nomm.n0 12) (Nomm.n11d 1936945012 (Nomm.n3 (Nomm.n0 24)) (Nomm.cons (Nomm.n1 (A 1752461154)) (Nomm.n0 12)) (store.env 146))) n1)
noncomputable def n3 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 24)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 26)) (Nomm.n0 13) (Nomm.n6 (Nomm.n3 (Nomm.n0 26)) (Nomm.cons (Nomm.n1 (A 1752461154)) (Nomm.n0 13)) (Nomm.n0 0))) n2)
noncomputable def n4 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 24)) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 26))) (Nomm.n0 13) (Nomm.n11d 1936945012 (Nomm.n3 (Nomm.n0 26)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 1406) (C (A 0) (A 7)))) Pill.nh2bc75d7e5a60))) (some (Prod.mk (bellAt store table 9) (Prod.mk (some (A 0)) Sock.dunno)))) (store.env 608))) n3)
noncomputable def n5 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 26)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 24)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (C (C (A 1) (A 7889260)) (C Pill.nheacabe13a494 Pill.nha0ed403a9f57))) (some (Prod.mk (bellAt store table 10) (Prod.mk (some (A 0)) Sock.dunno)))) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 13) (Nomm.n0 12)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno)))))) n4)
noncomputable def n6 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 26)) (Nomm.n0 12) n5)
noncomputable def n7 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n0 13) n6)
noncomputable def x474 : Noun := link_no_info% C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 26)))) (C (C (A 1) (A 0)) (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 26))))))) (C (C (A 0) (A 13)) (C (A 11) (C (C (A 1936945012) (C (A 3) (C (A 0) (A 26)))) (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) (C (A 8) (C (C (A 9) (C (A 1406) (C (A 0) (A 7)))) Pill.nh2bc75d7e5a60)))))))
noncomputable def x475 : Noun := link_no_info% C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 4)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 4)))) (C (C (A 1) (A 0)) (C (A 1) (A 1)))))))) (C (C (A 1) (C (A 1936287860) (A 0))) (C (C (A 1) (A 1752461154)) (C (A 6) (C (C (A 3) (C (A 0) (A 4))) (C (C (A 0) (A 2)) (C (A 7) (C (C (A 0) (A 2)) (C (C (A 0) (A 6)) (C (A 0) (A 7))))))))))
noncomputable def x476 : Noun := link_no_info% C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 58)))) (C (C (A 7) (C (C (A 0) (A 29)) (C (C (A 0) (A 6)) (C (A 0) (A 7))))) (C (A 11) (C (C (A 1936945012) (C (A 3) (C (A 0) (A 58)))) (C (A 0) (A 29))))))) (C (A 8) (C (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) (C (A 8) (C (C (A 9) (C (A 1406) (C (A 0) (A 31)))) (C (A 9) x473))))) (C (A 6) x475)))
noncomputable def x477 : Noun := link_no_info% C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 24)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 26)))) (C (C (A 1) (A 0)) (C (A 1) (A 1)))))))) (C (C (A 8) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 24)))) (C (C (A 7) (C (C (A 0) (A 12)) (C (C (A 0) (A 6)) (C (A 0) (A 7))))) (C (A 11) (C (C (A 1936945012) (C (A 3) (C (A 0) (A 24)))) (C (A 0) (A 12))))))) (C (A 8) x476))) (C (A 0) (A 0)))
noncomputable def x478 : Noun := link_no_info% C (C (A 6) (C (C (A 3) (C (A 0) (A 24))) (C (C (A 6) (C (C (A 3) (C (A 0) (A 26))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) (C (A 8) (C (C (A 9) (C (A 1406) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) Pill.nh1039f6d1c8a4)) (C (A 7) (C (C (A 0) (A 3)) Pill.comp.hb7de75ab941a)))) (C (A 0) (A 2)))))))))) (C (A 6) x477))
noncomputable def x479 : Noun := link_no_info% C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 26)))) (C (C (A 0) (A 13)) (C (A 6) (C (C (A 3) (C (A 0) (A 26))) (C (C (C (A 1) (A 1752461154)) (C (A 0) (A 13))) (C (A 0) (A 0)))))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 26)))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 24)))) (C (C (A 0) (A 12)) (C (A 11) (C (C (A 1936945012) (C (A 3) (C (A 0) (A 24)))) (C (C (A 1) (A 1752461154)) (C (A 0) (A 12)))))))) (C (A 6) x478))))
noncomputable def x480 : Noun := link_no_info% C (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 24)))) (C (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) (C (C (A 1) (A 7889260)) (C Pill.nheacabe13a494 Pill.nha0ed403a9f57)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 13)) (C (A 0) (A 12)))) (C (A 0) (A 1))))))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 24)))) (C (C (A 6) x474) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 24)))) x479)))))
noncomputable def x481 : Noun := link_no_info% C (C (A 5) (C (C (A 0) (A 12)) (C (A 0) (A 13)))) (C (C (A 0) (A 12)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 24)))) (C (C (A 0) (A 13)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 26)))) (C (C (A 0) (A 12)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 26)))) x480)))))))))
noncomputable def x482 : Noun := link_no_info% C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (C (A 1701736302) (A 0))))) (C (C (A 0) (A 58)) (C (A 0) (A 59))))) (C (A 0) (A 2)))))))))) (C (A 0) (A 28)))) (C (A 0) (A 2)))))
noncomputable def x483 : Noun := link_no_info% C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (C (A 1701736302) (A 0))))) (C (C (A 0) (A 28)) (C (A 0) (A 59))))) (C (A 0) (A 2)))))))))) (C (A 0) (A 58)))) (C (A 0) (A 2)))))
noncomputable def x484 : Noun := link_no_info% C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 24)))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 52)))) (C (C (C (A 1) (A 7889260)) Pill.nh6116bc60f0f3) (C (A 8) (C (C (A 9) (C (A 719530) (C (A 0) (A 7)))) x482))))) (C (A 8) (C (C (A 9) (C (A 719530) (C (A 0) (A 7)))) x483))))
noncomputable def x485 : Noun := link_no_info% C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 248)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 250)))) (C (C (A 1) (A 0)) (C (A 1) (A 1)))))))) (C (C (C (A 1) (A 1752461154)) (C (C (A 0) (A 6)) (C (A 0) (A 2)))) (C (A 8) (C (C (A 9) (C (A 1406) (C (A 0) (A 255)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (C (A 0) (A 6)) (C (A 0) (A 2)))))) (C (A 0) (A 2)))))))))
noncomputable def x486 : Noun := link_no_info% C (C (A 8) (C (C (A 0) (A 31)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (C (A 1701736302) (A 0))))) (C (C (A 0) (A 14)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 2798) (C (A 0) (A 127)))) Pill.comp.h47dda269512b))))))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 6) x485) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 4087))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 4)))) (C (C (A 1) (A 0)) (C (A 1) (A 1)))))))) (C (C (A 0) (A 2)) (C (A 1) (C (A 1936287860) (A 0))))))))
noncomputable def x487 : Noun := link_no_info% C (C (A 8) (C (C (A 0) (A 15)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (C (A 1701736302) (A 0))))) (C (C (A 0) (A 14)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 90077) (C (A 0) (A 63)))) Pill.nha1c42995f0a9))))))) (C (A 0) (A 2)))))))) (C (A 8) x486)
noncomputable def x488 : Noun := link_no_info% C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 10)))) (C (C (A 0) (A 22)) (C (A 6) (C (C (A 3) (C (A 0) (A 10))) (C (C (A 0) (A 10)) (C (A 0) (A 0)))))))) (C (A 8) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 26)))) (C (C (A 0) (A 55)) (C (A 6) (C (C (A 3) (C (A 0) (A 26))) (C (C (A 0) (A 27)) (C (A 0) (A 0)))))))) (C (A 8) x487)))
noncomputable def x489 : Noun := link_no_info% C (C (A 6) (C Pill.nh53e7d3d74b34 (C (C (A 6) (C Pill.nhf1e7035ac138 (C (C (A 6) (C Pill.nh7e2345d7b353 (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 1) (C (A 1936287860) (A 0))) (C (A 6) (C Pill.nh7e2345d7b353 (C (C (A 8) (C (C (A 6) (C Pill.nh87558aa0e3e1 (C (C (C (A 0) (A 12)) (C (A 0) (A 26))) (C (C (A 0) (A 26)) (C (A 0) (A 12)))))) (C (A 8) x488))) Pill.nheed5f12cce4c))))
noncomputable def x490 : Noun := link_no_info% C (C (A 0) (A 12)) (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) (C (A 6) (C Pill.nh83189edbb534 (C x484 (C (A 6) (C (C (A 6) (C Pill.nh87558aa0e3e1 (C (C (A 6) (C Pill.nhf03fc1503e0a (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 1) (C (A 1936287860) (A 0))) (C (A 6) x489)))))))))
noncomputable def n25 : Nomm := (Nomm.cons (Nomm.n1 (A 1752461154)) (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 114) (Nomm.cons (Nomm.n0 234) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (A 1))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (C (A 8) (C Pill.nh4b9b8f1a6a36 Pill.comp.h9ec1dc9ce37c)) (C (A 8) (C Pill.nh4b9b8f1a6a36 Pill.comp.h71fd9e0501bb)))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 59) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno))))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 5).fol) (some (Prod.mk (bellAt store table 5) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 115) (Nomm.cons (Nomm.n0 235) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (A 1))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (C (A 8) (C Pill.nhc62cc4eb8a16 Pill.comp.h9ec1dc9ce37c)) (C (A 8) (C Pill.nhc62cc4eb8a16 Pill.comp.h71fd9e0501bb)))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 59) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 1).fol) (some (Prod.mk (bellAt store table 1) (Prod.mk none Sock.dunno))))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 5).fol) (some (Prod.mk (bellAt store table 5) (Prod.mk none Sock.dunno))))))))
noncomputable def n26 : Nomm := (Nomm.cons (Nomm.n1 (A 1752461154)) (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 114) (Nomm.cons (Nomm.n0 116) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (A 1))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (C (A 8) (C Pill.nh4b9b8f1a6a36 Pill.comp.h9ec1dc9ce37c)) (C (A 8) (C Pill.nh4b9b8f1a6a36 Pill.comp.h71fd9e0501bb)))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 59) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno))))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 5).fol) (some (Prod.mk (bellAt store table 5) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 115) (Nomm.cons (Nomm.n0 117) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (A 1))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (C (A 8) (C Pill.nhc62cc4eb8a16 Pill.comp.h9ec1dc9ce37c)) (C (A 8) (C Pill.nhc62cc4eb8a16 Pill.comp.h71fd9e0501bb)))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 59) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 1).fol) (some (Prod.mk (bellAt store table 1) (Prod.mk none Sock.dunno))))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 5).fol) (some (Prod.mk (bellAt store table 5) (Prod.mk none Sock.dunno))))))))
noncomputable def n27 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 52)) n25 n26)
noncomputable def n28 : Nomm := (Nomm.cons (Nomm.n1 (A 1752461154)) (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 56) (Nomm.cons (Nomm.n0 234) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (A 1))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (C (A 8) (C Pill.nh4b9b8f1a6a36 Pill.comp.h9ec1dc9ce37c)) (C (A 8) (C Pill.nh4b9b8f1a6a36 Pill.comp.h71fd9e0501bb)))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 59) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno))))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 5).fol) (some (Prod.mk (bellAt store table 5) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 57) (Nomm.cons (Nomm.n0 235) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (A 1))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (C (A 8) (C Pill.nhc62cc4eb8a16 Pill.comp.h9ec1dc9ce37c)) (C (A 8) (C Pill.nhc62cc4eb8a16 Pill.comp.h71fd9e0501bb)))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 59) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 1).fol) (some (Prod.mk (bellAt store table 1) (Prod.mk none Sock.dunno))))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 5).fol) (some (Prod.mk (bellAt store table 5) (Prod.mk none Sock.dunno))))))))
noncomputable def n29 : Nomm := (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 56) (Nomm.cons (Nomm.n0 116) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (A 1))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (C (A 8) (C Pill.nh4b9b8f1a6a36 Pill.comp.h9ec1dc9ce37c)) (C (A 8) (C Pill.nh4b9b8f1a6a36 Pill.comp.h71fd9e0501bb)))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 59) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno))))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 5).fol) (some (Prod.mk (bellAt store table 5) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 57) (Nomm.cons (Nomm.n0 117) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (A 1))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (C (A 8) (C Pill.nhc62cc4eb8a16 Pill.comp.h9ec1dc9ce37c)) (C (A 8) (C Pill.nhc62cc4eb8a16 Pill.comp.h71fd9e0501bb)))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 59) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 1).fol) (some (Prod.mk (bellAt store table 1) (Prod.mk none Sock.dunno))))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 5).fol) (some (Prod.mk (bellAt store table 5) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 2))
noncomputable def n30 : Nomm := (Nomm.n7 n29 (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.cons (Nomm.n0 12) (Nomm.n0 13)))))
noncomputable def n31 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 0)) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 24)))) (C Pill.nhc0c1273e0a1d (C (A 1) (A 1))))) (C (C (A 1) (C (A 1701736302) (A 0))) (C (C (A 0) (A 12)) (C (A 0) (A 13))))))) (Nomm.n0 1))))) (Nomm.n0 1)) n30)
noncomputable def n32 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 52)) n28 n31)
noncomputable def x491 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 12)))) (C (C (A 1) (C (A 1701736302) (A 0))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 12)))) (C (C (A 0) (A 26)) (C (A 6) (C (C (A 3) (C (A 0) (A 12))) (C (C (A 0) (A 12)) (C (A 11) (C (C (A 1936945012) (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 12))))) (C (A 0) (A 26)))))))))))
noncomputable def x492 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 12)))) (C (C (A 1) (C (A 1701736302) (A 0))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 12)))) (C (C (A 0) (A 27)) (C (A 6) (C (C (A 3) (C (A 0) (A 12))) (C (C (A 0) (A 13)) (C (A 11) (C (C (A 1936945012) (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 12))))) (C (A 0) (A 27)))))))))))
noncomputable def n35 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 114) (Nomm.cons (Nomm.n0 234) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 12)))) (C (C (A 1) (C (A 1701736302) (A 0))) (C (A 6) x491))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 118) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 12)) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 12)) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 12)) (Nomm.n0 26) (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n0 12) (Nomm.n11d 1936945012 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 12)) (Nomm.n0 26) (store.env 28)))))))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (A 1))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (C (A 8) (C Pill.nh4b9b8f1a6a36 Pill.comp.h9ec1dc9ce37c)) (C (A 8) (C Pill.nh4b9b8f1a6a36 Pill.comp.h71fd9e0501bb)))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 119) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno)))))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 4).fol) (some (Prod.mk (bellAt store table 4) (Prod.mk none Sock.dunno))))))
noncomputable def n36 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 115) (Nomm.cons (Nomm.n0 235) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 12)))) (C (C (A 1) (C (A 1701736302) (A 0))) (C (A 6) x492))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 118) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 12)) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 12)) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 12)) (Nomm.n0 27) (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n0 13) (Nomm.n11d 1936945012 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 12)) (Nomm.n0 27) (store.env 41)))))))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (A 1))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (C (A 8) (C Pill.nhc62cc4eb8a16 Pill.comp.h9ec1dc9ce37c)) (C (A 8) (C Pill.nhc62cc4eb8a16 Pill.comp.h71fd9e0501bb)))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 119) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 1).fol) (some (Prod.mk (bellAt store table 1) (Prod.mk none Sock.dunno)))))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 4).fol) (some (Prod.mk (bellAt store table 4) (Prod.mk none Sock.dunno))))))
noncomputable def n37 : Nomm := (Nomm.cons n35 n36)
noncomputable def n38 : Nomm := (Nomm.cons (Nomm.n1 (A 7889260)) n37)
noncomputable def n39 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1701736302) (A 0)) (C (A 1701736302) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) x481)) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31086843545587956346266414709) (C (C (A 0) (A 32767)) (A 0)))) (Nomm.n0 1) (store.env 2))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (C (A 1701736302) (A 0)))) (Nomm.cons (Nomm.n0 58) (Nomm.cons (Nomm.n0 118) (Nomm.n0 119)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 4).fol) (some (Prod.mk (bellAt store table 4) (Prod.mk none Sock.dunno))))))) (Nomm.n0 28)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno))))))
noncomputable def n40 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 52)) n38 n39)
noncomputable def n41 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1701736302) (A 0)) (C (A 1701736302) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) x481)) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31086843545587956346266414709) (C (C (A 0) (A 32767)) (A 0)))) (Nomm.n0 1) (store.env 2))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (C (A 1701736302) (A 0)))) (Nomm.cons (Nomm.n0 28) (Nomm.cons (Nomm.n0 118) (Nomm.n0 119)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 4).fol) (some (Prod.mk (bellAt store table 4) (Prod.mk none Sock.dunno))))))) (Nomm.n0 58)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno))))))
noncomputable def n42 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 24)) n40 n41)
noncomputable def n43 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1701736302) (A 0)) (C (C (A 1701736302) (A 0)) (C (A 1) (A 1))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 0) (A 12)) (C (A 0) (A 26)))) x490))))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31086843545587956346266284909) (C (C (A 0) (A 32767)) (A 0)))) (Nomm.n0 1) (store.env 2))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 28) (Nomm.cons (Nomm.n0 58) (Nomm.n0 119))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 3).fol) (some (Prod.mk (bellAt store table 3) (Prod.mk none Sock.dunno))))))
noncomputable def n44 : Nomm := (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 12)))) (C (C (A 1) (C (A 1701736302) (A 0))) (C (A 6) x491))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 60) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 12)) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 12)) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 12)) (Nomm.n0 26) (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n0 12) (Nomm.n11d 1936945012 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 12)) (Nomm.n0 26) (store.env 28))))))))))
noncomputable def n45 : Nomm := (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 12)))) (C (C (A 1) (C (A 1701736302) (A 0))) (C (A 6) x491))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 122) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 12)) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 12)) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 12)) (Nomm.n0 26) (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n0 12) (Nomm.n11d 1936945012 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 12)) (Nomm.n0 26) (store.env 28))))))))))
noncomputable def n46 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 12)))) (C (C (A 1) (C (A 1701736302) (A 0))) (C (A 6) x491))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 246) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 12)) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 12)) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 12)) (Nomm.n0 26) (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n0 12) (Nomm.n11d 1936945012 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 12)) (Nomm.n0 26) (store.env 28)))))))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (A 1))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (C (A 8) (C Pill.nh4b9b8f1a6a36 Pill.comp.h9ec1dc9ce37c)) (C (A 8) (C Pill.nh4b9b8f1a6a36 Pill.comp.h71fd9e0501bb)))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 247) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno))))))))
noncomputable def n47 : Nomm := (Nomm.cons n45 n46)
noncomputable def n48 : Nomm := (Nomm.cons n44 n47)
noncomputable def n49 : Nomm := (Nomm.n10 6 n48 (Nomm.n0 2))
noncomputable def n50 : Nomm := (Nomm.n7 n49 (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 4).fol) (some (Prod.mk (bellAt store table 4) (Prod.mk none Sock.dunno)))))
noncomputable def n51 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 3) (Nomm.n0 1)) n50)
noncomputable def n52 : Nomm := (Nomm.n7 (Nomm.n0 3) n51)
noncomputable def n53 : Nomm := (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 12)))) (C (C (A 1) (C (A 1701736302) (A 0))) (C (A 6) x492))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 60) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 12)) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 12)) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 12)) (Nomm.n0 27) (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n0 13) (Nomm.n11d 1936945012 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 12)) (Nomm.n0 27) (store.env 41))))))))))
noncomputable def n54 : Nomm := (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 12)))) (C (C (A 1) (C (A 1701736302) (A 0))) (C (A 6) x492))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 122) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 12)) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 12)) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 12)) (Nomm.n0 27) (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n0 13) (Nomm.n11d 1936945012 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 12)) (Nomm.n0 27) (store.env 41))))))))))
noncomputable def n55 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 12)))) (C (C (A 1) (C (A 1701736302) (A 0))) (C (A 6) x492))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 246) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 12)) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 12)) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 12)) (Nomm.n0 27) (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n0 13) (Nomm.n11d 1936945012 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 12)) (Nomm.n0 27) (store.env 41)))))))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (A 1))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (C (A 8) (C Pill.nhc62cc4eb8a16 Pill.comp.h9ec1dc9ce37c)) (C (A 8) (C Pill.nhc62cc4eb8a16 Pill.comp.h71fd9e0501bb)))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 247) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 1).fol) (some (Prod.mk (bellAt store table 1) (Prod.mk none Sock.dunno))))))))
noncomputable def n56 : Nomm := (Nomm.cons n54 n55)
noncomputable def n57 : Nomm := (Nomm.cons n53 n56)
noncomputable def n58 : Nomm := (Nomm.n10 6 n57 (Nomm.n0 2))
noncomputable def n59 : Nomm := (Nomm.n7 n58 (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 4).fol) (some (Prod.mk (bellAt store table 4) (Prod.mk none Sock.dunno)))))
noncomputable def n60 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 3) (Nomm.n0 1)) n59)
noncomputable def n61 : Nomm := (Nomm.n7 (Nomm.n0 3) n60)
noncomputable def n62 : Nomm := (Nomm.cons n52 n61)
noncomputable def n63 : Nomm := (Nomm.n10 6 n62 (Nomm.n0 2))
noncomputable def n64 : Nomm := (Nomm.n7 n63 (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.cons (Nomm.n0 12) (Nomm.n0 13)))))
noncomputable def n65 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 0)) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 24)))) (C Pill.nhc0c1273e0a1d (C (A 1) (A 1))))) (C (C (A 1) (C (A 1701736302) (A 0))) (C (C (A 0) (A 12)) (C (A 0) (A 13))))))) (Nomm.n0 1))))) (Nomm.n0 1)) n64)
noncomputable def n66 : Nomm := (Nomm.cons n65 (Nomm.n0 1))
noncomputable def n67 : Nomm := (Nomm.n7 n66 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 4)) (Nomm.n6 (Nomm.n0 6) (Nomm.n1 (C (A 1936287860) (A 0))) (Nomm.n1 (C (A 1701736302) (A 0)))) (Nomm.n11d 1936945012 (Nomm.n3 (Nomm.n0 4)) (Nomm.n6 (Nomm.n0 6) (Nomm.cons (Nomm.n1 (A 1752461154)) (Nomm.n0 2)) (Nomm.n0 2)) (store.env 1094))))
noncomputable def n68 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 24)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 52)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 24)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 52)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))))) (Nomm.n0 1)) n67)
noncomputable def n69 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 52)) (Nomm.n6 (Nomm.n5 (Nomm.n0 12) (Nomm.n0 54)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n0 12) n68)
noncomputable def n70 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n6 (Nomm.n5 (Nomm.n0 26) (Nomm.n0 54)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n0 26) n69)
noncomputable def n71 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 108)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 108)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 108)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))))) n43 n70)
noncomputable def n72 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 24)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 52)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))) n42 n71)
noncomputable def n73 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n0 12) (Nomm.n0 26)) (Nomm.n0 12) n72)
noncomputable def n74 : Nomm := (Nomm.cons (Nomm.n1 (A 7889260)) (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 114) (Nomm.cons (Nomm.n0 234) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (A 1))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (C (A 8) (C Pill.nh4b9b8f1a6a36 Pill.comp.h9ec1dc9ce37c)) (C (A 8) (C Pill.nh4b9b8f1a6a36 Pill.comp.h71fd9e0501bb)))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 59) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno))))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 3).fol) (some (Prod.mk (bellAt store table 3) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 115) (Nomm.cons (Nomm.n0 235) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (A 1))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (C (A 8) (C Pill.nhc62cc4eb8a16 Pill.comp.h9ec1dc9ce37c)) (C (A 8) (C Pill.nhc62cc4eb8a16 Pill.comp.h71fd9e0501bb)))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 59) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 1).fol) (some (Prod.mk (bellAt store table 1) (Prod.mk none Sock.dunno))))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 3).fol) (some (Prod.mk (bellAt store table 3) (Prod.mk none Sock.dunno))))))))
noncomputable def n75 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1701736302) (A 0)) (C (A 1701736302) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) x481)) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31086843545587956346266414709) (C (C (A 0) (A 32767)) (A 0)))) (Nomm.n0 1) (store.env 2))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (C (A 1701736302) (A 0)))) (Nomm.cons (Nomm.n0 58) (Nomm.n0 59))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 3).fol) (some (Prod.mk (bellAt store table 3) (Prod.mk none Sock.dunno))))))) (Nomm.n0 28)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno))))))
noncomputable def n76 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 52)) n74 n75)
noncomputable def n77 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1701736302) (A 0)) (C (A 1701736302) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) x481)) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31086843545587956346266414709) (C (C (A 0) (A 32767)) (A 0)))) (Nomm.n0 1) (store.env 2))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (C (A 1701736302) (A 0)))) (Nomm.cons (Nomm.n0 28) (Nomm.n0 59))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 3).fol) (some (Prod.mk (bellAt store table 3) (Prod.mk none Sock.dunno))))))) (Nomm.n0 58)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno))))))
noncomputable def n78 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 24)) n76 n77)
noncomputable def n79 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 24)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 52)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 52)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))
noncomputable def n80 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 54)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 55)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 24)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 52)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 52)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))
noncomputable def n81 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n0 15) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (C (A 1701736302) (A 0)))) (Nomm.cons (Nomm.n0 14) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (A 1))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (C (A 8) (C Pill.nh4b9b8f1a6a36 Pill.comp.h9ec1dc9ce37c)) (C (A 8) (C Pill.nh4b9b8f1a6a36 Pill.comp.h71fd9e0501bb)))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 507) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno))))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 3).fol) (some (Prod.mk (bellAt store table 3) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n82 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n0 31) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (C (A 1701736302) (A 0)))) (Nomm.cons (Nomm.n0 14) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (A 1))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (C (A 8) (C Pill.nhc62cc4eb8a16 Pill.comp.h9ec1dc9ce37c)) (C (A 8) (C Pill.nhc62cc4eb8a16 Pill.comp.h71fd9e0501bb)))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 1019) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 1).fol) (some (Prod.mk (bellAt store table 1) (Prod.mk none Sock.dunno))))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 3).fol) (some (Prod.mk (bellAt store table 3) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n83 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 248)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 250)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))) (Nomm.cons (Nomm.n1 (A 1752461154)) (Nomm.cons (Nomm.n0 6) (Nomm.n0 2))) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 0)) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 24)))) (C Pill.nhc0c1273e0a1d (C (A 1) (A 1))))) (C (C (A 1) (C (A 1701736302) (A 0))) (C (C (A 0) (A 12)) (C (A 0) (A 13))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n0 6) (Nomm.n0 2))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.cons (Nomm.n0 12) (Nomm.n0 13))))))) (Nomm.n0 1)) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 4087)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 4)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))) (Nomm.n0 2) (Nomm.n1 (C (A 1936287860) (A 0)))))
noncomputable def n84 : Nomm := (Nomm.n7 n82 n83)
noncomputable def n85 : Nomm := (Nomm.n7 n81 n84)
noncomputable def n86 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 26)) (Nomm.n0 55) (Nomm.n6 (Nomm.n3 (Nomm.n0 26)) (Nomm.n0 27) (Nomm.n0 0))) (Nomm.n0 1)) n85)
noncomputable def n87 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 10)) (Nomm.n0 22) (Nomm.n6 (Nomm.n3 (Nomm.n0 10)) (Nomm.n0 10) (Nomm.n0 0))) (Nomm.n0 1)) n86)
noncomputable def n88 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 24)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))) (Nomm.cons (Nomm.n0 12) (Nomm.n0 26)) (Nomm.cons (Nomm.n0 26) (Nomm.n0 12))) (Nomm.n0 1)) n87)
noncomputable def n89 : Nomm := (Nomm.cons (Nomm.n1 (A 1752461154)) (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 114) (Nomm.cons (Nomm.n0 234) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (A 1))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (C (A 8) (C Pill.nh4b9b8f1a6a36 Pill.comp.h9ec1dc9ce37c)) (C (A 8) (C Pill.nh4b9b8f1a6a36 Pill.comp.h71fd9e0501bb)))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 59) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno))))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 3).fol) (some (Prod.mk (bellAt store table 3) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 115) (Nomm.cons (Nomm.n0 235) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (A 1))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (C (A 8) (C Pill.nhc62cc4eb8a16 Pill.comp.h9ec1dc9ce37c)) (C (A 8) (C Pill.nhc62cc4eb8a16 Pill.comp.h71fd9e0501bb)))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 59) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 1).fol) (some (Prod.mk (bellAt store table 1) (Prod.mk none Sock.dunno))))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 3).fol) (some (Prod.mk (bellAt store table 3) (Prod.mk none Sock.dunno))))))))
noncomputable def n90 : Nomm := (Nomm.cons (Nomm.n1 (A 1752461154)) (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 114) (Nomm.cons (Nomm.n0 116) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (A 1))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (C (A 8) (C Pill.nh4b9b8f1a6a36 Pill.comp.h9ec1dc9ce37c)) (C (A 8) (C Pill.nh4b9b8f1a6a36 Pill.comp.h71fd9e0501bb)))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 59) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno))))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 3).fol) (some (Prod.mk (bellAt store table 3) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 115) (Nomm.cons (Nomm.n0 117) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (A 1))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (C (A 8) (C Pill.nhc62cc4eb8a16 Pill.comp.h9ec1dc9ce37c)) (C (A 8) (C Pill.nhc62cc4eb8a16 Pill.comp.h71fd9e0501bb)))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 59) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 1).fol) (some (Prod.mk (bellAt store table 1) (Prod.mk none Sock.dunno))))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 3).fol) (some (Prod.mk (bellAt store table 3) (Prod.mk none Sock.dunno))))))))
noncomputable def n91 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 52)) n89 n90)
noncomputable def n92 : Nomm := (Nomm.cons (Nomm.n1 (A 1752461154)) (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 56) (Nomm.cons (Nomm.n0 234) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (A 1))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (C (A 8) (C Pill.nh4b9b8f1a6a36 Pill.comp.h9ec1dc9ce37c)) (C (A 8) (C Pill.nh4b9b8f1a6a36 Pill.comp.h71fd9e0501bb)))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 59) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno))))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 3).fol) (some (Prod.mk (bellAt store table 3) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 57) (Nomm.cons (Nomm.n0 235) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (A 1))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (C (A 8) (C Pill.nhc62cc4eb8a16 Pill.comp.h9ec1dc9ce37c)) (C (A 8) (C Pill.nhc62cc4eb8a16 Pill.comp.h71fd9e0501bb)))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 59) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 1).fol) (some (Prod.mk (bellAt store table 1) (Prod.mk none Sock.dunno))))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 3).fol) (some (Prod.mk (bellAt store table 3) (Prod.mk none Sock.dunno))))))))
noncomputable def n93 : Nomm := (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 56) (Nomm.cons (Nomm.n0 116) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (A 1))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (C (A 8) (C Pill.nh4b9b8f1a6a36 Pill.comp.h9ec1dc9ce37c)) (C (A 8) (C Pill.nh4b9b8f1a6a36 Pill.comp.h71fd9e0501bb)))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 59) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno))))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 3).fol) (some (Prod.mk (bellAt store table 3) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 57) (Nomm.cons (Nomm.n0 117) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (A 1))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (C (A 8) (C Pill.nhc62cc4eb8a16 Pill.comp.h9ec1dc9ce37c)) (C (A 8) (C Pill.nhc62cc4eb8a16 Pill.comp.h71fd9e0501bb)))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 59) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 1).fol) (some (Prod.mk (bellAt store table 1) (Prod.mk none Sock.dunno))))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 3).fol) (some (Prod.mk (bellAt store table 3) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 2))
noncomputable def n94 : Nomm := (Nomm.n7 n93 (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.cons (Nomm.n0 12) (Nomm.n0 13)))))
noncomputable def n95 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 0)) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 24)))) (C Pill.nhc0c1273e0a1d (C (A 1) (A 1))))) (C (C (A 1) (C (A 1701736302) (A 0))) (C (C (A 0) (A 12)) (C (A 0) (A 13))))))) (Nomm.n0 1))))) (Nomm.n0 1)) n94)
noncomputable def n96 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 52)) n92 n95)
noncomputable def n97 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 24)) n91 n96)
noncomputable def n98 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 24)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 52)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 52)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))))) n88 n97)
noncomputable def n99 : Nomm := (Nomm.n6 n80 (Nomm.n1 (C (A 1936287860) (A 0))) n98)
noncomputable def n100 : Nomm := (Nomm.n6 n79 (Nomm.n1 (C (A 1936287860) (A 0))) n99)

attribute [link_gen] n1 n2 n3 n4 n5 n6 n7 n25 n26 n27 n28 n29 n30 n31 n32 n35 n36 n37 n38 n39
attribute [link_gen] n40 n41 n42 n43 n44 n45 n46 n47 n48 n49 n50 n51 n52 n53 n54 n55 n56 n57 n58 n59
attribute [link_gen] n60 n61 n62 n63 n64 n65 n66 n67 n68 n69 n70 n71 n72 n73 n74 n75 n76 n77 n78 n79
attribute [link_gen] n80 n81 n82 n83 n84 n85 n86 n87 n88 n89 n90 n91 n92 n93 n94 n95 n96 n97 n98 n99
attribute [link_gen] n100

/-- The row of `s6/hed-lore/$`. -/
noncomputable abbrev «s6/hed-lore/$».row : Row := row0

theorem «s6/hed-lore/$».row_at : table.get 0 = some «s6/hed-lore/$».row := by kernel_rfl

/-- The nomm of `s6/hed-lore/$`, as the dump has it. -/
noncomputable def «s6/hed-lore/$».nomm : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.ca.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 24931) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 2))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 1)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ca.hed.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6579560) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 2)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 28) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n0 6) (Nomm.n0 12))))) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.ca.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 24931) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 2))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 1)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ca.hed.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6579560) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 2)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 29) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n0 6) (Nomm.n0 12))))))

theorem «s6/hed-lore/$».nomm_eq : nommOf store table «s6/hed-lore/$».row.c = «s6/hed-lore/$».nomm := by kernel_rfl

/-- **The first fact of `s6/hed-lore/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/hed-lore/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/hed-lore/$».row.k x) :
    minkR lib gul t x (store.env «s6/hed-lore/$».row.f) = nommG lib gul t x «s6/hed-lore/$».nomm :=
  «s6/hed-lore/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/hed-lore/$».row_at row0_checked gul t hx

/-- the formula of row 0: s6/hed-lore/$ -/
noncomputable def formula0 : Noun := (C (C (A 8) (C Pill.nh4b9b8f1a6a36 Pill.comp.h9ec1dc9ce37c)) (C (A 8) (C Pill.nh4b9b8f1a6a36 Pill.comp.h71fd9e0501bb)))

@[link_gen] theorem bell0_formula : (bellAt store table 0).fol = formula0 := by kernel_rfl

/-- The row of `s6/tel-lore/$`. -/
noncomputable abbrev «s6/tel-lore/$».row : Row := row1

theorem «s6/tel-lore/$».row_at : table.get 1 = some «s6/tel-lore/$».row := by kernel_rfl

/-- The nomm of `s6/tel-lore/$`, as the dump has it. -/
noncomputable def «s6/tel-lore/$».nomm : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.ca.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 24931) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 2))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 1)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ca.tel.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7103860) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 2)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 28) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n0 6) (Nomm.n0 13))))) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.ca.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 24931) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 2))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 1)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ca.tel.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7103860) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 2)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 29) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n0 6) (Nomm.n0 13))))))

theorem «s6/tel-lore/$».nomm_eq : nommOf store table «s6/tel-lore/$».row.c = «s6/tel-lore/$».nomm := by kernel_rfl

/-- **The first fact of `s6/tel-lore/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/tel-lore/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/tel-lore/$».row.k x) :
    minkR lib gul t x (store.env «s6/tel-lore/$».row.f) = nommG lib gul t x «s6/tel-lore/$».nomm :=
  «s6/tel-lore/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/tel-lore/$».row_at row1_checked gul t hx

/-- the formula of row 1: s6/tel-lore/$ -/
noncomputable def formula1 : Noun := (C (C (A 8) (C Pill.nhc62cc4eb8a16 Pill.comp.h9ec1dc9ce37c)) (C (A 8) (C Pill.nhc62cc4eb8a16 Pill.comp.h71fd9e0501bb)))

@[link_gen] theorem bell1_formula : (bellAt store table 1).fol = formula1 := by kernel_rfl

/-- The row of `s6/uni-need-ord/$`. -/
noncomputable abbrev «s6/uni-need-ord/$».row : Row := row2

theorem «s6/uni-need-ord/$».row_at : table.get 2 = some «s6/uni-need-ord/$».row := by kernel_rfl

/-- The nomm of `s6/uni-need-ord/$`, as the dump has it. -/
noncomputable def «s6/uni-need-ord/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n0 12) (Nomm.n0 13)) (Nomm.n0 12) n7)

theorem «s6/uni-need-ord/$».nomm_eq : nommOf store table «s6/uni-need-ord/$».row.c = «s6/uni-need-ord/$».nomm := by kernel_rfl

/-- **The first fact of `s6/uni-need-ord/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/uni-need-ord/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/uni-need-ord/$».row.k x) :
    minkR lib gul t x (store.env «s6/uni-need-ord/$».row.f) = nommG lib gul t x «s6/uni-need-ord/$».nomm :=
  «s6/uni-need-ord/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/uni-need-ord/$».row_at row2_checked gul t hx

/-- the formula of row 2: s6/uni-need-ord/$ -/
noncomputable def formula2 : Noun := (C (A 6) x481)

@[link_gen] theorem bell2_formula : (bellAt store table 2).fol = formula2 := by kernel_rfl

/-- the formula of row 9: None -/
noncomputable def formula9 : Noun := (C (A 8) (C (C (A 9) (C (A 1406) (C (A 0) (A 7)))) Pill.nh2bc75d7e5a60))

@[link_gen] theorem bell9_formula : (bellAt store table 9).fol = formula9 := by kernel_rfl

/-- the formula of row 10: None -/
noncomputable def formula10 : Noun := (C (C (A 1) (A 7889260)) (C Pill.nheacabe13a494 Pill.nha0ed403a9f57))

@[link_gen] theorem bell10_formula : (bellAt store table 10).fol = formula10 := by kernel_rfl

/-- the formula of row 11: None -/
noncomputable def formula11 : Noun := (C (A 8) (C (C (A 9) (C (A 1406) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) Pill.nh1039f6d1c8a4)) (C (A 7) (C (C (A 0) (A 3)) Pill.comp.hb7de75ab941a)))) (C (A 0) (A 2))))))))

@[link_gen] theorem bell11_formula : (bellAt store table 11).fol = formula11 := by kernel_rfl

/-- the formula of row 12: None -/
noncomputable def formula12 : Noun := (C (A 8) (C (C (A 9) (C (A 1406) (C (A 0) (A 31)))) (C (A 9) x473)))

@[link_gen] theorem bell12_formula : (bellAt store table 12).fol = formula12 := by kernel_rfl

/-- The row of `s6/msg-need-ord/$`. -/
noncomputable abbrev «s6/msg-need-ord/$».row : Row := row3

theorem «s6/msg-need-ord/$».row_at : table.get 3 = some «s6/msg-need-ord/$».row := by kernel_rfl

/-- The nomm of `s6/msg-need-ord/$`, as the dump has it. -/
noncomputable def «s6/msg-need-ord/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n5 (Nomm.n0 12) (Nomm.n0 26)) (Nomm.n0 12) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (C (A 6) (C Pill.nh83189edbb534 (C x484 (C (A 6) (C (C (A 6) (C Pill.nh87558aa0e3e1 (C (C (A 6) (C Pill.nhf03fc1503e0a (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 1) (C (A 1936287860) (A 0))) (C (A 6) x489)))))))) (some (Prod.mk (bellAt store table 8) (Prod.mk (some (A 0)) Sock.dunno))))))

theorem «s6/msg-need-ord/$».nomm_eq : nommOf store table «s6/msg-need-ord/$».row.c = «s6/msg-need-ord/$».nomm := by kernel_rfl

/-- **The first fact of `s6/msg-need-ord/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/msg-need-ord/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/msg-need-ord/$».row.k x) :
    minkR lib gul t x (store.env «s6/msg-need-ord/$».row.f) = nommG lib gul t x «s6/msg-need-ord/$».nomm :=
  «s6/msg-need-ord/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/msg-need-ord/$».row_at row3_checked gul t hx

/-- the formula of row 3: s6/msg-need-ord/$ -/
noncomputable def formula3 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 0) (A 12)) (C (A 0) (A 26)))) x490))))

@[link_gen] theorem bell3_formula : (bellAt store table 3).fol = formula3 := by kernel_rfl

/-- the formula of row 8: None -/
noncomputable def formula8 : Noun := (C (A 6) (C Pill.nh83189edbb534 (C x484 (C (A 6) (C (C (A 6) (C Pill.nh87558aa0e3e1 (C (C (A 6) (C Pill.nhf03fc1503e0a (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 1) (C (A 1936287860) (A 0))) (C (A 6) x489)))))))

@[link_gen] theorem bell8_formula : (bellAt store table 8).fol = formula8 := by kernel_rfl

/-- The row of `s6/msg-need-ord-fix-aware/$`. -/
noncomputable abbrev «s6/msg-need-ord-fix-aware/$».row : Row := row4

theorem «s6/msg-need-ord-fix-aware/$».row_at : table.get 4 = some «s6/msg-need-ord-fix-aware/$».row := by kernel_rfl

/-- The nomm of `s6/msg-need-ord-fix-aware/$`, as the dump has it. -/
noncomputable def «s6/msg-need-ord-fix-aware/$».nomm : Nomm := (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 0) (A 12)) (C (A 0) (A 26)))) (C (C (A 0) (A 12)) (C (A 6) (C Pill.nh83189edbb534 Pill.nh5ecc36e1bdf7)))))))) (some (Prod.mk (bellAt store table 7) (Prod.mk (some (A 0)) Sock.dunno))))

theorem «s6/msg-need-ord-fix-aware/$».nomm_eq : nommOf store table «s6/msg-need-ord-fix-aware/$».row.c = «s6/msg-need-ord-fix-aware/$».nomm := by kernel_rfl

/-- **The first fact of `s6/msg-need-ord-fix-aware/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/msg-need-ord-fix-aware/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/msg-need-ord-fix-aware/$».row.k x) :
    minkR lib gul t x (store.env «s6/msg-need-ord-fix-aware/$».row.f) = nommG lib gul t x «s6/msg-need-ord-fix-aware/$».nomm :=
  «s6/msg-need-ord-fix-aware/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/msg-need-ord-fix-aware/$».row_at row4_checked gul t hx

/-- the formula of row 4: s6/msg-need-ord-fix-aware/$ -/
noncomputable def formula4 : Noun := (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 0) (A 12)) (C (A 0) (A 26)))) (C (C (A 0) (A 12)) (C (A 6) (C Pill.nh83189edbb534 Pill.nh5ecc36e1bdf7)))))))))

@[link_gen] theorem bell4_formula : (bellAt store table 4).fol = formula4 := by kernel_rfl

/-- the formula of row 7: None -/
noncomputable def formula7 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 0) (A 12)) (C (A 0) (A 26)))) (C (C (A 0) (A 12)) (C (A 6) (C Pill.nh83189edbb534 Pill.nh5ecc36e1bdf7)))))))

@[link_gen] theorem bell7_formula : (bellAt store table 7).fol = formula7 := by kernel_rfl

/-- The row of `s6/msg-need-ord-kept/$`. -/
noncomputable abbrev «s6/msg-need-ord-kept/$».row : Row := row5

theorem «s6/msg-need-ord-kept/$».row_at : table.get 5 = some «s6/msg-need-ord-kept/$».row := by kernel_rfl

/-- The nomm of `s6/msg-need-ord-kept/$`, as the dump has it. -/
noncomputable def «s6/msg-need-ord-kept/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n5 (Nomm.n0 12) (Nomm.n0 26)) (Nomm.n0 12) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 24)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 52)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))) (Nomm.n11d 1851876717 (Nomm.n1 (A 2057427070488563480409969549402476)) (Nomm.n0 0) (store.env 1)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 52)) (Nomm.n0 26) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 52)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 24)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))))) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1701736302) (A 0)) (C (C (A 1701736302) (A 0)) (C (A 1) (A 1))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 0) (A 12)) (C (A 0) (A 26)))) x490))))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31086843545587956346266284909) (C (C (A 0) (A 32767)) (A 0)))) (Nomm.n0 1) (store.env 2))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 28) (Nomm.cons (Nomm.n0 58) (Nomm.n0 59))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 3).fol) (some (Prod.mk (bellAt store table 3) (Prod.mk none Sock.dunno)))))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 Pill.nheed5f12cce4c) (some (Prod.mk (bellAt store table 6) (Prod.mk (some (A 0)) Sock.dunno)))))))))

theorem «s6/msg-need-ord-kept/$».nomm_eq : nommOf store table «s6/msg-need-ord-kept/$».row.c = «s6/msg-need-ord-kept/$».nomm := by kernel_rfl

/-- **The first fact of `s6/msg-need-ord-kept/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/msg-need-ord-kept/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/msg-need-ord-kept/$».row.k x) :
    minkR lib gul t x (store.env «s6/msg-need-ord-kept/$».row.f) = nommG lib gul t x «s6/msg-need-ord-kept/$».nomm :=
  «s6/msg-need-ord-kept/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/msg-need-ord-kept/$».row_at row5_checked gul t hx

/-- the formula of row 5: s6/msg-need-ord-kept/$ -/
noncomputable def formula5 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 6) x48)))

@[link_gen] theorem bell5_formula : (bellAt store table 5).fol = formula5 := by kernel_rfl

/-- the formula of row 6: None -/
noncomputable def formula6 : Noun := Pill.nheed5f12cce4c

@[link_gen] theorem bell6_formula : (bellAt store table 6).fol = formula6 := by kernel_rfl

/-- The row of `row6/`. -/
noncomputable abbrev «row6/».row : Row := row6

theorem «row6/».row_at : table.get 6 = some «row6/».row := by kernel_rfl

/-- The nomm of `row6/`, as the dump has it. -/
noncomputable def «row6/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 24)) n27 n32)

theorem «row6/».nomm_eq : nommOf store table «row6/».row.c = «row6/».nomm := by kernel_rfl

/-- **The first fact of `row6/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row6/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row6/».row.k x) :
    minkR lib gul t x (store.env «row6/».row.f) = nommG lib gul t x «row6/».nomm :=
  «row6/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row6/».row_at row6_checked gul t hx

/-- The row of `row7/`. -/
noncomputable abbrev «row7/».row : Row := row7

theorem «row7/».row_at : table.get 7 = some «row7/».row := by kernel_rfl

/-- The nomm of `row7/`, as the dump has it. -/
noncomputable def «row7/».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) n73)

theorem «row7/».nomm_eq : nommOf store table «row7/».row.c = «row7/».nomm := by kernel_rfl

/-- **The first fact of `row7/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row7/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row7/».row.k x) :
    minkR lib gul t x (store.env «row7/».row.f) = nommG lib gul t x «row7/».nomm :=
  «row7/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row7/».row_at row7_checked gul t hx

/-- The row of `row8/`. -/
noncomputable abbrev «row8/».row : Row := row8

theorem «row8/».row_at : table.get 8 = some «row8/».row := by kernel_rfl

/-- The nomm of `row8/`, as the dump has it. -/
noncomputable def «row8/».nomm : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 24)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 52)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))) n78 n100)

theorem «row8/».nomm_eq : nommOf store table «row8/».row.c = «row8/».nomm := by kernel_rfl

/-- **The first fact of `row8/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row8/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row8/».row.k x) :
    minkR lib gul t x (store.env «row8/».row.f) = nommG lib gul t x «row8/».nomm :=
  «row8/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row8/».row_at row8_checked gul t hx

/-- The row of `row9/`. -/
noncomputable abbrev «row9/».row : Row := row9

theorem «row9/».row_at : table.get 9 = some «row9/».row := by kernel_rfl

/-- The nomm of `row9/`, as the dump has it. -/
noncomputable def «row9/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 0)) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 24)))) (C Pill.nhc0c1273e0a1d (C (A 1) (A 1))))) (C (C (A 1) (C (A 1701736302) (A 0))) (C (C (A 0) (A 12)) (C (A 0) (A 13))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 50) (Nomm.n0 26)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 51) (Nomm.n0 27)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno))))))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.cons (Nomm.n0 12) (Nomm.n0 13))))))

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
noncomputable def «row12/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 31) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 0)) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 24)))) (C Pill.nhc0c1273e0a1d (C (A 1) (A 1))))) (C (C (A 1) (C (A 1701736302) (A 0))) (C (C (A 0) (A 12)) (C (A 0) (A 13))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 12) (Nomm.n0 4)) (Nomm.n0 7)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 13) (Nomm.n0 5)) (Nomm.n0 7)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno))))))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.cons (Nomm.n0 12) (Nomm.n0 13))))))

theorem «row12/».nomm_eq : nommOf store table «row12/».row.c = «row12/».nomm := by kernel_rfl

/-- **The first fact of `row12/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row12/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row12/».row.k x) :
    minkR lib gul t x (store.env «row12/».row.f) = nommG lib gul t x «row12/».nomm :=
  «row12/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row12/».row_at row12_checked gul t hx

end Gen.NeedOrdRegs
end Link
end Formalization
