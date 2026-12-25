import proofs.generated.Link.SoftEmit.Checked
import proofs.Link.Checker.Attr

/-
The first fact of each arm of this table (`ARM.runs_nomm`): `+mink` on the arm's formula in the pill returns what the
Lean evaluator of nomm returns on the arm's nomm.  It follows from the row's check by the theorem of the checker.
Arms: s6/sure-at/$ s6/comp/$/soft-cut/$/^0/$ s6/comp/$/soft-cut/$ s6/gep/$ s6/need-to-ordered/$+ s6/comp/$/need-has-none/$ s6/comp/$/flatten-need/$ s6/comp/$/emir/$ s6/comp/$/emit/$ s6/comp/$/need-ord-alloc-regs/$ s6/comp/$/mono-try-call/$/^0/$ s6/comp/$/mono-try-call/$ s6/comp/$/soft-try/$ s6/comp/$/soft-cons/$/^0/$ s6/comp/$/soft-cons/$ s6/comp/$/soft-walk-emit/$ s6/comp/$/soft-walks/$/^0/$ s6/comp/$/soft-walks/$ s6/comp/$/soft-axes/$/^0/$ s6/comp/$/soft-axes/$ s6/comp/$/soft-fits/$/^0/$/^0/$ s6/comp/$/soft-fits/$/^0/$ s6/comp/$/soft-fits/$ s7/jmp-regs/$+ s7/get-regs/$ s6/comp/$/soft-free/$/^0/$/^0/$ s6/comp/$/soft-free/$/^0/$ s6/comp/$/soft-free/$ s6/comp/$/soft-emit/$/^0/$ s6/comp/$/soft-emit/$/^4/$/^0/$ s6/comp/$/soft-emit/$/^4/$/^1/$ s6/comp/$/soft-emit/$/^4/$ s6/comp/$/soft-emit/$/^6/$ s6/comp/$/soft-emit/$/^7/$ s6/comp/$/soft-emit/$ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.SoftEmit

open Nock

open SkaModel

noncomputable def x617 : Noun := link_no_info% C (C (A 3) (C (A 0) (A 24))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 3) (C (A 0) (A 26))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 26)))) (C (C (A 6) (C (C (A 3) (C (A 0) (A 27))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 1) (A 0)) (C (A 1) (A 1)))))))))
noncomputable def x618 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 12)))) (C (C (A 1) (C (A 1701736302) (A 0))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 12)))) (C (C (A 0) (A 26)) (C (A 6) (C (C (A 3) (C (A 0) (A 12))) (C (C (A 0) (A 12)) (C (A 11) (C (C (A 1936945012) (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 12))))) (C (A 0) (A 26)))))))))))
noncomputable def x619 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 12)))) (C (C (A 1) (C (A 1701736302) (A 0))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 12)))) (C (C (A 0) (A 27)) (C (A 6) (C (C (A 3) (C (A 0) (A 12))) (C (C (A 0) (A 13)) (C (A 11) (C (C (A 1936945012) (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 12))))) (C (A 0) (A 27)))))))))))
noncomputable def n3 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1701736302) (A 0)) (C (A 1) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 24)))) (C (C (A 1) (A 0)) (C (A 6) x617))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 58) (Nomm.n0 59)) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 24)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n3 (Nomm.n0 24)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n3 (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 26)) (Nomm.n6 (Nomm.n3 (Nomm.n0 27)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))))))))
noncomputable def n4 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 524287) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.cap.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7364963) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 28) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 36).fol) (some (Prod.mk (bellAt store table 36) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n5 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 524287) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.mas.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7561581) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 28) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 37).fol) (some (Prod.mk (bellAt store table 37) (Prod.mk none Sock.dunno))))))
noncomputable def n6 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 12)))) (C (C (A 1) (C (A 1701736302) (A 0))) (C (A 6) x618))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 58) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 12)) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 12)) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 12)) (Nomm.n0 26) (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n0 12) (Nomm.n11d 1936945012 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 12)) (Nomm.n0 26) (store.env 68)))))))))
noncomputable def n7 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.so.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28531) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.so.hed.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6579560) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 59) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n0 6) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 12)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 13)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))) (Nomm.n1 (C (A 1) (A 0))) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 26)) (Nomm.cons (Nomm.n0 24) (Nomm.n0 26))))))))
noncomputable def n8 : Nomm := (Nomm.cons n6 n7)
noncomputable def n9 : Nomm := (Nomm.cons n5 n8)
noncomputable def n10 : Nomm := (Nomm.n10 6 n9 (Nomm.n0 1))
noncomputable def n11 : Nomm := (Nomm.n7 n10 (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno)))))
noncomputable def n12 : Nomm := (Nomm.n7 (Nomm.n0 3) n11)
noncomputable def n13 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 524287) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.mas.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7561581) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 28) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 37).fol) (some (Prod.mk (bellAt store table 37) (Prod.mk none Sock.dunno))))))
noncomputable def n14 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 12)))) (C (C (A 1) (C (A 1701736302) (A 0))) (C (A 6) x619))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 58) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 12)) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 12)) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 12)) (Nomm.n0 27) (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n0 13) (Nomm.n11d 1936945012 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 12)) (Nomm.n0 27) (store.env 132)))))))))
noncomputable def n15 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.so.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28531) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.so.tel.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7103860) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 59) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n0 6) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 12)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 13)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))) (Nomm.n1 (C (A 1) (A 0))) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 27)) (Nomm.cons (Nomm.n0 25) (Nomm.n0 27))))))))
noncomputable def n16 : Nomm := (Nomm.cons n14 n15)
noncomputable def n17 : Nomm := (Nomm.cons n13 n16)
noncomputable def n18 : Nomm := (Nomm.n10 6 n17 (Nomm.n0 1))
noncomputable def n19 : Nomm := (Nomm.n7 n18 (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno)))))
noncomputable def n20 : Nomm := (Nomm.n7 (Nomm.n0 3) n19)
noncomputable def n21 : Nomm := (Nomm.n11d 1936945012 (Nomm.n5 (Nomm.n1 (A 3)) (Nomm.n0 2)) n20 (store.env 4679))
noncomputable def n22 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 2)) (Nomm.n0 2)) n12 n21)
noncomputable def n23 : Nomm := (Nomm.n7 n4 n22)
noncomputable def x620 : Noun := link_no_info% C (C (A 0) (A 3)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C Pill.nhfb664d8478f2 (C (C (A 8) (C (C (A 9) (C (A 94) (C (A 0) (A 7)))) Pill.comp.h718d5d81c994)) (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 11) (C (A 0) (A 255)))) (C (A 9) (C (A 686) (C (A 0) (A 1)))))) Pill.comp.h33e37faac32a))))) (C (A 0) (A 1))))))
noncomputable def x621 : Noun := link_no_info% C (C (A 0) (A 3)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C Pill.nhfb664d8478f2 (C (C (A 8) (C (C (A 9) (C (A 22) (C (A 0) (A 7)))) Pill.comp.h718d5d81c994)) (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 11) (C (A 0) (A 255)))) (C (A 9) (C (A 47) (C (A 0) (A 1)))))) Pill.comp.h33e37faac32a))))) (C (A 0) (A 1))))))
noncomputable def x622 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 12)))) (C Pill.nh9dcc97932720 (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 22) (C (A 0) (A 524287)))) Pill.comp.h9ec1dc9ce37c)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 2)) (C (A 0) (A 2)))) (C (C (A 7) x620) (C (A 11) (C (C (A 1936945012) (C (A 5) (C (C (A 1) (A 3)) (C (A 0) (A 2))))) (C (A 7) x621)))))))))
noncomputable def n27 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 998)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 999)) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 996)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1023) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 1701736302) (A 0)) (C (A 1) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) x622)) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 2022) (Nomm.cons (Nomm.n0 506) (Nomm.n0 1014))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno)))))) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))
noncomputable def n28 : Nomm := (Nomm.cons (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 268435455) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.peg.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6776176) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 8166) (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 2)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 38).fol) (some (Prod.mk (bellAt store table 38) (Prod.mk none Sock.dunno)))))) (Nomm.n1 (A 1))) (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 268435455) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.peg.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6776176) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 8166) (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 3)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 38).fol) (some (Prod.mk (bellAt store table 38) (Prod.mk none Sock.dunno)))))) (Nomm.n1 (A 1))))
noncomputable def n29 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 268435455) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.cap.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7364963) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 8167) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 36).fol) (some (Prod.mk (bellAt store table 36) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n30 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 2)) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.cons (Nomm.n0 4070) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 268435455) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.mas.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7561581) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 8167) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 37).fol) (some (Prod.mk (bellAt store table 37) (Prod.mk none Sock.dunno))))))) (Nomm.n1 (C (A 0) (A 1))))) (Nomm.n11d 1936945012 (Nomm.n5 (Nomm.n1 (A 3)) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n1 (C (A 0) (A 1))) (Nomm.cons (Nomm.n0 4070) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 268435455) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.mas.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7561581) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 8167) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 37).fol) (some (Prod.mk (bellAt store table 37) (Prod.mk none Sock.dunno))))))))) (store.env 2944)))
noncomputable def n31 : Nomm := (Nomm.n7 n29 n30)
noncomputable def n32 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 4071)) n28 n31)
noncomputable def n33 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 4070)) (Nomm.n1 (C (C (A 0) (A 1)) (C (A 0) (A 1)))) n32)
noncomputable def n34 : Nomm := (Nomm.cons n33 (Nomm.n0 1))
noncomputable def n35 : Nomm := (Nomm.cons (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 268435455) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 16367) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.has.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7561576) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n0 126) (Nomm.n0 62))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 39).fol) (some (Prod.mk (bellAt store table 39) (Prod.mk none Sock.dunno)))))) (Nomm.n1 (A 0)) (Nomm.cons (Nomm.cons (Nomm.n1 (A 7103843)) (Nomm.n0 2040)) (Nomm.n1 (A 0)))) (Nomm.n0 1))
noncomputable def n36 : Nomm := (Nomm.n10 16367 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 536870911) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 32751) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.put.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7632240) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n0 254) (Nomm.n0 126))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 40).fol) (some (Prod.mk (bellAt store table 40) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n37 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 536870911) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 32750) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.get.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7628135) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n0 254) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1073741823) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.peg.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6776176) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 254) (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 2)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 38).fol) (some (Prod.mk (bellAt store table 38) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 41).fol) (some (Prod.mk (bellAt store table 41) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n38 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1073741823) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 65518) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.get.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7628135) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n0 510) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 2147483647) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.peg.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6776176) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 510) (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 3)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 38).fol) (some (Prod.mk (bellAt store table 38) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 41).fol) (some (Prod.mk (bellAt store table 41) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n39 : Nomm := (Nomm.n10 1048558 (Nomm.n6 (Nomm.n0 6) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 34359738367) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 2097134) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.put.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7632240) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n0 16382) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 68719476735) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.peg.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6776176) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 16382) (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 2)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 38).fol) (some (Prod.mk (bellAt store table 38) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 62)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 42).fol) (some (Prod.mk (bellAt store table 42) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1048558)) (Nomm.n0 1))
noncomputable def n40 : Nomm := (Nomm.n10 1048558 (Nomm.n6 (Nomm.n0 2) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 34359738367) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 2097134) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.put.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7632240) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n0 16382) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 68719476735) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.peg.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6776176) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 16382) (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 3)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 38).fol) (some (Prod.mk (bellAt store table 38) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 30)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 42).fol) (some (Prod.mk (bellAt store table 42) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1048558)) (Nomm.n0 1))
noncomputable def n41 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 124 (Nomm.cons (Nomm.n0 30) (Nomm.cons (Nomm.n0 4092) (Nomm.cons (Nomm.n0 2040) (Nomm.n0 2041)))) (Nomm.n10 6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 68719476735) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.peg.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6776176) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 16382) (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 2)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 38).fol) (some (Prod.mk (bellAt store table 38) (Prod.mk none Sock.dunno)))))) (Nomm.n0 2047))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 1).fol) (some (Prod.mk (bellAt store table 1) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n42 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 503 (Nomm.cons (Nomm.n0 22) (Nomm.n0 23)) (Nomm.n10 124 (Nomm.cons (Nomm.n0 30) (Nomm.cons (Nomm.n0 8189) (Nomm.cons (Nomm.n0 4090) (Nomm.n0 4091)))) (Nomm.n10 6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 137438953471) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.peg.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6776176) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 32766) (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 3)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 38).fol) (some (Prod.mk (bellAt store table 38) (Prod.mk none Sock.dunno)))))) (Nomm.n0 4095)))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 1).fol) (some (Prod.mk (bellAt store table 1) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n43 : Nomm := (Nomm.n10 6 (Nomm.cons (Nomm.n0 4094) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n0 2) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n0 3) (Nomm.n6 (Nomm.n6 (Nomm.n6 (Nomm.n0 30) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n3 (Nomm.n0 510)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))) (Nomm.n1 (A 0)) (Nomm.cons (Nomm.cons (Nomm.n1 (A 6579560)) (Nomm.cons (Nomm.n0 1048568) (Nomm.n0 126))) (Nomm.n1 (A 0)))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n0 2) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 60) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n0 2) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n0 3) (Nomm.n6 (Nomm.n6 (Nomm.n6 (Nomm.n0 14) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n3 (Nomm.n0 254)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))) (Nomm.n1 (A 0)) (Nomm.cons (Nomm.cons (Nomm.n1 (A 7102836)) (Nomm.cons (Nomm.n0 1048568) (Nomm.n0 62))) (Nomm.n1 (A 0)))))) (Nomm.n0 28)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 43).fol) (some (Prod.mk (bellAt store table 43) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 43).fol) (some (Prod.mk (bellAt store table 43) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 43).fol) (some (Prod.mk (bellAt store table 43) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 2))
noncomputable def n44 : Nomm := (Nomm.n7 n43 (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 43).fol) (some (Prod.mk (bellAt store table 43) (Prod.mk none Sock.dunno)))))
noncomputable def n45 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 2) (Nomm.n0 1)) n44)
noncomputable def n46 : Nomm := (Nomm.n7 (Nomm.n0 3) n45)
noncomputable def n47 : Nomm := (Nomm.cons (Nomm.n0 16382) n46)
noncomputable def n48 : Nomm := (Nomm.n10 6 n47 (Nomm.n0 2))
noncomputable def n49 : Nomm := (Nomm.n7 n48 (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 43).fol) (some (Prod.mk (bellAt store table 43) (Prod.mk none Sock.dunno)))))
noncomputable def n50 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 2) (Nomm.n0 1)) n49)
noncomputable def n51 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 137438953471) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.weld.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1684825463) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) n50)
noncomputable def n52 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 137438953471) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.weld.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1684825463) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 58) (Nomm.n0 26)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 43).fol) (some (Prod.mk (bellAt store table 43) (Prod.mk none Sock.dunno)))))) (Nomm.cons (Nomm.n0 22) (Nomm.n0 23)))
noncomputable def n53 : Nomm := (Nomm.cons n51 n52)
noncomputable def n54 : Nomm := (Nomm.cons n53 (Nomm.n0 1048574))
noncomputable def n55 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n54)
noncomputable def n56 : Nomm := (Nomm.n7 (Nomm.n10 1048574 (Nomm.n0 5) (Nomm.n0 1)) n55)
noncomputable def n57 : Nomm := (Nomm.n7 n42 n56)
noncomputable def n58 : Nomm := (Nomm.n7 (Nomm.n0 1) n57)
noncomputable def n59 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n58)
noncomputable def n60 : Nomm := (Nomm.n7 (Nomm.n10 524286 (Nomm.n0 5) (Nomm.n0 1)) n59)
noncomputable def n61 : Nomm := (Nomm.n7 n41 n60)
noncomputable def n62 : Nomm := (Nomm.n7 (Nomm.n0 1) n61)
noncomputable def n63 : Nomm := (Nomm.n7 n40 n62)
noncomputable def n64 : Nomm := (Nomm.n7 n39 n63)
noncomputable def n65 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 4090)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n0 1)) n64)
noncomputable def n66 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 2040)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n0 1)) n65)
noncomputable def n67 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n66)
noncomputable def n68 : Nomm := (Nomm.n7 (Nomm.n10 65534 (Nomm.n0 5) (Nomm.n0 1)) n67)
noncomputable def n69 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n7 (Nomm.n0 8191) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n0 12) (Nomm.n10 2 (Nomm.n4 (Nomm.n0 12)) (Nomm.n0 6))))) (Nomm.cons (Nomm.n0 13) (Nomm.n0 32766)))) (Nomm.n0 1)) n68)
noncomputable def n70 : Nomm := (Nomm.n7 (Nomm.n0 1) n69)
noncomputable def n71 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n70)
noncomputable def n72 : Nomm := (Nomm.n7 (Nomm.n10 32766 (Nomm.n0 5) (Nomm.n0 1)) n71)
noncomputable def n73 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n7 (Nomm.n0 4095) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n0 12) (Nomm.n10 2 (Nomm.n4 (Nomm.n0 12)) (Nomm.n0 6))))) (Nomm.cons (Nomm.n0 13) (Nomm.n0 16382)))) (Nomm.n0 1)) n72)
noncomputable def n74 : Nomm := (Nomm.n7 (Nomm.n0 1) n73)
noncomputable def n75 : Nomm := (Nomm.n7 n38 n74)
noncomputable def n76 : Nomm := (Nomm.n7 n37 n75)
noncomputable def n77 : Nomm := (Nomm.n7 n36 n76)
noncomputable def n78 : Nomm := (Nomm.n7 n35 n77)
noncomputable def n79 : Nomm := (Nomm.n7 n34 n78)
noncomputable def n80 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 2020)) (Nomm.n6 (Nomm.n5 (Nomm.n0 504) (Nomm.n0 4042)) (Nomm.n1 (A 0)) (Nomm.cons (Nomm.cons (Nomm.n1 (A 7761773)) (Nomm.cons (Nomm.n0 504) (Nomm.n0 4042))) (Nomm.n1 (A 0)))) (Nomm.n1 (A 0))) (Nomm.n0 1)) n79)
noncomputable def n81 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 996)) (Nomm.cons (Nomm.n0 3990) (Nomm.n0 3991)) (Nomm.cons (Nomm.n0 996) (Nomm.n0 997))) (Nomm.n0 1)) n80)
noncomputable def n82 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 996)) (Nomm.cons (Nomm.cons (Nomm.n6 (Nomm.n5 (Nomm.n0 248) (Nomm.n0 997)) (Nomm.n1 (A 0)) (Nomm.cons (Nomm.cons (Nomm.n1 (A 7761773)) (Nomm.cons (Nomm.n0 248) (Nomm.n0 997))) (Nomm.n1 (A 0)))) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n0 1006) (Nomm.n0 1007)))) (Nomm.n0 254)) n81)
noncomputable def n83 : Nomm := (Nomm.n6 n27 (Nomm.cons (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.cons (Nomm.cons (Nomm.n0 998) (Nomm.cons (Nomm.n0 248) (Nomm.n0 498))) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n0 1006) (Nomm.n0 1007)))) (Nomm.n0 254)) n82)
noncomputable def n84 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 996)) (Nomm.n11d 1851876717 (Nomm.n1 (A 154789619477941176226240918350076600684)) (Nomm.n0 0) (store.env 2)) n83)
noncomputable def n85 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 996)) (Nomm.cons (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n0 1006) (Nomm.n0 1007)))) (Nomm.n0 254)) n84)
noncomputable def x623 : Noun := link_no_info% C (C (A 1) (A 0)) (C (A 6) (C (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 89591) (C (A 0) (A 1023)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 2022)) (C (C (A 0) (A 506)) (C (A 0) (A 1014))))) (C (A 0) (A 2)))))))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 1) (A 0)) (C (A 1) (A 1)))))
noncomputable def x624 : Noun := link_no_info% C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 998)))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 999)))) (C (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 996)))) x623)) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1)))
noncomputable def x625 : Noun := link_no_info% C (C (C (C (A 6) (C (C (A 5) (C (C (A 0) (A 248)) (C (A 0) (A 997)))) (C (C (A 1) (A 0)) (C (C (C (A 1) (A 7761773)) (C (C (A 0) (A 248)) (C (A 0) (A 997)))) (C (A 1) (A 0)))))) (C (C (A 1) (A 0)) (C (C (A 0) (A 1006)) (C (A 0) (A 1007))))) (C (A 0) (A 254))) (C (A 8) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 996)))) (C (C (C (A 0) (A 3990)) (C (A 0) (A 3991))) (C (C (A 0) (A 996)) (C (A 0) (A 997)))))) (C (A 8) Pill.comp.hde1260e2eb37)))
noncomputable def x626 : Noun := link_no_info% C (C (A 11) (C (C (A 1851876717) (C (A 1) (A 154789619477941176226240918350076600684))) (C (A 0) (A 0)))) (C (A 6) (C (C (A 6) x624) (C (C (C (C (A 1) (A 0)) (C (C (C (C (A 0) (A 998)) (C (C (A 0) (A 248)) (C (A 0) (A 498)))) (C (A 1) (A 0))) (C (C (A 0) (A 1006)) (C (A 0) (A 1007))))) (C (A 0) (A 254))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 996)))) x625)))))
noncomputable def x627 : Noun := link_no_info% C (C (A 1) (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 996)))) (C (C (C (C (A 1) (A 0)) (C (C (A 1) (A 0)) (C (C (A 0) (A 1006)) (C (A 0) (A 1007))))) (C (A 0) (A 254))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 996)))) x626)))))))) (C (A 9) (C (A 2) (C (A 0) (A 1))))
noncomputable def x628 : Noun := link_no_info% C (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 4194303)))) (C (A 9) (C (A 764) (C (A 10) (C (C (A 6) (C (A 0) (A 8062))) (C (A 0) (A 2)))))))) Pill.comp.hdefe7ce3038e)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C (C (A 0) (A 56)) (C (A 0) (A 10))))))) (C (A 8) (C (C (A 1) (A 1)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x627)))))
noncomputable def n92 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 524287) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.lth.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6845548) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 29) (Nomm.n0 28)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 44).fol) (some (Prod.mk (bellAt store table 44) (Prod.mk none Sock.dunno))))))
noncomputable def n93 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 524287) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.sub.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6452595) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 262143) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.met.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7628141) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.n0 29)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 45).fol) (some (Prod.mk (bellAt store table 45) (Prod.mk none Sock.dunno))))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 262143) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.met.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7628141) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.n0 28)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 45).fol) (some (Prod.mk (bellAt store table 45) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 46).fol) (some (Prod.mk (bellAt store table 46) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n94 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 524287) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.rsh.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6845298) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 2))) (Nomm.n0 61)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 47).fol) (some (Prod.mk (bellAt store table 47) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n95 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1048575) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.bex.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7890274) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 48).fol) (some (Prod.mk (bellAt store table 48) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n96 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 2097151) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.dis.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7563620) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 253) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.dec.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6514020) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 6) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 49).fol) (some (Prod.mk (bellAt store table 49) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 50).fol) (some (Prod.mk (bellAt store table 50) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.con.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7237475) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 6) (Nomm.n0 14)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 51).fol) (some (Prod.mk (bellAt store table 51) (Prod.mk none Sock.dunno))))))))
noncomputable def n97 : Nomm := (Nomm.n7 n95 n96)
noncomputable def n98 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n0 2) (Nomm.n0 60)) n97 (Nomm.n1 (A 0)))
noncomputable def n99 : Nomm := (Nomm.n7 n94 n98)
noncomputable def n100 : Nomm := (Nomm.n7 n93 n99)
noncomputable def n101 : Nomm := (Nomm.n6 n92 (Nomm.n1 (A 0)) n100)
noncomputable def n102 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n0 12) (Nomm.n0 13)) (Nomm.n1 (C (A 0) (A 1))) n101)
noncomputable def n103 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 13)) (Nomm.n0 0) n102)
noncomputable def x629 : Noun := link_no_info% C (C (A 9) (C (A 79) (C (A 0) (A 524287)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 10710) (C (A 0) (A 262143)))) Pill.nh231cd9a857d1)))) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 10710) (C (A 0) (A 262143)))) Pill.nh65b6c05a676d)))))) (C (A 0) (A 2))))))
noncomputable def x630 : Noun := link_no_info% C (C (A 8) (C (C (A 9) (C (A 1518) (C (A 0) (A 2097151)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 253)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 2398) (C (A 0) (A 4194303)))) Pill.comp.hfccb6ab58cc1)))))) (C (A 0) (A 2)))))))) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 9) (C (A 756) (C (A 0) (A 4194303)))) Pill.comp.h0cec1da81978)))
noncomputable def x631 : Noun := link_no_info% C (C (A 8) x629) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 21438) (C (A 0) (A 524287)))) Pill.nhe73cf5bced11)) (C (A 6) (C (C (A 5) (C (C (A 0) (A 2)) (C (A 0) (A 60)))) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 2676) (C (A 0) (A 1048575)))) Pill.comp.hc5808a113229)) (C (A 8) x630))) (C (A 1) (A 0)))))))
noncomputable def x632 : Noun := link_no_info% C (C (A 0) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 13)))) (C (C (A 0) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 0) (A 12)) (C (A 0) (A 13)))) (C (C (A 1) (C (A 0) (A 1))) (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 2399) (C (A 0) (A 524287)))) Pill.nh9c463d8a4981)) (C (C (A 1) (A 0)) (C (A 8) x631))))))))))
noncomputable def x633 : Noun := link_no_info% C (C (C (A 1) (A 1752461154)) (C Pill.nh2af91fd6bf96 (C (A 8) (C (C (A 0) (A 1)) Pill.nh7eced90ac04a)))) (C (A 11) (C (C (A 1936945012) (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 12))))) (C (C (A 1) (A 7889260)) (C (C (A 8) (C (C (A 0) (A 1)) Pill.nh69fcae1317ce)) (C (A 8) (C (C (A 0) (A 1)) Pill.comp.hee3f3036228f))))))
noncomputable def x634 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 12)))) (C (C (A 1) (C (A 1701736302) (A 0))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 12)))) (C (C (A 1) (C (A 1936287860) (A 0))) (C (A 6) (C (C (A 3) (C (A 0) (A 12))) (C Pill.nhda8fbbcd91ce (C (A 6) (C (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 12)))) x633)))))))))
noncomputable def x635 : Noun := link_no_info% C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 12)))))))))) (C (C (A 1) (A 1)) (C (A 6) (C Pill.comp.h103def9cddb6 (C (C (A 1) (A 0)) (C (A 6) (C Pill.comp.h07541e01ff6d (C (C (A 1) (A 0)) (C (A 1) (A 1)))))))))
noncomputable def n111 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.weld.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1684825463) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 28) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 6).fol) (some (Prod.mk (bellAt store table 6) (Prod.mk none Sock.dunno))))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 29) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 6).fol) (some (Prod.mk (bellAt store table 6) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 43).fol) (some (Prod.mk (bellAt store table 43) (Prod.mk none Sock.dunno))))))
noncomputable def n112 : Nomm := (Nomm.cons (Nomm.n0 26) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.weld.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1684825463) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 118) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 6).fol) (some (Prod.mk (bellAt store table 6) (Prod.mk none Sock.dunno))))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 119) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 6).fol) (some (Prod.mk (bellAt store table 6) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 43).fol) (some (Prod.mk (bellAt store table 43) (Prod.mk none Sock.dunno)))))))
noncomputable def n113 : Nomm := (Nomm.n11d 1936945012 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 12)) (Nomm.cons (Nomm.n0 26) (Nomm.cons (Nomm.n0 54) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.weld.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1684825463) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 238) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 6).fol) (some (Prod.mk (bellAt store table 6) (Prod.mk none Sock.dunno))))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 239) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 6).fol) (some (Prod.mk (bellAt store table 6) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 43).fol) (some (Prod.mk (bellAt store table 43) (Prod.mk none Sock.dunno)))))))) (store.env 3885))
noncomputable def n114 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 12)) n112 n113)
noncomputable def n115 : Nomm := (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) n111 n114)
noncomputable def n116 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 12)) (Nomm.cons (Nomm.n0 13) (Nomm.n1 (A 0))) n115)
noncomputable def n117 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 12)) (Nomm.n1 (A 0)) n116)
noncomputable def x636 : Noun := link_no_info% C (C (A 0) (A 54)) (C (A 8) (C (C (A 9) (C (A 12515316) (C (A 0) (A 4194303)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 0) (A 1)) Pill.nh69fcae1317ce)))) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 0) (A 1)) Pill.comp.hee3f3036228f)))))) (C (A 0) (A 2))))))))
noncomputable def x637 : Noun := link_no_info% C (C (C (A 0) (A 26)) (C (A 8) (C (C (A 9) (C (A 12515316) (C (A 0) (A 4194303)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) Pill.nh2af91fd6bf96)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 0) (A 1)) Pill.nh7eced90ac04a)))))) (C (A 0) (A 2))))))))) (C (A 11) (C (C (A 1936945012) (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 12))))) (C (C (A 0) (A 26)) x636)))
noncomputable def x638 : Noun := link_no_info% C (C (A 8) (C (C (A 9) (C (A 12515316) (C (A 0) (A 4194303)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) Pill.nhd51924552588)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 0) (A 1)) Pill.comp.h71fd9e0501bb)))))) (C (A 0) (A 2)))))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 12)))) x637))
noncomputable def n121 : Nomm := (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n0 12) (Nomm.n10 2 (Nomm.n4 (Nomm.n0 12)) (Nomm.n0 6)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 62 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.cons (Nomm.cons (Nomm.n1 (A 1936287860)) (Nomm.n0 2)) (Nomm.n0 62))))))
noncomputable def n122 : Nomm := (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 12) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 9).fol) (some (Prod.mk (bellAt store table 9) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 62 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 29) (Nomm.n0 3)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 9).fol) (some (Prod.mk (bellAt store table 9) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 126 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 12)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 4)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n0 0) (Nomm.cons (Nomm.cons (Nomm.n0 6) (Nomm.n0 2)) (Nomm.n0 126)))))))))))
noncomputable def n123 : Nomm := (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n0 12) (Nomm.n10 2 (Nomm.n4 (Nomm.n0 12)) (Nomm.n0 6)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 62 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 58) (Nomm.n0 3)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 9).fol) (some (Prod.mk (bellAt store table 9) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 126 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 123) (Nomm.n0 7)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 9).fol) (some (Prod.mk (bellAt store table 9) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 254 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 12)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 4)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n0 0) (Nomm.cons (Nomm.cons (Nomm.n1 (A 1752461154)) (Nomm.cons (Nomm.n0 14) (Nomm.cons (Nomm.n0 6) (Nomm.n0 2)))) (Nomm.n0 254)))))))))))))))
noncomputable def n124 : Nomm := (Nomm.n7 (Nomm.n10 62 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n0 12) (Nomm.n10 2 (Nomm.n4 (Nomm.n0 12)) (Nomm.n0 6)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 126 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 122) (Nomm.n0 7)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 9).fol) (some (Prod.mk (bellAt store table 9) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 254 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 251) (Nomm.n0 15)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 9).fol) (some (Prod.mk (bellAt store table 9) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 510 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.cons (Nomm.cons (Nomm.n1 (A 7889260)) (Nomm.cons (Nomm.n0 30) (Nomm.cons (Nomm.n0 14) (Nomm.cons (Nomm.n0 6) (Nomm.n0 2))))) (Nomm.n0 510))))))))))))))))
noncomputable def n125 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n0 12) (Nomm.n10 2 (Nomm.n4 (Nomm.n0 12)) (Nomm.n0 6)))))) (Nomm.n0 1)) n124)
noncomputable def n126 : Nomm := (Nomm.n7 (Nomm.n0 1) n125)
noncomputable def n127 : Nomm := (Nomm.n11d 1936945012 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 12)) n126 (store.env 4392))
noncomputable def n128 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 12)) n123 n127)
noncomputable def n129 : Nomm := (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) n122 n128)
noncomputable def n130 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 12)) n121 n129)
noncomputable def x639 : Noun := link_no_info% C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 47871) (C (A 0) (A 7)))))) (C (A 7) (C (C (A 10) (C (C (A 62) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (C (C (A 1) (A 1936287860)) (C (A 0) (A 2))) (C (A 0) (A 62))))))))))
noncomputable def x640 : Noun := link_no_info% C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C Pill.nh147bb9e59927 (C (A 7) (C (C (A 10) (C (C (A 126) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 6) (C Pill.comp.h52fb39f7837e (C (C (A 0) (A 0)) (C (C (C (A 0) (A 6)) (C (A 0) (A 2))) (C (A 0) (A 126)))))))))))))
noncomputable def x641 : Noun := link_no_info% C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 123))) (C (A 0) (A 7)))))))) (C (A 7) (C (C (A 10) (C (C (A 254) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 6) (C Pill.comp.h52fb39f7837e (C (C (A 0) (A 0)) (C Pill.comp.h1ef321e7525f (C (A 0) (A 254))))))))))
noncomputable def x642 : Noun := link_no_info% C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) Pill.nhc5c259fae36d)) (C (A 7) (C (C (A 10) (C (C (A 126) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x641)))))))))))
noncomputable def x643 : Noun := link_no_info% C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 251))) (C (A 0) (A 15)))))))) (C (A 7) (C (C (A 10) (C (C (A 510) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (C (C (A 1) (A 7889260)) Pill.comp.h4a7e55d2ae6d) (C (A 0) (A 510)))))))
noncomputable def x644 : Noun := link_no_info% C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 122))) (C (A 0) (A 7)))))))) (C (A 7) (C (C (A 10) (C (C (A 254) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x643)))))))))
noncomputable def x645 : Noun := link_no_info% C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 47871) (C (A 0) (A 15)))))) (C (A 7) (C (C (A 10) (C (C (A 126) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) x644))))))))))
noncomputable def x646 : Noun := link_no_info% C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 47871) (C (A 0) (A 7)))))) (C (A 7) (C (C (A 10) (C (C (A 62) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) x642))))))) (C (A 11) (C (C (A 1936945012) (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 12))))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 47871) (C (A 0) (A 7)))))) (C (A 7) (C (C (A 10) (C (C (A 62) (C (A 0) (A 5))) (C (A 0) (A 1)))) x645))))))))
noncomputable def x647 : Noun := link_no_info% C (A 6) (C (C (A 3) (C (A 0) (A 12))) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C Pill.nh08b036caf169 (C (A 7) (C (C (A 10) (C (C (A 62) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) x640)))))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 12)))) x646))))
noncomputable def n140 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n0 30) (Nomm.n0 505)) (Nomm.n0 0) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 7171938) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.comp.emit.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2147419151942586036067) (C (C (A 0) (A 524287)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.cons (Nomm.n1 (A 7761773)) (Nomm.cons (Nomm.n0 30) (Nomm.n0 505))) (Nomm.n1 (A 0)))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 7368552))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.n0 14))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 8).fol) (some (Prod.mk (bellAt store table 8) (Prod.mk none Sock.dunno)))))))
noncomputable def n141 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 2047) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 7171938) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.comp.emit.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2147419151942586036067) (C (C (A 0) (A 524287)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.cons (Nomm.n1 (A 6579560)) (Nomm.cons (Nomm.n0 510) (Nomm.n0 14))) (Nomm.cons (Nomm.cons (Nomm.n1 (A 7102836)) (Nomm.cons (Nomm.n0 510) (Nomm.n0 30))) (Nomm.n1 (A 0))))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 7368552))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.n0 6))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 8).fol) (some (Prod.mk (bellAt store table 8) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1))
noncomputable def n142 : Nomm := (Nomm.n7 (Nomm.n10 16382 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4095) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 7171938) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.comp.emit.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2147419151942586036067) (C (C (A 0) (A 524287)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n1 (A 7433315)) (Nomm.cons (Nomm.n0 1022) (Nomm.cons (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 2)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 510)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 8).fol) (some (Prod.mk (bellAt store table 8) (Prod.mk none Sock.dunno))))))))
noncomputable def n143 : Nomm := (Nomm.n7 n141 n142)
noncomputable def n144 : Nomm := (Nomm.n7 (Nomm.n0 1) n143)
noncomputable def n145 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n144)
noncomputable def n146 : Nomm := (Nomm.n7 (Nomm.n10 8190 (Nomm.n0 5) (Nomm.n0 1)) n145)
noncomputable def n147 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 252 (Nomm.n0 4088) (Nomm.n10 30 (Nomm.n0 6) (Nomm.n10 6 (Nomm.n0 2) (Nomm.n0 15)))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 10).fol) (some (Prod.mk (bellAt store table 10) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) n146)
noncomputable def n148 : Nomm := (Nomm.n7 (Nomm.n0 1) n147)
noncomputable def n149 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n148)
noncomputable def n150 : Nomm := (Nomm.n7 (Nomm.n10 4094 (Nomm.n0 5) (Nomm.n0 1)) n149)
noncomputable def n151 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 252 (Nomm.n0 2041) (Nomm.n10 30 (Nomm.n0 6) (Nomm.n0 7))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 10).fol) (some (Prod.mk (bellAt store table 10) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) n150)
noncomputable def n152 : Nomm := (Nomm.n7 (Nomm.n0 1) n151)
noncomputable def n153 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n152)
noncomputable def n154 : Nomm := (Nomm.n7 (Nomm.n10 2046 (Nomm.n0 5) (Nomm.n0 1)) n153)
noncomputable def n155 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n0 12) (Nomm.n10 2 (Nomm.n4 (Nomm.n0 12)) (Nomm.n0 6)))))) (Nomm.n0 1)) n154)
noncomputable def n156 : Nomm := (Nomm.n7 (Nomm.n0 1) n155)
noncomputable def n157 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n156)
noncomputable def n158 : Nomm := (Nomm.n7 (Nomm.n10 1022 (Nomm.n0 5) (Nomm.n0 1)) n157)
noncomputable def n159 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n0 12) (Nomm.n10 2 (Nomm.n4 (Nomm.n0 12)) (Nomm.n0 6)))))) (Nomm.n0 1)) n158)
noncomputable def n160 : Nomm := (Nomm.n7 (Nomm.n0 1) n159)
noncomputable def n161 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n5 (Nomm.n0 510) (Nomm.n0 16370)) (Nomm.n0 0) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 2047) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 7171938) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.comp.emit.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2147419151942586036067) (C (C (A 0) (A 524287)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.cons (Nomm.n1 (A 6579560)) (Nomm.cons (Nomm.n0 510) (Nomm.n0 14))) (Nomm.cons (Nomm.cons (Nomm.n1 (A 7102836)) (Nomm.cons (Nomm.n0 510) (Nomm.n0 30))) (Nomm.cons (Nomm.cons (Nomm.n1 (A 7761773)) (Nomm.cons (Nomm.n0 510) (Nomm.n0 16370))) (Nomm.n1 (A 0)))))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 7368552))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.n0 6))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 8).fol) (some (Prod.mk (bellAt store table 8) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 1))
noncomputable def n162 : Nomm := (Nomm.n7 (Nomm.n10 16382 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4095) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 7171938) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.comp.emit.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2147419151942586036067) (C (C (A 0) (A 524287)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n1 (A 7433315)) (Nomm.cons (Nomm.n0 1022) (Nomm.cons (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 2)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 510)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 8).fol) (some (Prod.mk (bellAt store table 8) (Prod.mk none Sock.dunno))))))))
noncomputable def n163 : Nomm := (Nomm.n7 n161 n162)
noncomputable def n164 : Nomm := (Nomm.n7 (Nomm.n0 1) n163)
noncomputable def n165 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n164)
noncomputable def n166 : Nomm := (Nomm.n7 (Nomm.n10 8190 (Nomm.n0 5) (Nomm.n0 1)) n165)
noncomputable def n167 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 252 (Nomm.n0 16358) (Nomm.n10 30 (Nomm.n0 6) (Nomm.n10 6 (Nomm.n0 2) (Nomm.n0 15)))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 10).fol) (some (Prod.mk (bellAt store table 10) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) n166)
noncomputable def n168 : Nomm := (Nomm.n7 (Nomm.n0 1) n167)
noncomputable def n169 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n168)
noncomputable def n170 : Nomm := (Nomm.n7 (Nomm.n10 4094 (Nomm.n0 5) (Nomm.n0 1)) n169)
noncomputable def n171 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 252 (Nomm.n0 8167) (Nomm.n10 30 (Nomm.n0 6) (Nomm.n0 7))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 10).fol) (some (Prod.mk (bellAt store table 10) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) n170)
noncomputable def n172 : Nomm := (Nomm.n7 (Nomm.n0 1) n171)
noncomputable def n173 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n172)
noncomputable def n174 : Nomm := (Nomm.n7 (Nomm.n10 2046 (Nomm.n0 5) (Nomm.n0 1)) n173)
noncomputable def n175 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n0 12) (Nomm.n10 2 (Nomm.n4 (Nomm.n0 12)) (Nomm.n0 6)))))) (Nomm.n0 1)) n174)
noncomputable def n176 : Nomm := (Nomm.n7 (Nomm.n0 1) n175)
noncomputable def n177 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n176)
noncomputable def n178 : Nomm := (Nomm.n7 (Nomm.n10 1022 (Nomm.n0 5) (Nomm.n0 1)) n177)
noncomputable def n179 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n0 12) (Nomm.n10 2 (Nomm.n4 (Nomm.n0 12)) (Nomm.n0 6)))))) (Nomm.n0 1)) n178)
noncomputable def n180 : Nomm := (Nomm.n7 (Nomm.n0 1) n179)
noncomputable def n181 : Nomm := (Nomm.n11d 1936945012 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 504)) n180 (store.env 2695))
noncomputable def n182 : Nomm := (Nomm.n6 (Nomm.n3 (Nomm.n0 504)) n160 n181)
noncomputable def n183 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 504)) n140 n182)
noncomputable def n184 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 504)) (Nomm.n11d 1851876717 (Nomm.n1 (A 2057427070488563480409969549402476)) (Nomm.n0 0) (store.env 2)) n183)
noncomputable def x648 : Noun := link_no_info% C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))) (C (C (A 7) (C (C (A 0) (A 3)) (C (C (C (A 1) (A 7761773)) (C (C (A 0) (A 30)) (C (A 0) (A 505)))) (C (A 1) (A 0))))) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 7368552)))) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))) (C (A 0) (A 14))))))
noncomputable def x649 : Noun := link_no_info% C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))) (C (C (A 7) (C (C (A 0) (A 3)) (C (C (C (A 1) (A 6579560)) (C (C (A 0) (A 510)) (C (A 0) (A 14)))) (C (C (C (A 1) (A 7102836)) (C (C (A 0) (A 510)) (C (A 0) (A 30)))) (C (A 1) (A 0)))))) Pill.comp.h62e54a35083e))) (C (A 0) (A 2)))
noncomputable def x650 : Noun := link_no_info% C (A 7) (C (C (A 10) (C (C (A 8190) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 682) (C (A 0) (A 2047)))) (C (A 9) (C (A 2) x649)))))) Pill.comp.hce21b981e1a5)))))))
noncomputable def x651 : Noun := link_no_info% C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 252) (C (A 0) (A 2041))) (C (A 10) (C (C (A 30) (C (A 0) (A 6))) (C (A 0) (A 7)))))))))) (C (A 7) (C (C (A 10) (C (C (A 4094) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 252) (C (A 0) (A 4088))) Pill.comp.hde8ab2399235)))))) x650))))))))
noncomputable def x652 : Noun := link_no_info% C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 47871) (C (A 0) (A 255)))))) (C (A 7) (C (C (A 10) (C (C (A 2046) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x651)))))))))))
noncomputable def x653 : Noun := link_no_info% C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))) (C (C (A 7) (C (C (A 0) (A 3)) (C (C (C (A 1) (A 6579560)) (C (C (A 0) (A 510)) (C (A 0) (A 14)))) (C (C (C (A 1) (A 7102836)) (C (C (A 0) (A 510)) (C (A 0) (A 30)))) (C (C (C (A 1) (A 7761773)) (C (C (A 0) (A 510)) (C (A 0) (A 16370)))) (C (A 1) (A 0))))))) Pill.comp.h62e54a35083e)
noncomputable def x654 : Noun := link_no_info% C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 0) (A 510)) (C (A 0) (A 16370)))) (C (C (A 0) (A 0)) (C (A 8) (C (C (A 9) (C (A 682) (C (A 0) (A 2047)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) x653) (C (A 0) (A 2))))))))))))) Pill.comp.hce21b981e1a5)))
noncomputable def x655 : Noun := link_no_info% C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 252) (C (A 0) (A 16358))) Pill.comp.hde8ab2399235)))))) (C (A 7) (C (C (A 10) (C (C (A 8190) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) x654))))))))
noncomputable def x656 : Noun := link_no_info% C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 252) (C (A 0) (A 8167))) (C (A 10) (C (C (A 30) (C (A 0) (A 6))) (C (A 0) (A 7)))))))))) (C (A 7) (C (C (A 10) (C (C (A 4094) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) x655)))))))
noncomputable def x657 : Noun := link_no_info% C (C (A 10) (C (C (A 1022) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 47871) (C (A 0) (A 255)))))) (C (A 7) (C (C (A 10) (C (C (A 2046) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) x656)))))))))
noncomputable def x658 : Noun := link_no_info% C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 47871) (C (A 0) (A 127)))))) (C (A 7) (C (C (A 10) (C (C (A 1022) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) x652))))))) (C (A 11) (C (C (A 1936945012) (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 504))))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 47871) (C (A 0) (A 127)))))) (C (A 7) x657)))))))
noncomputable def x659 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 504)))) (C (C (A 6) (C (C (A 5) (C (C (A 0) (A 30)) (C (A 0) (A 505)))) (C (C (A 0) (A 0)) (C (A 8) (C (C (A 9) (C (A 682) (C (A 0) (A 127)))) (C (A 9) (C (A 2) (C (A 10) (C x648 (C (A 0) (A 2))))))))))) (C (A 6) (C (C (A 3) (C (A 0) (A 504))) x658)))
noncomputable def x660 : Noun := link_no_info% C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 504)))) (C (C (C (A 0) (A 6)) (C (A 0) (A 510))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 504)))) (C (C (A 11) (C (C (A 1851876717) (C (A 1) (A 2057427070488563480409969549402476))) (C (A 0) (A 0)))) (C (A 6) x659)))))))
noncomputable def n198 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 12)))) (C (C (C (A 0) (A 13)) (C (A 1) (A 0))) (C (A 6) (C (C (A 3) (C (A 0) (A 12))) x638))))))))))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 34163015376315324584446352121101539962723) (C (C (A 0) (A 524287)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 58) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 6).fol) (some (Prod.mk (bellAt store table 6) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n199 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 7171938) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.comp.emit.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2147419151942586036067) (C (C (A 0) (A 524287)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 8388607) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.snoc.battery) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 6) (Nomm.n0 494)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 52).fol) (some (Prod.mk (bellAt store table 52) (Prod.mk none Sock.dunno))))))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 7368552))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.n0 495))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 8).fol) (some (Prod.mk (bellAt store table 8) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1))
noncomputable def n200 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 31) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 12)))) (C (C (C (A 1) (C (A 1701736302) (A 0))) (C (A 0) (A 30))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 12)))) (C x639 x647))))))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2829695190694203207273848698775902899554514301504315027299) (C (C (A 0) (A 524287)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 511) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) (C (A 7) (C (C (A 0) (A 1)) (C (A 6) x634)))))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 521287272613397182259271341728687470) (C (C (A 0) (A 32767)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 250) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 4).fol) (some (Prod.mk (bellAt store table 4) (Prod.mk none Sock.dunno))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 9).fol) (some (Prod.mk (bellAt store table 9) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1))
noncomputable def n201 : Nomm := (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n1 (A 7368552)) (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 33554431) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.snoc.battery) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 33554431) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 15)) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.turn.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1852994932) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 12)))) (C (C (C (A 0) (A 13)) (C (A 1) (A 0))) (C (A 6) (C (C (A 3) (C (A 0) (A 12))) x638))))))))))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 34163015376315324584446352121101539962723) (C (C (A 0) (A 524287)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 6) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 6).fol) (some (Prod.mk (bellAt store table 6) (Prod.mk none Sock.dunno))))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n0 33554431) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (Nomm.n0 1))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 53).fol) (some (Prod.mk (bellAt store table 53) (Prod.mk none Sock.dunno))))))) (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 502)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 52).fol) (some (Prod.mk (bellAt store table 52) (Prod.mk none Sock.dunno)))))) (Nomm.n0 6))))
noncomputable def n202 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) n201)
noncomputable def n203 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) n202)
noncomputable def n204 : Nomm := (Nomm.n10 6 n203 (Nomm.n0 2))
noncomputable def n205 : Nomm := (Nomm.n7 n204 (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 8).fol) (some (Prod.mk (bellAt store table 8) (Prod.mk none Sock.dunno)))))
noncomputable def n206 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 7171938) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.comp.emit.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2147419151942586036067) (C (C (A 0) (A 524287)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) n205)
noncomputable def n207 : Nomm := (Nomm.n7 (Nomm.n0 1) n206)
noncomputable def n208 : Nomm := (Nomm.cons n207 (Nomm.n0 1))
noncomputable def n209 : Nomm := (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.cons (Nomm.n1 (A 7171433)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 6))) (Nomm.cons (Nomm.cons (Nomm.n1 (A 7171433)) (Nomm.cons (Nomm.n1 (A 1)) (Nomm.n0 2))) (Nomm.n1 (A 0))))) (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n1 (A 7368552)) (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 268435455) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.snoc.battery) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 268435455) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 15)) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.turn.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1852994932) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 254) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (C (A 1) (A 0)) (C (A 0) (A 30)))) (Nomm.n0 1))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 54).fol) (some (Prod.mk (bellAt store table 54) (Prod.mk none Sock.dunno))))))) (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 2)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 52).fol) (some (Prod.mk (bellAt store table 52) (Prod.mk none Sock.dunno)))))) (Nomm.n0 62)))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 8).fol) (some (Prod.mk (bellAt store table 8) (Prod.mk none Sock.dunno)))))
noncomputable def n210 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 511) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 7171938) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.comp.emit.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2147419151942586036067) (C (C (A 0) (A 524287)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) n209)
noncomputable def n211 : Nomm := (Nomm.n7 (Nomm.n0 1) n210)
noncomputable def n212 : Nomm := (Nomm.cons n211 (Nomm.n0 1))
noncomputable def n213 : Nomm := (Nomm.n7 (Nomm.n10 4094 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1023) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1701736302) (A 0)) (C (A 0) (C (A 0) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 0) (A 54)) (C (A 8) (C (C (A 0) (A 119)) (C (A 8) (C (C (A 0) (A 122)) (C (A 8) (C x660 (C (A 9) (C (A 2) (C (A 0) (A 1))))))))))))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 9445006826332878585246660398261830589181795) (C (C (A 0) (A 524287)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 126) (Nomm.cons (Nomm.n0 62) (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n0 2044) (Nomm.n0 2))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 11).fol) (some (Prod.mk (bellAt store table 11) (Prod.mk none Sock.dunno))))))))
noncomputable def n214 : Nomm := (Nomm.n7 n212 n213)
noncomputable def n215 : Nomm := (Nomm.n7 (Nomm.n0 1) n214)
noncomputable def n216 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n215)
noncomputable def n217 : Nomm := (Nomm.n7 (Nomm.n10 2046 (Nomm.n0 5) (Nomm.n0 1)) n216)
noncomputable def n218 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n0 12) (Nomm.n10 2 (Nomm.n4 (Nomm.n0 12)) (Nomm.n0 6)))))) (Nomm.n0 1)) n217)
noncomputable def n219 : Nomm := (Nomm.n7 (Nomm.n0 1) n218)
noncomputable def n220 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n219)
noncomputable def n221 : Nomm := (Nomm.n7 (Nomm.n10 1022 (Nomm.n0 5) (Nomm.n0 1)) n220)
noncomputable def n222 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n0 12) (Nomm.n10 2 (Nomm.n4 (Nomm.n0 12)) (Nomm.n0 6)))))) (Nomm.n0 1)) n221)
noncomputable def n223 : Nomm := (Nomm.n7 (Nomm.n0 1) n222)
noncomputable def n224 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n223)
noncomputable def n225 : Nomm := (Nomm.n7 (Nomm.n10 510 (Nomm.n0 5) (Nomm.n0 1)) n224)
noncomputable def n226 : Nomm := (Nomm.n7 n208 n225)
noncomputable def n227 : Nomm := (Nomm.n7 (Nomm.n0 1) n226)
noncomputable def n228 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n227)
noncomputable def n229 : Nomm := (Nomm.n7 (Nomm.n10 254 (Nomm.n0 5) (Nomm.n0 1)) n228)
noncomputable def n230 : Nomm := (Nomm.n7 n200 n229)
noncomputable def n231 : Nomm := (Nomm.n7 (Nomm.n0 1) n230)
noncomputable def n232 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n231)
noncomputable def n233 : Nomm := (Nomm.n7 (Nomm.n10 126 (Nomm.n0 5) (Nomm.n0 1)) n232)
noncomputable def n234 : Nomm := (Nomm.n7 n199 n233)
noncomputable def n235 : Nomm := (Nomm.n7 (Nomm.n0 1) n234)
noncomputable def n236 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 16777215) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 250) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.get.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7628135) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 41).fol) (some (Prod.mk (bellAt store table 41) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n237 : Nomm := (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n0 12) (Nomm.n10 2 (Nomm.n4 (Nomm.n0 12)) (Nomm.n0 6)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 510 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.cons (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.cons (Nomm.cons (Nomm.n1 (A 7171433)) (Nomm.cons (Nomm.n0 1015) (Nomm.n0 2))) (Nomm.n1 (A 0))) (Nomm.n0 2))) (Nomm.n0 510))))))
noncomputable def n238 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 65535) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.so.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28531) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.so.hed.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6579560) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 1019) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n0 6) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 12)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 13)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))) (Nomm.n1 (C (A 1) (A 0))) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 26)) (Nomm.cons (Nomm.n0 24) (Nomm.n0 26))))))))
noncomputable def n239 : Nomm := (Nomm.n10 60 (Nomm.n0 4) (Nomm.n10 6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 134217727) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.peg.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6776176) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 62) (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 2)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 38).fol) (some (Prod.mk (bellAt store table 38) (Prod.mk none Sock.dunno)))))) (Nomm.n0 7)))
noncomputable def n240 : Nomm := (Nomm.n10 123 n238 n239)
noncomputable def n241 : Nomm := (Nomm.n7 n240 (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 13).fol) (some (Prod.mk (bellAt store table 13) (Prod.mk none Sock.dunno)))))
noncomputable def n242 : Nomm := (Nomm.n7 (Nomm.n0 1) n241)
noncomputable def n243 : Nomm := (Nomm.cons n242 (Nomm.n0 1))
noncomputable def n244 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 131071) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.so.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28531) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.so.tel.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7103860) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 2043) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n0 6) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 12)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 13)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))) (Nomm.n1 (C (A 1) (A 0))) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 27)) (Nomm.cons (Nomm.n0 25) (Nomm.n0 27))))))))
noncomputable def n245 : Nomm := (Nomm.n10 60 (Nomm.n0 13) (Nomm.n10 6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 268435455) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.peg.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6776176) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 126) (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 3)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 38).fol) (some (Prod.mk (bellAt store table 38) (Prod.mk none Sock.dunno)))))) (Nomm.n0 15)))
noncomputable def n246 : Nomm := (Nomm.n10 123 n244 n245)
noncomputable def n247 : Nomm := (Nomm.n7 n246 (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 13).fol) (some (Prod.mk (bellAt store table 13) (Prod.mk none Sock.dunno)))))
noncomputable def n248 : Nomm := (Nomm.n7 (Nomm.n0 1) n247)
noncomputable def n249 : Nomm := (Nomm.cons n248 (Nomm.n0 1))
noncomputable def n250 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.cons (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 536870911) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.weld.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1684825463) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 60) (Nomm.n0 28)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 43).fol) (some (Prod.mk (bellAt store table 43) (Prod.mk none Sock.dunno)))))) (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 536870911) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.weld.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1684825463) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 2) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 250) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n0 2) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 122) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.cons (Nomm.n1 (A 7237475)) (Nomm.cons (Nomm.n0 59) (Nomm.cons (Nomm.n0 27) (Nomm.n0 2)))) (Nomm.n1 (A 0)))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 43).fol) (some (Prod.mk (bellAt store table 43) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 43).fol) (some (Prod.mk (bellAt store table 43) (Prod.mk none Sock.dunno))))))) (Nomm.n0 2))) (Nomm.n0 4094)))
noncomputable def n251 : Nomm := (Nomm.n7 (Nomm.n10 4094 (Nomm.n0 5) (Nomm.n0 1)) n250)
noncomputable def n252 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 511) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n0 12) (Nomm.n10 2 (Nomm.n4 (Nomm.n0 12)) (Nomm.n0 6)))))) (Nomm.n0 1)) n251)
noncomputable def n253 : Nomm := (Nomm.n7 (Nomm.n0 1) n252)
noncomputable def n254 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n253)
noncomputable def n255 : Nomm := (Nomm.n7 (Nomm.n10 2046 (Nomm.n0 5) (Nomm.n0 1)) n254)
noncomputable def n256 : Nomm := (Nomm.n7 n249 n255)
noncomputable def n257 : Nomm := (Nomm.n7 (Nomm.n0 1) n256)
noncomputable def n258 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n257)
noncomputable def n259 : Nomm := (Nomm.n7 (Nomm.n10 1022 (Nomm.n0 5) (Nomm.n0 1)) n258)
noncomputable def n260 : Nomm := (Nomm.n7 n243 n259)
noncomputable def n261 : Nomm := (Nomm.n7 (Nomm.n0 1) n260)
noncomputable def n262 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 124) (Nomm.n0 1)) n261)
noncomputable def n263 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 248)) (Nomm.n11d 1851876717 (Nomm.n1 (A 2057427070488563480409969549402476)) (Nomm.n0 0) (store.env 2)) n262)
noncomputable def n264 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 248)) n237 n263)
noncomputable def n265 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 248)) (Nomm.cons (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 498))) (Nomm.n0 254)) n264)
noncomputable def n266 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 248)) (Nomm.cons (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 249))) (Nomm.n0 254)) n265)
noncomputable def n267 : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 6) x635))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 252) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 5).fol) (some (Prod.mk (bellAt store table 5) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n0 12) (Nomm.n10 2 (Nomm.n4 (Nomm.n0 12)) (Nomm.n0 6)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 510 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.cons (Nomm.cons (Nomm.cons (Nomm.cons (Nomm.n0 13) (Nomm.cons (Nomm.n0 252) (Nomm.cons (Nomm.n0 507) (Nomm.n0 2)))) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 2))) (Nomm.n0 510)))))) (Nomm.cons (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 5))) (Nomm.n0 254)))
noncomputable def n268 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 2)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) n266 n267)
noncomputable def n269 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 7171938) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.comp.emit.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2147419151942586036067) (C (C (A 0) (A 524287)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.cons (Nomm.n1 (A 7171433)) (Nomm.cons (Nomm.n0 205) (Nomm.n0 103))) (Nomm.n1 (A 0)))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 7368552))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.n0 29))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 8).fol) (some (Prod.mk (bellAt store table 8) (Prod.mk none Sock.dunno))))))
noncomputable def n270 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 7171938) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.comp.emit.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2147419151942586036067) (C (C (A 0) (A 524287)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n0 231) (Nomm.n1 (A 0)))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 7368552))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.n0 61))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 8).fol) (some (Prod.mk (bellAt store table 8) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1))
noncomputable def n271 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 31) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 7171938) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.comp.emit.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2147419151942586036067) (C (C (A 0) (A 524287)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 7368552))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 120)) (Nomm.n1 (A 0)))) (Nomm.n0 6))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 8).fol) (some (Prod.mk (bellAt store table 8) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1))
noncomputable def n272 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 6) x635))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 252) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 5).fol) (some (Prod.mk (bellAt store table 5) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n0 12) (Nomm.n10 2 (Nomm.n4 (Nomm.n0 12)) (Nomm.n0 6))))) (Nomm.cons (Nomm.n0 6) (Nomm.n0 1022)))) (Nomm.n0 1))
noncomputable def n273 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 511) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 6) x635))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 509) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 5).fol) (some (Prod.mk (bellAt store table 5) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.n0 511) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n0 12) (Nomm.n10 2 (Nomm.n4 (Nomm.n0 12)) (Nomm.n0 6))))) (Nomm.cons (Nomm.n0 6) (Nomm.n0 2046)))) (Nomm.n0 1))
noncomputable def n274 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 2047) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 7171938) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.comp.emit.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2147419151942586036067) (C (C (A 0) (A 524287)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.cons (Nomm.n1 (A 7237475)) (Nomm.cons (Nomm.n0 14) (Nomm.cons (Nomm.n0 6) (Nomm.n0 2)))) (Nomm.n1 (A 0)))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 7368552))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 2)) (Nomm.n1 (A 0)))) (Nomm.n0 510))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 8).fol) (some (Prod.mk (bellAt store table 8) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1))
noncomputable def n275 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.cons (Nomm.n0 62) (Nomm.cons (Nomm.n0 2045) (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 2097151) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.so.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28531) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.so.tel.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7103860) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 131046) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n0 6) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 12)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 13)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))) (Nomm.n1 (C (A 1) (A 0))) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 27)) (Nomm.cons (Nomm.n0 25) (Nomm.n0 27)))))))) (Nomm.n0 14)))) (Nomm.n0 2)) (Nomm.n0 1023)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 15).fol) (some (Prod.mk (bellAt store table 15) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n276 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.cons (Nomm.n0 254) (Nomm.cons (Nomm.n0 4092) (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.so.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28531) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.so.hed.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6579560) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 262118) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n0 6) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 12)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 13)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))) (Nomm.n1 (C (A 1) (A 0))) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 26)) (Nomm.cons (Nomm.n0 24) (Nomm.n0 26)))))))) (Nomm.n0 62)))) (Nomm.n0 2)) (Nomm.n0 2047)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 15).fol) (some (Prod.mk (bellAt store table 15) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n277 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 16383) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 7171938) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.comp.emit.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2147419151942586036067) (C (C (A 0) (A 524287)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 8589934591) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.weld.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1684825463) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 16376)) (Nomm.n1 (A 0)) (Nomm.cons (Nomm.cons (Nomm.n1 (A 6579560)) (Nomm.cons (Nomm.n0 65528) (Nomm.n0 510))) (Nomm.n1 (A 0))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 16378)) (Nomm.n1 (A 0)) (Nomm.cons (Nomm.cons (Nomm.n1 (A 7102836)) (Nomm.cons (Nomm.n0 65528) (Nomm.n0 254))) (Nomm.n1 (A 0)))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 43).fol) (some (Prod.mk (bellAt store table 43) (Prod.mk none Sock.dunno))))))) (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n1 (A 7368552)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 2)))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 8).fol) (some (Prod.mk (bellAt store table 8) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1))
noncomputable def n278 : Nomm := (Nomm.n7 (Nomm.n10 131070 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 32767) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 7171938) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.comp.emit.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2147419151942586036067) (C (C (A 0) (A 524287)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 7433315))) (Nomm.cons (Nomm.n0 262136) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 2))) (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 2046)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 8).fol) (some (Prod.mk (bellAt store table 8) (Prod.mk none Sock.dunno))))))))
noncomputable def n279 : Nomm := (Nomm.n7 n277 n278)
noncomputable def n280 : Nomm := (Nomm.n7 (Nomm.n0 1) n279)
noncomputable def n281 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n280)
noncomputable def n282 : Nomm := (Nomm.n7 (Nomm.n10 65534 (Nomm.n0 5) (Nomm.n0 1)) n281)
noncomputable def n283 : Nomm := (Nomm.n7 n276 n282)
noncomputable def n284 : Nomm := (Nomm.n7 (Nomm.n0 1) n283)
noncomputable def n285 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n284)
noncomputable def n286 : Nomm := (Nomm.n7 (Nomm.n10 32766 (Nomm.n0 5) (Nomm.n0 1)) n285)
noncomputable def n287 : Nomm := (Nomm.n7 n275 n286)
noncomputable def n288 : Nomm := (Nomm.n7 (Nomm.n0 1) n287)
noncomputable def n289 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n288)
noncomputable def n290 : Nomm := (Nomm.n7 (Nomm.n10 16382 (Nomm.n0 5) (Nomm.n0 1)) n289)
noncomputable def n291 : Nomm := (Nomm.n7 n274 n290)
noncomputable def n292 : Nomm := (Nomm.n7 (Nomm.n0 1) n291)
noncomputable def n293 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n292)
noncomputable def n294 : Nomm := (Nomm.n7 (Nomm.n10 8190 (Nomm.n0 5) (Nomm.n0 1)) n293)
noncomputable def n295 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1023) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n0 12) (Nomm.n10 2 (Nomm.n4 (Nomm.n0 12)) (Nomm.n0 6)))))) (Nomm.n0 1)) n294)
noncomputable def n296 : Nomm := (Nomm.n7 (Nomm.n0 1) n295)
noncomputable def n297 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n296)
noncomputable def n298 : Nomm := (Nomm.n7 (Nomm.n10 4094 (Nomm.n0 5) (Nomm.n0 1)) n297)
noncomputable def n299 : Nomm := (Nomm.n7 n273 n298)
noncomputable def n300 : Nomm := (Nomm.n7 (Nomm.n0 1) n299)
noncomputable def n301 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n300)
noncomputable def n302 : Nomm := (Nomm.n7 (Nomm.n10 2046 (Nomm.n0 5) (Nomm.n0 1)) n301)
noncomputable def n303 : Nomm := (Nomm.n7 n272 n302)
noncomputable def n304 : Nomm := (Nomm.n7 (Nomm.n0 1) n303)
noncomputable def n305 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n304)
noncomputable def n306 : Nomm := (Nomm.n7 (Nomm.n10 1022 (Nomm.n0 5) (Nomm.n0 1)) n305)
noncomputable def n307 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n0 12) (Nomm.n10 2 (Nomm.n4 (Nomm.n0 12)) (Nomm.n0 6)))))) (Nomm.n0 1)) n306)
noncomputable def n308 : Nomm := (Nomm.n7 (Nomm.n0 1) n307)
noncomputable def n309 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n308)
noncomputable def n310 : Nomm := (Nomm.n7 (Nomm.n10 510 (Nomm.n0 5) (Nomm.n0 1)) n309)
noncomputable def n311 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n0 12) (Nomm.n10 2 (Nomm.n4 (Nomm.n0 12)) (Nomm.n0 6)))))) (Nomm.n0 1)) n310)
noncomputable def n312 : Nomm := (Nomm.n7 (Nomm.n0 1) n311)
noncomputable def n313 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n312)
noncomputable def n314 : Nomm := (Nomm.n7 (Nomm.n10 254 (Nomm.n0 5) (Nomm.n0 1)) n313)
noncomputable def n315 : Nomm := (Nomm.n7 n271 n314)
noncomputable def n316 : Nomm := (Nomm.n7 (Nomm.n0 1) n315)
noncomputable def n317 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n316)
noncomputable def n318 : Nomm := (Nomm.n7 (Nomm.n10 126 (Nomm.n0 5) (Nomm.n0 1)) n317)
noncomputable def n319 : Nomm := (Nomm.n7 n270 n318)
noncomputable def n320 : Nomm := (Nomm.n7 (Nomm.n0 1) n319)
noncomputable def n321 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 50) (Nomm.n0 1)) n320)
noncomputable def n322 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 100)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 100)) (Nomm.n1 (A 0)) (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 100)))) (Nomm.n0 0) n321)
noncomputable def n323 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 100)) n269 n322)
noncomputable def x661 : Noun := link_no_info% C (A 8) (C (C (A 9) (C (A 682) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))) (C (C (A 7) (C (C (A 0) (A 3)) (C (C (C (A 1) (A 7171433)) (C (C (A 0) (A 205)) (C (A 0) (A 103)))) (C (A 1) (A 0))))) Pill.comp.h10c189367b65))) (C (A 0) (A 2)))))))
noncomputable def x662 : Noun := link_no_info% C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (C (A 0) (A 231)) (C (A 1) (A 0))))) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 7368552)))) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))) (C (A 0) (A 61))))))) (C (A 0) (A 2)))))
noncomputable def x663 : Noun := link_no_info% C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 7368552)))) (C (C (A 7) (C (C (A 0) (A 3)) (C (C (C (A 1) (A 0)) (C (A 0) (A 120))) (C (A 1) (A 0))))) (C (A 0) (A 6))))))) (C (A 0) (A 2)))
noncomputable def x664 : Noun := link_no_info% C (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 24540) (C (A 0) (A 255)))) Pill.comp.h50171f255803)) (C (C (A 9) (C (A 47871) (C (A 0) (A 255)))) (C (C (A 0) (A 6)) (C (A 0) (A 1022)))))))) (C (A 7) (C (C (A 10) (C (C (A 2046) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) Pill.comp.hb98195ef5871)))))
noncomputable def x665 : Noun := link_no_info% C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 47871) (C (A 0) (A 127)))))) (C (A 7) (C (C (A 10) (C (C (A 1022) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x664)))))))))))
noncomputable def x666 : Noun := link_no_info% C (C (A 10) (C (C (A 254) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 47871) (C (A 0) (A 63)))))) (C (A 7) (C (C (A 10) (C (C (A 510) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) x665)))))))))
noncomputable def x667 : Noun := link_no_info% C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 682) (C (A 0) (A 15)))) x662)))) (C (A 7) (C (C (A 10) (C (C (A 126) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 682) (C (A 0) (A 31)))) (C (A 9) (C (A 2) x663)))))) (C (A 7) x666)))))))))
noncomputable def x668 : Noun := link_no_info% C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 100)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 100)))) (C (C (A 1) (A 0)) (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 100)))))))))) (C (C (A 0) (A 0)) (C (A 8) (C (C (A 0) (A 50)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x667))))))
noncomputable def x669 : Noun := link_no_info% C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 6012) (C (A 0) (A 15)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 120)) (C (A 0) (A 61)))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 10) (C (C (A 126) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 14) (C (C (A 0) (A 121)) (C (A 0) (A 2)))) (C (A 0) (A 3))))))))))
noncomputable def x670 : Noun := link_no_info% C (C (A 10) (C (C (A 12) (C (A 8) (C (C (A 9) (C (A 3128703) (C (A 0) (A 4194303)))) Pill.comp.h9ec1dc9ce37c))) (C (A 0) (A 1)))) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 28)))) (C (C (C (A 0) (A 29)) (C (A 0) (A 62))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x669))))))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))
noncomputable def n334 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 33554431) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 30) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.put.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7632240) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 253) (Nomm.n0 14)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 42).fol) (some (Prod.mk (bellAt store table 42) (Prod.mk none Sock.dunno))))))
noncomputable def n335 : Nomm := (Nomm.n7 (Nomm.n10 62 (Nomm.n0 125) (Nomm.n10 14 (Nomm.n7 (Nomm.n10 62 (Nomm.n0 124) (Nomm.n10 6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 67108863) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.peg.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6776176) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 14) (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 2)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 38).fol) (some (Prod.mk (bellAt store table 38) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 18).fol) (some (Prod.mk (bellAt store table 18) (Prod.mk none Sock.dunno))))) (Nomm.n10 6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 67108863) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.peg.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6776176) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 14) (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 3)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 38).fol) (some (Prod.mk (bellAt store table 38) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 18).fol) (some (Prod.mk (bellAt store table 18) (Prod.mk none Sock.dunno)))))
noncomputable def n336 : Nomm := (Nomm.n10 14 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 33554431) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 30) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.put.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7632240) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 506) (Nomm.n0 14)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 42).fol) (some (Prod.mk (bellAt store table 42) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n337 : Nomm := (Nomm.n7 (Nomm.n10 62 (Nomm.n0 503) (Nomm.n10 14 (Nomm.n7 (Nomm.n10 62 (Nomm.n0 502) (Nomm.n10 6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 67108863) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.peg.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6776176) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 14) (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 2)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 38).fol) (some (Prod.mk (bellAt store table 38) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 18).fol) (some (Prod.mk (bellAt store table 18) (Prod.mk none Sock.dunno))))) (Nomm.n10 6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 67108863) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.peg.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6776176) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 14) (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 3)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 38).fol) (some (Prod.mk (bellAt store table 38) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 18).fol) (some (Prod.mk (bellAt store table 18) (Prod.mk none Sock.dunno)))))
noncomputable def n338 : Nomm := (Nomm.n7 n336 n337)
noncomputable def n339 : Nomm := (Nomm.n11d 1936945012 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 124)) n338 (store.env 3627))
noncomputable def n340 : Nomm := (Nomm.n6 (Nomm.n3 (Nomm.n0 124)) n335 n339)
noncomputable def n341 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 124)) n334 n340)
noncomputable def n342 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 124)) (Nomm.n0 14) n341)
noncomputable def x671 : Noun := link_no_info% C (C (A 10) (C (C (A 14) (C (A 8) (C Pill.comp.hc2dcb727a567 (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 506)) (C (A 0) (A 14)))) (C (A 0) (A 2))))))))) (C (A 0) (A 1)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 62) (C (A 0) (A 503))) (C (A 10) (C (C (A 14) (C (A 9) (C (A 2) (C (A 10) (C (C (A 62) (C (A 0) (A 502))) Pill.comp.hcd82e2a02c17))))) Pill.comp.h3356b1de8109))))))
noncomputable def x672 : Noun := link_no_info% C (C (A 9) (C (A 2) (C (A 10) (C (C (A 62) (C (A 0) (A 125))) (C (A 10) (C (C (A 14) (C (A 9) (C (A 2) (C (A 10) (C (C (A 62) (C (A 0) (A 124))) Pill.comp.hcd82e2a02c17))))) Pill.comp.h3356b1de8109)))))) (C (A 11) (C (C (A 1936945012) (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 124))))) (C (A 7) x671)))
noncomputable def x673 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 124)))) (C (C (A 0) (A 14)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 124)))) (C (C (A 8) (C Pill.comp.hc2dcb727a567 (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 253)) (C (A 0) (A 14)))) (C (A 0) (A 2)))))))) (C (A 6) (C (C (A 3) (C (A 0) (A 124))) x672))))))
noncomputable def x674 : Noun := link_no_info% C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (A 1)) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 124)))) (C (C (A 11) (C (C (A 1851876717) (C (A 1) (A 2057427070488563480409969549402476))) (C (A 0) (A 0)))) (C (A 6) x673))))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))
noncomputable def n347 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 67108863) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 2039) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.get.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7628135) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 41).fol) (some (Prod.mk (bellAt store table 41) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n348 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 1018)) (Nomm.n1 (A 1)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4095) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) x632))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 4086) (Nomm.n0 126)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 3).fol) (some (Prod.mk (bellAt store table 3) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 2)) (Nomm.n1 (A 1)) (Nomm.n5 (Nomm.n0 13) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 536870911) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.peg.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6776176) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 4090) (Nomm.n0 13)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 38).fol) (some (Prod.mk (bellAt store table 38) (Prod.mk none Sock.dunno)))))))))))
noncomputable def x675 : Noun := link_no_info% C (C (A 8) (C (C (A 9) (C (A 358358) (C (A 0) (A 4095)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 4086)) (C (A 0) (A 126)))) (C (A 0) (A 2)))))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C (C (A 1) (A 1)) (C (A 5) (C (C (A 0) (A 13)) (C (A 8) (C (C (A 9) (C (A 46) (C (A 0) (A 536870911)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 4090)) (C (A 0) (A 13)))) (C (A 0) (A 2)))))))))))))
noncomputable def x676 : Noun := link_no_info% C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 67108863)))) (C (A 9) (C (A 764) (C (A 10) (C (C (A 6) (C (A 0) (A 2039))) (C (A 0) (A 2)))))))) Pill.comp.hc5808a113229)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 1018)))) (C (C (A 1) (A 1)) (C (A 8) x675)))))))
noncomputable def n351 : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.n10 60 (Nomm.n0 248) (Nomm.n10 6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 67108863) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.peg.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6776176) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 30) (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 2)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 38).fol) (some (Prod.mk (bellAt store table 38) (Prod.mk none Sock.dunno)))))) (Nomm.n0 3))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 21).fol) (some (Prod.mk (bellAt store table 21) (Prod.mk none Sock.dunno))))) (Nomm.n6 (Nomm.n7 (Nomm.n10 60 (Nomm.n0 249) (Nomm.n10 6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 67108863) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.peg.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6776176) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 30) (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 3)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 38).fol) (some (Prod.mk (bellAt store table 38) (Prod.mk none Sock.dunno)))))) (Nomm.n0 3))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 21).fol) (some (Prod.mk (bellAt store table 21) (Prod.mk none Sock.dunno))))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))
noncomputable def n352 : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.n10 60 (Nomm.n0 998) (Nomm.n10 6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 67108863) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.peg.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6776176) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 30) (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 2)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 38).fol) (some (Prod.mk (bellAt store table 38) (Prod.mk none Sock.dunno)))))) (Nomm.n0 3))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 21).fol) (some (Prod.mk (bellAt store table 21) (Prod.mk none Sock.dunno))))) (Nomm.n6 (Nomm.n7 (Nomm.n10 60 (Nomm.n0 999) (Nomm.n10 6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 67108863) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.peg.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6776176) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 30) (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 3)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 38).fol) (some (Prod.mk (bellAt store table 38) (Prod.mk none Sock.dunno)))))) (Nomm.n0 3))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 21).fol) (some (Prod.mk (bellAt store table 21) (Prod.mk none Sock.dunno))))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))
noncomputable def n353 : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n0 2) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 1010) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 20).fol) (some (Prod.mk (bellAt store table 20) (Prod.mk none Sock.dunno)))))) n352 (Nomm.n1 (A 1)))
noncomputable def n354 : Nomm := (Nomm.n11d 1936945012 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 248)) n353 (store.env 3794))
noncomputable def n355 : Nomm := (Nomm.n6 (Nomm.n3 (Nomm.n0 248)) n351 n354)
noncomputable def n356 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 248)) (Nomm.n7 (Nomm.cons (Nomm.n0 2) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 505) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 20).fol) (some (Prod.mk (bellAt store table 20) (Prod.mk none Sock.dunno)))))) n355)
noncomputable def n357 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 248)) (Nomm.n1 (A 0)) n356)
noncomputable def n358 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 248)) (Nomm.n11d 1851876717 (Nomm.n1 (A 154789619477941176226240918350076600684)) (Nomm.n0 0) (store.env 2)) n357)
noncomputable def x677 : Noun := link_no_info% C (C (A 8) (C (C (A 0) (A 2)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 1010))) (C (A 0) (A 2)))))))) (C (C (A 6) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 60) (C (A 0) (A 998))) Pill.comp.hd3abba3f85ee)))) (C (C (A 6) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 60) (C (A 0) (A 999))) Pill.comp.h45abc66e8760)))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1)))
noncomputable def x678 : Noun := link_no_info% C (C (A 6) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 60) (C (A 0) (A 248))) Pill.comp.hd3abba3f85ee)))) (C (C (A 6) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 60) (C (A 0) (A 249))) Pill.comp.h45abc66e8760)))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 11) (C (C (A 1936945012) (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 248))))) (C (A 6) x677)))
noncomputable def x679 : Noun := link_no_info% C (C (A 11) (C (C (A 1851876717) (C (A 1) (A 154789619477941176226240918350076600684))) (C (A 0) (A 0)))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 248)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 248)))) (C (C (A 8) (C (C (A 0) (A 2)) Pill.nh945e530f3cab)) (C (A 6) (C (C (A 3) (C (A 0) (A 248))) x678))))))))
noncomputable def n362 : Nomm := (Nomm.cons (Nomm.n0 26) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 131071) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.weld.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1684825463) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 25030634) (C (A 0) (A 131071)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 97710) (C (A 0) (A 131071)))))))) (C (A 0) (A 2))))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 118) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 23).fol) (some (Prod.mk (bellAt store table 23) (Prod.mk none Sock.dunno))))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 25030634) (C (A 0) (A 131071)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 97710) (C (A 0) (A 131071)))))))) (C (A 0) (A 2))))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 119) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 23).fol) (some (Prod.mk (bellAt store table 23) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 43).fol) (some (Prod.mk (bellAt store table 43) (Prod.mk none Sock.dunno)))))))
noncomputable def n363 : Nomm := (Nomm.cons (Nomm.n0 26) (Nomm.cons (Nomm.n0 54) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 131071) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.weld.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1684825463) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 25030634) (C (A 0) (A 131071)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 97710) (C (A 0) (A 131071)))))))) (C (A 0) (A 2))))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 238) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 23).fol) (some (Prod.mk (bellAt store table 23) (Prod.mk none Sock.dunno))))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 25030634) (C (A 0) (A 131071)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 97710) (C (A 0) (A 131071)))))))) (C (A 0) (A 2))))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 239) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 23).fol) (some (Prod.mk (bellAt store table 23) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 43).fol) (some (Prod.mk (bellAt store table 43) (Prod.mk none Sock.dunno))))))))
noncomputable def n364 : Nomm := (Nomm.cons (Nomm.n0 26) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 131071) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.weld.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1684825463) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 25030634) (C (A 0) (A 131071)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 97710) (C (A 0) (A 131071)))))))) (C (A 0) (A 2))))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 118) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 23).fol) (some (Prod.mk (bellAt store table 23) (Prod.mk none Sock.dunno))))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 25030634) (C (A 0) (A 131071)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 97710) (C (A 0) (A 131071)))))))) (C (A 0) (A 2))))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 119) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 23).fol) (some (Prod.mk (bellAt store table 23) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 43).fol) (some (Prod.mk (bellAt store table 43) (Prod.mk none Sock.dunno)))))))
noncomputable def n365 : Nomm := (Nomm.cons (Nomm.n0 26) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 131071) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.weld.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1684825463) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 25030634) (C (A 0) (A 131071)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 97710) (C (A 0) (A 131071)))))))) (C (A 0) (A 2))))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 118) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 23).fol) (some (Prod.mk (bellAt store table 23) (Prod.mk none Sock.dunno))))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 25030634) (C (A 0) (A 131071)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 97710) (C (A 0) (A 131071)))))))) (C (A 0) (A 2))))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 119) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 23).fol) (some (Prod.mk (bellAt store table 23) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 43).fol) (some (Prod.mk (bellAt store table 43) (Prod.mk none Sock.dunno)))))))
noncomputable def n366 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7368552)) (Nomm.n0 12)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 25030634) (C (A 0) (A 131071)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 97710) (C (A 0) (A 131071)))))))) (C (A 0) (A 2))))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 29) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 23).fol) (some (Prod.mk (bellAt store table 23) (Prod.mk none Sock.dunno)))))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7368042)) (Nomm.n0 12)) (Nomm.n0 27) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6712682)) (Nomm.n0 12)) (Nomm.n0 54) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7369578)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 7) (Nomm.n1 (A 0)))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6714218)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 14) (Nomm.n1 (A 0)))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7237476)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 3) (Nomm.n1 (A 0)))) (Nomm.n11d 1936945012 (Nomm.n5 (Nomm.n1 (A 7171938)) (Nomm.n0 12)) (Nomm.n1 (A 0)) (store.env 0))))))))
noncomputable def n367 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 8024674)) (Nomm.n0 12)) n365 n366)
noncomputable def n368 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7238242)) (Nomm.n0 12)) n364 n367)
noncomputable def n369 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7434597)) (Nomm.n0 12)) n363 n368)
noncomputable def n370 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7433315)) (Nomm.n0 12)) n362 n369)
noncomputable def n371 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7172963)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 14) (Nomm.cons (Nomm.n0 30) (Nomm.n1 (A 0))))) n370)
noncomputable def n372 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6714211)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 14) (Nomm.cons (Nomm.n0 30) (Nomm.n1 (A 0))))) n371)
noncomputable def n373 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7107427)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 14) (Nomm.cons (Nomm.n0 15) (Nomm.n1 (A 0))))) n372)
noncomputable def n374 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7168355)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 30) (Nomm.n0 14))) n373)
noncomputable def n375 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6709603)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 30) (Nomm.n0 14))) n374)
noncomputable def n376 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7102819)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 15) (Nomm.n0 14))) n375)
noncomputable def n377 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7040878)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 6) (Nomm.cons (Nomm.n0 14) (Nomm.cons (Nomm.n0 15) (Nomm.n1 (A 0)))))) n376)
noncomputable def n378 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7958643)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 6) (Nomm.cons (Nomm.n0 14) (Nomm.cons (Nomm.n0 15) (Nomm.n1 (A 0)))))) n377)
noncomputable def n379 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6644584)) (Nomm.n0 12)) (Nomm.n1 (A 0)) n378)
noncomputable def n380 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7365480)) (Nomm.n0 12)) (Nomm.n1 (A 0)) n379)
noncomputable def n381 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6647144)) (Nomm.n0 12)) (Nomm.n0 54) n380)
noncomputable def n382 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7368040)) (Nomm.n0 12)) (Nomm.n0 54) n381)
noncomputable def n383 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6644840)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 14) (Nomm.n1 (A 0)))) n382)
noncomputable def n384 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7365736)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 14) (Nomm.n1 (A 0)))) n383)
noncomputable def n385 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6648680)) (Nomm.n0 12)) (Nomm.n1 (A 0)) n384)
noncomputable def n386 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7369576)) (Nomm.n0 12)) (Nomm.n1 (A 0)) n385)
noncomputable def n387 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7696741)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 6) (Nomm.cons (Nomm.n0 7) (Nomm.n1 (A 0))))) n386)
noncomputable def n388 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6451052)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 3) (Nomm.n1 (A 0)))) n387)
noncomputable def n389 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7103843)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 3) (Nomm.n1 (A 0)))) n388)
noncomputable def n390 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7102836)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 6) (Nomm.cons (Nomm.n0 7) (Nomm.n1 (A 0))))) n389)
noncomputable def n391 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6579560)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 6) (Nomm.cons (Nomm.n0 7) (Nomm.n1 (A 0))))) n390)
noncomputable def n392 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7237475)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 6) (Nomm.cons (Nomm.n0 14) (Nomm.cons (Nomm.n0 15) (Nomm.n1 (A 0)))))) n391)
noncomputable def n393 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6516329)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 6) (Nomm.cons (Nomm.n0 7) (Nomm.n1 (A 0))))) n392)
noncomputable def n394 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7761773)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 6) (Nomm.cons (Nomm.n0 7) (Nomm.n1 (A 0))))) n393)
noncomputable def x680 : Noun := link_no_info% C (C (A 9) (C (A 12515316) (C (A 0) (A 131071)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 687) (C (A 0) (A 7)))) Pill.nh69fcae1317ce)))) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 687) (C (A 0) (A 7)))) Pill.comp.hee3f3036228f)))))) (C (A 0) (A 2))))))
noncomputable def x681 : Noun := link_no_info% C (C (A 7) (C (C (A 0) (A 6)) (C (C (A 0) (A 14)) (C (A 1) (A 0))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7237476)) (C (A 0) (A 12)))) (C (C (A 7) (C (C (A 0) (A 6)) (C (C (A 0) (A 3)) (C (A 1) (A 0))))) (C (A 11) (C (C (A 1936945012) (C (A 5) (C (C (A 1) (A 7171938)) (C (A 0) (A 12))))) (C (A 1) (A 0)))))))
noncomputable def x682 : Noun := link_no_info% C (C (A 0) (A 27)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 6712682)) (C (A 0) (A 12)))) (C (C (A 0) (A 54)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7369578)) (C (A 0) (A 12)))) (C (C (A 7) (C (C (A 0) (A 6)) (C (C (A 0) (A 7)) (C (A 1) (A 0))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 6714218)) (C (A 0) (A 12)))) x681))))))))
noncomputable def x683 : Noun := link_no_info% C (A 6) (C (C (A 5) (C (C (A 1) (A 8024674)) (C (A 0) (A 12)))) (C Pill.nheb4dc3d3f6f1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 7368552)) (C (A 0) (A 12)))) (C (C (A 8) (C (C (A 9) (C (A 687) (C (A 0) (A 7)))) Pill.comp.h71fd9e0501bb)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7368042)) (C (A 0) (A 12)))) x682)))))))
noncomputable def x684 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 7433315)) (C (A 0) (A 12)))) (C Pill.nheb4dc3d3f6f1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 7434597)) (C (A 0) (A 12)))) (C (C (C (A 0) (A 26)) (C (C (A 0) (A 54)) (C (A 8) x680))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7238242)) (C (A 0) (A 12)))) (C Pill.nheb4dc3d3f6f1 x683)))))))
noncomputable def x685 : Noun := link_no_info% C (C (A 7) (C (C (A 0) (A 6)) (C (C (A 0) (A 30)) (C (A 0) (A 14))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7107427)) (C (A 0) (A 12)))) (C (C (A 7) Pill.nh4f1561d443fc) (C (A 6) (C (C (A 5) (C (C (A 1) (A 6714211)) (C (A 0) (A 12)))) (C Pill.nhef2dd7692e98 (C (A 6) (C (C (A 5) (C (C (A 1) (A 7172963)) (C (A 0) (A 12)))) (C Pill.nhef2dd7692e98 (C (A 6) x684))))))))))
noncomputable def x686 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 7102819)) (C (A 0) (A 12)))) (C (C (A 7) (C (C (A 0) (A 6)) (C (C (A 0) (A 15)) (C (A 0) (A 14))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 6709603)) (C (A 0) (A 12)))) (C (C (A 7) (C (C (A 0) (A 6)) (C (C (A 0) (A 30)) (C (A 0) (A 14))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7168355)) (C (A 0) (A 12)))) x685))))))
noncomputable def x687 : Noun := link_no_info% C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 6644584)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7958643)) (C (A 0) (A 12)))) (C Pill.nh0c5efa8504fd (C (A 6) (C (C (A 5) (C (C (A 1) (A 7040878)) (C (A 0) (A 12)))) (C Pill.nh0c5efa8504fd (C (A 6) x686))))))))))
noncomputable def x688 : Noun := link_no_info% C (C (A 7) (C (C (A 0) (A 6)) (C (C (A 0) (A 14)) (C (A 1) (A 0))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7368040)) (C (A 0) (A 12)))) (C (C (A 0) (A 54)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 6647144)) (C (A 0) (A 12)))) (C (C (A 0) (A 54)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7365480)) (C (A 0) (A 12)))) x687))))))))
noncomputable def x689 : Noun := link_no_info% C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 6648680)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7365736)) (C (A 0) (A 12)))) (C (C (A 7) (C (C (A 0) (A 6)) (C (C (A 0) (A 14)) (C (A 1) (A 0))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 6644840)) (C (A 0) (A 12)))) x688))))))))
noncomputable def x690 : Noun := link_no_info% C (C (A 7) (C (C (A 0) (A 6)) (C (C (A 0) (A 3)) (C (A 1) (A 0))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 6451052)) (C (A 0) (A 12)))) (C (C (A 7) (C (C (A 0) (A 6)) (C (C (A 0) (A 3)) (C (A 1) (A 0))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7696741)) (C (A 0) (A 12)))) (C Pill.nha0a2b259d3d1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 7369576)) (C (A 0) (A 12)))) x689))))))))
noncomputable def x691 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 7237475)) (C (A 0) (A 12)))) (C Pill.nh0c5efa8504fd (C (A 6) (C (C (A 5) (C (C (A 1) (A 6579560)) (C (A 0) (A 12)))) (C Pill.nha0a2b259d3d1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 7102836)) (C (A 0) (A 12)))) (C Pill.nha0a2b259d3d1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 7103843)) (C (A 0) (A 12)))) x690)))))))))
noncomputable def x692 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 7171433)) (C (A 0) (A 12)))) (C (C (A 7) (C (C (A 0) (A 6)) (C (C (A 0) (A 7)) (C (A 1) (A 0))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7761773)) (C (A 0) (A 12)))) (C Pill.nha0a2b259d3d1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 6516329)) (C (A 0) (A 12)))) (C Pill.nha0a2b259d3d1 (C (A 6) x691))))))))
noncomputable def x693 : Noun := link_no_info% C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 340) (C (A 0) (A 16383)))) Pill.comp.hc5808a113229)))) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 268435455)))) (C (A 9) (C (A 381) (C (A 10) (C (C (A 6) (C (A 0) (A 4091))) (C (A 0) (A 2)))))))))))) (C (A 0) (A 2))
noncomputable def n409 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n0 250) (Nomm.n0 12)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 33554431) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 30) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.has.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7561576) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 28) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 39).fol) (some (Prod.mk (bellAt store table 39) (Prod.mk none Sock.dunno)))))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))))
noncomputable def n410 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 33554431) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 16350) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.got.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 28) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 58).fol) (some (Prod.mk (bellAt store table 58) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n411 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 67108863) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 15)) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.lien.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1852139884) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 26) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 7172963) (C (C (C (A 1) (A 0)) (C (A 0) (A 0))) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 195550) (C (A 0) (A 268435455)))) (C (A 9) (C (A 2) (C (A 10) x693)))))) (Nomm.n0 1))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 59).fol) (some (Prod.mk (bellAt store table 59) (Prod.mk none Sock.dunno))))))
noncomputable def n412 : Nomm := (Nomm.cons (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7368552)) (Nomm.n0 22)) (Nomm.cons (Nomm.n0 47) (Nomm.n1 (A 0))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7433315)) (Nomm.n0 22)) (Nomm.cons (Nomm.n0 189) (Nomm.cons (Nomm.n0 191) (Nomm.n1 (A 0)))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7434597)) (Nomm.n0 22)) (Nomm.cons (Nomm.n0 381) (Nomm.cons (Nomm.n0 383) (Nomm.n1 (A 0)))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7238242)) (Nomm.n0 22)) (Nomm.cons (Nomm.n0 189) (Nomm.cons (Nomm.n0 191) (Nomm.n1 (A 0)))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 8024674)) (Nomm.n0 22)) (Nomm.cons (Nomm.n0 189) (Nomm.cons (Nomm.n0 191) (Nomm.n1 (A 0)))) (Nomm.n11d 1936945012 (Nomm.n1 (A 0)) (Nomm.n1 (A 0)) (store.env 0))))))) (Nomm.n0 1))
noncomputable def n413 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 2)) (Nomm.n1 (A 1)) (Nomm.n7 (Nomm.n10 14 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 134217727) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 126) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.put.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7632240) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 124) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 40).fol) (some (Prod.mk (bellAt store table 40) (Prod.mk none Sock.dunno)))))) (Nomm.n10 6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 134217727) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.weld.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1684825463) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 6) (Nomm.n0 125)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 43).fol) (some (Prod.mk (bellAt store table 43) (Prod.mk none Sock.dunno)))))) (Nomm.n0 7))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 26).fol) (some (Prod.mk (bellAt store table 26) (Prod.mk none Sock.dunno))))))
noncomputable def n414 : Nomm := (Nomm.n7 n412 n413)
noncomputable def n415 : Nomm := (Nomm.n6 n411 (Nomm.n1 (A 1)) n414)
noncomputable def n416 : Nomm := (Nomm.n7 n410 n415)
noncomputable def n417 : Nomm := (Nomm.n6 n409 (Nomm.n7 (Nomm.n10 6 (Nomm.n0 13) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 26).fol) (some (Prod.mk (bellAt store table 26) (Prod.mk none Sock.dunno))))) n416)
noncomputable def x694 : Noun := link_no_info% C (C (A 9) (C (A 195550) (C (A 0) (A 67108863)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 26)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C Pill.comp.hd6e6363b4320 (C (C (A 1) (C (A 8) (C (C (A 9) (C (A 195550) (C (A 0) (A 268435455)))) (C (A 9) (C (A 2) (C (A 10) x693)))))) (C (A 0) (A 1))))))))) (C (A 0) (A 2))))))
noncomputable def x695 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 7238242)) (C (A 0) (A 22)))) (C (C (C (A 0) (A 189)) (C (C (A 0) (A 191)) (C (A 1) (A 0)))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 8024674)) (C (A 0) (A 22)))) (C (C (C (A 0) (A 189)) (C (C (A 0) (A 191)) (C (A 1) (A 0)))) (C (A 11) (C (C (A 1936945012) (C (A 1) (A 0))) (C (A 1) (A 0))))))))
noncomputable def x696 : Noun := link_no_info% C (C (C (A 0) (A 47)) (C (A 1) (A 0))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7433315)) (C (A 0) (A 22)))) (C (C (C (A 0) (A 189)) (C (C (A 0) (A 191)) (C (A 1) (A 0)))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7434597)) (C (A 0) (A 22)))) (C (C (C (A 0) (A 381)) (C (C (A 0) (A 383)) (C (A 1) (A 0)))) (C (A 6) x695)))))))
noncomputable def x697 : Noun := link_no_info% C (C (A 14) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 134217727)))) (C (A 9) (C (A 84) (C (A 10) (C (C (A 6) (C (A 0) (A 126))) (C (A 0) (A 2)))))))) Pill.comp.h2ea7983ea251))) (C (A 10) (C (C (A 6) (C (A 8) (C (C (A 9) (C (A 12515316) (C (A 0) (A 134217727)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 6)) (C (A 0) (A 125)))) (C (A 0) (A 2))))))))) (C (A 0) (A 7))))
noncomputable def x698 : Noun := link_no_info% C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 33554431)))) (C (A 9) (C (A 701) (C (A 10) (C (C (A 6) (C (A 0) (A 16350))) (C (A 0) (A 2)))))))) Pill.comp.h9ec1dc9ce37c)) (C (A 6) (C (C (A 8) x694) (C (C (A 1) (A 1)) (C (A 8) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 7368552)) (C (A 0) (A 22)))) x696)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C (C (A 1) (A 1)) (C (A 9) (C (A 2) (C (A 10) x697)))))))))))
noncomputable def x699 : Noun := link_no_info% C (C (A 6) (C (C (A 5) (C (C (A 0) (A 250)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 33554431)))) Pill.comp.h2af26b89c90a)) Pill.comp.h9ec1dc9ce37c)) (C (C (A 1) (A 0)) (C (A 1) (A 1)))))))) (C Pill.comp.h07541e01ff6d (C (A 8) x698))
noncomputable def n424 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 511) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1701736302) (A 0)) (C (A 0) (C (A 0) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 1) (A 1)) (C (A 8) (C (C (A 1) (C (A 8) (C (C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) (C (A 8) x676)) (C (A 0) (A 1))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 248)))) x679))))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 114) (Nomm.cons (Nomm.n0 230) (Nomm.cons (Nomm.n0 231) (Nomm.n0 254)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 22).fol) (some (Prod.mk (bellAt store table 22) (Prod.mk none Sock.dunno))))))
noncomputable def n425 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 511) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (C (C (A 1701736302) (A 0)) (C (A 0) (A 0)))) (C (C (A 1701736302) (A 0)) (C (C (A 1) (A 0)) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) x628)) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 28) (Nomm.cons (Nomm.n0 65470) (Nomm.cons (Nomm.n0 16364) (Nomm.cons (Nomm.n0 62) (Nomm.n0 30))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1))
noncomputable def n426 : Nomm := (Nomm.n7 (Nomm.n10 4094 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.n7 (Nomm.n10 62 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 536870911) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.weld.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1684825463) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 508) (Nomm.n0 12)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 43).fol) (some (Prod.mk (bellAt store table 43) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 536870911) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.weld.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1684825463) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 509) (Nomm.n0 26)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 43).fol) (some (Prod.mk (bellAt store table 43) (Prod.mk none Sock.dunno))))))) (Nomm.n10 30 (Nomm.n0 22) (Nomm.n10 14 (Nomm.n0 23) (Nomm.n10 6 (Nomm.n0 29) (Nomm.n0 3))))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 28).fol) (some (Prod.mk (bellAt store table 28) (Prod.mk none Sock.dunno)))))))
noncomputable def n427 : Nomm := (Nomm.n7 n425 n426)
noncomputable def n428 : Nomm := (Nomm.n7 (Nomm.n0 1) n427)
noncomputable def n429 : Nomm := (Nomm.n6 n424 n428 (Nomm.n0 0))
noncomputable def x700 : Noun := link_no_info% C (C (A 8) (C (C (A 9) (C (A 12515316) (C (A 0) (A 536870911)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 508)) (C (A 0) (A 12)))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 9) (C (A 12515316) (C (A 0) (A 536870911)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 509)) (C (A 0) (A 26)))) (C (A 0) (A 2))))))))
noncomputable def x701 : Noun := link_no_info% C (C (A 10) (C (C (A 4094) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 62) x700) (C (A 10) (C (C (A 30) (C (A 0) (A 22))) (C (A 10) (C (C (A 14) (C (A 0) (A 23))) (C (A 10) (C (C (A 6) (C (A 0) (A 29))) (C (A 0) (A 3))))))))))))))
noncomputable def x702 : Noun := link_no_info% C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 1529786) (C (A 0) (A 511)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (C (A 0) (A 65470)) (C (C (A 0) (A 16364)) (C (C (A 0) (A 62)) (C (A 0) (A 30))))))) (C (A 0) (A 2)))))))))) (C (A 7) x701)))
noncomputable def x703 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (C (A 0) (A 62)) (C (A 0) (A 2046))) (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 95735) (C (A 0) (A 511)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 114)) (C (C (A 0) (A 230)) (C (C (A 0) (A 231)) (C (A 0) (A 254)))))) (C (A 0) (A 2)))))))) (C (C (A 7) x702) (C (A 0) (A 0))))))
noncomputable def x704 : Noun := link_no_info% C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 8) (C (C (A 9) (C (A 2398) (C (A 0) (A 137438953471)))) Pill.comp.h8db95583458a))) (C (A 0) (A 3)))))))) (C (A 7) (C (C (A 10) (C (C (A 1048574) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (C (C (A 0) (A 6)) (C (A 0) (A 2))) (C (A 0) (A 1048574)))))))
noncomputable def x705 : Noun := link_no_info% C (C (C (A 1) (A 0)) (C (A 0) (A 262142))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 47871) (C (A 0) (A 65535)))))) (C (A 7) (C (C (A 10) (C (C (A 524286) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x704)))))))))))
noncomputable def x706 : Noun := link_no_info% C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 62) (C (A 0) (A 2))) (C (A 10) (C (C (A 14) (C (A 0) (A 125))) (C (A 10) (C (C (A 6) (C (A 0) (A 61))) (C (A 0) (A 7)))))))))))) (C (A 7) (C (C (A 10) (C (C (A 8388606) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (C (C (A 0) (A 4)) (C (A 0) (A 124))) (C (A 0) (A 8388606)))))))
noncomputable def x707 : Noun := link_no_info% C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 11263) (C (A 0) (A 524287)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 498)) (C (C (A 0) (A 499)) (C (C (A 0) (A 6)) (C (C (A 0) (A 60)) (C (A 0) (A 254))))))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 10) (C (C (A 4194302) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x706)))))))
noncomputable def x708 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 14)))) (C (C (C (C (A 0) (A 62)) (C (A 0) (A 254))) (C (A 0) (A 1048574))) (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C (A 8) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 13)))) (C (C (A 0) (A 254)) (C (A 0) (A 26))))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x707))))) (C (A 0) (A 0))))))
noncomputable def n439 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 8589934591) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.lent.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1953391980) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 60).fol) (some (Prod.mk (bellAt store table 60) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) x705))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 29).fol) (some (Prod.mk (bellAt store table 29) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 1))
noncomputable def n440 : Nomm := (Nomm.n7 (Nomm.n10 131070 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 17179869183) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.flop.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1886350438) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 30) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 55).fol) (some (Prod.mk (bellAt store table 55) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 34359738367) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.flop.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1886350438) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 55).fol) (some (Prod.mk (bellAt store table 55) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) x708)) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 30).fol) (some (Prod.mk (bellAt store table 30) (Prod.mk none Sock.dunno))))))))))
noncomputable def n441 : Nomm := (Nomm.n7 n439 n440)
noncomputable def n442 : Nomm := (Nomm.n7 (Nomm.n0 1) n441)
noncomputable def n443 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 2031) (Nomm.n0 1)) n442)
noncomputable def n444 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 126) (Nomm.n0 1)) n443)
noncomputable def n445 : Nomm := (Nomm.n7 (Nomm.n0 1) n444)
noncomputable def n446 : Nomm := (Nomm.cons n445 (Nomm.n0 1))
noncomputable def n447 : Nomm := (Nomm.n10 32766 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 8191) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 0) (C (A 7171938) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.comp.emir.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2110525663795166932835) (C (C (A 0) (A 524287)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 4194046) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4294967295) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.snoc.battery) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 1022) (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n1 (A 7171433)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 6))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 52).fol) (some (Prod.mk (bellAt store table 52) (Prod.mk none Sock.dunno))))))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 7368552))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.n0 12)))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 7).fol) (some (Prod.mk (bellAt store table 7) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n448 : Nomm := (Nomm.cons (Nomm.n0 5) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 8191) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 0) (C (A 7171938) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.comp.emir.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2110525663795166932835) (C (C (A 0) (A 524287)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 8388094) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 8024674))) (Nomm.cons (Nomm.n0 13) (Nomm.cons (Nomm.n0 1015) (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 30))))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 7).fol) (some (Prod.mk (bellAt store table 7) (Prod.mk none Sock.dunno)))))))
noncomputable def n449 : Nomm := (Nomm.n7 n447 n448)
noncomputable def n450 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n449)
noncomputable def n451 : Nomm := (Nomm.n7 (Nomm.n10 32766 (Nomm.n0 5) (Nomm.n0 1)) n450)
noncomputable def n452 : Nomm := (Nomm.n7 n446 n451)
noncomputable def n453 : Nomm := (Nomm.n7 (Nomm.n0 1) n452)
noncomputable def n454 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n453)
noncomputable def n455 : Nomm := (Nomm.n7 (Nomm.n10 16382 (Nomm.n0 5) (Nomm.n0 1)) n454)
noncomputable def n456 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 2047) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n0 12) (Nomm.n10 2 (Nomm.n4 (Nomm.n0 12)) (Nomm.n0 6)))))) (Nomm.n0 1)) n455)
noncomputable def x709 : Noun := link_no_info% C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 47790) (C (A 0) (A 1048575)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 243)) (C (C (A 0) (A 14)) (C (A 7) (C (C (A 0) (A 3)) (C (C (A 0) (A 114)) (C (A 0) (A 62)))))))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 10) (C (C (A 8388606) (C (A 0) (A 5))) (C (A 0) (A 1)))) Pill.comp.h895c6f27ac0f))
noncomputable def n458 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 67108863) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.flop.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1886350438) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 2088959) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 55).fol) (some (Prod.mk (bellAt store table 55) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) x703)) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 28).fol) (some (Prod.mk (bellAt store table 28) (Prod.mk none Sock.dunno))))))))))) (Nomm.n0 1))
noncomputable def n459 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 16777215) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.lent.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1953391980) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 13) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 60).fol) (some (Prod.mk (bellAt store table 60) (Prod.mk none Sock.dunno))))))
noncomputable def n460 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 16777215) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 16777215) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.silt.battery) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 16777215) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 15)) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.turn.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1852994932) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 13) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 1701736302) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 0) (A 12))) (Nomm.n0 1))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 61).fol) (some (Prod.mk (bellAt store table 61) (Prod.mk none Sock.dunno))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 62).fol) (some (Prod.mk (bellAt store table 62) (Prod.mk none Sock.dunno))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 63).fol) (some (Prod.mk (bellAt store table 63) (Prod.mk none Sock.dunno))))))
noncomputable def n461 : Nomm := (Nomm.n5 n459 n460)
noncomputable def n462 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 16777215) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.weld.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1684825463) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 12) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 16777215) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 15)) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.murn.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1852994925) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 13) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 1701736302) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) x50)) (Nomm.n0 1))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 64).fol) (some (Prod.mk (bellAt store table 64) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 43).fol) (some (Prod.mk (bellAt store table 43) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n463 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 33554431) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 15)) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.murn.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1852994925) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 29) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 1701736302) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) x51)) (Nomm.n0 1))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 65).fol) (some (Prod.mk (bellAt store table 65) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n464 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 67108863) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 32734) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.got.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 65278) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 58).fol) (some (Prod.mk (bellAt store table 58) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n465 : Nomm := (Nomm.n6 (Nomm.n3 (Nomm.n0 2)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 4)) (Nomm.n6 (Nomm.n3 (Nomm.n0 5)) (Nomm.n6 (Nomm.n3 (Nomm.n0 11)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7368552)) (Nomm.n0 22)) (Nomm.n6 (Nomm.n3 (Nomm.n0 23)) (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 46)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))
noncomputable def n466 : Nomm := (Nomm.n10 14 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 134217727) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.weld.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1684825463) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 26) (Nomm.n0 30)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 43).fol) (some (Prod.mk (bellAt store table 43) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n467 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 0) (C (A 7171938) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.comp.emir.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2110525663795166932835) (C (C (A 0) (A 524287)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 130814) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n0 30) (Nomm.n0 27)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 7).fol) (some (Prod.mk (bellAt store table 7) (Prod.mk none Sock.dunno))))))
noncomputable def n468 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 134217727) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 65502) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.got.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 261630) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 58).fol) (some (Prod.mk (bellAt store table 58) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n469 : Nomm := (Nomm.n6 (Nomm.n3 (Nomm.n0 2)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 4)) (Nomm.n6 (Nomm.n3 (Nomm.n0 5)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 10)) (Nomm.n6 (Nomm.n3 (Nomm.n0 11)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7368552)) (Nomm.n0 22)) (Nomm.n6 (Nomm.n3 (Nomm.n0 23)) (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 46)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))
noncomputable def n470 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 536870911) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.malt.battery) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 536870911) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 15)) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.turn.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1852994932) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 509) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 1701736302) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (C (A 0) (A 12)) (C (A 0) (A 26)))) (Nomm.n0 1))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 66).fol) (some (Prod.mk (bellAt store table 66) (Prod.mk none Sock.dunno))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 67).fol) (some (Prod.mk (bellAt store table 67) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n471 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 1048575) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.so.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28531) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1) (A 0)) (C (A 1) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.so.knit.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1953066603) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1))
noncomputable def n472 : Nomm := (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 32749))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 1048575) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.so.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28531) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.so.tel.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7103860) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 65516) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n0 6) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 12)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 13)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))) (Nomm.n1 (C (A 1) (A 0))) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 27)) (Nomm.cons (Nomm.n0 25) (Nomm.n0 27)))))))))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1684631414)) (Nomm.n0 12)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1684631414)) (Nomm.n0 13)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))) (Nomm.n1 (A 1684631414)) (Nomm.cons (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 26)) (Nomm.cons (Nomm.n0 25) (Nomm.n0 27))))))
noncomputable def n473 : Nomm := (Nomm.n7 n471 n472)
noncomputable def n474 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1851876717)) (Nomm.n0 8186)) n473 (Nomm.n0 32748))
noncomputable def n475 : Nomm := (Nomm.cons n474 (Nomm.n0 1))
noncomputable def n476 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4095) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1701736302) (A 0)) (C (A 0) (C (A 1) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 1) (A 1)) (C (A 8) (C (C (A 1) Pill.comp.h467185682394) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 262110) (Nomm.cons (Nomm.n0 14) (Nomm.n0 6))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 14).fol) (some (Prod.mk (bellAt store table 14) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1))
noncomputable def n477 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 32767) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 7171938) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.comp.emit.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2147419151942586036067) (C (C (A 0) (A 524287)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n0 2) (Nomm.n1 (A 0)))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 7368552))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.n0 134215678))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 8).fol) (some (Prod.mk (bellAt store table 8) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1))
noncomputable def n478 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 65535) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 7171938) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.comp.emit.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2147419151942586036067) (C (C (A 0) (A 524287)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 34359738367) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.snoc.battery) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 250) (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n1 (A 7365736)) (Nomm.cons (Nomm.n1 (A 1851876717)) (Nomm.cons (Nomm.n0 123) (Nomm.n0 29)))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 52).fol) (some (Prod.mk (bellAt store table 52) (Prod.mk none Sock.dunno))))))) (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n1 (A 7368552)) (Nomm.cons (Nomm.cons (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 123)) (Nomm.n1 (A 0))) (Nomm.n0 2)))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 8).fol) (some (Prod.mk (bellAt store table 8) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1))
noncomputable def n479 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 131071) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 7) x670)) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 252) (Nomm.n0 6)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 17).fol) (some (Prod.mk (bellAt store table 17) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1))
noncomputable def n480 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 137438953471) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 67108830) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.got.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 67108734) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 58).fol) (some (Prod.mk (bellAt store table 58) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n481 : Nomm := (Nomm.n6 (Nomm.n3 (Nomm.n0 2)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 4)) (Nomm.n6 (Nomm.n3 (Nomm.n0 5)) (Nomm.n6 (Nomm.n3 (Nomm.n0 11)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7368552)) (Nomm.n0 22)) (Nomm.n6 (Nomm.n3 (Nomm.n0 23)) (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 46)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))
noncomputable def n482 : Nomm := (Nomm.n10 2097150 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 524287) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 0) (C (A 7171938) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.comp.emir.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2110525663795166932835) (C (C (A 0) (A 524287)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 134217598) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n0 26) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 7368552))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (C (A 0) (A 0)))) (Nomm.n0 62)))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 7).fol) (some (Prod.mk (bellAt store table 7) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n483 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 549755813887) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 268435422) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.got.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 1020) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 58).fol) (some (Prod.mk (bellAt store table 58) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n484 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1099511627775) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.rear.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1918985586) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 26) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 68).fol) (some (Prod.mk (bellAt store table 68) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n6 (Nomm.n3 (Nomm.n0 2)) (Nomm.n5 (Nomm.n1 (A 6647144)) (Nomm.n0 4)) (Nomm.n1 (A 1))))
noncomputable def n485 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 2097151) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 7171938) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.comp.emit.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2147419151942586036067) (C (C (A 0) (A 524287)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1099511627775) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.rear.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1918985586) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 26) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 68).fol) (some (Prod.mk (bellAt store table 68) (Prod.mk none Sock.dunno)))))) (Nomm.n1 (A 0)))) (Nomm.n0 27))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 8).fol) (some (Prod.mk (bellAt store table 8) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1))
noncomputable def n486 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 7171938) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.comp.emit.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2147419151942586036067) (C (C (A 0) (A 524287)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.cons (Nomm.n1 (A 6644840)) (Nomm.cons (Nomm.n1 (A 1851876717)) (Nomm.cons (Nomm.n0 510) (Nomm.n0 2045)))) (Nomm.n1 (A 0)))) (Nomm.n0 59))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 8).fol) (some (Prod.mk (bellAt store table 8) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1))
noncomputable def n487 : Nomm := (Nomm.n7 (Nomm.n10 33554430 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 8388607) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 0) (C (A 7171938) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.comp.emir.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2110525663795166932835) (C (C (A 0) (A 524287)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 8188) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4398046511103) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.snip.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1885957747) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 122) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 69).fol) (some (Prod.mk (bellAt store table 69) (Prod.mk none Sock.dunno))))))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 8024674))) (Nomm.cons (Nomm.n0 62) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 6))) (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 2))))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 7).fol) (some (Prod.mk (bellAt store table 7) (Prod.mk none Sock.dunno))))))))
noncomputable def n488 : Nomm := (Nomm.n7 n486 n487)
noncomputable def n489 : Nomm := (Nomm.n7 (Nomm.n0 1) n488)
noncomputable def n490 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n489)
noncomputable def n491 : Nomm := (Nomm.n7 (Nomm.n10 16777214 (Nomm.n0 5) (Nomm.n0 1)) n490)
noncomputable def n492 : Nomm := (Nomm.n7 n485 n491)
noncomputable def n493 : Nomm := (Nomm.n7 (Nomm.n0 1) n492)
noncomputable def n494 : Nomm := (Nomm.n6 n484 n493 (Nomm.n0 0))
noncomputable def n495 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 2)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 4)) (Nomm.n6 (Nomm.n3 (Nomm.n0 5)) (Nomm.n6 (Nomm.n3 (Nomm.n0 11)) (Nomm.n5 (Nomm.n1 (A 7368552)) (Nomm.n0 22)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) n494 (Nomm.n0 0))
noncomputable def n496 : Nomm := (Nomm.n7 n483 n495)
noncomputable def n497 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n496)
noncomputable def n498 : Nomm := (Nomm.n7 (Nomm.n10 4194302 (Nomm.n0 5) (Nomm.n0 1)) n497)
noncomputable def n499 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n10 8190 (Nomm.n0 2097150) (Nomm.n0 2046)) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 31).fol) (some (Prod.mk (bellAt store table 31) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1)) n498)
noncomputable def n500 : Nomm := (Nomm.n7 (Nomm.n0 1) n499)
noncomputable def n501 : Nomm := (Nomm.n7 n482 n500)
noncomputable def n502 : Nomm := (Nomm.n6 n481 n501 (Nomm.n0 0))
noncomputable def n503 : Nomm := (Nomm.n7 n480 n502)
noncomputable def n504 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n503)
noncomputable def n505 : Nomm := (Nomm.n7 (Nomm.n10 1048574 (Nomm.n0 5) (Nomm.n0 1)) n504)
noncomputable def n506 : Nomm := (Nomm.n7 n479 n505)
noncomputable def n507 : Nomm := (Nomm.n7 (Nomm.n0 1) n506)
noncomputable def n508 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n507)
noncomputable def n509 : Nomm := (Nomm.n7 (Nomm.n10 524286 (Nomm.n0 5) (Nomm.n0 1)) n508)
noncomputable def n510 : Nomm := (Nomm.n7 n478 n509)
noncomputable def n511 : Nomm := (Nomm.n7 (Nomm.n0 1) n510)
noncomputable def n512 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n511)
noncomputable def n513 : Nomm := (Nomm.n7 (Nomm.n10 262142 (Nomm.n0 5) (Nomm.n0 1)) n512)
noncomputable def n514 : Nomm := (Nomm.n7 n477 n513)
noncomputable def n515 : Nomm := (Nomm.n7 (Nomm.n0 1) n514)
noncomputable def n516 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n515)
noncomputable def n517 : Nomm := (Nomm.n7 (Nomm.n10 131070 (Nomm.n0 5) (Nomm.n0 1)) n516)
noncomputable def n518 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 16383) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n0 12) (Nomm.n10 2 (Nomm.n4 (Nomm.n0 12)) (Nomm.n0 6)))))) (Nomm.n0 1)) n517)
noncomputable def n519 : Nomm := (Nomm.n7 (Nomm.n0 1) n518)
noncomputable def n520 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 33550334) (Nomm.n0 1)) n519)
noncomputable def n521 : Nomm := (Nomm.n6 (Nomm.n3 (Nomm.n0 33550334)) n520 (Nomm.n0 0))
noncomputable def n522 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 8191) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 7171938) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.comp.emit.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2147419151942586036067) (C (C (A 0) (A 524287)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.n7 (Nomm.n0 3) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 131054)) (Nomm.cons (Nomm.n1 (A 7369578)) (Nomm.cons (Nomm.n0 65526) (Nomm.n0 11))) (Nomm.cons (Nomm.n1 (A 6714218)) (Nomm.cons (Nomm.n0 65526) (Nomm.cons (Nomm.n0 11) (Nomm.n0 262109)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 8).fol) (some (Prod.mk (bellAt store table 8) (Prod.mk none Sock.dunno))))))
noncomputable def n523 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 65535) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 7171938) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.comp.emit.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2147419151942586036067) (C (C (A 0) (A 524287)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n0 2) (Nomm.n1 (A 0)))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.cons (Nomm.n1 (A 7761773)) (Nomm.cons (Nomm.n0 2) (Nomm.n0 67107838))) (Nomm.n1 (A 0)))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 7368552))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.n0 268433406))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 8).fol) (some (Prod.mk (bellAt store table 8) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1))
noncomputable def n524 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 131071) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 12)))) (C (C (C (A 0) (A 13)) (C (A 1) (A 0))) (C (A 6) (C (C (A 3) (C (A 0) (A 12))) x638))))))))))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 34163015376315324584446352121101539962723) (C (C (A 0) (A 524287)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 8388574) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 6).fol) (some (Prod.mk (bellAt store table 6) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n525 : Nomm := (Nomm.n10 1048574 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 262143) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 0) (C (A 7171938) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.comp.emir.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2110525663795166932835) (C (C (A 0) (A 524287)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 67108734) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.cons (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 2147475454)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 4194286)) (Nomm.cons (Nomm.n1 (A 7102819)) (Nomm.cons (Nomm.n0 2097142) (Nomm.cons (Nomm.n0 2) (Nomm.n0 62)))) (Nomm.cons (Nomm.n1 (A 6709603)) (Nomm.cons (Nomm.n0 2097142) (Nomm.cons (Nomm.n0 2) (Nomm.cons (Nomm.n0 62) (Nomm.n0 8388573)))))) (Nomm.cons (Nomm.n1 (A 7168355)) (Nomm.cons (Nomm.n0 2097142) (Nomm.cons (Nomm.n0 2) (Nomm.cons (Nomm.n0 62) (Nomm.n0 4294950909)))))) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n1 (A 7368552)) (Nomm.cons (Nomm.cons (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.n1 (A 0))) (Nomm.n0 6))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 7).fol) (some (Prod.mk (bellAt store table 7) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n526 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 262143) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 7171938) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.comp.emit.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2147419151942586036067) (C (C (A 0) (A 524287)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 2147475454)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 4194286)) (Nomm.cons (Nomm.n1 (A 7107427)) (Nomm.cons (Nomm.n0 2097142) (Nomm.cons (Nomm.n0 507) (Nomm.n0 30)))) (Nomm.cons (Nomm.n1 (A 6714211)) (Nomm.cons (Nomm.n0 2097142) (Nomm.cons (Nomm.n0 507) (Nomm.cons (Nomm.n0 30) (Nomm.n0 8388573)))))) (Nomm.cons (Nomm.n1 (A 7172963)) (Nomm.cons (Nomm.n0 2097142) (Nomm.cons (Nomm.n0 507) (Nomm.cons (Nomm.n0 30) (Nomm.n0 4294950909)))))) (Nomm.n1 (A 0)))) (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n1 (A 7368552)) (Nomm.cons (Nomm.cons (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 30)) (Nomm.n1 (A 0))) (Nomm.n0 6)))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 8).fol) (some (Prod.mk (bellAt store table 8) (Prod.mk none Sock.dunno))))))
noncomputable def n527 : Nomm := (Nomm.n7 n525 n526)
noncomputable def n528 : Nomm := (Nomm.n7 n524 n527)
noncomputable def n529 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n528)
noncomputable def n530 : Nomm := (Nomm.n7 (Nomm.n10 524286 (Nomm.n0 5) (Nomm.n0 1)) n529)
noncomputable def n531 : Nomm := (Nomm.n7 n523 n530)
noncomputable def n532 : Nomm := (Nomm.n7 (Nomm.n0 1) n531)
noncomputable def n533 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n532)
noncomputable def n534 : Nomm := (Nomm.n7 (Nomm.n10 262142 (Nomm.n0 5) (Nomm.n0 1)) n533)
noncomputable def n535 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 32767) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n0 12) (Nomm.n10 2 (Nomm.n4 (Nomm.n0 12)) (Nomm.n0 6)))))) (Nomm.n0 1)) n534)
noncomputable def n536 : Nomm := (Nomm.n7 (Nomm.n0 1) n535)
noncomputable def n537 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n536)
noncomputable def n538 : Nomm := (Nomm.n7 (Nomm.n10 131070 (Nomm.n0 5) (Nomm.n0 1)) n537)
noncomputable def n539 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 16383) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n0 12) (Nomm.n10 2 (Nomm.n4 (Nomm.n0 12)) (Nomm.n0 6)))))) (Nomm.n0 1)) n538)
noncomputable def n540 : Nomm := (Nomm.n7 (Nomm.n0 1) n539)
noncomputable def n541 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n540)
noncomputable def n542 : Nomm := (Nomm.n7 (Nomm.n10 65534 (Nomm.n0 5) (Nomm.n0 1)) n541)
noncomputable def n543 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 8191) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n0 12) (Nomm.n10 2 (Nomm.n4 (Nomm.n0 12)) (Nomm.n0 6)))))) (Nomm.n0 1)) n542)
noncomputable def n544 : Nomm := (Nomm.n7 (Nomm.n0 1) n543)
noncomputable def n545 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1818845556)) (Nomm.n0 32762)) n522 n544)
noncomputable def n546 : Nomm := (Nomm.n7 (Nomm.n0 1) n545)
noncomputable def n547 : Nomm := (Nomm.cons n546 (Nomm.n0 1))
noncomputable def n548 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 16383) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 7171938) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.comp.emit.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2147419151942586036067) (C (C (A 0) (A 524287)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n0 58) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 7368552))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.n0 6))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 8).fol) (some (Prod.mk (bellAt store table 8) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1))
noncomputable def n549 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 32767) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 7) x670)) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 60) (Nomm.n0 6)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 17).fol) (some (Prod.mk (bellAt store table 17) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1))
noncomputable def n550 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 34359738367) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.silt.battery) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 34359738367) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.zing.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1735289210) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 34359738367) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 15)) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.turn.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1852994932) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 4094) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 1701736302) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 1500) (C (A 0) (A 262143)))) Pill.comp.h33e37faac32a))) (Nomm.n0 1))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 70).fol) (some (Prod.mk (bellAt store table 70) (Prod.mk none Sock.dunno))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 71).fol) (some (Prod.mk (bellAt store table 71) (Prod.mk none Sock.dunno))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 62).fol) (some (Prod.mk (bellAt store table 62) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n551 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 131071) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (C (A 0) (A 28)) (C (A 1) (A 0))) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 1) (A 0)) (C (A 6) x699))))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 524284) (Nomm.cons (Nomm.n0 134217214) (Nomm.n0 6))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 27).fol) (some (Prod.mk (bellAt store table 27) (Prod.mk none Sock.dunno))))))
noncomputable def n552 : Nomm := (Nomm.n7 (Nomm.n10 1048574 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.n7 (Nomm.n10 1048574 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 262143) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 0) (C (A 7171938) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.comp.emir.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2110525663795166932835) (C (C (A 0) (A 524287)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 134217470) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n0 32766) (Nomm.n0 32763)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 7).fol) (some (Prod.mk (bellAt store table 7) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 262143) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 0) (C (A 7171938) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.comp.emir.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2110525663795166932835) (C (C (A 0) (A 524287)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 268434942) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 7368552))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.n0 6)))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 7).fol) (some (Prod.mk (bellAt store table 7) (Prod.mk none Sock.dunno)))))))))
noncomputable def n553 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n0 4094) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 32751) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 14)))) (C (C (C (A 0) (A 6)) (C (A 0) (A 4194302))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x709))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 33).fol) (some (Prod.mk (bellAt store table 33) (Prod.mk none Sock.dunno))))))))) (Nomm.n0 1)) n552)
noncomputable def n554 : Nomm := (Nomm.n7 (Nomm.n0 1) n553)
noncomputable def n555 : Nomm := (Nomm.n6 n551 n554 (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n10 8190 (Nomm.n0 524286) (Nomm.n0 510)) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 31).fol) (some (Prod.mk (bellAt store table 31) (Prod.mk none Sock.dunno)))))) (Nomm.n0 3)))
noncomputable def n556 : Nomm := (Nomm.n7 n550 n555)
noncomputable def n557 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n556)
noncomputable def n558 : Nomm := (Nomm.n7 (Nomm.n10 262142 (Nomm.n0 5) (Nomm.n0 1)) n557)
noncomputable def n559 : Nomm := (Nomm.n7 n549 n558)
noncomputable def n560 : Nomm := (Nomm.n7 (Nomm.n0 1) n559)
noncomputable def n561 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n560)
noncomputable def n562 : Nomm := (Nomm.n7 (Nomm.n10 131070 (Nomm.n0 5) (Nomm.n0 1)) n561)
noncomputable def n563 : Nomm := (Nomm.n7 n548 n562)
noncomputable def n564 : Nomm := (Nomm.n7 (Nomm.n0 1) n563)
noncomputable def n565 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n564)
noncomputable def n566 : Nomm := (Nomm.n7 (Nomm.n10 65534 (Nomm.n0 5) (Nomm.n0 1)) n565)
noncomputable def n567 : Nomm := (Nomm.n7 n547 n566)
noncomputable def n568 : Nomm := (Nomm.n7 (Nomm.n0 1) n567)
noncomputable def n569 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1851876717)) (Nomm.n0 32762)) n521 n568)
noncomputable def n570 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n569)
noncomputable def n571 : Nomm := (Nomm.n7 (Nomm.n10 32766 (Nomm.n0 5) (Nomm.n0 1)) n570)
noncomputable def n572 : Nomm := (Nomm.n7 n476 n571)
noncomputable def n573 : Nomm := (Nomm.n7 (Nomm.n0 1) n572)
noncomputable def n574 : Nomm := (Nomm.n7 n475 n573)
noncomputable def n575 : Nomm := (Nomm.n7 n470 n574)
noncomputable def n576 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 7) (C (C (A 0) (A 1)) (C (A 8) Pill.comp.ha8231ca04e2b)))) (Nomm.n0 1))) (Nomm.n0 1)) n575)
noncomputable def n577 : Nomm := (Nomm.n6 n469 n576 (Nomm.n0 0))
noncomputable def n578 : Nomm := (Nomm.n7 n468 n577)
noncomputable def n579 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 6)) n467 n578)
noncomputable def n580 : Nomm := (Nomm.n7 n466 n579)
noncomputable def n581 : Nomm := (Nomm.n6 n465 n580 (Nomm.n0 0))
noncomputable def n582 : Nomm := (Nomm.n7 n464 n581)
noncomputable def n583 : Nomm := (Nomm.n7 n463 n582)
noncomputable def n584 : Nomm := (Nomm.n7 n462 n583)
noncomputable def n585 : Nomm := (Nomm.n6 n461 n584 (Nomm.n0 0))
noncomputable def n586 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n585)
noncomputable def n587 : Nomm := (Nomm.n7 (Nomm.n10 126 (Nomm.n0 5) (Nomm.n0 1)) n586)
noncomputable def n588 : Nomm := (Nomm.n7 n458 n587)
noncomputable def n589 : Nomm := (Nomm.n7 (Nomm.n0 1) n588)
noncomputable def n590 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 x674) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 478) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 19).fol) (some (Prod.mk (bellAt store table 19) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) n589)
noncomputable def n591 : Nomm := (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 28) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 4).fol) (some (Prod.mk (bellAt store table 4) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 29) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 4).fol) (some (Prod.mk (bellAt store table 4) (Prod.mk none Sock.dunno))))))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 12)) (Nomm.cons (Nomm.n1 (A 1752461154)) (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 118) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 4).fol) (some (Prod.mk (bellAt store table 4) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 119) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 4).fol) (some (Prod.mk (bellAt store table 4) (Prod.mk none Sock.dunno)))))))) (Nomm.n11d 1936945012 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 12)) (Nomm.cons (Nomm.n1 (A 7889260)) (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 238) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 4).fol) (some (Prod.mk (bellAt store table 4) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 239) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 4).fol) (some (Prod.mk (bellAt store table 4) (Prod.mk none Sock.dunno)))))))) (store.env 4487))))
noncomputable def n592 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 12)) (Nomm.n1 (C (A 1936287860) (A 0))) n591)
noncomputable def n593 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 12)) (Nomm.n1 (C (A 1701736302) (A 0))) n592)

attribute [link_gen] n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14 n15 n16 n17 n18 n19 n20 n21 n22
attribute [link_gen] n23 n27 n28 n29 n30 n31 n32 n33 n34 n35 n36 n37 n38 n39 n40 n41 n42 n43 n44 n45
attribute [link_gen] n46 n47 n48 n49 n50 n51 n52 n53 n54 n55 n56 n57 n58 n59 n60 n61 n62 n63 n64 n65
attribute [link_gen] n66 n67 n68 n69 n70 n71 n72 n73 n74 n75 n76 n77 n78 n79 n80 n81 n82 n83 n84 n85
attribute [link_gen] n92 n93 n94 n95 n96 n97 n98 n99 n100 n101 n102 n103 n111 n112 n113 n114 n115 n116 n117 n121
attribute [link_gen] n122 n123 n124 n125 n126 n127 n128 n129 n130 n140 n141 n142 n143 n144 n145 n146 n147 n148 n149 n150
attribute [link_gen] n151 n152 n153 n154 n155 n156 n157 n158 n159 n160 n161 n162 n163 n164 n165 n166 n167 n168 n169 n170
attribute [link_gen] n171 n172 n173 n174 n175 n176 n177 n178 n179 n180 n181 n182 n183 n184 n198 n199 n200 n201 n202 n203
attribute [link_gen] n204 n205 n206 n207 n208 n209 n210 n211 n212 n213 n214 n215 n216 n217 n218 n219 n220 n221 n222 n223
attribute [link_gen] n224 n225 n226 n227 n228 n229 n230 n231 n232 n233 n234 n235 n236 n237 n238 n239 n240 n241 n242 n243
attribute [link_gen] n244 n245 n246 n247 n248 n249 n250 n251 n252 n253 n254 n255 n256 n257 n258 n259 n260 n261 n262 n263
attribute [link_gen] n264 n265 n266 n267 n268 n269 n270 n271 n272 n273 n274 n275 n276 n277 n278 n279 n280 n281 n282 n283
attribute [link_gen] n284 n285 n286 n287 n288 n289 n290 n291 n292 n293 n294 n295 n296 n297 n298 n299 n300 n301 n302 n303
attribute [link_gen] n304 n305 n306 n307 n308 n309 n310 n311 n312 n313 n314 n315 n316 n317 n318 n319 n320 n321 n322 n323
attribute [link_gen] n334 n335 n336 n337 n338 n339 n340 n341 n342 n347 n348 n351 n352 n353 n354 n355 n356 n357 n358 n362
attribute [link_gen] n363 n364 n365 n366 n367 n368 n369 n370 n371 n372 n373 n374 n375 n376 n377 n378 n379 n380 n381 n382
attribute [link_gen] n383 n384 n385 n386 n387 n388 n389 n390 n391 n392 n393 n394 n409 n410 n411 n412 n413 n414 n415 n416
attribute [link_gen] n417 n424 n425 n426 n427 n428 n429 n439 n440 n441 n442 n443 n444 n445 n446 n447 n448 n449 n450 n451
attribute [link_gen] n452 n453 n454 n455 n456 n458 n459 n460 n461 n462 n463 n464 n465 n466 n467 n468 n469 n470 n471 n472
attribute [link_gen] n473 n474 n475 n476 n477 n478 n479 n480 n481 n482 n483 n484 n485 n486 n487 n488 n489 n490 n491 n492
attribute [link_gen] n493 n494 n495 n496 n497 n498 n499 n500 n501 n502 n503 n504 n505 n506 n507 n508 n509 n510 n511 n512
attribute [link_gen] n513 n514 n515 n516 n517 n518 n519 n520 n521 n522 n523 n524 n525 n526 n527 n528 n529 n530 n531 n532
attribute [link_gen] n533 n534 n535 n536 n537 n538 n539 n540 n541 n542 n543 n544 n545 n546 n547 n548 n549 n550 n551 n552
attribute [link_gen] n553 n554 n555 n556 n557 n558 n559 n560 n561 n562 n563 n564 n565 n566 n567 n568 n569 n570 n571 n572
attribute [link_gen] n573 n574 n575 n576 n577 n578 n579 n580 n581 n582 n583 n584 n585 n586 n587 n588 n589 n590 n591 n592
attribute [link_gen] n593

/-- The row of `s6/sure-at/$`. -/
noncomputable abbrev «s6/sure-at/$».row : Row := row0

theorem «s6/sure-at/$».row_at : table.get 0 = some «s6/sure-at/$».row := by kernel_rfl

/-- The nomm of `s6/sure-at/$`, as the dump has it. -/
noncomputable def «s6/sure-at/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 12)) n3 n23)

theorem «s6/sure-at/$».nomm_eq : nommOf store table «s6/sure-at/$».row.c = «s6/sure-at/$».nomm := by kernel_rfl

/-- **The first fact of `s6/sure-at/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/sure-at/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/sure-at/$».row.k x) :
    minkR lib gul t x (store.env «s6/sure-at/$».row.f) = nommG lib gul t x «s6/sure-at/$».nomm :=
  «s6/sure-at/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/sure-at/$».row_at row0_checked gul t hx

/-- the formula of row 0: s6/sure-at/$ -/
noncomputable def formula0 : Noun := (C (A 6) x622)

@[link_gen] theorem bell0_formula : (bellAt store table 0).fol = formula0 := by kernel_rfl

/-- the formula of row 36: s16/cap/$ -/
noncomputable def formula36 : Noun := Pill.cap.battery

@[link_gen] theorem bell36_formula : (bellAt store table 36).fol = formula36 := by kernel_rfl

/-- the formula of row 37: s16/mas/$ -/
noncomputable def formula37 : Noun := Pill.mas.battery

@[link_gen] theorem bell37_formula : (bellAt store table 37).fol = formula37 := by kernel_rfl

/-- The row of `s6/comp/$/soft-cut/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/soft-cut/$/^0/$».row : Row := row1

theorem «s6/comp/$/soft-cut/$/^0/$».row_at : table.get 1 = some «s6/comp/$/soft-cut/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-cut/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-cut/$/^0/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) n85)

theorem «s6/comp/$/soft-cut/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/soft-cut/$/^0/$».row.c = «s6/comp/$/soft-cut/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-cut/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-cut/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-cut/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-cut/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/soft-cut/$/^0/$».nomm :=
  «s6/comp/$/soft-cut/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-cut/$/^0/$».row_at row1_checked gul t hx

/-- the formula of row 1: s6/comp/$/soft-cut/$/^0/$ -/
noncomputable def formula1 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 996)))) (C (C (C (C (A 1) (A 0)) (C (C (A 1) (A 0)) (C (C (A 0) (A 1006)) (C (A 0) (A 1007))))) (C (A 0) (A 254))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 996)))) x626)))))))

@[link_gen] theorem bell1_formula : (bellAt store table 1).fol = formula1 := by kernel_rfl

/-- the formula of row 38: s16/peg/$ -/
noncomputable def formula38 : Noun := Pill.peg.battery

@[link_gen] theorem bell38_formula : (bellAt store table 38).fol = formula38 := by kernel_rfl

/-- the formula of row 39: None -/
noncomputable def formula39 : Noun := Pill.in.has.battery

@[link_gen] theorem bell39_formula : (bellAt store table 39).fol = formula39 := by kernel_rfl

/-- the formula of row 40: None -/
noncomputable def formula40 : Noun := Pill.in.put.battery

@[link_gen] theorem bell40_formula : (bellAt store table 40).fol = formula40 := by kernel_rfl

/-- the formula of row 41: None -/
noncomputable def formula41 : Noun := Pill.by.get.battery

@[link_gen] theorem bell41_formula : (bellAt store table 41).fol = formula41 := by kernel_rfl

/-- the formula of row 42: None -/
noncomputable def formula42 : Noun := Pill.by.put.battery

@[link_gen] theorem bell42_formula : (bellAt store table 42).fol = formula42 := by kernel_rfl

/-- the formula of row 43: s15/weld/$ -/
noncomputable def formula43 : Noun := Pill.weld.battery

@[link_gen] theorem bell43_formula : (bellAt store table 43).fol = formula43 := by kernel_rfl

/-- The row of `s6/comp/$/soft-cut/$`. -/
noncomputable abbrev «s6/comp/$/soft-cut/$».row : Row := row2

theorem «s6/comp/$/soft-cut/$».row_at : table.get 2 = some «s6/comp/$/soft-cut/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-cut/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-cut/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 8062) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.get.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7628135) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 56) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 41).fol) (some (Prod.mk (bellAt store table 41) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 2)) (Nomm.n0 56) (Nomm.n0 10))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 1)) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 996)))) (C (C (C (C (A 1) (A 0)) (C (C (A 1) (A 0)) (C (C (A 0) (A 1006)) (C (A 0) (A 1007))))) (C (A 0) (A 254))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 996)))) x626)))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 1).fol) (some (Prod.mk (bellAt store table 1) (Prod.mk none Sock.dunno)))))))))

theorem «s6/comp/$/soft-cut/$».nomm_eq : nommOf store table «s6/comp/$/soft-cut/$».row.c = «s6/comp/$/soft-cut/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-cut/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-cut/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-cut/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-cut/$».row.f) = nommG lib gul t x «s6/comp/$/soft-cut/$».nomm :=
  «s6/comp/$/soft-cut/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-cut/$».row_at row2_checked gul t hx

/-- the formula of row 2: s6/comp/$/soft-cut/$ -/
noncomputable def formula2 : Noun := (C (A 8) x628)

@[link_gen] theorem bell2_formula : (bellAt store table 2).fol = formula2 := by kernel_rfl

/-- The row of `s6/gep/$`. -/
noncomputable abbrev «s6/gep/$».row : Row := row3

theorem «s6/gep/$».row_at : table.get 3 = some «s6/gep/$».row := by kernel_rfl

/-- The nomm of `s6/gep/$`, as the dump has it. -/
noncomputable def «s6/gep/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 12)) (Nomm.n0 0) n103)

theorem «s6/gep/$».nomm_eq : nommOf store table «s6/gep/$».row.c = «s6/gep/$».nomm := by kernel_rfl

/-- **The first fact of `s6/gep/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/gep/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/gep/$».row.k x) :
    minkR lib gul t x (store.env «s6/gep/$».row.f) = nommG lib gul t x «s6/gep/$».nomm :=
  «s6/gep/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/gep/$».row_at row3_checked gul t hx

/-- the formula of row 3: s6/gep/$ -/
noncomputable def formula3 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) x632))

@[link_gen] theorem bell3_formula : (bellAt store table 3).fol = formula3 := by kernel_rfl

/-- the formula of row 44: s16/lth/$ -/
noncomputable def formula44 : Noun := Pill.lth.battery

@[link_gen] theorem bell44_formula : (bellAt store table 44).fol = formula44 := by kernel_rfl

/-- the formula of row 45: s15/met/$ -/
noncomputable def formula45 : Noun := Pill.met.battery

@[link_gen] theorem bell45_formula : (bellAt store table 45).fol = formula45 := by kernel_rfl

/-- the formula of row 46: s16/sub/$ -/
noncomputable def formula46 : Noun := Pill.sub.battery

@[link_gen] theorem bell46_formula : (bellAt store table 46).fol = formula46 := by kernel_rfl

/-- the formula of row 47: s15/rsh/$ -/
noncomputable def formula47 : Noun := Pill.rsh.battery

@[link_gen] theorem bell47_formula : (bellAt store table 47).fol = formula47 := by kernel_rfl

/-- the formula of row 48: s15/bex/$ -/
noncomputable def formula48 : Noun := Pill.bex.battery

@[link_gen] theorem bell48_formula : (bellAt store table 48).fol = formula48 := by kernel_rfl

/-- the formula of row 49: s16/dec/$ -/
noncomputable def formula49 : Noun := Pill.dec.battery

@[link_gen] theorem bell49_formula : (bellAt store table 49).fol = formula49 := by kernel_rfl

/-- the formula of row 50: s15/dis/$ -/
noncomputable def formula50 : Noun := Pill.dis.battery

@[link_gen] theorem bell50_formula : (bellAt store table 50).fol = formula50 := by kernel_rfl

/-- the formula of row 51: s15/con/$ -/
noncomputable def formula51 : Noun := Pill.con.battery

@[link_gen] theorem bell51_formula : (bellAt store table 51).fol = formula51 := by kernel_rfl

/-- The row of `s6/need-to-ordered/$`. -/
noncomputable abbrev «s6/need-to-ordered/$».row : Row := row4

theorem «s6/need-to-ordered/$».row_at : table.get 4 = some «s6/need-to-ordered/$».row := by kernel_rfl

/-- The nomm of `s6/need-to-ordered/$`, as the dump has it. -/
noncomputable def «s6/need-to-ordered/$».nomm : Nomm := (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (C (A 7) (C (C (A 0) (A 1)) (C (A 6) x634)))) (some (Prod.mk (bellAt store table 35) (Prod.mk (some (A 0)) Sock.dunno))))

theorem «s6/need-to-ordered/$».nomm_eq : nommOf store table «s6/need-to-ordered/$».row.c = «s6/need-to-ordered/$».nomm := by kernel_rfl

/-- **The first fact of `s6/need-to-ordered/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/need-to-ordered/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/need-to-ordered/$».row.k x) :
    minkR lib gul t x (store.env «s6/need-to-ordered/$».row.f) = nommG lib gul t x «s6/need-to-ordered/$».nomm :=
  «s6/need-to-ordered/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/need-to-ordered/$».row_at row4_checked gul t hx

/-- the formula of row 4: s6/need-to-ordered/$ -/
noncomputable def formula4 : Noun := (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) (C (A 7) (C (C (A 0) (A 1)) (C (A 6) x634)))))

@[link_gen] theorem bell4_formula : (bellAt store table 4).fol = formula4 := by kernel_rfl

/-- the formula of row 35: None -/
noncomputable def formula35 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 6) x634)))

@[link_gen] theorem bell35_formula : (bellAt store table 35).fol = formula35 := by kernel_rfl

/-- The row of `s6/comp/$/need-has-none/$`. -/
noncomputable abbrev «s6/comp/$/need-has-none/$».row : Row := row5

theorem «s6/comp/$/need-has-none/$».row_at : table.get 5 = some «s6/comp/$/need-has-none/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/need-has-none/$`, as the dump has it. -/
noncomputable def «s6/comp/$/need-has-none/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 12)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 12)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 12)) (Nomm.n1 (A 0)) (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 12)))) (Nomm.n1 (A 1)) (Nomm.n6 (Nomm.n7 (Nomm.n10 6 (Nomm.n0 12) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 5).fol) (some (Prod.mk (bellAt store table 5) (Prod.mk none Sock.dunno))))) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n7 (Nomm.n10 6 (Nomm.n0 13) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 5).fol) (some (Prod.mk (bellAt store table 5) (Prod.mk none Sock.dunno))))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))))))

theorem «s6/comp/$/need-has-none/$».nomm_eq : nommOf store table «s6/comp/$/need-has-none/$».row.c = «s6/comp/$/need-has-none/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/need-has-none/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/need-has-none/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/need-has-none/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/need-has-none/$».row.f) = nommG lib gul t x «s6/comp/$/need-has-none/$».nomm :=
  «s6/comp/$/need-has-none/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/need-has-none/$».row_at row5_checked gul t hx

/-- the formula of row 5: s6/comp/$/need-has-none/$ -/
noncomputable def formula5 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 6) x635))))

@[link_gen] theorem bell5_formula : (bellAt store table 5).fol = formula5 := by kernel_rfl

/-- The row of `s6/comp/$/flatten-need/$`. -/
noncomputable abbrev «s6/comp/$/flatten-need/$».row : Row := row6

theorem «s6/comp/$/flatten-need/$».row_at : table.get 6 = some «s6/comp/$/flatten-need/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/flatten-need/$`, as the dump has it. -/
noncomputable def «s6/comp/$/flatten-need/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) n117)

theorem «s6/comp/$/flatten-need/$».nomm_eq : nommOf store table «s6/comp/$/flatten-need/$».row.c = «s6/comp/$/flatten-need/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/flatten-need/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/flatten-need/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/flatten-need/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/flatten-need/$».row.f) = nommG lib gul t x «s6/comp/$/flatten-need/$».nomm :=
  «s6/comp/$/flatten-need/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/flatten-need/$».row_at row6_checked gul t hx

/-- the formula of row 6: s6/comp/$/flatten-need/$ -/
noncomputable def formula6 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 12)))) (C (C (C (A 0) (A 13)) (C (A 1) (A 0))) (C (A 6) (C (C (A 3) (C (A 0) (A 12))) x638))))))))))

@[link_gen] theorem bell6_formula : (bellAt store table 6).fol = formula6 := by kernel_rfl

/-- The row of `s6/comp/$/emir/$`. -/
noncomputable abbrev «s6/comp/$/emir/$».row : Row := row7

theorem «s6/comp/$/emir/$».row_at : table.get 7 = some «s6/comp/$/emir/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/emir/$`, as the dump has it. -/
noncomputable def «s6/comp/$/emir/$».nomm : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n1 (A 1)))) (Nomm.n0 30) (Nomm.n10 62 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 2014) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.put.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7632240) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 28) (Nomm.n0 29)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 42).fol) (some (Prod.mk (bellAt store table 42) (Prod.mk none Sock.dunno)))))) (Nomm.n0 30)))

theorem «s6/comp/$/emir/$».nomm_eq : nommOf store table «s6/comp/$/emir/$».row.c = «s6/comp/$/emir/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/emir/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/emir/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/emir/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/emir/$».row.f) = nommG lib gul t x «s6/comp/$/emir/$».nomm :=
  «s6/comp/$/emir/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/emir/$».row_at row7_checked gul t hx

/-- the formula of row 7: s6/comp/$/emir/$ -/
noncomputable def formula7 : Noun := Pill.comp.emir.battery

@[link_gen] theorem bell7_formula : (bellAt store table 7).fol = formula7 := by kernel_rfl

/-- The row of `s6/comp/$/emit/$`. -/
noncomputable abbrev «s6/comp/$/emit/$».row : Row := row8

theorem «s6/comp/$/emit/$».row_at : table.get 8 = some «s6/comp/$/emit/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/emit/$`, as the dump has it. -/
noncomputable def «s6/comp/$/emit/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n0 26) (Nomm.n10 6 (Nomm.n4 (Nomm.n0 26)) (Nomm.n0 6)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 62 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.cons (Nomm.n0 2) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 0) (C (A 7171938) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.comp.emir.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2110525663795166932835) (C (C (A 0) (A 524287)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 6) (Nomm.n0 30)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 7).fol) (some (Prod.mk (bellAt store table 7) (Prod.mk none Sock.dunno)))))))))))

theorem «s6/comp/$/emit/$».nomm_eq : nommOf store table «s6/comp/$/emit/$».row.c = «s6/comp/$/emit/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/emit/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/emit/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/emit/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/emit/$».row.f) = nommG lib gul t x «s6/comp/$/emit/$».nomm :=
  «s6/comp/$/emit/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/emit/$».row_at row8_checked gul t hx

/-- the formula of row 8: s6/comp/$/emit/$ -/
noncomputable def formula8 : Noun := Pill.comp.emit.battery

@[link_gen] theorem bell8_formula : (bellAt store table 8).fol = formula8 := by kernel_rfl

/-- The row of `s6/comp/$/need-ord-alloc-regs/$`. -/
noncomputable abbrev «s6/comp/$/need-ord-alloc-regs/$».row : Row := row9

theorem «s6/comp/$/need-ord-alloc-regs/$».row_at : table.get 9 = some «s6/comp/$/need-ord-alloc-regs/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/need-ord-alloc-regs/$`, as the dump has it. -/
noncomputable def «s6/comp/$/need-ord-alloc-regs/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 12)) (Nomm.cons (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n0 30)) n130)

theorem «s6/comp/$/need-ord-alloc-regs/$».nomm_eq : nommOf store table «s6/comp/$/need-ord-alloc-regs/$».row.c = «s6/comp/$/need-ord-alloc-regs/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/need-ord-alloc-regs/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/need-ord-alloc-regs/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/need-ord-alloc-regs/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/need-ord-alloc-regs/$».row.f) = nommG lib gul t x «s6/comp/$/need-ord-alloc-regs/$».nomm :=
  «s6/comp/$/need-ord-alloc-regs/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/need-ord-alloc-regs/$».row_at row9_checked gul t hx

/-- the formula of row 9: s6/comp/$/need-ord-alloc-regs/$ -/
noncomputable def formula9 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 12)))) (C (C (C (A 1) (C (A 1701736302) (A 0))) (C (A 0) (A 30))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 12)))) (C x639 x647))))))

@[link_gen] theorem bell9_formula : (bellAt store table 9).fol = formula9 := by kernel_rfl

/-- The row of `s6/comp/$/mono-try-call/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/mono-try-call/$/^0/$».row : Row := row10

theorem «s6/comp/$/mono-try-call/$/^0/$».row_at : table.get 10 = some «s6/comp/$/mono-try-call/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/mono-try-call/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/mono-try-call/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 504)) (Nomm.cons (Nomm.n0 6) (Nomm.n0 510)) n184)

theorem «s6/comp/$/mono-try-call/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/mono-try-call/$/^0/$».row.c = «s6/comp/$/mono-try-call/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/mono-try-call/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/mono-try-call/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/mono-try-call/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/mono-try-call/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/mono-try-call/$/^0/$».nomm :=
  «s6/comp/$/mono-try-call/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/mono-try-call/$/^0/$».row_at row10_checked gul t hx

/-- the formula of row 10: s6/comp/$/mono-try-call/$/^0/$ -/
noncomputable def formula10 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 504)))) (C (C (C (A 0) (A 6)) (C (A 0) (A 510))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 504)))) (C (C (A 11) (C (C (A 1851876717) (C (A 1) (A 2057427070488563480409969549402476))) (C (A 0) (A 0)))) (C (A 6) x659)))))))

@[link_gen] theorem bell10_formula : (bellAt store table 10).fol = formula10 := by kernel_rfl

/-- The row of `s6/comp/$/mono-try-call/$`. -/
noncomputable abbrev «s6/comp/$/mono-try-call/$».row : Row := row11

theorem «s6/comp/$/mono-try-call/$».row_at : table.get 11 = some «s6/comp/$/mono-try-call/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/mono-try-call/$`, as the dump has it. -/
noncomputable def «s6/comp/$/mono-try-call/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 54) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 119) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 122) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 504)))) (C (C (C (A 0) (A 6)) (C (A 0) (A 510))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 504)))) (C (C (A 11) (C (C (A 1851876717) (C (A 1) (A 2057427070488563480409969549402476))) (C (A 0) (A 0)))) (C (A 6) x659)))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 10).fol) (some (Prod.mk (bellAt store table 10) (Prod.mk none Sock.dunno)))))))))

theorem «s6/comp/$/mono-try-call/$».nomm_eq : nommOf store table «s6/comp/$/mono-try-call/$».row.c = «s6/comp/$/mono-try-call/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/mono-try-call/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/mono-try-call/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/mono-try-call/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/mono-try-call/$».row.f) = nommG lib gul t x «s6/comp/$/mono-try-call/$».nomm :=
  «s6/comp/$/mono-try-call/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/mono-try-call/$».row_at row11_checked gul t hx

/-- the formula of row 11: s6/comp/$/mono-try-call/$ -/
noncomputable def formula11 : Noun := (C (A 8) (C (C (A 0) (A 54)) (C (A 8) (C (C (A 0) (A 119)) (C (A 8) (C (C (A 0) (A 122)) (C (A 8) (C x660 (C (A 9) (C (A 2) (C (A 0) (A 1))))))))))))

@[link_gen] theorem bell11_formula : (bellAt store table 11).fol = formula11 := by kernel_rfl

/-- The row of `s6/comp/$/soft-try/$`. -/
noncomputable abbrev «s6/comp/$/soft-try/$».row : Row := row12

theorem «s6/comp/$/soft-try/$».row_at : table.get 12 = some «s6/comp/$/soft-try/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-try/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-try/$».nomm : Nomm := (Nomm.n7 n198 n235)

theorem «s6/comp/$/soft-try/$».nomm_eq : nommOf store table «s6/comp/$/soft-try/$».row.c = «s6/comp/$/soft-try/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-try/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-try/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-try/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-try/$».row.f) = nommG lib gul t x «s6/comp/$/soft-try/$».nomm :=
  «s6/comp/$/soft-try/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-try/$».row_at row12_checked gul t hx

/-- the formula of row 12: s6/comp/$/soft-try/$ -/
noncomputable def formula12 : Noun := (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 1500) (C (A 0) (A 7)))) Pill.comp.h718d5d81c994)) (C (A 7) Pill.comp.h815b6977c1a8)))

@[link_gen] theorem bell12_formula : (bellAt store table 12).fol = formula12 := by kernel_rfl

/-- the formula of row 52: s15/snoc/$ -/
noncomputable def formula52 : Noun := Pill.snoc.battery

@[link_gen] theorem bell52_formula : (bellAt store table 52).fol = formula52 := by kernel_rfl

/-- the formula of row 53: s15/turn/$ -/
noncomputable def formula53 : Noun := Pill.turn.battery

@[link_gen] theorem bell53_formula : (bellAt store table 53).fol = formula53 := by kernel_rfl

/-- the formula of row 54: s15/turn/$ -/
noncomputable def formula54 : Noun := Pill.turn.battery

@[link_gen] theorem bell54_formula : (bellAt store table 54).fol = formula54 := by kernel_rfl

/-- The row of `s6/comp/$/soft-cons/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/soft-cons/$/^0/$».row : Row := row13

theorem «s6/comp/$/soft-cons/$/^0/$».row_at : table.get 13 = some «s6/comp/$/soft-cons/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-cons/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-cons/$/^0/$».nomm : Nomm := (Nomm.n7 n236 n268)

theorem «s6/comp/$/soft-cons/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/soft-cons/$/^0/$».row.c = «s6/comp/$/soft-cons/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-cons/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-cons/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-cons/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-cons/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/soft-cons/$/^0/$».nomm :=
  «s6/comp/$/soft-cons/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-cons/$/^0/$».row_at row13_checked gul t hx

/-- the formula of row 13: s6/comp/$/soft-cons/$/^0/$ -/
noncomputable def formula13 : Noun := Pill.comp.h467185682394

@[link_gen] theorem bell13_formula : (bellAt store table 13).fol = formula13 := by kernel_rfl

/-- The row of `s6/comp/$/soft-cons/$`. -/
noncomputable abbrev «s6/comp/$/soft-cons/$».row : Row := row14

theorem «s6/comp/$/soft-cons/$».row_at : table.get 14 = some «s6/comp/$/soft-cons/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-cons/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-cons/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 1)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.comp.h467185682394) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 13).fol) (some (Prod.mk (bellAt store table 13) (Prod.mk none Sock.dunno)))))))

theorem «s6/comp/$/soft-cons/$».nomm_eq : nommOf store table «s6/comp/$/soft-cons/$».row.c = «s6/comp/$/soft-cons/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-cons/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-cons/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-cons/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-cons/$».row.f) = nommG lib gul t x «s6/comp/$/soft-cons/$».nomm :=
  «s6/comp/$/soft-cons/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-cons/$».row_at row14_checked gul t hx

/-- the formula of row 14: s6/comp/$/soft-cons/$ -/
noncomputable def formula14 : Noun := (C (A 8) (C (C (A 1) (A 1)) (C (A 8) (C (C (A 1) Pill.comp.h467185682394) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))

@[link_gen] theorem bell14_formula : (bellAt store table 14).fol = formula14 := by kernel_rfl

/-- The row of `s6/comp/$/soft-walk-emit/$`. -/
noncomputable abbrev «s6/comp/$/soft-walk-emit/$».row : Row := row15

theorem «s6/comp/$/soft-walk-emit/$».row_at : table.get 15 = some «s6/comp/$/soft-walk-emit/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-walk-emit/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-walk-emit/$».nomm : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 6) x635))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 114) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 5).fol) (some (Prod.mk (bellAt store table 5) (Prod.mk none Sock.dunno)))))) n323 (Nomm.cons (Nomm.n0 13) (Nomm.n0 30)))

theorem «s6/comp/$/soft-walk-emit/$».nomm_eq : nommOf store table «s6/comp/$/soft-walk-emit/$».row.c = «s6/comp/$/soft-walk-emit/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-walk-emit/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-walk-emit/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-walk-emit/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-walk-emit/$».row.f) = nommG lib gul t x «s6/comp/$/soft-walk-emit/$».nomm :=
  «s6/comp/$/soft-walk-emit/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-walk-emit/$».row_at row15_checked gul t hx

/-- the formula of row 15: s6/comp/$/soft-walk-emit/$ -/
noncomputable def formula15 : Noun := (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 24540) (C (A 0) (A 7)))) Pill.comp.he9351d9f7bcd)) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 100)))) (C x661 (C (A 6) x668)))) (C (C (A 0) (A 13)) (C (A 0) (A 30))))))

@[link_gen] theorem bell15_formula : (bellAt store table 15).fol = formula15 := by kernel_rfl

/-- The row of `s6/comp/$/soft-walks/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/soft-walks/$/^0/$».row : Row := row16

theorem «s6/comp/$/soft-walks/$/^0/$».row_at : table.get 16 = some «s6/comp/$/soft-walks/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-walks/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-walks/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 28)) (Nomm.cons (Nomm.n0 29) (Nomm.n0 62)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (C (C (A 1701736302) (A 0)) (C (C (A 1) (A 0)) (A 0)))) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 24540) (C (A 0) (A 7)))) Pill.comp.he9351d9f7bcd)) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 100)))) (C x661 (C (A 6) x668)))) (C (C (A 0) (A 13)) (C (A 0) (A 30))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 120) (Nomm.n0 61)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 15).fol) (some (Prod.mk (bellAt store table 15) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 126 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.n7 (Nomm.n10 14 (Nomm.cons (Nomm.n0 121) (Nomm.n0 2)) (Nomm.n0 3)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 16).fol) (some (Prod.mk (bellAt store table 16) (Prod.mk none Sock.dunno))))))))))

theorem «s6/comp/$/soft-walks/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/soft-walks/$/^0/$».row.c = «s6/comp/$/soft-walks/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-walks/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-walks/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-walks/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-walks/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/soft-walks/$/^0/$».nomm :=
  «s6/comp/$/soft-walks/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-walks/$/^0/$».row_at row16_checked gul t hx

/-- the formula of row 16: s6/comp/$/soft-walks/$/^0/$ -/
noncomputable def formula16 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 28)))) (C (C (C (A 0) (A 29)) (C (A 0) (A 62))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x669))))))

@[link_gen] theorem bell16_formula : (bellAt store table 16).fol = formula16 := by kernel_rfl

/-- The row of `s6/comp/$/soft-walks/$`. -/
noncomputable abbrev «s6/comp/$/soft-walks/$».row : Row := row17

theorem «s6/comp/$/soft-walks/$».row_at : table.get 17 = some «s6/comp/$/soft-walks/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-walks/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-walks/$».nomm : Nomm := (Nomm.n7 (Nomm.n10 12 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.flop.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1886350438) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 28) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 55).fol) (some (Prod.mk (bellAt store table 55) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 28)))) (C (C (C (A 0) (A 29)) (C (A 0) (A 62))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x669))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 16).fol) (some (Prod.mk (bellAt store table 16) (Prod.mk none Sock.dunno)))))))

theorem «s6/comp/$/soft-walks/$».nomm_eq : nommOf store table «s6/comp/$/soft-walks/$».row.c = «s6/comp/$/soft-walks/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-walks/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-walks/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-walks/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-walks/$».row.f) = nommG lib gul t x «s6/comp/$/soft-walks/$».nomm :=
  «s6/comp/$/soft-walks/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-walks/$».row_at row17_checked gul t hx

/-- the formula of row 17: s6/comp/$/soft-walks/$ -/
noncomputable def formula17 : Noun := (C (A 7) x670)

@[link_gen] theorem bell17_formula : (bellAt store table 17).fol = formula17 := by kernel_rfl

/-- the formula of row 55: s15/flop/$ -/
noncomputable def formula55 : Noun := Pill.flop.battery

@[link_gen] theorem bell55_formula : (bellAt store table 55).fol = formula55 := by kernel_rfl

/-- The row of `s6/comp/$/soft-axes/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/soft-axes/$/^0/$».row : Row := row18

theorem «s6/comp/$/soft-axes/$/^0/$».row_at : table.get 18 = some «s6/comp/$/soft-axes/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-axes/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-axes/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 124)) (Nomm.n11d 1851876717 (Nomm.n1 (A 2057427070488563480409969549402476)) (Nomm.n0 0) (store.env 2)) n342)

theorem «s6/comp/$/soft-axes/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/soft-axes/$/^0/$».row.c = «s6/comp/$/soft-axes/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-axes/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-axes/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-axes/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-axes/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/soft-axes/$/^0/$».nomm :=
  «s6/comp/$/soft-axes/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-axes/$/^0/$».row_at row18_checked gul t hx

/-- the formula of row 18: s6/comp/$/soft-axes/$/^0/$ -/
noncomputable def formula18 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 124)))) (C (C (A 11) (C (C (A 1851876717) (C (A 1) (A 2057427070488563480409969549402476))) (C (A 0) (A 0)))) (C (A 6) x673))))

@[link_gen] theorem bell18_formula : (bellAt store table 18).fol = formula18 := by kernel_rfl

/-- The row of `s6/comp/$/soft-axes/$`. -/
noncomputable abbrev «s6/comp/$/soft-axes/$».row : Row := row19

theorem «s6/comp/$/soft-axes/$».row_at : table.get 19 = some «s6/comp/$/soft-axes/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-axes/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-axes/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 1)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 124)))) (C (C (A 11) (C (C (A 1851876717) (C (A 1) (A 2057427070488563480409969549402476))) (C (A 0) (A 0)))) (C (A 6) x673))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 18).fol) (some (Prod.mk (bellAt store table 18) (Prod.mk none Sock.dunno))))))))

theorem «s6/comp/$/soft-axes/$».nomm_eq : nommOf store table «s6/comp/$/soft-axes/$».row.c = «s6/comp/$/soft-axes/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-axes/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-axes/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-axes/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-axes/$».row.f) = nommG lib gul t x «s6/comp/$/soft-axes/$».nomm :=
  «s6/comp/$/soft-axes/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-axes/$».row_at row19_checked gul t hx

/-- the formula of row 19: s6/comp/$/soft-axes/$ -/
noncomputable def formula19 : Noun := x674

@[link_gen] theorem bell19_formula : (bellAt store table 19).fol = formula19 := by kernel_rfl

/-- The row of `s6/comp/$/soft-fits/$/^0/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/soft-fits/$/^0/$/^0/$».row : Row := row20

theorem «s6/comp/$/soft-fits/$/^0/$/^0/$».row_at : table.get 20 = some «s6/comp/$/soft-fits/$/^0/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-fits/$/^0/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-fits/$/^0/$/^0/$».nomm : Nomm := (Nomm.n7 n347 n348)

theorem «s6/comp/$/soft-fits/$/^0/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/soft-fits/$/^0/$/^0/$».row.c = «s6/comp/$/soft-fits/$/^0/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-fits/$/^0/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-fits/$/^0/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-fits/$/^0/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-fits/$/^0/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/soft-fits/$/^0/$/^0/$».nomm :=
  «s6/comp/$/soft-fits/$/^0/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-fits/$/^0/$/^0/$».row_at row20_checked gul t hx

/-- the formula of row 20: s6/comp/$/soft-fits/$/^0/$/^0/$ -/
noncomputable def formula20 : Noun := (C (A 8) x676)

@[link_gen] theorem bell20_formula : (bellAt store table 20).fol = formula20 := by kernel_rfl

/-- The row of `s6/comp/$/soft-fits/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/soft-fits/$/^0/$».row : Row := row21

theorem «s6/comp/$/soft-fits/$/^0/$».row_at : table.get 21 = some «s6/comp/$/soft-fits/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-fits/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-fits/$/^0/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) x676)) (Nomm.n0 1))) (Nomm.n0 1)) n358)

theorem «s6/comp/$/soft-fits/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/soft-fits/$/^0/$».row.c = «s6/comp/$/soft-fits/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-fits/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-fits/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-fits/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-fits/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/soft-fits/$/^0/$».nomm :=
  «s6/comp/$/soft-fits/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-fits/$/^0/$».row_at row21_checked gul t hx

/-- the formula of row 21: s6/comp/$/soft-fits/$/^0/$ -/
noncomputable def formula21 : Noun := (C (A 8) (C (C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) (C (A 8) x676)) (C (A 0) (A 1))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 248)))) x679))))

@[link_gen] theorem bell21_formula : (bellAt store table 21).fol = formula21 := by kernel_rfl

/-- The row of `s6/comp/$/soft-fits/$`. -/
noncomputable abbrev «s6/comp/$/soft-fits/$».row : Row := row22

theorem «s6/comp/$/soft-fits/$».row_at : table.get 22 = some «s6/comp/$/soft-fits/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-fits/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-fits/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 1)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) (C (A 8) x676)) (C (A 0) (A 1))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 248)))) x679))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 21).fol) (some (Prod.mk (bellAt store table 21) (Prod.mk none Sock.dunno)))))))

theorem «s6/comp/$/soft-fits/$».nomm_eq : nommOf store table «s6/comp/$/soft-fits/$».row.c = «s6/comp/$/soft-fits/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-fits/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-fits/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-fits/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-fits/$».row.f) = nommG lib gul t x «s6/comp/$/soft-fits/$».nomm :=
  «s6/comp/$/soft-fits/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-fits/$».row_at row22_checked gul t hx

/-- the formula of row 22: s6/comp/$/soft-fits/$ -/
noncomputable def formula22 : Noun := (C (A 8) (C (C (A 1) (A 1)) (C (A 8) (C (C (A 1) (C (A 8) (C (C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) (C (A 8) x676)) (C (A 0) (A 1))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 248)))) x679))))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))

@[link_gen] theorem bell22_formula : (bellAt store table 22).fol = formula22 := by kernel_rfl

/-- The row of `s7/jmp-regs/$`. -/
noncomputable abbrev «s7/jmp-regs/$».row : Row := row23

theorem «s7/jmp-regs/$».row_at : table.get 23 = some «s7/jmp-regs/$».row := by kernel_rfl

/-- The nomm of `s7/jmp-regs/$`, as the dump has it. -/
noncomputable def «s7/jmp-regs/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 131071) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 15)) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.murn.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1852994925) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 28) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n0 131071) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 0) (A 6))) (Nomm.n0 1))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 56).fol) (some (Prod.mk (bellAt store table 56) (Prod.mk none Sock.dunno))))))

theorem «s7/jmp-regs/$».nomm_eq : nommOf store table «s7/jmp-regs/$».row.c = «s7/jmp-regs/$».nomm := by kernel_rfl

/-- **The first fact of `s7/jmp-regs/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s7/jmp-regs/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s7/jmp-regs/$».row.k x) :
    minkR lib gul t x (store.env «s7/jmp-regs/$».row.f) = nommG lib gul t x «s7/jmp-regs/$».nomm :=
  «s7/jmp-regs/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s7/jmp-regs/$».row_at row23_checked gul t hx

/-- the formula of row 23: s7/jmp-regs/$ -/
noncomputable def formula23 : Noun := (C (A 8) (C (C (A 9) (C (A 25030634) (C (A 0) (A 131071)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 97710) (C (A 0) (A 131071)))))))) (C (A 0) (A 2))))))))

@[link_gen] theorem bell23_formula : (bellAt store table 23).fol = formula23 := by kernel_rfl

/-- the formula of row 56: s15/murn/$ -/
noncomputable def formula56 : Noun := Pill.murn.battery

@[link_gen] theorem bell56_formula : (bellAt store table 56).fol = formula56 := by kernel_rfl

/-- The row of `s7/get-regs/$`. -/
noncomputable abbrev «s7/get-regs/$».row : Row := row24

theorem «s7/get-regs/$».row_at : table.get 24 = some «s7/get-regs/$».row := by kernel_rfl

/-- The nomm of `s7/get-regs/$`, as the dump has it. -/
noncomputable def «s7/get-regs/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7171433)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 7) (Nomm.n1 (A 0)))) n394)

theorem «s7/get-regs/$».nomm_eq : nommOf store table «s7/get-regs/$».row.c = «s7/get-regs/$».nomm := by kernel_rfl

/-- **The first fact of `s7/get-regs/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s7/get-regs/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s7/get-regs/$».row.k x) :
    minkR lib gul t x (store.env «s7/get-regs/$».row.f) = nommG lib gul t x «s7/get-regs/$».nomm :=
  «s7/get-regs/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s7/get-regs/$».row_at row24_checked gul t hx

/-- the formula of row 24: s7/get-regs/$ -/
noncomputable def formula24 : Noun := (C (A 6) x692)

@[link_gen] theorem bell24_formula : (bellAt store table 24).fol = formula24 := by kernel_rfl

/-- The row of `s6/comp/$/soft-free/$/^0/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/soft-free/$/^0/$/^0/$».row : Row := row25

theorem «s6/comp/$/soft-free/$/^0/$/^0/$».row_at : table.get 25 = some «s6/comp/$/soft-free/$/^0/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-free/$/^0/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-free/$/^0/$/^0/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 268435455) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 15)) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.lien.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1852139884) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 16383) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 7171938) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) x692)) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 24).fol) (some (Prod.mk (bellAt store table 24) (Prod.mk none Sock.dunno))))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 268435455) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 4091) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.has.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7561576) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 57).fol) (some (Prod.mk (bellAt store table 57) (Prod.mk none Sock.dunno))))))

theorem «s6/comp/$/soft-free/$/^0/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/soft-free/$/^0/$/^0/$».row.c = «s6/comp/$/soft-free/$/^0/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-free/$/^0/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-free/$/^0/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-free/$/^0/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-free/$/^0/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/soft-free/$/^0/$/^0/$».nomm :=
  «s6/comp/$/soft-free/$/^0/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-free/$/^0/$/^0/$».row_at row25_checked gul t hx

/-- the formula of row 25: s6/comp/$/soft-free/$/^0/$/^0/$ -/
noncomputable def formula25 : Noun := (C (A 8) (C (C (A 9) (C (A 195550) (C (A 0) (A 268435455)))) (C (A 9) (C (A 2) (C (A 10) x693)))))

@[link_gen] theorem bell25_formula : (bellAt store table 25).fol = formula25 := by kernel_rfl

/-- the formula of row 57: s15/lien/$ -/
noncomputable def formula57 : Noun := Pill.lien.battery

@[link_gen] theorem bell57_formula : (bellAt store table 57).fol = formula57 := by kernel_rfl

/-- The row of `s6/comp/$/soft-free/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/soft-free/$/^0/$».row : Row := row26

theorem «s6/comp/$/soft-free/$/^0/$».row_at : table.get 26 = some «s6/comp/$/soft-free/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-free/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-free/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 6)) (Nomm.n1 (A 0)) n417)

theorem «s6/comp/$/soft-free/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/soft-free/$/^0/$».row.c = «s6/comp/$/soft-free/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-free/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-free/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-free/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-free/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/soft-free/$/^0/$».nomm :=
  «s6/comp/$/soft-free/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-free/$/^0/$».row_at row26_checked gul t hx

/-- the formula of row 26: s6/comp/$/soft-free/$/^0/$ -/
noncomputable def formula26 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 1) (A 0)) (C (A 6) x699))))

@[link_gen] theorem bell26_formula : (bellAt store table 26).fol = formula26 := by kernel_rfl

/-- the formula of row 58: None -/
noncomputable def formula58 : Noun := Pill.by.got.battery

@[link_gen] theorem bell58_formula : (bellAt store table 58).fol = formula58 := by kernel_rfl

/-- the formula of row 59: s15/lien/$ -/
noncomputable def formula59 : Noun := Pill.lien.battery

@[link_gen] theorem bell59_formula : (bellAt store table 59).fol = formula59 := by kernel_rfl

/-- The row of `s6/comp/$/soft-free/$`. -/
noncomputable abbrev «s6/comp/$/soft-free/$».row : Row := row27

theorem «s6/comp/$/soft-free/$».row_at : table.get 27 = some «s6/comp/$/soft-free/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-free/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-free/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.cons (Nomm.n0 28) (Nomm.n1 (A 0))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 1) (A 0)) (C (A 6) x699))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 26).fol) (some (Prod.mk (bellAt store table 26) (Prod.mk none Sock.dunno))))))))

theorem «s6/comp/$/soft-free/$».nomm_eq : nommOf store table «s6/comp/$/soft-free/$».row.c = «s6/comp/$/soft-free/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-free/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-free/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-free/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-free/$».row.f) = nommG lib gul t x «s6/comp/$/soft-free/$».nomm :=
  «s6/comp/$/soft-free/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-free/$».row_at row27_checked gul t hx

/-- the formula of row 27: s6/comp/$/soft-free/$ -/
noncomputable def formula27 : Noun := (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (C (A 0) (A 28)) (C (A 1) (A 0))) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 1) (A 0)) (C (A 6) x699))))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))))

@[link_gen] theorem bell27_formula : (bellAt store table 27).fol = formula27 := by kernel_rfl

/-- The row of `s6/comp/$/soft-emit/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/soft-emit/$/^0/$».row : Row := row28

theorem «s6/comp/$/soft-emit/$/^0/$».row_at : table.get 28 = some «s6/comp/$/soft-emit/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-emit/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-emit/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 6)) (Nomm.cons (Nomm.n0 62) (Nomm.n0 2046)) n429)

theorem «s6/comp/$/soft-emit/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/soft-emit/$/^0/$».row.c = «s6/comp/$/soft-emit/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-emit/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-emit/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-emit/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-emit/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/soft-emit/$/^0/$».nomm :=
  «s6/comp/$/soft-emit/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-emit/$/^0/$».row_at row28_checked gul t hx

/-- the formula of row 28: s6/comp/$/soft-emit/$/^0/$ -/
noncomputable def formula28 : Noun := (C (A 6) x703)

@[link_gen] theorem bell28_formula : (bellAt store table 28).fol = formula28 := by kernel_rfl

/-- The row of `s6/comp/$/soft-emit/$/^4/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/soft-emit/$/^4/$/^0/$».row : Row := row29

theorem «s6/comp/$/soft-emit/$/^4/$/^0/$».row_at : table.get 29 = some «s6/comp/$/soft-emit/$/^4/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-emit/$/^4/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-emit/$/^4/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 6)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 262142)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 65535) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n0 12) (Nomm.n10 2 (Nomm.n4 (Nomm.n0 12)) (Nomm.n0 6)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 524286 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 137438953471) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.dec.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6514020) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 30) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 49).fol) (some (Prod.mk (bellAt store table 49) (Prod.mk none Sock.dunno)))))) (Nomm.n0 3)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 29).fol) (some (Prod.mk (bellAt store table 29) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 1048574 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.cons (Nomm.cons (Nomm.n0 6) (Nomm.n0 2)) (Nomm.n0 1048574)))))))))))

theorem «s6/comp/$/soft-emit/$/^4/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/soft-emit/$/^4/$/^0/$».row.c = «s6/comp/$/soft-emit/$/^4/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-emit/$/^4/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-emit/$/^4/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-emit/$/^4/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-emit/$/^4/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/soft-emit/$/^4/$/^0/$».nomm :=
  «s6/comp/$/soft-emit/$/^4/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-emit/$/^4/$/^0/$».row_at row29_checked gul t hx

/-- the formula of row 29: s6/comp/$/soft-emit/$/^4/$/^0/$ -/
noncomputable def formula29 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) x705))

@[link_gen] theorem bell29_formula : (bellAt store table 29).fol = formula29 := by kernel_rfl

/-- The row of `s6/comp/$/soft-emit/$/^4/$/^1/$`. -/
noncomputable abbrev «s6/comp/$/soft-emit/$/^4/$/^1/$».row : Row := row30

theorem «s6/comp/$/soft-emit/$/^4/$/^1/$».row_at : table.get 30 = some «s6/comp/$/soft-emit/$/^4/$/^1/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-emit/$/^4/$/^1/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-emit/$/^4/$/^1/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 14)) (Nomm.cons (Nomm.cons (Nomm.n0 62) (Nomm.n0 254)) (Nomm.n0 1048574)) (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n7 (Nomm.cons (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 13)) (Nomm.n0 254) (Nomm.n0 26)) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 524287) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 1701736302) (A 0)) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 1500) (C (A 0) (A 7)))) Pill.comp.h718d5d81c994)) (C (A 7) Pill.comp.h815b6977c1a8)))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 498) (Nomm.cons (Nomm.n0 499) (Nomm.cons (Nomm.n0 6) (Nomm.cons (Nomm.n0 60) (Nomm.n0 254))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 12).fol) (some (Prod.mk (bellAt store table 12) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 4194302 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 62 (Nomm.n0 2) (Nomm.n10 14 (Nomm.n0 125) (Nomm.n10 6 (Nomm.n0 61) (Nomm.n0 7)))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 30).fol) (some (Prod.mk (bellAt store table 30) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 8388606 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.cons (Nomm.cons (Nomm.n0 4) (Nomm.n0 124)) (Nomm.n0 8388606))))))))))) (Nomm.n0 0)))

theorem «s6/comp/$/soft-emit/$/^4/$/^1/$».nomm_eq : nommOf store table «s6/comp/$/soft-emit/$/^4/$/^1/$».row.c = «s6/comp/$/soft-emit/$/^4/$/^1/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-emit/$/^4/$/^1/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-emit/$/^4/$/^1/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-emit/$/^4/$/^1/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-emit/$/^4/$/^1/$».row.f) = nommG lib gul t x «s6/comp/$/soft-emit/$/^4/$/^1/$».nomm :=
  «s6/comp/$/soft-emit/$/^4/$/^1/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-emit/$/^4/$/^1/$».row_at row30_checked gul t hx

/-- the formula of row 30: s6/comp/$/soft-emit/$/^4/$/^1/$ -/
noncomputable def formula30 : Noun := (C (A 6) x708)

@[link_gen] theorem bell30_formula : (bellAt store table 30).fol = formula30 := by kernel_rfl

/-- The row of `s6/comp/$/soft-emit/$/^4/$`. -/
noncomputable abbrev «s6/comp/$/soft-emit/$/^4/$».row : Row := row31

theorem «s6/comp/$/soft-emit/$/^4/$».row_at : table.get 31 = some «s6/comp/$/soft-emit/$/^4/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-emit/$/^4/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-emit/$/^4/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) n456)

theorem «s6/comp/$/soft-emit/$/^4/$».nomm_eq : nommOf store table «s6/comp/$/soft-emit/$/^4/$».row.c = «s6/comp/$/soft-emit/$/^4/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-emit/$/^4/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-emit/$/^4/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-emit/$/^4/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-emit/$/^4/$».row.f) = nommG lib gul t x «s6/comp/$/soft-emit/$/^4/$».nomm :=
  «s6/comp/$/soft-emit/$/^4/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-emit/$/^4/$».row_at row31_checked gul t hx

/-- the formula of row 31: s6/comp/$/soft-emit/$/^4/$ -/
noncomputable def formula31 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 8) Pill.comp.ha8231ca04e2b)))

@[link_gen] theorem bell31_formula : (bellAt store table 31).fol = formula31 := by kernel_rfl

/-- the formula of row 60: s15/lent/$ -/
noncomputable def formula60 : Noun := Pill.lent.battery

@[link_gen] theorem bell60_formula : (bellAt store table 60).fol = formula60 := by kernel_rfl

/-- The row of `s6/comp/$/soft-emit/$/^6/$`. -/
noncomputable abbrev «s6/comp/$/soft-emit/$/^6/$».row : Row := row32

theorem «s6/comp/$/soft-emit/$/^6/$».row_at : table.get 32 = some «s6/comp/$/soft-emit/$/^6/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-emit/$/^6/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-emit/$/^6/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 262143) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 12)))) (C (C (C (A 0) (A 13)) (C (A 1) (A 0))) (C (A 6) (C (C (A 3) (C (A 0) (A 12))) x638))))))))))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 34163015376315324584446352121101539962723) (C (C (A 0) (A 524287)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 59) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 6).fol) (some (Prod.mk (bellAt store table 6) (Prod.mk none Sock.dunno))))))

theorem «s6/comp/$/soft-emit/$/^6/$».nomm_eq : nommOf store table «s6/comp/$/soft-emit/$/^6/$».row.c = «s6/comp/$/soft-emit/$/^6/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-emit/$/^6/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-emit/$/^6/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-emit/$/^6/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-emit/$/^6/$».row.f) = nommG lib gul t x «s6/comp/$/soft-emit/$/^6/$».nomm :=
  «s6/comp/$/soft-emit/$/^6/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-emit/$/^6/$».row_at row32_checked gul t hx

/-- the formula of row 32: s6/comp/$/soft-emit/$/^6/$ -/
noncomputable def formula32 : Noun := (C (A 8) (C (C (A 9) (C (A 1500) (C (A 0) (A 262143)))) Pill.comp.h33e37faac32a))

@[link_gen] theorem bell32_formula : (bellAt store table 32).fol = formula32 := by kernel_rfl

/-- The row of `s6/comp/$/soft-emit/$/^7/$`. -/
noncomputable abbrev «s6/comp/$/soft-emit/$/^7/$».row : Row := row33

theorem «s6/comp/$/soft-emit/$/^7/$».row_at : table.get 33 = some «s6/comp/$/soft-emit/$/^7/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-emit/$/^7/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-emit/$/^7/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 14)) (Nomm.cons (Nomm.n0 6) (Nomm.n0 4194302)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1048575) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1701736302) (A 0)) (C (A 0) (C (A 0) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 0) (A 54)) (C (A 8) (C (C (A 0) (A 119)) (C (A 8) (C (C (A 0) (A 122)) (C (A 8) (C x660 (C (A 9) (C (A 2) (C (A 0) (A 1))))))))))))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 9445006826332878585246660398261830589181795) (C (C (A 0) (A 524287)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 243) (Nomm.cons (Nomm.n0 14) (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n0 114) (Nomm.n0 62))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 11).fol) (some (Prod.mk (bellAt store table 11) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 8388606 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.n7 (Nomm.n10 14 (Nomm.n0 61) (Nomm.n10 6 (Nomm.n0 2) (Nomm.n0 3))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 33).fol) (some (Prod.mk (bellAt store table 33) (Prod.mk none Sock.dunno))))))))))

theorem «s6/comp/$/soft-emit/$/^7/$».nomm_eq : nommOf store table «s6/comp/$/soft-emit/$/^7/$».row.c = «s6/comp/$/soft-emit/$/^7/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-emit/$/^7/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-emit/$/^7/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-emit/$/^7/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-emit/$/^7/$».row.f) = nommG lib gul t x «s6/comp/$/soft-emit/$/^7/$».nomm :=
  «s6/comp/$/soft-emit/$/^7/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-emit/$/^7/$».row_at row33_checked gul t hx

/-- the formula of row 33: s6/comp/$/soft-emit/$/^7/$ -/
noncomputable def formula33 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 14)))) (C (C (C (A 0) (A 6)) (C (A 0) (A 4194302))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x709))))))

@[link_gen] theorem bell33_formula : (bellAt store table 33).fol = formula33 := by kernel_rfl

/-- The row of `s6/comp/$/soft-emit/$`. -/
noncomputable abbrev «s6/comp/$/soft-emit/$».row : Row := row34

theorem «s6/comp/$/soft-emit/$».row_at : table.get 34 = some «s6/comp/$/soft-emit/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-emit/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-emit/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 57343)) (Nomm.n0 30) n590)

theorem «s6/comp/$/soft-emit/$».nomm_eq : nommOf store table «s6/comp/$/soft-emit/$».row.c = «s6/comp/$/soft-emit/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-emit/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-emit/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-emit/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-emit/$».row.f) = nommG lib gul t x «s6/comp/$/soft-emit/$».nomm :=
  «s6/comp/$/soft-emit/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-emit/$».row_at row34_checked gul t hx

/-- the formula of row 34: s6/comp/$/soft-emit/$ -/
noncomputable def formula34 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 57343)))) (C (C (A 0) (A 30)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 382844) (C (A 0) (A 7)))) Pill.comp.h739c3c2c8e79)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) Pill.comp.ha22606e059ed))))))))

@[link_gen] theorem bell34_formula : (bellAt store table 34).fol = formula34 := by kernel_rfl

/-- the formula of row 61: s15/turn/$ -/
noncomputable def formula61 : Noun := Pill.turn.battery

@[link_gen] theorem bell61_formula : (bellAt store table 61).fol = formula61 := by kernel_rfl

/-- the formula of row 62: s15/silt/$ -/
noncomputable def formula62 : Noun := Pill.silt.battery

@[link_gen] theorem bell62_formula : (bellAt store table 62).fol = formula62 := by kernel_rfl

/-- the formula of row 63: s15/by/wyt -/
noncomputable def formula63 : Noun := Pill.by.wyt.arm

@[link_gen] theorem bell63_formula : (bellAt store table 63).fol = formula63 := by kernel_rfl

/-- the formula of row 64: s15/murn/$ -/
noncomputable def formula64 : Noun := Pill.murn.battery

@[link_gen] theorem bell64_formula : (bellAt store table 64).fol = formula64 := by kernel_rfl

/-- the formula of row 65: s15/murn/$ -/
noncomputable def formula65 : Noun := Pill.murn.battery

@[link_gen] theorem bell65_formula : (bellAt store table 65).fol = formula65 := by kernel_rfl

/-- the formula of row 66: s15/turn/$ -/
noncomputable def formula66 : Noun := Pill.turn.battery

@[link_gen] theorem bell66_formula : (bellAt store table 66).fol = formula66 := by kernel_rfl

/-- the formula of row 67: s15/malt/$ -/
noncomputable def formula67 : Noun := Pill.malt.battery

@[link_gen] theorem bell67_formula : (bellAt store table 67).fol = formula67 := by kernel_rfl

/-- the formula of row 68: s15/rear/$ -/
noncomputable def formula68 : Noun := Pill.rear.battery

@[link_gen] theorem bell68_formula : (bellAt store table 68).fol = formula68 := by kernel_rfl

/-- the formula of row 69: s15/snip/$ -/
noncomputable def formula69 : Noun := Pill.snip.battery

@[link_gen] theorem bell69_formula : (bellAt store table 69).fol = formula69 := by kernel_rfl

/-- the formula of row 70: s15/turn/$ -/
noncomputable def formula70 : Noun := Pill.turn.battery

@[link_gen] theorem bell70_formula : (bellAt store table 70).fol = formula70 := by kernel_rfl

/-- the formula of row 71: s15/zing/$ -/
noncomputable def formula71 : Noun := Pill.zing.battery

@[link_gen] theorem bell71_formula : (bellAt store table 71).fol = formula71 := by kernel_rfl

/-- The row of `row35/`. -/
noncomputable abbrev «row35/».row : Row := row35

theorem «row35/».row_at : table.get 35 = some «row35/».row := by kernel_rfl

/-- The nomm of `row35/`, as the dump has it. -/
noncomputable def «row35/».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) n593)

theorem «row35/».nomm_eq : nommOf store table «row35/».row.c = «row35/».nomm := by kernel_rfl

/-- **The first fact of `row35/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row35/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row35/».row.k x) :
    minkR lib gul t x (store.env «row35/».row.f) = nommG lib gul t x «row35/».nomm :=
  «row35/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row35/».row_at row35_checked gul t hx

end Gen.SoftEmit
end Link
end Formalization
