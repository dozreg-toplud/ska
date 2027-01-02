import proofs.generated.Link.RemoveEmptyMiddle.Checked
import proofs.Link.Checker.Attr

/-
The first fact of each arm of this table (`ARM.runs_nomm`): `+mink` on the arm's formula in the pill returns what the
Lean evaluator of nomm returns on the arm's nomm.  It follows from the row's check by the theorem of the checker.
Arms: s7/jmp/$+ s7/pole/$+ s5/remove-empty-middle/$/^2/rewrite-hop/$/^0/$ s5/remove-empty-middle/$/^2/rewrite-hop/$/^1/$ s5/remove-empty-middle/$/^2/rewrite-hop/$/^2/$ s5/remove-empty-middle/$/^2/rewrite-hop/$ s5/remove-empty-middle/$/^2/rewrite-jump/$ s5/remove-empty-middle/$/^2/$/^0/$ s5/remove-empty-middle/$/^2/$ s7/jmp-regs/$ s7/get-regs/$ s5/remove-empty-middle/$/^1/$/^0/$ s5/remove-empty-middle/$/^1/$/^1/$ s5/remove-empty-middle/$/^1/$ s5/remove-empty-middle/$ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.RemoveEmptyMiddle

open Nock

open SkaModel

noncomputable def n0 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 65535) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.nh0475cec5e96d) (Nomm.n0 1))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))) (C (A 0) (A 1)))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 65535) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.nh0475cec5e96d) (Nomm.n0 1))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nhf29e82310efc (C (A 8) (C (C (A 0) (A 30)) Pill.comp.h71fd9e0501bb))) Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))) (C (A 0) (A 1)))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 40415) (C (A 0) (A 32767)))) Pill.nhca755767c4e0)) Pill.comp.hbc3df32630ef))) (Nomm.n0 1)))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nhf29e82310efc (C (A 8) (C (C (A 0) (A 30)) Pill.comp.h71fd9e0501bb))) Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))) (Nomm.n0 1))))))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))) (Nomm.n0 1))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n1 (A 0)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 15).fol) (some (Prod.mk (bellAt store table 15) (Prod.mk none Sock.dunno))))))
noncomputable def n1 : Nomm := (Nomm.cons n0 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 32767) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.nhb302757eb34e) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 1869576053))) (Nomm.n1 (A 0))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n1 (A 0))))))
noncomputable def n2 : Nomm := (Nomm.cons n1 (Nomm.n0 1))
noncomputable def x551 : Noun := link_no_info% C (C (C (A 6) (C (C (A 5) (C (C (A 0) (A 12)) (C (A 1) (A 7237475)))) (C (C (A 1) (A 7237475)) (C (A 0) (A 0))))) Pill.nh83896fc1c63d) (C (A 6) (C (C (A 5) (C (C (A 1) (A 6579560)) (C (A 0) (A 12)))) (C (C (C (A 6) (C (C (A 5) (C (C (A 0) (A 12)) (C (A 1) (A 6579560)))) (C (C (A 1) (A 6579560)) (C (A 0) (A 0))))) Pill.nhb2971c449483) Pill.nhcf2734b3ca15)))
noncomputable def x552 : Noun := link_no_info% C (C (C (A 6) (C (C (A 5) (C (C (A 0) (A 12)) (C (A 1) (A 7761773)))) (C (C (A 1) (A 7761773)) (C (A 0) (A 0))))) Pill.nhb2971c449483) (C (A 6) (C (C (A 5) (C (C (A 1) (A 6516329)) (C (A 0) (A 12)))) (C (C (C (A 6) (C (C (A 5) (C (C (A 0) (A 12)) (C (A 1) (A 6516329)))) (C (C (A 1) (A 6516329)) (C (A 0) (A 0))))) Pill.nhb2971c449483) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7237475)) (C (A 0) (A 12)))) x551)))))
noncomputable def x553 : Noun := link_no_info% C (C (A 6) (C (C (A 5) (C (C (A 1) (A 7171433)) (C (A 0) (A 12)))) (C (C (C (A 6) (C (C (A 5) (C (C (A 0) (A 12)) (C (A 1) (A 7171433)))) (C (C (A 1) (A 7171433)) (C (A 0) (A 0))))) (C (C (A 0) (A 26)) Pill.nh0d0d3c160c95)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7761773)) (C (A 0) (A 12)))) x552))))) Pill.comp.hbc3df32630ef
noncomputable def x554 : Noun := link_no_info% C (C (A 9) (C (A 6102) (C (A 0) (A 67108863)))) (C (A 9) (C (A 94) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 760) (C (A 0) (A 67108863)))) (C (A 9) (C (A 46) (C (A 10) (C (C (A 6) (C (A 0) (A 510))) (C (A 0) (A 2)))))))) Pill.comp.hc5808a113229))))) (C (A 0) (A 2))))))
noncomputable def x555 : Noun := link_no_info% C (C (A 3) (C (A 0) (A 6))) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 30) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 268435455)))) Pill.nh76fda188b286)) Pill.nh8330baa71f00))) (C (A 10) (C (C (A 14) (C (A 0) (A 29))) (C (A 10) (C (C (A 6) (C (A 0) (A 13))) (C (A 0) (A 1)))))))))) (C (A 0) (A 0)))
noncomputable def n8 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 8388607) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 254) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.got.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 29) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 20).fol) (some (Prod.mk (bellAt store table 20) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n9 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 16777215) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 15)) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.levy.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2037802348) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 12) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 5) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 8) x554) Pill.nh5d8e6b44002c))))) (Nomm.n0 1))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 21).fol) (some (Prod.mk (bellAt store table 21) (Prod.mk none Sock.dunno))))))
noncomputable def n10 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 12) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 124) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 14)))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 0) (A 30)) (C (A 0) (A 0))))) (C (A 6) x555))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 3).fol) (some (Prod.mk (bellAt store table 3) (Prod.mk none Sock.dunno))))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 134217727)))) Pill.nh88c2a465c4d3)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 29)) (C (A 0) (A 14)))) (C (A 0) (A 2)))))))))))) (Nomm.n0 1))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 67108863) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 15)) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.turn.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1852994932) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 494) (Nomm.n0 6)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 22).fol) (some (Prod.mk (bellAt store table 22) (Prod.mk none Sock.dunno)))))) (Nomm.n0 239)) (Nomm.n0 15)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 5).fol) (some (Prod.mk (bellAt store table 5) (Prod.mk none Sock.dunno)))))))
noncomputable def n11 : Nomm := (Nomm.n6 n9 n10 (Nomm.n0 14))
noncomputable def n12 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7368552)) (Nomm.n0 22)) n11 (Nomm.n0 14))
noncomputable def n13 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 10)) n12 (Nomm.n0 14))
noncomputable def x556 : Noun := link_no_info% C (C (A 9) (C (A 12220) (C (A 0) (A 16777215)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 12)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) (C (A 5) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 8) x554) Pill.nh5d8e6b44002c))))) (C (A 0) (A 1))))))))) (C (A 0) (A 2))))))
noncomputable def x557 : Noun := link_no_info% C (C (A 1) (A 0)) (C (A 8) (C (C (A 0) (A 12)) (C (A 8) (C (C (A 0) (A 124)) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 14)))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 0) (A 30)) (C (A 0) (A 0))))) (C (A 6) x555))))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))))
noncomputable def x558 : Noun := link_no_info% C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 134217727)))) Pill.nh88c2a465c4d3)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 29)) (C (A 0) (A 14)))) (C (A 0) (A 2)))))))))))) (C (A 0) (A 1))
noncomputable def x559 : Noun := link_no_info% C (C (A 8) x557) (C (A 8) (C (C (A 8) (C (C (A 1) (A 0)) x558)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 782206) (C (A 0) (A 67108863)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 494)) (C (A 0) (A 6)))) (C (A 0) (A 2)))))))) (C (A 0) (A 239)))) (C (A 0) (A 15))))))))
noncomputable def x560 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 10)))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 7368552)) (C (A 0) (A 22)))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 46)))) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 23))) (C (A 0) (A 3)))))) (C (A 0) (A 14))))) (C (A 0) (A 14))))) (C (A 0) (A 14)))
noncomputable def n19 : Nomm := (Nomm.n10 7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) (C (C (A 8) (C Pill.nh49d41770ece1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 4)))) (C (C (A 6) x560) (C (A 0) (A 0))))))) (C (A 0) (A 6)))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 1854) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 6).fol) (some (Prod.mk (bellAt store table 6) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) (C (C (A 8) (C Pill.nh49d41770ece1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 4)))) (C (C (A 6) x560) (C (A 0) (A 0))))))) (C (A 0) (A 6)))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 1855) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 6).fol) (some (Prod.mk (bellAt store table 6) (Prod.mk none Sock.dunno))))))) (Nomm.n0 103))
noncomputable def n20 : Nomm := (Nomm.n10 15 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) (C (C (A 8) (C Pill.nh49d41770ece1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 4)))) (C (C (A 6) x560) (C (A 0) (A 0))))))) (C (A 0) (A 6)))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 3710) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 6).fol) (some (Prod.mk (bellAt store table 6) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) (C (C (A 8) (C Pill.nh49d41770ece1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 4)))) (C (C (A 6) x560) (C (A 0) (A 0))))))) (C (A 0) (A 6)))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 3711) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 6).fol) (some (Prod.mk (bellAt store table 6) (Prod.mk none Sock.dunno))))))) (Nomm.n0 103))
noncomputable def n21 : Nomm := (Nomm.n10 7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) (C (C (A 8) (C Pill.nh49d41770ece1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 4)))) (C (C (A 6) x560) (C (A 0) (A 0))))))) (C (A 0) (A 6)))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 1854) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 6).fol) (some (Prod.mk (bellAt store table 6) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) (C (C (A 8) (C Pill.nh49d41770ece1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 4)))) (C (C (A 6) x560) (C (A 0) (A 0))))))) (C (A 0) (A 6)))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 1855) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 6).fol) (some (Prod.mk (bellAt store table 6) (Prod.mk none Sock.dunno))))))) (Nomm.n0 103))
noncomputable def n22 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 8024674)) (Nomm.n0 206)) (Nomm.n10 7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) (C (C (A 8) (C Pill.nh49d41770ece1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 4)))) (C (C (A 6) x560) (C (A 0) (A 0))))))) (C (A 0) (A 6)))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 1854) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 6).fol) (some (Prod.mk (bellAt store table 6) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) (C (C (A 8) (C Pill.nh49d41770ece1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 4)))) (C (C (A 6) x560) (C (A 0) (A 0))))))) (C (A 0) (A 6)))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 1855) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 6).fol) (some (Prod.mk (bellAt store table 6) (Prod.mk none Sock.dunno))))))) (Nomm.n0 103)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7368552)) (Nomm.n0 206)) (Nomm.n10 3 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C Pill.nh49d41770ece1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 10)))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 7368552)) (C (A 0) (A 22)))) (C (C (A 6) (C (C (A 8) x556) (C (C (A 8) x559) (C (A 0) (A 14))))) (C (A 0) (A 14))))) (C (A 0) (A 14)))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 463) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 5).fol) (some (Prod.mk (bellAt store table 5) (Prod.mk none Sock.dunno)))))) (Nomm.n0 103)) (Nomm.n11d 1936945012 (Nomm.n1 (A 0)) (Nomm.n0 103) (store.env 154))))
noncomputable def n23 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7238242)) (Nomm.n0 206)) n21 n22)
noncomputable def n24 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7434597)) (Nomm.n0 206)) n20 n23)
noncomputable def n25 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7433315)) (Nomm.n0 206)) n19 n24)
noncomputable def n26 : Nomm := (Nomm.cons n25 (Nomm.n0 1))
noncomputable def n27 : Nomm := (Nomm.cons (Nomm.n6 (Nomm.n0 58) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n0 2) (Nomm.n0 231)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 16777215) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 123) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.put.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7632240) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 120) (Nomm.n7 (Nomm.n0 3) (Nomm.n10 7 (Nomm.n0 2) (Nomm.n0 57)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 18).fol) (some (Prod.mk (bellAt store table 18) (Prod.mk none Sock.dunno)))))))
noncomputable def x561 : Noun := link_no_info% C (A 10) (C (C (A 15) (C (C (A 8) (C (C (A 9) (C (A 11) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 3710))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 9) (C (A 11) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 3711))) (C (A 0) (A 2)))))))))) (C (A 0) (A 103)))
noncomputable def x562 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 7368552)) (C (A 0) (A 206)))) (C (C (A 10) (C (C (A 3) (C (A 8) (C (C (A 9) (C (A 4) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 463))) (C (A 0) (A 2))))))))) (C (A 0) (A 103)))) (C (A 11) (C (C (A 1936945012) (C (A 1) (A 0))) (C (A 0) (A 103)))))
noncomputable def x563 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 7433315)) (C (A 0) (A 206)))) (C Pill.nh6490828ad474 (C (A 6) (C (C (A 5) (C (C (A 1) (A 7434597)) (C (A 0) (A 206)))) (C x561 (C (A 6) (C (C (A 5) (C (C (A 1) (A 7238242)) (C (A 0) (A 206)))) (C Pill.nh6490828ad474 (C (A 6) (C (C (A 5) (C (C (A 1) (A 8024674)) (C (A 0) (A 206)))) (C Pill.nh6490828ad474 (C (A 6) x562)))))))))))
noncomputable def x564 : Noun := link_no_info% C (C (A 6) (C (C (A 0) (A 58)) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 0) (A 2)) (C (A 0) (A 231)))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 1) (A 0)) (C (A 1) (A 1)))))))) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 16777215)))) Pill.nhda338e12add7)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 120)) (C (A 7) (C (C (A 0) (A 3)) (C (A 10) (C (C (A 7) (C (A 0) (A 2))) (C (A 0) (A 57)))))))) (C (A 0) (A 2))))))))
noncomputable def n32 : Nomm := (Nomm.cons (Nomm.n0 26) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 131071) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.weld.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1684825463) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 25030634) (C (A 0) (A 131071)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 97710) (C (A 0) (A 131071)))))))) (C (A 0) (A 2))))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 118) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 9).fol) (some (Prod.mk (bellAt store table 9) (Prod.mk none Sock.dunno))))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 25030634) (C (A 0) (A 131071)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 97710) (C (A 0) (A 131071)))))))) (C (A 0) (A 2))))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 119) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 9).fol) (some (Prod.mk (bellAt store table 9) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 25).fol) (some (Prod.mk (bellAt store table 25) (Prod.mk none Sock.dunno)))))))
noncomputable def n33 : Nomm := (Nomm.cons (Nomm.n0 26) (Nomm.cons (Nomm.n0 54) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 131071) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.weld.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1684825463) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 25030634) (C (A 0) (A 131071)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 97710) (C (A 0) (A 131071)))))))) (C (A 0) (A 2))))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 238) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 9).fol) (some (Prod.mk (bellAt store table 9) (Prod.mk none Sock.dunno))))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 25030634) (C (A 0) (A 131071)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 97710) (C (A 0) (A 131071)))))))) (C (A 0) (A 2))))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 239) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 9).fol) (some (Prod.mk (bellAt store table 9) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 25).fol) (some (Prod.mk (bellAt store table 25) (Prod.mk none Sock.dunno))))))))
noncomputable def n34 : Nomm := (Nomm.cons (Nomm.n0 26) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 131071) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.weld.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1684825463) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 25030634) (C (A 0) (A 131071)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 97710) (C (A 0) (A 131071)))))))) (C (A 0) (A 2))))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 118) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 9).fol) (some (Prod.mk (bellAt store table 9) (Prod.mk none Sock.dunno))))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 25030634) (C (A 0) (A 131071)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 97710) (C (A 0) (A 131071)))))))) (C (A 0) (A 2))))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 119) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 9).fol) (some (Prod.mk (bellAt store table 9) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 25).fol) (some (Prod.mk (bellAt store table 25) (Prod.mk none Sock.dunno)))))))
noncomputable def n35 : Nomm := (Nomm.cons (Nomm.n0 26) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 131071) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.weld.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1684825463) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 25030634) (C (A 0) (A 131071)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 97710) (C (A 0) (A 131071)))))))) (C (A 0) (A 2))))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 118) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 9).fol) (some (Prod.mk (bellAt store table 9) (Prod.mk none Sock.dunno))))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 25030634) (C (A 0) (A 131071)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 97710) (C (A 0) (A 131071)))))))) (C (A 0) (A 2))))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 119) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 9).fol) (some (Prod.mk (bellAt store table 9) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 25).fol) (some (Prod.mk (bellAt store table 25) (Prod.mk none Sock.dunno)))))))
noncomputable def n36 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7368552)) (Nomm.n0 12)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 25030634) (C (A 0) (A 131071)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 97710) (C (A 0) (A 131071)))))))) (C (A 0) (A 2))))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 29) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 9).fol) (some (Prod.mk (bellAt store table 9) (Prod.mk none Sock.dunno)))))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7368042)) (Nomm.n0 12)) (Nomm.n0 27) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6712682)) (Nomm.n0 12)) (Nomm.n0 54) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7369578)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 7) (Nomm.n1 (A 0)))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6714218)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 14) (Nomm.n1 (A 0)))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7237476)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 3) (Nomm.n1 (A 0)))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7892836)) (Nomm.n0 12)) (Nomm.n0 26) (Nomm.n11d 1936945012 (Nomm.n5 (Nomm.n1 (A 7171938)) (Nomm.n0 12)) (Nomm.n1 (A 0)) (store.env 0)))))))))
noncomputable def n37 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 8024674)) (Nomm.n0 12)) n35 n36)
noncomputable def n38 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7238242)) (Nomm.n0 12)) n34 n37)
noncomputable def n39 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7434597)) (Nomm.n0 12)) n33 n38)
noncomputable def n40 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7433315)) (Nomm.n0 12)) n32 n39)
noncomputable def n41 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7107698)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 7) (Nomm.n1 (A 0)))) n40)
noncomputable def n42 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7172963)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 14) (Nomm.cons (Nomm.n0 30) (Nomm.n1 (A 0))))) n41)
noncomputable def n43 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6714211)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 14) (Nomm.cons (Nomm.n0 30) (Nomm.n1 (A 0))))) n42)
noncomputable def n44 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7107427)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 14) (Nomm.cons (Nomm.n0 15) (Nomm.n1 (A 0))))) n43)
noncomputable def n45 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7168355)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 30) (Nomm.n0 14))) n44)
noncomputable def n46 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6709603)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 30) (Nomm.n0 14))) n45)
noncomputable def n47 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7102819)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 15) (Nomm.n0 14))) n46)
noncomputable def n48 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7040878)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 6) (Nomm.cons (Nomm.n0 14) (Nomm.cons (Nomm.n0 15) (Nomm.n1 (A 0)))))) n47)
noncomputable def n49 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7958643)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 6) (Nomm.cons (Nomm.n0 14) (Nomm.cons (Nomm.n0 15) (Nomm.n1 (A 0)))))) n48)
noncomputable def n50 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6648936)) (Nomm.n0 12)) (Nomm.n1 (A 0)) n49)
noncomputable def n51 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7365480)) (Nomm.n0 12)) (Nomm.n1 (A 0)) n50)
noncomputable def n52 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7368040)) (Nomm.n0 12)) (Nomm.n0 54) n51)
noncomputable def n53 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7369832)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 14) (Nomm.n1 (A 0)))) n52)
noncomputable def n54 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6644840)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 14) (Nomm.n1 (A 0)))) n53)
noncomputable def n55 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7365736)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 14) (Nomm.n1 (A 0)))) n54)
noncomputable def n56 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6648680)) (Nomm.n0 12)) (Nomm.n1 (A 0)) n55)
noncomputable def n57 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7369576)) (Nomm.n0 12)) (Nomm.n1 (A 0)) n56)
noncomputable def n58 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7696741)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 6) (Nomm.cons (Nomm.n0 7) (Nomm.n1 (A 0))))) n57)
noncomputable def n59 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6451052)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 3) (Nomm.n1 (A 0)))) n58)
noncomputable def n60 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7103843)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 3) (Nomm.n1 (A 0)))) n59)
noncomputable def n61 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7102836)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 6) (Nomm.cons (Nomm.n0 7) (Nomm.n1 (A 0))))) n60)
noncomputable def n62 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6579560)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 6) (Nomm.cons (Nomm.n0 7) (Nomm.n1 (A 0))))) n61)
noncomputable def n63 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7237475)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 6) (Nomm.cons (Nomm.n0 14) (Nomm.cons (Nomm.n0 15) (Nomm.n1 (A 0)))))) n62)
noncomputable def n64 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6516329)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 6) (Nomm.cons (Nomm.n0 7) (Nomm.n1 (A 0))))) n63)
noncomputable def n65 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7761773)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 6) (Nomm.cons (Nomm.n0 7) (Nomm.n1 (A 0))))) n64)
noncomputable def x565 : Noun := link_no_info% C (C (A 9) (C (A 12515316) (C (A 0) (A 131071)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 687) (C (A 0) (A 7)))) Pill.nh69fcae1317ce)))) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 687) (C (A 0) (A 7)))) Pill.comp.hee3f3036228f)))))) (C (A 0) (A 2))))))
noncomputable def x566 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 7237476)) (C (A 0) (A 12)))) (C (C (A 7) (C (C (A 0) (A 6)) (C (C (A 0) (A 3)) (C (A 1) (A 0))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7892836)) (C (A 0) (A 12)))) (C (C (A 0) (A 26)) (C (A 11) (C (C (A 1936945012) (C (A 5) (C (C (A 1) (A 7171938)) (C (A 0) (A 12))))) (C (A 1) (A 0))))))))
noncomputable def x567 : Noun := link_no_info% C (C (A 0) (A 54)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7369578)) (C (A 0) (A 12)))) (C (C (A 7) (C (C (A 0) (A 6)) (C (C (A 0) (A 7)) (C (A 1) (A 0))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 6714218)) (C (A 0) (A 12)))) (C (C (A 7) (C (C (A 0) (A 6)) (C (C (A 0) (A 14)) (C (A 1) (A 0))))) (C (A 6) x566)))))))
noncomputable def x568 : Noun := link_no_info% C (A 6) (C (C (A 5) (C (C (A 1) (A 7368552)) (C (A 0) (A 12)))) (C (C (A 8) (C (C (A 9) (C (A 687) (C (A 0) (A 7)))) Pill.comp.h71fd9e0501bb)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7368042)) (C (A 0) (A 12)))) (C (C (A 0) (A 27)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 6712682)) (C (A 0) (A 12)))) x567)))))))
noncomputable def x569 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 7434597)) (C (A 0) (A 12)))) (C (C (C (A 0) (A 26)) (C (C (A 0) (A 54)) (C (A 8) x565))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7238242)) (C (A 0) (A 12)))) (C Pill.nheb4dc3d3f6f1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 8024674)) (C (A 0) (A 12)))) (C Pill.nheb4dc3d3f6f1 x568)))))))
noncomputable def x570 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 7172963)) (C (A 0) (A 12)))) (C Pill.nhef2dd7692e98 (C (A 6) (C (C (A 5) (C (C (A 1) (A 7107698)) (C (A 0) (A 12)))) (C (C (A 7) (C (C (A 0) (A 6)) (C (C (A 0) (A 7)) (C (A 1) (A 0))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7433315)) (C (A 0) (A 12)))) (C Pill.nheb4dc3d3f6f1 (C (A 6) x569))))))))
noncomputable def x571 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 7168355)) (C (A 0) (A 12)))) (C (C (A 7) (C (C (A 0) (A 6)) (C (C (A 0) (A 30)) (C (A 0) (A 14))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7107427)) (C (A 0) (A 12)))) (C (C (A 7) Pill.nh4f1561d443fc) (C (A 6) (C (C (A 5) (C (C (A 1) (A 6714211)) (C (A 0) (A 12)))) (C Pill.nhef2dd7692e98 (C (A 6) x570))))))))
noncomputable def x572 : Noun := link_no_info% C Pill.nh0c5efa8504fd (C (A 6) (C (C (A 5) (C (C (A 1) (A 7102819)) (C (A 0) (A 12)))) (C (C (A 7) (C (C (A 0) (A 6)) (C (C (A 0) (A 15)) (C (A 0) (A 14))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 6709603)) (C (A 0) (A 12)))) (C (C (A 7) (C (C (A 0) (A 6)) (C (C (A 0) (A 30)) (C (A 0) (A 14))))) (C (A 6) x571)))))))
noncomputable def x573 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 7365480)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 6648936)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7958643)) (C (A 0) (A 12)))) (C Pill.nh0c5efa8504fd (C (A 6) (C (C (A 5) (C (C (A 1) (A 7040878)) (C (A 0) (A 12)))) x572)))))))))
noncomputable def x574 : Noun := link_no_info% C (C (A 7) (C (C (A 0) (A 6)) (C (C (A 0) (A 14)) (C (A 1) (A 0))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7369832)) (C (A 0) (A 12)))) (C (C (A 7) (C (C (A 0) (A 6)) (C (C (A 0) (A 14)) (C (A 1) (A 0))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7368040)) (C (A 0) (A 12)))) (C (C (A 0) (A 54)) (C (A 6) x573)))))))
noncomputable def x575 : Noun := link_no_info% C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 6648680)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7365736)) (C (A 0) (A 12)))) (C (C (A 7) (C (C (A 0) (A 6)) (C (C (A 0) (A 14)) (C (A 1) (A 0))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 6644840)) (C (A 0) (A 12)))) x574))))))))
noncomputable def x576 : Noun := link_no_info% C (C (A 7) (C (C (A 0) (A 6)) (C (C (A 0) (A 3)) (C (A 1) (A 0))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 6451052)) (C (A 0) (A 12)))) (C (C (A 7) (C (C (A 0) (A 6)) (C (C (A 0) (A 3)) (C (A 1) (A 0))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7696741)) (C (A 0) (A 12)))) (C Pill.nha0a2b259d3d1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 7369576)) (C (A 0) (A 12)))) x575))))))))
noncomputable def x577 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 7237475)) (C (A 0) (A 12)))) (C Pill.nh0c5efa8504fd (C (A 6) (C (C (A 5) (C (C (A 1) (A 6579560)) (C (A 0) (A 12)))) (C Pill.nha0a2b259d3d1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 7102836)) (C (A 0) (A 12)))) (C Pill.nha0a2b259d3d1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 7103843)) (C (A 0) (A 12)))) x576)))))))))
noncomputable def x578 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 7171433)) (C (A 0) (A 12)))) (C (C (A 7) (C (C (A 0) (A 6)) (C (C (A 0) (A 7)) (C (A 1) (A 0))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7761773)) (C (A 0) (A 12)))) (C Pill.nha0a2b259d3d1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 6516329)) (C (A 0) (A 12)))) (C Pill.nha0a2b259d3d1 (C (A 6) x577))))))))
noncomputable def n80 : Nomm := (Nomm.n10 29 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 13)) (C (C (A 0) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.roll.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1819045746) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 7171938) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) x578)) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 487) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 10).fol) (some (Prod.mk (bellAt store table 10) (Prod.mk none Sock.dunno))))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n10 13 (Nomm.n0 29) (Nomm.n0 2)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 27).fol) (some (Prod.mk (bellAt store table 27) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n81 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 13)) (C (C (A 0) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.roll.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1819045746) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 486) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 7107698) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) x553)) (Nomm.n0 1))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 1).fol) (some (Prod.mk (bellAt store table 1) (Prod.mk none Sock.dunno)))))) (Nomm.n0 29)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 3128828) (C (A 0) (A 16777215)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 340) (C (A 0) (A 1023)))) Pill.comp.h9ec1dc9ce37c)))) Pill.nh335f16895584)) (C (A 0) (A 2))))))))) (Nomm.n0 1))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 28).fol) (some (Prod.mk (bellAt store table 28) (Prod.mk none Sock.dunno))))))
noncomputable def n82 : Nomm := (Nomm.n7 n80 n81)
noncomputable def n83 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 524287) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 15)) (C (A 0) (C (A 0) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.any.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7958113) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 7171938) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 3) (C (A 0) (A 12))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 26)))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 7368552)) (C (A 0) (A 54)))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1)))))) (Nomm.n0 1)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 29).fol) (some (Prod.mk (bellAt store table 29) (Prod.mk none Sock.dunno))))))
noncomputable def n84 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 524287) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 13)) (C (C (A 0) (A 0)) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.rep.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7366002) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (C (A 0) (C (A 0) (C (A 7171938) (A 0))))) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) x22)) (Nomm.n0 1)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 30).fol) (some (Prod.mk (bellAt store table 30) (Prod.mk none Sock.dunno))))))
noncomputable def n85 : Nomm := (Nomm.n6 n83 n84 (Nomm.n1 (A 0)))
noncomputable def n86 : Nomm := (Nomm.cons n85 (Nomm.n0 1))

attribute [link_gen] n0 n1 n2 n8 n9 n10 n11 n12 n13 n19 n20 n21 n22 n23 n24 n25 n26 n27 n32 n33
attribute [link_gen] n34 n35 n36 n37 n38 n39 n40 n41 n42 n43 n44 n45 n46 n47 n48 n49 n50 n51 n52 n53
attribute [link_gen] n54 n55 n56 n57 n58 n59 n60 n61 n62 n63 n64 n65 n80 n81 n82 n83 n84 n85 n86

/-- The row of `s7/jmp/$`. -/
noncomputable abbrev «s7/jmp/$».row : Row := row0

theorem «s7/jmp/$».row_at : table.get 0 = some «s7/jmp/$».row := by kernel_rfl

/-- The nomm of `s7/jmp/$`, as the dump has it. -/
noncomputable def «s7/jmp/$».nomm : Nomm := (Nomm.n7 n2 (Nomm.n7 (Nomm.cons (Nomm.n5 (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 2)) (Nomm.n0 1)) (Nomm.n0 6)))

theorem «s7/jmp/$».nomm_eq : nommOf store table «s7/jmp/$».row.c = «s7/jmp/$».nomm := by kernel_rfl

/-- **The first fact of `s7/jmp/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s7/jmp/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s7/jmp/$».row.k x) :
    minkR lib gul t x (store.env «s7/jmp/$».row.f) = nommG lib gul t x «s7/jmp/$».nomm :=
  «s7/jmp/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s7/jmp/$».row_at row0_checked gul t hx

/-- the formula of row 0: s7/jmp/$ -/
noncomputable def formula0 : Noun := (C (A 8) (C x153 Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell0_formula : (bellAt store table 0).fol = formula0 := by kernel_rfl

/-- the formula of row 15: None -/
noncomputable def formula15 : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell15_formula : (bellAt store table 15).fol = formula15 := by kernel_rfl

/-- The row of `s7/pole/$`. -/
noncomputable abbrev «s7/pole/$».row : Row := row1

theorem «s7/pole/$».row_at : table.get 1 = some «s7/pole/$».row := by kernel_rfl

/-- The nomm of `s7/pole/$`, as the dump has it. -/
noncomputable def «s7/pole/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.cons (Nomm.n1 (A 7107698)) (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 32767) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.nhb302757eb34e) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 25717))) (Nomm.n1 (A 0))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n1 (A 0))))) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 32767) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.nhb302757eb34e) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 1702000245))) (Nomm.n1 (A 0))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n1 (A 0))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (C (A 7107698) (C (A 0) (A 0))))))

theorem «s7/pole/$».nomm_eq : nommOf store table «s7/pole/$».row.c = «s7/pole/$».nomm := by kernel_rfl

/-- **The first fact of `s7/pole/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s7/pole/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s7/pole/$».row.k x) :
    minkR lib gul t x (store.env «s7/pole/$».row.f) = nommG lib gul t x «s7/pole/$».nomm :=
  «s7/pole/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s7/pole/$».row_at row1_checked gul t hx

/-- the formula of row 1: s7/pole/$ -/
noncomputable def formula1 : Noun := (C (A 8) x553)

@[link_gen] theorem bell1_formula : (bellAt store table 1).fol = formula1 := by kernel_rfl

/-- The row of `s5/remove-empty-middle/$/^2/rewrite-hop/$/^0/$`. -/
noncomputable abbrev «s5/remove-empty-middle/$/^2/rewrite-hop/$/^0/$».row : Row := row2

theorem «s5/remove-empty-middle/$/^2/rewrite-hop/$/^0/$».row_at : table.get 2 = some «s5/remove-empty-middle/$/^2/rewrite-hop/$/^0/$».row := by kernel_rfl

/-- The nomm of `s5/remove-empty-middle/$/^2/rewrite-hop/$/^0/$`, as the dump has it. -/
noncomputable def «s5/remove-empty-middle/$/^2/rewrite-hop/$/^0/$».nomm : Nomm := (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 67108863) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 67108863) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ju.battery) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 510) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ju.get.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 16).fol) (some (Prod.mk (bellAt store table 16) (Prod.mk none Sock.dunno))))))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.del.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7103844) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 253) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 17).fol) (some (Prod.mk (bellAt store table 17) (Prod.mk none Sock.dunno)))))))

theorem «s5/remove-empty-middle/$/^2/rewrite-hop/$/^0/$».nomm_eq : nommOf store table «s5/remove-empty-middle/$/^2/rewrite-hop/$/^0/$».row.c = «s5/remove-empty-middle/$/^2/rewrite-hop/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s5/remove-empty-middle/$/^2/rewrite-hop/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/remove-empty-middle/$/^2/rewrite-hop/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/remove-empty-middle/$/^2/rewrite-hop/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s5/remove-empty-middle/$/^2/rewrite-hop/$/^0/$».row.f) = nommG lib gul t x «s5/remove-empty-middle/$/^2/rewrite-hop/$/^0/$».nomm :=
  «s5/remove-empty-middle/$/^2/rewrite-hop/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/remove-empty-middle/$/^2/rewrite-hop/$/^0/$».row_at row2_checked gul t hx

/-- the formula of row 2: s5/remove-empty-middle/$/^2/rewrite-hop/$/^0/$ -/
noncomputable def formula2 : Noun := (C (A 5) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 8) x554) Pill.nh5d8e6b44002c))))

@[link_gen] theorem bell2_formula : (bellAt store table 2).fol = formula2 := by kernel_rfl

/-- the formula of row 16: None -/
noncomputable def formula16 : Noun := Pill.ju.get.battery

@[link_gen] theorem bell16_formula : (bellAt store table 16).fol = formula16 := by kernel_rfl

/-- the formula of row 17: None -/
noncomputable def formula17 : Noun := Pill.in.del.battery

@[link_gen] theorem bell17_formula : (bellAt store table 17).fol = formula17 := by kernel_rfl

/-- The row of `s5/remove-empty-middle/$/^2/rewrite-hop/$/^1/$`. -/
noncomputable abbrev «s5/remove-empty-middle/$/^2/rewrite-hop/$/^1/$».row : Row := row3

theorem «s5/remove-empty-middle/$/^2/rewrite-hop/$/^1/$».row_at : table.get 3 = some «s5/remove-empty-middle/$/^2/rewrite-hop/$/^1/$».row := by kernel_rfl

/-- The nomm of `s5/remove-empty-middle/$/^2/rewrite-hop/$/^1/$`, as the dump has it. -/
noncomputable def «s5/remove-empty-middle/$/^2/rewrite-hop/$/^1/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 14)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 6)) (Nomm.n0 30) (Nomm.n0 0)) (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n7 (Nomm.n10 30 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 268435455) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 62) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.put.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7632240) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 60) (Nomm.n0 28)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 18).fol) (some (Prod.mk (bellAt store table 18) (Prod.mk none Sock.dunno)))))) (Nomm.n10 14 (Nomm.n0 29) (Nomm.n10 6 (Nomm.n0 13) (Nomm.n0 1)))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 3).fol) (some (Prod.mk (bellAt store table 3) (Prod.mk none Sock.dunno))))) (Nomm.n0 0)))

theorem «s5/remove-empty-middle/$/^2/rewrite-hop/$/^1/$».nomm_eq : nommOf store table «s5/remove-empty-middle/$/^2/rewrite-hop/$/^1/$».row.c = «s5/remove-empty-middle/$/^2/rewrite-hop/$/^1/$».nomm := by kernel_rfl

/-- **The first fact of `s5/remove-empty-middle/$/^2/rewrite-hop/$/^1/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/remove-empty-middle/$/^2/rewrite-hop/$/^1/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/remove-empty-middle/$/^2/rewrite-hop/$/^1/$».row.k x) :
    minkR lib gul t x (store.env «s5/remove-empty-middle/$/^2/rewrite-hop/$/^1/$».row.f) = nommG lib gul t x «s5/remove-empty-middle/$/^2/rewrite-hop/$/^1/$».nomm :=
  «s5/remove-empty-middle/$/^2/rewrite-hop/$/^1/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/remove-empty-middle/$/^2/rewrite-hop/$/^1/$».row_at row3_checked gul t hx

/-- the formula of row 3: s5/remove-empty-middle/$/^2/rewrite-hop/$/^1/$ -/
noncomputable def formula3 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 14)))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 0) (A 30)) (C (A 0) (A 0))))) (C (A 6) x555))))

@[link_gen] theorem bell3_formula : (bellAt store table 3).fol = formula3 := by kernel_rfl

/-- the formula of row 18: None -/
noncomputable def formula18 : Noun := Pill.by.put.battery

@[link_gen] theorem bell18_formula : (bellAt store table 18).fol = formula18 := by kernel_rfl

/-- The row of `s5/remove-empty-middle/$/^2/rewrite-hop/$/^2/$`. -/
noncomputable abbrev «s5/remove-empty-middle/$/^2/rewrite-hop/$/^2/$».row : Row := row4

theorem «s5/remove-empty-middle/$/^2/rewrite-hop/$/^2/$».row_at : table.get 4 = some «s5/remove-empty-middle/$/^2/rewrite-hop/$/^2/$».row := by kernel_rfl

/-- The nomm of `s5/remove-empty-middle/$/^2/rewrite-hop/$/^2/$`, as the dump has it. -/
noncomputable def «s5/remove-empty-middle/$/^2/rewrite-hop/$/^2/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 6)) (Nomm.n1 (A 0)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 134217727) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 30) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.gut.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 29) (Nomm.n0 14)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 19).fol) (some (Prod.mk (bellAt store table 19) (Prod.mk none Sock.dunno)))))))

theorem «s5/remove-empty-middle/$/^2/rewrite-hop/$/^2/$».nomm_eq : nommOf store table «s5/remove-empty-middle/$/^2/rewrite-hop/$/^2/$».row.c = «s5/remove-empty-middle/$/^2/rewrite-hop/$/^2/$».nomm := by kernel_rfl

/-- **The first fact of `s5/remove-empty-middle/$/^2/rewrite-hop/$/^2/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/remove-empty-middle/$/^2/rewrite-hop/$/^2/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/remove-empty-middle/$/^2/rewrite-hop/$/^2/$».row.k x) :
    minkR lib gul t x (store.env «s5/remove-empty-middle/$/^2/rewrite-hop/$/^2/$».row.f) = nommG lib gul t x «s5/remove-empty-middle/$/^2/rewrite-hop/$/^2/$».nomm :=
  «s5/remove-empty-middle/$/^2/rewrite-hop/$/^2/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/remove-empty-middle/$/^2/rewrite-hop/$/^2/$».row_at row4_checked gul t hx

/-- the formula of row 4: s5/remove-empty-middle/$/^2/rewrite-hop/$/^2/$ -/
noncomputable def formula4 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 134217727)))) Pill.nh88c2a465c4d3)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 29)) (C (A 0) (A 14)))) (C (A 0) (A 2)))))))))))

@[link_gen] theorem bell4_formula : (bellAt store table 4).fol = formula4 := by kernel_rfl

/-- the formula of row 19: None -/
noncomputable def formula19 : Noun := Pill.by.gut.battery

@[link_gen] theorem bell19_formula : (bellAt store table 19).fol = formula19 := by kernel_rfl

/-- The row of `s5/remove-empty-middle/$/^2/rewrite-hop/$`. -/
noncomputable abbrev «s5/remove-empty-middle/$/^2/rewrite-hop/$».row : Row := row5

theorem «s5/remove-empty-middle/$/^2/rewrite-hop/$».row_at : table.get 5 = some «s5/remove-empty-middle/$/^2/rewrite-hop/$».row := by kernel_rfl

/-- The nomm of `s5/remove-empty-middle/$/^2/rewrite-hop/$`, as the dump has it. -/
noncomputable def «s5/remove-empty-middle/$/^2/rewrite-hop/$».nomm : Nomm := (Nomm.n7 n8 n13)

theorem «s5/remove-empty-middle/$/^2/rewrite-hop/$».nomm_eq : nommOf store table «s5/remove-empty-middle/$/^2/rewrite-hop/$».row.c = «s5/remove-empty-middle/$/^2/rewrite-hop/$».nomm := by kernel_rfl

/-- **The first fact of `s5/remove-empty-middle/$/^2/rewrite-hop/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/remove-empty-middle/$/^2/rewrite-hop/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/remove-empty-middle/$/^2/rewrite-hop/$».row.k x) :
    minkR lib gul t x (store.env «s5/remove-empty-middle/$/^2/rewrite-hop/$».row.f) = nommG lib gul t x «s5/remove-empty-middle/$/^2/rewrite-hop/$».nomm :=
  «s5/remove-empty-middle/$/^2/rewrite-hop/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/remove-empty-middle/$/^2/rewrite-hop/$».row_at row5_checked gul t hx

/-- the formula of row 5: s5/remove-empty-middle/$/^2/rewrite-hop/$ -/
noncomputable def formula5 : Noun := (C (A 8) (C Pill.nh49d41770ece1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 10)))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 7368552)) (C (A 0) (A 22)))) (C (C (A 6) (C (C (A 8) x556) (C (C (A 8) x559) (C (A 0) (A 14))))) (C (A 0) (A 14))))) (C (A 0) (A 14)))))))

@[link_gen] theorem bell5_formula : (bellAt store table 5).fol = formula5 := by kernel_rfl

/-- the formula of row 20: None -/
noncomputable def formula20 : Noun := Pill.by.got.battery

@[link_gen] theorem bell20_formula : (bellAt store table 20).fol = formula20 := by kernel_rfl

/-- the formula of row 21: s15/levy/$ -/
noncomputable def formula21 : Noun := Pill.levy.battery

@[link_gen] theorem bell21_formula : (bellAt store table 21).fol = formula21 := by kernel_rfl

/-- the formula of row 22: s15/turn/$ -/
noncomputable def formula22 : Noun := Pill.turn.battery

@[link_gen] theorem bell22_formula : (bellAt store table 22).fol = formula22 := by kernel_rfl

/-- The row of `s5/remove-empty-middle/$/^2/rewrite-jump/$`. -/
noncomputable abbrev «s5/remove-empty-middle/$/^2/rewrite-jump/$».row : Row := row6

theorem «s5/remove-empty-middle/$/^2/rewrite-jump/$».row_at : table.get 6 = some «s5/remove-empty-middle/$/^2/rewrite-jump/$».row := by kernel_rfl

/-- The nomm of `s5/remove-empty-middle/$/^2/rewrite-jump/$`, as the dump has it. -/
noncomputable def «s5/remove-empty-middle/$/^2/rewrite-jump/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 12)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 8388607) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 254) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.got.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 29) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 20).fol) (some (Prod.mk (bellAt store table 20) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 4)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 10)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7368552)) (Nomm.n0 22)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 46)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 23) (Nomm.n0 3)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 6).fol) (some (Prod.mk (bellAt store table 6) (Prod.mk none Sock.dunno))))) (Nomm.n0 14)) (Nomm.n0 14)) (Nomm.n0 14)) (Nomm.n0 0))) (Nomm.n0 6))

theorem «s5/remove-empty-middle/$/^2/rewrite-jump/$».nomm_eq : nommOf store table «s5/remove-empty-middle/$/^2/rewrite-jump/$».row.c = «s5/remove-empty-middle/$/^2/rewrite-jump/$».nomm := by kernel_rfl

/-- **The first fact of `s5/remove-empty-middle/$/^2/rewrite-jump/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/remove-empty-middle/$/^2/rewrite-jump/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/remove-empty-middle/$/^2/rewrite-jump/$».row.k x) :
    minkR lib gul t x (store.env «s5/remove-empty-middle/$/^2/rewrite-jump/$».row.f) = nommG lib gul t x «s5/remove-empty-middle/$/^2/rewrite-jump/$».nomm :=
  «s5/remove-empty-middle/$/^2/rewrite-jump/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/remove-empty-middle/$/^2/rewrite-jump/$».row_at row6_checked gul t hx

/-- the formula of row 6: s5/remove-empty-middle/$/^2/rewrite-jump/$ -/
noncomputable def formula6 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) (C (C (A 8) (C Pill.nh49d41770ece1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 4)))) (C (C (A 6) x560) (C (A 0) (A 0))))))) (C (A 0) (A 6)))))

@[link_gen] theorem bell6_formula : (bellAt store table 6).fol = formula6 := by kernel_rfl

/-- The row of `s5/remove-empty-middle/$/^2/$/^0/$`. -/
noncomputable abbrev «s5/remove-empty-middle/$/^2/$/^0/$».row : Row := row7

theorem «s5/remove-empty-middle/$/^2/$/^0/$».row_at : table.get 7 = some «s5/remove-empty-middle/$/^2/$/^0/$».row := by kernel_rfl

/-- The nomm of `s5/remove-empty-middle/$/^2/$/^0/$`, as the dump has it. -/
noncomputable def «s5/remove-empty-middle/$/^2/$/^0/$».nomm : Nomm := (Nomm.n7 n26 n27)

theorem «s5/remove-empty-middle/$/^2/$/^0/$».nomm_eq : nommOf store table «s5/remove-empty-middle/$/^2/$/^0/$».row.c = «s5/remove-empty-middle/$/^2/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s5/remove-empty-middle/$/^2/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/remove-empty-middle/$/^2/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/remove-empty-middle/$/^2/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s5/remove-empty-middle/$/^2/$/^0/$».row.f) = nommG lib gul t x «s5/remove-empty-middle/$/^2/$/^0/$».nomm :=
  «s5/remove-empty-middle/$/^2/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/remove-empty-middle/$/^2/$/^0/$».row_at row7_checked gul t hx

/-- the formula of row 7: s5/remove-empty-middle/$/^2/$/^0/$ -/
noncomputable def formula7 : Noun := (C (A 8) (C (C (A 6) x563) x564))

@[link_gen] theorem bell7_formula : (bellAt store table 7).fol = formula7 := by kernel_rfl

/-- The row of `s5/remove-empty-middle/$/^2/$`. -/
noncomputable abbrev «s5/remove-empty-middle/$/^2/$».row : Row := row8

theorem «s5/remove-empty-middle/$/^2/$».row_at : table.get 8 = some «s5/remove-empty-middle/$/^2/$».row := by kernel_rfl

/-- The nomm of `s5/remove-empty-middle/$/^2/$`, as the dump has it. -/
noncomputable def «s5/remove-empty-middle/$/^2/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 2097151) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 62) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 13)) (C (C (A 0) (A 0)) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.rep.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7366002) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (C (A 0) (C (A 0) (C (A 7171938) (A 0))))) (C (A 1) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 6) x563) x564))) (Nomm.n0 1)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 23).fol) (some (Prod.mk (bellAt store table 23) (Prod.mk none Sock.dunno))))))

theorem «s5/remove-empty-middle/$/^2/$».nomm_eq : nommOf store table «s5/remove-empty-middle/$/^2/$».row.c = «s5/remove-empty-middle/$/^2/$».nomm := by kernel_rfl

/-- **The first fact of `s5/remove-empty-middle/$/^2/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/remove-empty-middle/$/^2/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/remove-empty-middle/$/^2/$».row.k x) :
    minkR lib gul t x (store.env «s5/remove-empty-middle/$/^2/$».row.f) = nommG lib gul t x «s5/remove-empty-middle/$/^2/$».nomm :=
  «s5/remove-empty-middle/$/^2/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/remove-empty-middle/$/^2/$».row_at row8_checked gul t hx

/-- the formula of row 8: s5/remove-empty-middle/$/^2/$ -/
noncomputable def formula8 : Noun := (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 2097151)))) Pill.nh82b9f7fc145d)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C Pill.nhc21f965a4520 (C (C (A 1) (C (A 8) (C (C (A 6) x563) x564))) (C (A 0) (A 1)))))))) (C (A 0) (A 2))))))))

@[link_gen] theorem bell8_formula : (bellAt store table 8).fol = formula8 := by kernel_rfl

/-- the formula of row 23: None -/
noncomputable def formula23 : Noun := Pill.by.rep.battery

@[link_gen] theorem bell23_formula : (bellAt store table 23).fol = formula23 := by kernel_rfl

/-- The row of `s7/jmp-regs/$`. -/
noncomputable abbrev «s7/jmp-regs/$».row : Row := row9

theorem «s7/jmp-regs/$».row_at : table.get 9 = some «s7/jmp-regs/$».row := by kernel_rfl

/-- The nomm of `s7/jmp-regs/$`, as the dump has it. -/
noncomputable def «s7/jmp-regs/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 131071) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 15)) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.murn.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1852994925) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 28) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n0 131071) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 0) (A 6))) (Nomm.n0 1))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 24).fol) (some (Prod.mk (bellAt store table 24) (Prod.mk none Sock.dunno))))))

theorem «s7/jmp-regs/$».nomm_eq : nommOf store table «s7/jmp-regs/$».row.c = «s7/jmp-regs/$».nomm := by kernel_rfl

/-- **The first fact of `s7/jmp-regs/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s7/jmp-regs/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s7/jmp-regs/$».row.k x) :
    minkR lib gul t x (store.env «s7/jmp-regs/$».row.f) = nommG lib gul t x «s7/jmp-regs/$».nomm :=
  «s7/jmp-regs/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s7/jmp-regs/$».row_at row9_checked gul t hx

/-- the formula of row 9: s7/jmp-regs/$ -/
noncomputable def formula9 : Noun := (C (A 8) (C (C (A 9) (C (A 25030634) (C (A 0) (A 131071)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 97710) (C (A 0) (A 131071)))))))) (C (A 0) (A 2))))))))

@[link_gen] theorem bell9_formula : (bellAt store table 9).fol = formula9 := by kernel_rfl

/-- the formula of row 24: s15/murn/$ -/
noncomputable def formula24 : Noun := Pill.murn.battery

@[link_gen] theorem bell24_formula : (bellAt store table 24).fol = formula24 := by kernel_rfl

/-- The row of `s7/get-regs/$`. -/
noncomputable abbrev «s7/get-regs/$».row : Row := row10

theorem «s7/get-regs/$».row_at : table.get 10 = some «s7/get-regs/$».row := by kernel_rfl

/-- The nomm of `s7/get-regs/$`, as the dump has it. -/
noncomputable def «s7/get-regs/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7171433)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 7) (Nomm.n1 (A 0)))) n65)

theorem «s7/get-regs/$».nomm_eq : nommOf store table «s7/get-regs/$».row.c = «s7/get-regs/$».nomm := by kernel_rfl

/-- **The first fact of `s7/get-regs/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s7/get-regs/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s7/get-regs/$».row.k x) :
    minkR lib gul t x (store.env «s7/get-regs/$».row.f) = nommG lib gul t x «s7/get-regs/$».nomm :=
  «s7/get-regs/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s7/get-regs/$».row_at row10_checked gul t hx

/-- the formula of row 10: s7/get-regs/$ -/
noncomputable def formula10 : Noun := (C (A 6) x578)

@[link_gen] theorem bell10_formula : (bellAt store table 10).fol = formula10 := by kernel_rfl

/-- the formula of row 25: s15/weld/$ -/
noncomputable def formula25 : Noun := Pill.weld.battery

@[link_gen] theorem bell25_formula : (bellAt store table 25).fol = formula25 := by kernel_rfl

/-- The row of `s5/remove-empty-middle/$/^1/$/^0/$`. -/
noncomputable abbrev «s5/remove-empty-middle/$/^1/$/^0/$».row : Row := row11

theorem «s5/remove-empty-middle/$/^1/$/^0/$».row_at : table.get 11 = some «s5/remove-empty-middle/$/^1/$/^0/$».row := by kernel_rfl

/-- The nomm of `s5/remove-empty-middle/$/^1/$/^0/$`, as the dump has it. -/
noncomputable def «s5/remove-empty-middle/$/^1/$/^0/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 8388607) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ju.battery) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 29) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ju.put.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 28) (Nomm.n0 248)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 26).fol) (some (Prod.mk (bellAt store table 26) (Prod.mk none Sock.dunno))))))

theorem «s5/remove-empty-middle/$/^1/$/^0/$».nomm_eq : nommOf store table «s5/remove-empty-middle/$/^1/$/^0/$».row.c = «s5/remove-empty-middle/$/^1/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s5/remove-empty-middle/$/^1/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/remove-empty-middle/$/^1/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/remove-empty-middle/$/^1/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s5/remove-empty-middle/$/^1/$/^0/$».row.f) = nommG lib gul t x «s5/remove-empty-middle/$/^1/$/^0/$».nomm :=
  «s5/remove-empty-middle/$/^1/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/remove-empty-middle/$/^1/$/^0/$».row_at row11_checked gul t hx

/-- the formula of row 11: s5/remove-empty-middle/$/^1/$/^0/$ -/
noncomputable def formula11 : Noun := (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 760) (C (A 0) (A 8388607)))) Pill.nh55e64f917d5f)) Pill.nh1647c3f5e908))

@[link_gen] theorem bell11_formula : (bellAt store table 11).fol = formula11 := by kernel_rfl

/-- the formula of row 26: None -/
noncomputable def formula26 : Noun := Pill.ju.put.battery

@[link_gen] theorem bell26_formula : (bellAt store table 26).fol = formula26 := by kernel_rfl

/-- The row of `s5/remove-empty-middle/$/^1/$/^1/$`. -/
noncomputable abbrev «s5/remove-empty-middle/$/^1/$/^1/$».row : Row := row12

theorem «s5/remove-empty-middle/$/^1/$/^1/$».row_at : table.get 12 = some «s5/remove-empty-middle/$/^1/$/^1/$».row := by kernel_rfl

/-- The nomm of `s5/remove-empty-middle/$/^1/$/^1/$`, as the dump has it. -/
noncomputable def «s5/remove-empty-middle/$/^1/$/^1/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 16777215) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 13)) (C (C (A 0) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.roll.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1819045746) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1023) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 7171938) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) x578)) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 28) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 10).fol) (some (Prod.mk (bellAt store table 10) (Prod.mk none Sock.dunno))))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n10 13 (Nomm.n0 13) (Nomm.n0 14)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 27).fol) (some (Prod.mk (bellAt store table 27) (Prod.mk none Sock.dunno))))))

theorem «s5/remove-empty-middle/$/^1/$/^1/$».nomm_eq : nommOf store table «s5/remove-empty-middle/$/^1/$/^1/$».row.c = «s5/remove-empty-middle/$/^1/$/^1/$».nomm := by kernel_rfl

/-- **The first fact of `s5/remove-empty-middle/$/^1/$/^1/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/remove-empty-middle/$/^1/$/^1/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/remove-empty-middle/$/^1/$/^1/$».row.k x) :
    minkR lib gul t x (store.env «s5/remove-empty-middle/$/^1/$/^1/$».row.f) = nommG lib gul t x «s5/remove-empty-middle/$/^1/$/^1/$».nomm :=
  «s5/remove-empty-middle/$/^1/$/^1/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/remove-empty-middle/$/^1/$/^1/$».row_at row12_checked gul t hx

/-- the formula of row 12: s5/remove-empty-middle/$/^1/$/^1/$ -/
noncomputable def formula12 : Noun := (C (A 8) (C (C (A 9) (C (A 3128828) (C (A 0) (A 16777215)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 340) (C (A 0) (A 1023)))) Pill.comp.h9ec1dc9ce37c)))) Pill.nh335f16895584)) (C (A 0) (A 2))))))))

@[link_gen] theorem bell12_formula : (bellAt store table 12).fol = formula12 := by kernel_rfl

/-- the formula of row 27: s15/roll/$ -/
noncomputable def formula27 : Noun := Pill.roll.battery

@[link_gen] theorem bell27_formula : (bellAt store table 27).fol = formula27 := by kernel_rfl

/-- The row of `s5/remove-empty-middle/$/^1/$`. -/
noncomputable abbrev «s5/remove-empty-middle/$/^1/$».row : Row := row13

theorem «s5/remove-empty-middle/$/^1/$».row_at : table.get 13 = some «s5/remove-empty-middle/$/^1/$».row := by kernel_rfl

/-- The nomm of `s5/remove-empty-middle/$/^1/$`, as the dump has it. -/
noncomputable def «s5/remove-empty-middle/$/^1/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 760) (C (A 0) (A 8388607)))) Pill.nh55e64f917d5f)) Pill.nh1647c3f5e908))) (Nomm.n0 1))) (Nomm.n0 1)) n82)

theorem «s5/remove-empty-middle/$/^1/$».nomm_eq : nommOf store table «s5/remove-empty-middle/$/^1/$».row.c = «s5/remove-empty-middle/$/^1/$».nomm := by kernel_rfl

/-- **The first fact of `s5/remove-empty-middle/$/^1/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/remove-empty-middle/$/^1/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/remove-empty-middle/$/^1/$».row.k x) :
    minkR lib gul t x (store.env «s5/remove-empty-middle/$/^1/$».row.f) = nommG lib gul t x «s5/remove-empty-middle/$/^1/$».nomm :=
  «s5/remove-empty-middle/$/^1/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/remove-empty-middle/$/^1/$».row_at row13_checked gul t hx

/-- the formula of row 13: s5/remove-empty-middle/$/^1/$ -/
noncomputable def formula13 : Noun := (C (A 8) x22)

@[link_gen] theorem bell13_formula : (bellAt store table 13).fol = formula13 := by kernel_rfl

/-- the formula of row 28: s15/roll/$ -/
noncomputable def formula28 : Noun := Pill.roll.battery

@[link_gen] theorem bell28_formula : (bellAt store table 28).fol = formula28 := by kernel_rfl

/-- The row of `s5/remove-empty-middle/$`. -/
noncomputable abbrev «s5/remove-empty-middle/$».row : Row := row14

theorem «s5/remove-empty-middle/$».row_at : table.get 14 = some «s5/remove-empty-middle/$».row := by kernel_rfl

/-- The nomm of `s5/remove-empty-middle/$`, as the dump has it. -/
noncomputable def «s5/remove-empty-middle/$».nomm : Nomm := (Nomm.n7 n86 (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.nhf6f9711e7401) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 8).fol) (some (Prod.mk (bellAt store table 8) (Prod.mk none Sock.dunno)))))))

theorem «s5/remove-empty-middle/$».nomm_eq : nommOf store table «s5/remove-empty-middle/$».row.c = «s5/remove-empty-middle/$».nomm := by kernel_rfl

/-- **The first fact of `s5/remove-empty-middle/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/remove-empty-middle/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/remove-empty-middle/$».row.k x) :
    minkR lib gul t x (store.env «s5/remove-empty-middle/$».row.f) = nommG lib gul t x «s5/remove-empty-middle/$».nomm :=
  «s5/remove-empty-middle/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/remove-empty-middle/$».row_at row14_checked gul t hx

/-- the formula of row 14: s5/remove-empty-middle/$ -/
noncomputable def formula14 : Noun := (C (A 8) (C (C (A 6) x23) (C (A 8) (C (C (A 1) Pill.nhf6f9711e7401) (C (A 9) (C (A 10) (C (A 0) (A 1))))))))

@[link_gen] theorem bell14_formula : (bellAt store table 14).fol = formula14 := by kernel_rfl

/-- the formula of row 29: None -/
noncomputable def formula29 : Noun := Pill.by.any.battery

@[link_gen] theorem bell29_formula : (bellAt store table 29).fol = formula29 := by kernel_rfl

/-- the formula of row 30: None -/
noncomputable def formula30 : Noun := Pill.by.rep.battery

@[link_gen] theorem bell30_formula : (bellAt store table 30).fol = formula30 := by kernel_rfl

/-- The row of `row15/`. -/
noncomputable abbrev «row15/».row : Row := row15

theorem «row15/».row_at : table.get 15 = some «row15/».row := by kernel_rfl

/-- The nomm of `row15/`, as the dump has it. -/
noncomputable def «row15/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row15/».nomm_eq : nommOf store table «row15/».row.c = «row15/».nomm := by kernel_rfl

/-- **The first fact of `row15/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row15/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row15/».row.k x) :
    minkR lib gul t x (store.env «row15/».row.f) = nommG lib gul t x «row15/».nomm :=
  «row15/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row15/».row_at row15_checked gul t hx

end Gen.RemoveEmptyMiddle
end Link
end Formalization
