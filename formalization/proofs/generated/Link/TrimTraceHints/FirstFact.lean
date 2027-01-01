import proofs.generated.Link.TrimTraceHints.Checked
import proofs.Link.Checker.Attr

/-
The first fact of each arm of this table (`ARM.runs_nomm`): `+mink` on the arm's formula in the pill returns what the
Lean evaluator of nomm returns on the arm's nomm.  It follows from the row's check by the theorem of the checker.
Arms: s7/jmp/$+ s7/pole/$+ s5/trim-trace-hints/$/^0/$/^0/$ s5/trim-trace-hints/$/^0/$/^1/$/^0/$ s5/trim-trace-hints/$/^0/$/^1/$ s5/trim-trace-hints/$/^0/$/^2/$/^0/$ s5/trim-trace-hints/$/^0/$/^2/$ s5/trim-trace-hints/$/^0/$ s5/trim-trace-hints/$ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.TrimTraceHints

open Nock

open SkaModel

noncomputable def n0 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 65535) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.nh0475cec5e96d) (Nomm.n0 1))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))) (C (A 0) (A 1)))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 65535) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.nh0475cec5e96d) (Nomm.n0 1))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nhf29e82310efc (C (A 8) (C (C (A 0) (A 30)) Pill.comp.h71fd9e0501bb))) Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))) (C (A 0) (A 1)))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 40415) (C (A 0) (A 32767)))) Pill.nhca755767c4e0)) Pill.comp.hbc3df32630ef))) (Nomm.n0 1)))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nhf29e82310efc (C (A 8) (C (C (A 0) (A 30)) Pill.comp.h71fd9e0501bb))) Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))) (Nomm.n0 1))))))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))) (Nomm.n0 1))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n1 (A 0)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 9).fol) (some (Prod.mk (bellAt store table 9) (Prod.mk none Sock.dunno))))))
noncomputable def n1 : Nomm := (Nomm.cons n0 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 32767) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.nhb302757eb34e) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 1869576053))) (Nomm.n1 (A 0))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n1 (A 0))))))
noncomputable def n2 : Nomm := (Nomm.cons n1 (Nomm.n0 1))
noncomputable def n3 : Nomm := (Nomm.n7 (Nomm.n10 1020 (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7369832)) (Nomm.n0 236)) (Nomm.n6 (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1851876717)) (Nomm.n0 474)) (Nomm.n1 (A 0)) (Nomm.n5 (Nomm.n1 (A 1953460339)) (Nomm.n0 474))) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 268435455) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 2044) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.put.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7632240) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 6) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 11).fol) (some (Prod.mk (bellAt store table 11) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1020)) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n4 (Nomm.n0 28)) (Nomm.cons (Nomm.cons (Nomm.n0 2) (Nomm.n0 58)) (Nomm.n0 119))) (Nomm.n0 3)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno))))))
noncomputable def n4 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 58)) (Nomm.n1 (A 0)) (Nomm.n7 (Nomm.n10 509 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 268435455) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 2045) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.put.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7632240) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 6) (Nomm.n0 244)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 12).fol) (some (Prod.mk (bellAt store table 12) (Prod.mk none Sock.dunno)))))) (Nomm.n10 6 (Nomm.cons (Nomm.n4 (Nomm.n0 28)) (Nomm.cons (Nomm.n0 117) (Nomm.n0 119))) (Nomm.n0 3))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno))))))
noncomputable def n5 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7761773)) (Nomm.n0 236)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7368040)) (Nomm.n0 236)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7102836)) (Nomm.n0 236)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7696741)) (Nomm.n0 236)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7369576)) (Nomm.n0 236)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7365480)) (Nomm.n0 236)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7365736)) (Nomm.n0 236)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6648936)) (Nomm.n0 236)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7369832)) (Nomm.n0 236)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7237475)) (Nomm.n0 236)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6579560)) (Nomm.n0 236)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6648680)) (Nomm.n0 236)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7171433)) (Nomm.n0 236)) (Nomm.n1 (A 0)) (Nomm.n5 (Nomm.n1 (A 6644840)) (Nomm.n0 236)))))))))))))))
noncomputable def n6 : Nomm := (Nomm.n7 (Nomm.n10 508 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 268435455) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 2044) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.gas.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7561575) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 122) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 13).fol) (some (Prod.mk (bellAt store table 13) (Prod.mk none Sock.dunno)))))) (Nomm.n10 27 (Nomm.n0 119) (Nomm.n10 12 (Nomm.n4 (Nomm.n0 28)) (Nomm.n0 3)))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno)))))
noncomputable def n7 : Nomm := (Nomm.n6 n5 (Nomm.n7 (Nomm.n10 27 (Nomm.n0 119) (Nomm.n10 12 (Nomm.n4 (Nomm.n0 28)) (Nomm.n0 3))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno))))) n6)
noncomputable def n8 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6648936)) (Nomm.n0 236)) n4 n7)
noncomputable def n9 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7368040)) (Nomm.n0 236)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7365480)) (Nomm.n0 236)) (Nomm.n1 (A 0)) (Nomm.n5 (Nomm.n1 (A 7369832)) (Nomm.n0 236)))) n3 n8)
noncomputable def n10 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.cons (Nomm.n0 252) (Nomm.n0 12)) (Nomm.n0 1)) n9)
noncomputable def x485 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 7369832)) (C (A 0) (A 236)))) (C (C (A 6) (C (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1851876717)) (C (A 0) (A 474)))) (C (C (A 1) (A 0)) (C (A 5) (C (C (A 1) (A 1953460339)) (C (A 0) (A 474))))))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1)))
noncomputable def x486 : Noun := link_no_info% C (C (A 10) (C (C (A 1020) (C (A 6) (C (C (A 6) x485) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 268435455)))) (C (A 9) (C (A 84) (C (A 10) (C (C (A 6) (C (A 0) (A 2044))) (C (A 0) (A 2)))))))) Pill.comp.hfccb6ab58cc1)) (C (A 0) (A 1020)))))) (C (A 0) (A 1)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 4) (C (A 0) (A 28))) (C (C (C (A 0) (A 2)) (C (A 0) (A 58))) (C (A 0) (A 119))))) (C (A 0) (A 3))))))
noncomputable def x487 : Noun := link_no_info% C (C (A 509) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 268435455)))) (C (A 9) (C (A 340) (C (A 10) (C (C (A 6) (C (A 0) (A 2045))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 6)) (C (A 0) (A 244)))) (C (A 0) (A 2))))))))) (C (A 10) (C (C (A 6) (C (C (A 4) (C (A 0) (A 28))) (C (C (A 0) (A 117)) (C (A 0) (A 119))))) (C (A 0) (A 3))))
noncomputable def x488 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 6579560)) (C (A 0) (A 236)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 6648680)) (C (A 0) (A 236)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7171433)) (C (A 0) (A 236)))) (C (C (A 1) (A 0)) (C (A 5) (C (C (A 1) (A 6644840)) (C (A 0) (A 236)))))))))))
noncomputable def x489 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 7365736)) (C (A 0) (A 236)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 6648936)) (C (A 0) (A 236)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7369832)) (C (A 0) (A 236)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7237475)) (C (A 0) (A 236)))) (C (C (A 1) (A 0)) (C (A 6) x488)))))))))))
noncomputable def x490 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 7102836)) (C (A 0) (A 236)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7696741)) (C (A 0) (A 236)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7369576)) (C (A 0) (A 236)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7365480)) (C (A 0) (A 236)))) (C (C (A 1) (A 0)) (C (A 6) x489)))))))))))
noncomputable def x491 : Noun := link_no_info% C (C (A 6) (C (C (A 5) (C (C (A 1) (A 7761773)) (C (A 0) (A 236)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7368040)) (C (A 0) (A 236)))) (C (C (A 1) (A 0)) (C (A 6) x490))))))) (C (C (A 9) (C (A 2) Pill.nhb1554e455ed1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 508) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 268435455)))) (C (A 9) (C (A 187) (C (A 10) (C (C (A 6) (C (A 0) (A 2044))) (C (A 0) (A 2)))))))) Pill.comp.hfb68a35652b8))) Pill.nhb1554e455ed1)))))
noncomputable def x492 : Noun := link_no_info% C (C (A 6) (C (C (A 5) (C (C (A 1) (A 7368040)) (C (A 0) (A 236)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7365480)) (C (A 0) (A 236)))) (C (C (A 1) (A 0)) (C (A 5) (C (C (A 1) (A 7369832)) (C (A 0) (A 236)))))))))) (C (C (A 7) x486) (C (A 6) (C (C (A 5) (C (C (A 1) (A 6648936)) (C (A 0) (A 236)))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 58)))) (C (C (A 1) (A 0)) (C (A 9) (C (A 2) (C (A 10) x487)))))) (C (A 6) x491)))))
noncomputable def x493 : Noun := link_no_info% C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 4294967295)))) (C (A 9) (C (A 187) (C (A 10) (C (C (A 6) (C (A 0) (A 32764))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (C (A 0) (A 24)) (C (C (A 0) (A 26)) (C (A 1) (A 0))))))) (C (A 0) (A 2)))))))
noncomputable def x494 : Noun := link_no_info% C (C (A 0) (A 16380)) (C (A 6) (C (C (A 3) (C (A 0) (A 13))) (C (C (A 7) (C (C (A 10) (C (C (A 16380) (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 0) (A 24)) (C (A 0) (A 26)))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C x493 (C (A 0) (A 16380)))))) (C (A 0) (A 1)))) Pill.nhb7de75ab941a)) (C (A 0) (A 0)))))
noncomputable def n21 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 536870911) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 4094) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.get.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7628135) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 57) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 14).fol) (some (Prod.mk (bellAt store table 14) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n22 : Nomm := (Nomm.n7 (Nomm.n10 2046 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1073741823) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 8190) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.put.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7632240) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 121) (Nomm.n0 62)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 12).fol) (some (Prod.mk (bellAt store table 12) (Prod.mk none Sock.dunno)))))) (Nomm.n10 6 (Nomm.n0 29) (Nomm.n0 3))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 4).fol) (some (Prod.mk (bellAt store table 4) (Prod.mk none Sock.dunno)))))
noncomputable def n23 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1073741823) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.lent.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1953391980) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 13) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 15).fol) (some (Prod.mk (bellAt store table 15) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1073741823) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.lent.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1953391980) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 62) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 15).fol) (some (Prod.mk (bellAt store table 15) (Prod.mk none Sock.dunno))))))) (Nomm.n7 (Nomm.n10 4092 (Nomm.n7 (Nomm.cons (Nomm.cons (Nomm.n0 5) (Nomm.n0 30)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) x494))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 3).fol) (some (Prod.mk (bellAt store table 3) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 29) (Nomm.n0 3)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 4).fol) (some (Prod.mk (bellAt store table 4) (Prod.mk none Sock.dunno)))))) (Nomm.n0 32764))
noncomputable def n24 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 2)) n22 n23)
noncomputable def n25 : Nomm := (Nomm.n7 n21 n24)
noncomputable def x495 : Noun := link_no_info% C (C (A 2046) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 1073741823)))) (C (A 9) (C (A 340) (C (A 10) (C (C (A 6) (C (A 0) (A 8190))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 121)) (C (A 0) (A 62)))) (C (A 0) (A 2))))))))) (C (A 10) (C (C (A 6) (C (A 0) (A 29))) (C (A 0) (A 3))))
noncomputable def x496 : Noun := link_no_info% C (C (A 5) (C (C (A 8) (C (C (A 9) (C (A 195541) (C (A 0) (A 1073741823)))) Pill.comp.h8316933028a2)) (C (A 8) (C (C (A 9) (C (A 195541) (C (A 0) (A 1073741823)))) Pill.comp.hde8f0ee2c325)))) (C (C (A 7) (C (C (A 10) (C (C (A 4092) (C (A 8) (C (C (C (A 0) (A 5)) (C (A 0) (A 30))) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) x494))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))) (C (A 0) (A 1)))) Pill.nh7fa572d8b8e3)) (C (A 0) (A 32764)))
noncomputable def x497 : Noun := link_no_info% C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 536870911)))) (C (A 9) (C (A 764) (C (A 10) (C (C (A 6) (C (A 0) (A 4094))) (C (A 0) (A 2)))))))) Pill.comp.h0a2180086881)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C (C (A 9) (C (A 2) (C (A 10) x495))) (C (A 6) x496)))))
noncomputable def n29 : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 268435455) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 2044) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.has.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7561576) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n0 124) (Nomm.n0 28))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 16).fol) (some (Prod.mk (bellAt store table 16) (Prod.mk none Sock.dunno)))))) (Nomm.n1 (A 1)) (Nomm.n1 (A 0)))
noncomputable def n30 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 268435455) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 2045) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.get.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7628135) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n0 124) (Nomm.n0 28))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 14).fol) (some (Prod.mk (bellAt store table 14) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n31 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 2)) (Nomm.n1 (A 1)) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 536870911) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 4092) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.has.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7561576) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 13) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 16).fol) (some (Prod.mk (bellAt store table 16) (Prod.mk none Sock.dunno)))))) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))))
noncomputable def n32 : Nomm := (Nomm.n7 n30 n31)
noncomputable def n33 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6648936)) (Nomm.n0 116)) n32 (Nomm.n11d 1936945012 (Nomm.n1 (A 0)) (Nomm.n1 (A 1)) (store.env 18)))
noncomputable def n34 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7368040)) (Nomm.n0 116)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7365480)) (Nomm.n0 116)) (Nomm.n1 (A 0)) (Nomm.n5 (Nomm.n1 (A 7369832)) (Nomm.n0 116)))) n29 n33)
noncomputable def n35 : Nomm := (Nomm.n6 n34 (Nomm.n0 2) (Nomm.cons (Nomm.n0 58) (Nomm.n0 2)))
noncomputable def n36 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n4 (Nomm.n0 12)) (Nomm.n0 27)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 5).fol) (some (Prod.mk (bellAt store table 5) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) n35)
noncomputable def x498 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 7369578)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 6714218)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7237476)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 11) (C (C (A 1936945012) (C (A 5) (C (C (A 1) (A 7171938)) (C (A 0) (A 2))))) (C (A 1) (A 0)))))))))))
noncomputable def x499 : Noun := link_no_info% C (C (C (A 0) (A 14)) (C (C (A 0) (A 15)) (C (A 1) (A 0)))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7368552)) (C (A 0) (A 2)))) (C (C (C (A 0) (A 3)) (C (A 1) (A 0))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7368042)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 6712682)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 6) x498))))))))))
noncomputable def x500 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 7434597)) (C (A 0) (A 2)))) (C (C (C (A 0) (A 30)) (C (C (A 0) (A 31)) (C (A 1) (A 0)))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7238242)) (C (A 0) (A 2)))) (C (C (C (A 0) (A 14)) (C (C (A 0) (A 15)) (C (A 1) (A 0)))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 8024674)) (C (A 0) (A 2)))) x499))))))
noncomputable def n40 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 8388607) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 508) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 15)) (C (C (A 0) (A 0)) (C (C (A 0) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 1) (C (A 6) x239)) (C (A 9) (C (A 2) (C (A 0) (A 1))))))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7238261) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 0) (C (A 7171938) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) x35)) (Nomm.n0 1)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 18).fol) (some (Prod.mk (bellAt store table 18) (Prod.mk none Sock.dunno))))))
noncomputable def n41 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 8388607) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 62) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.get.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7628135) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 28) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 14).fol) (some (Prod.mk (bellAt store table 14) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n42 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 16777215) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 1020) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.got.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 60) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 19).fol) (some (Prod.mk (bellAt store table 19) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n43 : Nomm := (Nomm.n10 508 (Nomm.n6 (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 8024674)) (Nomm.n0 118)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7368552)) (Nomm.n0 118)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7434597)) (Nomm.n0 118)) (Nomm.n1 (A 0)) (Nomm.n5 (Nomm.n1 (A 7433315)) (Nomm.n0 118))))) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 134217727) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 1020) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.gas.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7561575) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 6) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 13).fol) (some (Prod.mk (bellAt store table 13) (Prod.mk none Sock.dunno)))))) (Nomm.n0 508)) (Nomm.n0 1))
noncomputable def n44 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 8191) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 7171938) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 7) (C (C (A 0) (A 6)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7433315)) (C (A 0) (A 2)))) (C (C (C (A 0) (A 14)) (C (C (A 0) (A 15)) (C (A 1) (A 0)))) (C (A 6) x500))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 123) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 6) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7433315)) (Nomm.n0 2)) (Nomm.cons (Nomm.n0 14) (Nomm.cons (Nomm.n0 15) (Nomm.n1 (A 0)))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7434597)) (Nomm.n0 2)) (Nomm.cons (Nomm.n0 30) (Nomm.cons (Nomm.n0 31) (Nomm.n1 (A 0)))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7238242)) (Nomm.n0 2)) (Nomm.cons (Nomm.n0 14) (Nomm.cons (Nomm.n0 15) (Nomm.n1 (A 0)))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 8024674)) (Nomm.n0 2)) (Nomm.cons (Nomm.n0 14) (Nomm.cons (Nomm.n0 15) (Nomm.n1 (A 0)))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7368552)) (Nomm.n0 2)) (Nomm.cons (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7368042)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6712682)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7369578)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6714218)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7237476)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (Nomm.n11d 1936945012 (Nomm.n5 (Nomm.n1 (A 7171938)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (store.env 0)))))))))))))))) (Nomm.n0 1))
noncomputable def n45 : Nomm := (Nomm.n7 n44 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 30) (C (A 0) (A 2046))) (C (A 10) (C (C (A 14) (C (C (A 0) (A 2044)) (C (A 0) (A 2045)))) (C (A 10) (C (C (A 6) (C (A 0) (A 1021))) (C (A 0) (A 127)))))))))) x497)))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 4).fol) (some (Prod.mk (bellAt store table 4) (Prod.mk none Sock.dunno)))))))
noncomputable def n46 : Nomm := (Nomm.n7 n43 n45)
noncomputable def n47 : Nomm := (Nomm.n7 (Nomm.n10 509 (Nomm.n0 55) (Nomm.n0 1)) n46)
noncomputable def n48 : Nomm := (Nomm.n7 (Nomm.n10 508 (Nomm.n0 54) (Nomm.n0 1)) n47)
noncomputable def n49 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 10) (Nomm.n0 1)) n48)
noncomputable def n50 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 2)) (Nomm.n0 2044) n49)
noncomputable def n51 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n0 13) (Nomm.n0 10))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 27)))) (C (C (C (A 1) (A 0)) (C (C (A 0) (A 26)) (C (C (A 0) (A 508)) (C (A 0) (A 509))))) (C (A 8) (C (C (C (A 0) (A 252)) (C (A 0) (A 12))) (C (A 6) x492))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1)) n50)
noncomputable def n52 : Nomm := (Nomm.n7 n42 n51)
noncomputable def n53 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 2)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 29) (Nomm.n0 3)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 7).fol) (some (Prod.mk (bellAt store table 7) (Prod.mk none Sock.dunno))))) n52)
noncomputable def n54 : Nomm := (Nomm.n7 n41 n53)

attribute [link_gen] n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n21 n22 n23 n24 n25 n29 n30 n31 n32
attribute [link_gen] n33 n34 n35 n36 n40 n41 n42 n43 n44 n45 n46 n47 n48 n49 n50 n51 n52 n53 n54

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
noncomputable def formula0 : Noun := (C (A 8) (C x138 Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell0_formula : (bellAt store table 0).fol = formula0 := by kernel_rfl

/-- the formula of row 9: None -/
noncomputable def formula9 : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell9_formula : (bellAt store table 9).fol = formula9 := by kernel_rfl

/-- The row of `s7/pole/$`. -/
noncomputable abbrev «s7/pole/$».row : Row := row1

theorem «s7/pole/$».row_at : table.get 1 = some «s7/pole/$».row := by kernel_rfl

/-- The nomm of `s7/pole/$`, as the dump has it. -/
noncomputable def «s7/pole/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.cons (Nomm.n1 (A 7172963)) (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1) (A 0)) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ident_mold.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n1 (C (C (A 1) (A 0)) (C (A 0) (A 0)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 10).fol) (some (Prod.mk (bellAt store table 10) (Prod.mk none Sock.dunno)))))) (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 32767) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.nhb302757eb34e) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 1702000245))) (Nomm.n1 (A 0))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n1 (A 0))))) (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 32767) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.nhb302757eb34e) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 1702000245))) (Nomm.n1 (A 0))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n1 (A 0))))) (Nomm.n1 (A 0)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n5 (Nomm.n1 (C (A 7172963) (C (C (C (A 1) (A 0)) (C (A 0) (A 0))) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 2)) (Nomm.n0 1)) (Nomm.n0 6)))

theorem «s7/pole/$».nomm_eq : nommOf store table «s7/pole/$».row.c = «s7/pole/$».nomm := by kernel_rfl

/-- **The first fact of `s7/pole/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s7/pole/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s7/pole/$».row.k x) :
    minkR lib gul t x (store.env «s7/pole/$».row.f) = nommG lib gul t x «s7/pole/$».nomm :=
  «s7/pole/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s7/pole/$».row_at row1_checked gul t hx

/-- the formula of row 1: s7/pole/$ -/
noncomputable def formula1 : Noun := (C (A 8) x154)

@[link_gen] theorem bell1_formula : (bellAt store table 1).fol = formula1 := by kernel_rfl

/-- the formula of row 10: s9/bell/$ -/
noncomputable def formula10 : Noun := Pill.ident_mold.battery

@[link_gen] theorem bell10_formula : (bellAt store table 10).fol = formula10 := by kernel_rfl

/-- The row of `s5/trim-trace-hints/$/^0/$/^0/$`. -/
noncomputable abbrev «s5/trim-trace-hints/$/^0/$/^0/$».row : Row := row2

theorem «s5/trim-trace-hints/$/^0/$/^0/$».row_at : table.get 2 = some «s5/trim-trace-hints/$/^0/$/^0/$».row := by kernel_rfl

/-- The nomm of `s5/trim-trace-hints/$/^0/$/^0/$`, as the dump has it. -/
noncomputable def «s5/trim-trace-hints/$/^0/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 27)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n0 26) (Nomm.cons (Nomm.n0 508) (Nomm.n0 509)))) n10)

theorem «s5/trim-trace-hints/$/^0/$/^0/$».nomm_eq : nommOf store table «s5/trim-trace-hints/$/^0/$/^0/$».row.c = «s5/trim-trace-hints/$/^0/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s5/trim-trace-hints/$/^0/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/trim-trace-hints/$/^0/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/trim-trace-hints/$/^0/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s5/trim-trace-hints/$/^0/$/^0/$».row.f) = nommG lib gul t x «s5/trim-trace-hints/$/^0/$/^0/$».nomm :=
  «s5/trim-trace-hints/$/^0/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/trim-trace-hints/$/^0/$/^0/$».row_at row2_checked gul t hx

/-- the formula of row 2: s5/trim-trace-hints/$/^0/$/^0/$ -/
noncomputable def formula2 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 27)))) (C (C (C (A 1) (A 0)) (C (C (A 0) (A 26)) (C (C (A 0) (A 508)) (C (A 0) (A 509))))) (C (A 8) (C (C (C (A 0) (A 252)) (C (A 0) (A 12))) (C (A 6) x492))))))

@[link_gen] theorem bell2_formula : (bellAt store table 2).fol = formula2 := by kernel_rfl

/-- the formula of row 11: None -/
noncomputable def formula11 : Noun := Pill.in.put.battery

@[link_gen] theorem bell11_formula : (bellAt store table 11).fol = formula11 := by kernel_rfl

/-- the formula of row 12: None -/
noncomputable def formula12 : Noun := Pill.by.put.battery

@[link_gen] theorem bell12_formula : (bellAt store table 12).fol = formula12 := by kernel_rfl

/-- the formula of row 13: None -/
noncomputable def formula13 : Noun := Pill.in.gas.battery

@[link_gen] theorem bell13_formula : (bellAt store table 13).fol = formula13 := by kernel_rfl

/-- The row of `s5/trim-trace-hints/$/^0/$/^1/$/^0/$`. -/
noncomputable abbrev «s5/trim-trace-hints/$/^0/$/^1/$/^0/$».row : Row := row3

theorem «s5/trim-trace-hints/$/^0/$/^1/$/^0/$».row_at : table.get 3 = some «s5/trim-trace-hints/$/^0/$/^1/$/^0/$».row := by kernel_rfl

/-- The nomm of `s5/trim-trace-hints/$/^0/$/^1/$/^0/$`, as the dump has it. -/
noncomputable def «s5/trim-trace-hints/$/^0/$/^1/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 12)) (Nomm.n0 16380) (Nomm.n6 (Nomm.n3 (Nomm.n0 13)) (Nomm.n7 (Nomm.n10 16380 (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n0 24) (Nomm.n0 26)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4294967295) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 32764) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.gas.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7561575) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n0 24) (Nomm.cons (Nomm.n0 26) (Nomm.n1 (A 0))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 13).fol) (some (Prod.mk (bellAt store table 13) (Prod.mk none Sock.dunno)))))) (Nomm.n0 16380)) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 25) (Nomm.n0 27)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 3).fol) (some (Prod.mk (bellAt store table 3) (Prod.mk none Sock.dunno)))))) (Nomm.n0 0)))

theorem «s5/trim-trace-hints/$/^0/$/^1/$/^0/$».nomm_eq : nommOf store table «s5/trim-trace-hints/$/^0/$/^1/$/^0/$».row.c = «s5/trim-trace-hints/$/^0/$/^1/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s5/trim-trace-hints/$/^0/$/^1/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/trim-trace-hints/$/^0/$/^1/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/trim-trace-hints/$/^0/$/^1/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s5/trim-trace-hints/$/^0/$/^1/$/^0/$».row.f) = nommG lib gul t x «s5/trim-trace-hints/$/^0/$/^1/$/^0/$».nomm :=
  «s5/trim-trace-hints/$/^0/$/^1/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/trim-trace-hints/$/^0/$/^1/$/^0/$».row_at row3_checked gul t hx

/-- the formula of row 3: s5/trim-trace-hints/$/^0/$/^1/$/^0/$ -/
noncomputable def formula3 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) x494))

@[link_gen] theorem bell3_formula : (bellAt store table 3).fol = formula3 := by kernel_rfl

/-- The row of `s5/trim-trace-hints/$/^0/$/^1/$`. -/
noncomputable abbrev «s5/trim-trace-hints/$/^0/$/^1/$».row : Row := row4

theorem «s5/trim-trace-hints/$/^0/$/^1/$».row_at : table.get 4 = some «s5/trim-trace-hints/$/^0/$/^1/$».row := by kernel_rfl

/-- The nomm of `s5/trim-trace-hints/$/^0/$/^1/$`, as the dump has it. -/
noncomputable def «s5/trim-trace-hints/$/^0/$/^1/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 6)) (Nomm.n7 (Nomm.n10 30 (Nomm.n0 2046) (Nomm.n10 14 (Nomm.cons (Nomm.n0 2044) (Nomm.n0 2045)) (Nomm.n10 6 (Nomm.n0 1021) (Nomm.n0 127)))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 7).fol) (some (Prod.mk (bellAt store table 7) (Prod.mk none Sock.dunno))))) n25)

theorem «s5/trim-trace-hints/$/^0/$/^1/$».nomm_eq : nommOf store table «s5/trim-trace-hints/$/^0/$/^1/$».row.c = «s5/trim-trace-hints/$/^0/$/^1/$».nomm := by kernel_rfl

/-- **The first fact of `s5/trim-trace-hints/$/^0/$/^1/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/trim-trace-hints/$/^0/$/^1/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/trim-trace-hints/$/^0/$/^1/$».row.k x) :
    minkR lib gul t x (store.env «s5/trim-trace-hints/$/^0/$/^1/$».row.f) = nommG lib gul t x «s5/trim-trace-hints/$/^0/$/^1/$».nomm :=
  «s5/trim-trace-hints/$/^0/$/^1/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/trim-trace-hints/$/^0/$/^1/$».row_at row4_checked gul t hx

/-- the formula of row 4: s5/trim-trace-hints/$/^0/$/^1/$ -/
noncomputable def formula4 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 30) (C (A 0) (A 2046))) (C (A 10) (C (C (A 14) (C (C (A 0) (A 2044)) (C (A 0) (A 2045)))) (C (A 10) (C (C (A 6) (C (A 0) (A 1021))) (C (A 0) (A 127)))))))))) x497)))

@[link_gen] theorem bell4_formula : (bellAt store table 4).fol = formula4 := by kernel_rfl

/-- the formula of row 7: s5/trim-trace-hints/$/^0/$ -/
noncomputable def formula7 : Noun := (C (A 6) (C Pill.comp.ha5658211f050 (C (C (A 8) x36) (C (A 8) x37))))

@[link_gen] theorem bell7_formula : (bellAt store table 7).fol = formula7 := by kernel_rfl

/-- the formula of row 14: None -/
noncomputable def formula14 : Noun := Pill.by.get.battery

@[link_gen] theorem bell14_formula : (bellAt store table 14).fol = formula14 := by kernel_rfl

/-- the formula of row 15: s15/lent/$ -/
noncomputable def formula15 : Noun := Pill.lent.battery

@[link_gen] theorem bell15_formula : (bellAt store table 15).fol = formula15 := by kernel_rfl

/-- The row of `s5/trim-trace-hints/$/^0/$/^2/$/^0/$`. -/
noncomputable abbrev «s5/trim-trace-hints/$/^0/$/^2/$/^0/$».row : Row := row5

theorem «s5/trim-trace-hints/$/^0/$/^2/$/^0/$».row_at : table.get 5 = some «s5/trim-trace-hints/$/^0/$/^2/$/^0/$».row := by kernel_rfl

/-- The nomm of `s5/trim-trace-hints/$/^0/$/^2/$/^0/$`, as the dump has it. -/
noncomputable def «s5/trim-trace-hints/$/^0/$/^2/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 13)) (Nomm.n1 (A 0)) n36)

theorem «s5/trim-trace-hints/$/^0/$/^2/$/^0/$».nomm_eq : nommOf store table «s5/trim-trace-hints/$/^0/$/^2/$/^0/$».row.c = «s5/trim-trace-hints/$/^0/$/^2/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s5/trim-trace-hints/$/^0/$/^2/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/trim-trace-hints/$/^0/$/^2/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/trim-trace-hints/$/^0/$/^2/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s5/trim-trace-hints/$/^0/$/^2/$/^0/$».row.f) = nommG lib gul t x «s5/trim-trace-hints/$/^0/$/^2/$/^0/$».nomm :=
  «s5/trim-trace-hints/$/^0/$/^2/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/trim-trace-hints/$/^0/$/^2/$/^0/$».row_at row5_checked gul t hx

/-- the formula of row 5: s5/trim-trace-hints/$/^0/$/^2/$/^0/$ -/
noncomputable def formula5 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 13)))) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 4) (C (A 0) (A 12))) (C (A 0) (A 27)))) (C (A 0) (A 1)))))) (C (A 6) (C (C (A 6) x33) (C (C (A 0) (A 2)) (C (C (A 0) (A 58)) (C (A 0) (A 2)))))))))))

@[link_gen] theorem bell5_formula : (bellAt store table 5).fol = formula5 := by kernel_rfl

/-- the formula of row 16: None -/
noncomputable def formula16 : Noun := Pill.in.has.battery

@[link_gen] theorem bell16_formula : (bellAt store table 16).fol = formula16 := by kernel_rfl

/-- The row of `s5/trim-trace-hints/$/^0/$/^2/$`. -/
noncomputable abbrev «s5/trim-trace-hints/$/^0/$/^2/$».row : Row := row6

theorem «s5/trim-trace-hints/$/^0/$/^2/$».row_at : table.get 6 = some «s5/trim-trace-hints/$/^0/$/^2/$».row := by kernel_rfl

/-- The nomm of `s5/trim-trace-hints/$/^0/$/^2/$`, as the dump has it. -/
noncomputable def «s5/trim-trace-hints/$/^0/$/^2/$».nomm : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 33554431) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 254) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.has.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7561576) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 28) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 17).fol) (some (Prod.mk (bellAt store table 17) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.cons (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 54)) (Nomm.n0 1)) (Nomm.n10 6 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 13)))) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 4) (C (A 0) (A 12))) (C (A 0) (A 27)))) (C (A 0) (A 1)))))) (C (A 6) (C (C (A 6) x33) (C (C (A 0) (A 2)) (C (C (A 0) (A 58)) (C (A 0) (A 2)))))))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 5).fol) (some (Prod.mk (bellAt store table 5) (Prod.mk none Sock.dunno)))))) (Nomm.n0 29))) (Nomm.n0 13))

theorem «s5/trim-trace-hints/$/^0/$/^2/$».nomm_eq : nommOf store table «s5/trim-trace-hints/$/^0/$/^2/$».row.c = «s5/trim-trace-hints/$/^0/$/^2/$».nomm := by kernel_rfl

/-- **The first fact of `s5/trim-trace-hints/$/^0/$/^2/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/trim-trace-hints/$/^0/$/^2/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/trim-trace-hints/$/^0/$/^2/$».row.k x) :
    minkR lib gul t x (store.env «s5/trim-trace-hints/$/^0/$/^2/$».row.f) = nommG lib gul t x «s5/trim-trace-hints/$/^0/$/^2/$».nomm :=
  «s5/trim-trace-hints/$/^0/$/^2/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/trim-trace-hints/$/^0/$/^2/$».row_at row6_checked gul t hx

/-- the formula of row 6: s5/trim-trace-hints/$/^0/$/^2/$ -/
noncomputable def formula6 : Noun := (C (A 6) x35)

@[link_gen] theorem bell6_formula : (bellAt store table 6).fol = formula6 := by kernel_rfl

/-- the formula of row 17: None -/
noncomputable def formula17 : Noun := Pill.by.has.battery

@[link_gen] theorem bell17_formula : (bellAt store table 17).fol = formula17 := by kernel_rfl

/-- The row of `s5/trim-trace-hints/$/^0/$`. -/
noncomputable abbrev «s5/trim-trace-hints/$/^0/$».row : Row := row7

theorem «s5/trim-trace-hints/$/^0/$».row_at : table.get 7 = some «s5/trim-trace-hints/$/^0/$».row := by kernel_rfl

/-- The nomm of `s5/trim-trace-hints/$/^0/$`, as the dump has it. -/
noncomputable def «s5/trim-trace-hints/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) n40 n54)

theorem «s5/trim-trace-hints/$/^0/$».nomm_eq : nommOf store table «s5/trim-trace-hints/$/^0/$».row.c = «s5/trim-trace-hints/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s5/trim-trace-hints/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/trim-trace-hints/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/trim-trace-hints/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s5/trim-trace-hints/$/^0/$».row.f) = nommG lib gul t x «s5/trim-trace-hints/$/^0/$».nomm :=
  «s5/trim-trace-hints/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/trim-trace-hints/$/^0/$».row_at row7_checked gul t hx

/-- the formula of row 18: None -/
noncomputable def formula18 : Noun := (C (A 8) (C (C (A 1) (C (A 6) x239)) (C (A 9) (C (A 2) (C (A 0) (A 1))))))

@[link_gen] theorem bell18_formula : (bellAt store table 18).fol = formula18 := by kernel_rfl

/-- the formula of row 19: None -/
noncomputable def formula19 : Noun := Pill.by.got.battery

@[link_gen] theorem bell19_formula : (bellAt store table 19).fol = formula19 := by kernel_rfl

/-- The row of `s5/trim-trace-hints/$`. -/
noncomputable abbrev «s5/trim-trace-hints/$».row : Row := row8

theorem «s5/trim-trace-hints/$».row_at : table.get 8 = some «s5/trim-trace-hints/$».row := by kernel_rfl

/-- The nomm of `s5/trim-trace-hints/$`, as the dump has it. -/
noncomputable def «s5/trim-trace-hints/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 524287) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.put.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7632240) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 12).fol) (some (Prod.mk (bellAt store table 12) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 61) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C Pill.comp.ha5658211f050 (C (C (A 8) x36) (C (A 8) x37))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 7).fol) (some (Prod.mk (bellAt store table 7) (Prod.mk none Sock.dunno))))))))))

theorem «s5/trim-trace-hints/$».nomm_eq : nommOf store table «s5/trim-trace-hints/$».row.c = «s5/trim-trace-hints/$».nomm := by kernel_rfl

/-- **The first fact of `s5/trim-trace-hints/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/trim-trace-hints/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/trim-trace-hints/$».row.k x) :
    minkR lib gul t x (store.env «s5/trim-trace-hints/$».row.f) = nommG lib gul t x «s5/trim-trace-hints/$».nomm :=
  «s5/trim-trace-hints/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/trim-trace-hints/$».row_at row8_checked gul t hx

/-- the formula of row 8: s5/trim-trace-hints/$ -/
noncomputable def formula8 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x38)))

@[link_gen] theorem bell8_formula : (bellAt store table 8).fol = formula8 := by kernel_rfl

/-- The row of `row9/`. -/
noncomputable abbrev «row9/».row : Row := row9

theorem «row9/».row_at : table.get 9 = some «row9/».row := by kernel_rfl

/-- The nomm of `row9/`, as the dump has it. -/
noncomputable def «row9/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row9/».nomm_eq : nommOf store table «row9/».row.c = «row9/».nomm := by kernel_rfl

/-- **The first fact of `row9/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row9/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row9/».row.k x) :
    minkR lib gul t x (store.env «row9/».row.f) = nommG lib gul t x «row9/».nomm :=
  «row9/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row9/».row_at row9_checked gul t hx

end Gen.TrimTraceHints
end Link
end Formalization
