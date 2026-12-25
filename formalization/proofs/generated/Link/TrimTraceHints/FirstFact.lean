import proofs.generated.Link.TrimTraceHints.Checked
import proofs.Link.Checker.Attr

/-
The first fact of each arm of this table (`ARM.runs_nomm`): `+mink` on the arm's formula in the pill returns what the
Lean evaluator of nomm returns on the arm's nomm.  It follows from the row's check by the theorem of the checker.
Arms: s7/jmp/$+ s7/pole/$+ s5/trim-trace-hints/$/^3/$ s5/trim-trace-hints/$/^2/$/^0/$ s5/trim-trace-hints/$/^2/$ s5/trim-trace-hints/$/^5/$/^0/$ s5/trim-trace-hints/$/^5/$ s5/trim-trace-hints/$/^4/$/^0/$ s5/trim-trace-hints/$/^4/$/^1/$ s5/trim-trace-hints/$/^4/$ s5/trim-trace-hints/$/^1/$/^1/$/^0/$ s5/trim-trace-hints/$/^1/$/^0/$ s5/trim-trace-hints/$/^1/$/^1/$ s5/trim-trace-hints/$/^1/$/^2/$ s5/trim-trace-hints/$/^1/$/^3/$ s5/trim-trace-hints/$/^1/$ s5/trim-trace-hints/$ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.TrimTraceHints

open Nock

open SkaModel

noncomputable def n0 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 65535) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.nh0475cec5e96d) (Nomm.n0 1))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))) (C (A 0) (A 1)))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 65535) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.nh0475cec5e96d) (Nomm.n0 1))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nhf29e82310efc (C (A 8) (C (C (A 0) (A 30)) Pill.comp.h71fd9e0501bb))) Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))) (C (A 0) (A 1)))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 40415) (C (A 0) (A 32767)))) Pill.nhca755767c4e0)) Pill.comp.hbc3df32630ef))) (Nomm.n0 1)))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nhf29e82310efc (C (A 8) (C (C (A 0) (A 30)) Pill.comp.h71fd9e0501bb))) Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))) (Nomm.n0 1))))))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))) (Nomm.n0 1))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n1 (A 0)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 17).fol) (some (Prod.mk (bellAt store table 17) (Prod.mk none Sock.dunno))))))
noncomputable def n1 : Nomm := (Nomm.cons n0 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 32767) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.nhb302757eb34e) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 1869576053))) (Nomm.n1 (A 0))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n1 (A 0))))))
noncomputable def n2 : Nomm := (Nomm.cons n1 (Nomm.n0 1))
noncomputable def x497 : Noun := link_no_info% C (C (C (A 6) (C (C (A 5) (C (C (A 0) (A 12)) (C (A 1) (A 7761773)))) (C (C (A 1) (A 7761773)) (C (A 0) (A 0))))) Pill.nhb2971c449483) (C (A 6) (C (C (A 5) (C (C (A 1) (A 6516329)) (C (A 0) (A 12)))) (C (C (C (A 6) (C (C (A 5) (C (C (A 0) (A 12)) (C (A 1) (A 6516329)))) (C (C (A 1) (A 6516329)) (C (A 0) (A 0))))) Pill.nhb2971c449483) (C (A 6) Pill.nh0cb7cf2da088))))
noncomputable def x498 : Noun := link_no_info% C (C (A 6) (C (C (A 5) (C (C (A 1) (A 7171433)) (C (A 0) (A 12)))) (C (C (C (A 6) (C (C (A 5) (C (C (A 0) (A 12)) (C (A 1) (A 7171433)))) (C (C (A 1) (A 7171433)) (C (A 0) (A 0))))) (C (C (A 0) (A 26)) Pill.nh0d0d3c160c95)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7761773)) (C (A 0) (A 12)))) x497))))) Pill.comp.hbc3df32630ef
noncomputable def n5 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n5 (Nomm.n1 (A 7368040)) (Nomm.n0 12)) (Nomm.n1 (A 1))) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n1 (A 491327481188)) (Nomm.cons (Nomm.n0 26) (Nomm.cons (Nomm.n0 54) (Nomm.n0 55)))))) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n5 (Nomm.n1 (A 6647144)) (Nomm.n0 12)) (Nomm.n1 (A 1))) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n1 (A 1)) (Nomm.cons (Nomm.n1 (A 491327481188)) (Nomm.cons (Nomm.n0 26) (Nomm.cons (Nomm.n0 54) (Nomm.n0 55)))))) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n5 (Nomm.n1 (A 7365480)) (Nomm.n0 12)) (Nomm.n1 (A 1))) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n1 (A 500152823659)) (Nomm.cons (Nomm.n0 26) (Nomm.n0 27))))) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n5 (Nomm.n1 (A 6644584)) (Nomm.n0 12)) (Nomm.n1 (A 1))) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n1 (A 1)) (Nomm.cons (Nomm.n1 (A 500152823659)) (Nomm.cons (Nomm.n0 26) (Nomm.n0 27))))) (Nomm.n11d 1936945012 (Nomm.n1 (A 0)) (Nomm.n1 (A 0)) (store.env 0))))))
noncomputable def n6 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6644840)) (Nomm.n0 12)) (Nomm.n6 (Nomm.n3 (Nomm.n0 13)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1851876717)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n5 (Nomm.n1 (A 1953460339)) (Nomm.n0 26))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n1 (A 1)) (Nomm.cons (Nomm.n1 (A 1702194275)) (Nomm.cons (Nomm.n0 26) (Nomm.n0 54))))) n5)
noncomputable def n7 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7365736)) (Nomm.n0 12)) (Nomm.n6 (Nomm.n3 (Nomm.n0 13)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1851876717)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n5 (Nomm.n1 (A 1953460339)) (Nomm.n0 26))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n1 (A 1702194275)) (Nomm.cons (Nomm.n0 26) (Nomm.n0 54))))) n6)
noncomputable def n8 : Nomm := (Nomm.n7 (Nomm.n0 1) n7)
noncomputable def n9 : Nomm := (Nomm.n7 (Nomm.n10 6 (Nomm.n0 28) (Nomm.n0 2)) n8)
noncomputable def n10 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 126) (Nomm.n0 1)) n9)
noncomputable def n11 : Nomm := (Nomm.cons n10 (Nomm.n0 1))
noncomputable def n12 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 2)) (Nomm.n0 29) (Nomm.n6 (Nomm.n0 10) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 67108863) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 61) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.put.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7632240) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 27) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 20).fol) (some (Prod.mk (bellAt store table 20) (Prod.mk none Sock.dunno)))))) (Nomm.n0 29)))
noncomputable def n13 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n5 (Nomm.n1 (A 7368040)) (Nomm.n0 12)) (Nomm.n1 (A 1))) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n1 (A 491327481188)) (Nomm.cons (Nomm.n0 26) (Nomm.cons (Nomm.n0 54) (Nomm.n0 55)))))) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n5 (Nomm.n1 (A 6647144)) (Nomm.n0 12)) (Nomm.n1 (A 1))) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n1 (A 1)) (Nomm.cons (Nomm.n1 (A 491327481188)) (Nomm.cons (Nomm.n0 26) (Nomm.cons (Nomm.n0 54) (Nomm.n0 55)))))) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n5 (Nomm.n1 (A 7365480)) (Nomm.n0 12)) (Nomm.n1 (A 1))) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n1 (A 500152823659)) (Nomm.cons (Nomm.n0 26) (Nomm.n0 27))))) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n5 (Nomm.n1 (A 6644584)) (Nomm.n0 12)) (Nomm.n1 (A 1))) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n1 (A 1)) (Nomm.cons (Nomm.n1 (A 500152823659)) (Nomm.cons (Nomm.n0 26) (Nomm.n0 27))))) (Nomm.n11d 1936945012 (Nomm.n1 (A 0)) (Nomm.n1 (A 0)) (store.env 0))))))
noncomputable def n14 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6644840)) (Nomm.n0 12)) (Nomm.n6 (Nomm.n3 (Nomm.n0 13)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1851876717)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n5 (Nomm.n1 (A 1953460339)) (Nomm.n0 26))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n1 (A 1)) (Nomm.cons (Nomm.n1 (A 1702194275)) (Nomm.cons (Nomm.n0 26) (Nomm.n0 54))))) n13)
noncomputable def n15 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7365736)) (Nomm.n0 12)) (Nomm.n6 (Nomm.n3 (Nomm.n0 13)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1851876717)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n5 (Nomm.n1 (A 1953460339)) (Nomm.n0 26))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n1 (A 1702194275)) (Nomm.cons (Nomm.n0 26) (Nomm.n0 54))))) n14)
noncomputable def n16 : Nomm := (Nomm.n7 (Nomm.n0 1) n15)
noncomputable def n17 : Nomm := (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) n16)
noncomputable def n18 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 1022) (Nomm.n0 1)) n17)
noncomputable def n19 : Nomm := (Nomm.cons n18 (Nomm.n0 1))
noncomputable def x499 : Noun := link_no_info% C (C (A 0) (A 58)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C Pill.comp.hd6e6363b4320 (C (C (A 1) (C (A 8) (C (C (A 8) (C (C (A 0) (A 1022)) Pill.comp.hc5808a113229)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C (C (A 1) (A 1)) (C (A 8) (C (C (A 0) (A 254)) Pill.nh65c492622572)))))))) (C (A 0) (A 1)))))))
noncomputable def n21 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n5 (Nomm.n1 (A 7368040)) (Nomm.n0 12)) (Nomm.n1 (A 1))) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n1 (A 491327481188)) (Nomm.cons (Nomm.n0 26) (Nomm.cons (Nomm.n0 54) (Nomm.n0 55)))))) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n5 (Nomm.n1 (A 6647144)) (Nomm.n0 12)) (Nomm.n1 (A 1))) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n1 (A 1)) (Nomm.cons (Nomm.n1 (A 491327481188)) (Nomm.cons (Nomm.n0 26) (Nomm.cons (Nomm.n0 54) (Nomm.n0 55)))))) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n5 (Nomm.n1 (A 7365480)) (Nomm.n0 12)) (Nomm.n1 (A 1))) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n1 (A 500152823659)) (Nomm.cons (Nomm.n0 26) (Nomm.n0 27))))) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n5 (Nomm.n1 (A 6644584)) (Nomm.n0 12)) (Nomm.n1 (A 1))) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n1 (A 1)) (Nomm.cons (Nomm.n1 (A 500152823659)) (Nomm.cons (Nomm.n0 26) (Nomm.n0 27))))) (Nomm.n11d 1936945012 (Nomm.n1 (A 0)) (Nomm.n1 (A 0)) (store.env 0))))))
noncomputable def n22 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6644840)) (Nomm.n0 12)) (Nomm.n6 (Nomm.n3 (Nomm.n0 13)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1851876717)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n5 (Nomm.n1 (A 1953460339)) (Nomm.n0 26))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n1 (A 1)) (Nomm.cons (Nomm.n1 (A 1702194275)) (Nomm.cons (Nomm.n0 26) (Nomm.n0 54))))) n21)
noncomputable def n23 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7365736)) (Nomm.n0 12)) (Nomm.n6 (Nomm.n3 (Nomm.n0 13)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1851876717)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n5 (Nomm.n1 (A 1953460339)) (Nomm.n0 26))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n1 (A 1702194275)) (Nomm.cons (Nomm.n0 26) (Nomm.n0 54))))) n22)
noncomputable def n24 : Nomm := (Nomm.n7 (Nomm.n0 1) n23)
noncomputable def n25 : Nomm := (Nomm.n7 (Nomm.n10 6 (Nomm.n0 58) (Nomm.n0 2)) n24)
noncomputable def n26 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 2046) (Nomm.n0 1)) n25)
noncomputable def n27 : Nomm := (Nomm.cons n26 (Nomm.n0 1))
noncomputable def n28 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 2)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 58)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7365736)) (Nomm.n0 116)) (Nomm.n6 (Nomm.n3 (Nomm.n0 117)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1802401128)) (Nomm.n0 234)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1684955496)) (Nomm.n0 234)) (Nomm.n1 (A 0)) (Nomm.n5 (Nomm.n1 (A 1702063980)) (Nomm.n0 234)))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (C (A 0) (C (A 0) (A 0)))) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 58)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6644840)) (Nomm.n0 116)) (Nomm.n6 (Nomm.n3 (Nomm.n0 117)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1802401128)) (Nomm.n0 234)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1684955496)) (Nomm.n0 234)) (Nomm.n1 (A 0)) (Nomm.n5 (Nomm.n1 (A 1702063980)) (Nomm.n0 234)))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (C (A 0) (C (A 1) (A 0)))) (Nomm.n11d 1936945012 (Nomm.n1 (A 0)) (Nomm.n1 (A 0)) (store.env 0)))) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n0 10) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n0 510) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 27) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno)))))) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 11)) (Nomm.n1 (A 0))))))
noncomputable def n29 : Nomm := (Nomm.n7 n27 n28)
noncomputable def n30 : Nomm := (Nomm.cons n29 (Nomm.n0 1))
noncomputable def n31 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 2)) (Nomm.n7 (Nomm.n10 13 (Nomm.n0 59) (Nomm.n0 3)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 7).fol) (some (Prod.mk (bellAt store table 7) (Prod.mk none Sock.dunno))))) (Nomm.n6 (Nomm.n0 10) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.cons (Nomm.n0 11) (Nomm.n0 28)) (Nomm.n0 59)) (Nomm.n0 3)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 7).fol) (some (Prod.mk (bellAt store table 7) (Prod.mk none Sock.dunno))))) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 28)) (Nomm.n6 (Nomm.n5 (Nomm.n0 56) (Nomm.n0 11)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 57) (Nomm.n0 59)) (Nomm.n0 3)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 7).fol) (some (Prod.mk (bellAt store table 7) (Prod.mk none Sock.dunno))))) (Nomm.n1 (A 0)))))
noncomputable def n32 : Nomm := (Nomm.n7 n30 n31)
noncomputable def x500 : Noun := link_no_info% C (C (A 1) (C (A 0) (C (A 0) (A 0)))) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 58))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 6644840)) (C (A 0) (A 116)))) Pill.nh858725b075ab)) (C (A 1) (A 1))))) (C (C (A 1) (C (A 0) (C (A 1) (A 0)))) (C (A 11) (C (C (A 1936945012) (C (A 1) (A 0))) (C (A 1) (A 0)))))))
noncomputable def x501 : Noun := link_no_info% C (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 58))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 7365736)) (C (A 0) (A 116)))) Pill.nh858725b075ab)) (C (A 1) (A 1))))) x500)) (C (C (A 1) (A 0)) (C (C (A 0) (A 10)) (C (A 6) (C (C (A 8) (C (C (A 0) (A 510)) Pill.nh65c492622572)) (C (C (C (A 1) (A 0)) (C (A 0) (A 11))) (C (A 1) (A 0)))))))
noncomputable def x502 : Noun := link_no_info% C (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (C (A 0) (A 11)) (C (A 0) (A 28))) (C (A 0) (A 59)))) (C (A 0) (A 3)))))) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 28))) (C (C (A 6) (C (C (A 5) (C (C (A 0) (A 56)) (C (A 0) (A 11)))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C Pill.nh1a5d1190efef (C (A 1) (A 0)))))
noncomputable def x503 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 13)))) (C (C (C (A 1) (A 0)) (C (A 0) (A 12))) (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 0) (A 2046)) Pill.comp.h718d5d81c994)) (C (A 6) (C Pill.comp.hea6e60cb1a1d x501)))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C Pill.nh5a74a72a3911 (C (A 6) (C (C (A 0) (A 10)) x502))))))))
noncomputable def n37 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1073741823) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 510) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.get.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7628135) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 57) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 23).fol) (some (Prod.mk (bellAt store table 23) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n38 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 2)) (Nomm.n7 (Nomm.n10 254 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 2147483647) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 1022) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.put.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7632240) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 121) (Nomm.n0 125)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 24).fol) (some (Prod.mk (bellAt store table 24) (Prod.mk none Sock.dunno)))))) (Nomm.n10 6 (Nomm.n0 29) (Nomm.n0 3))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 8).fol) (some (Prod.mk (bellAt store table 8) (Prod.mk none Sock.dunno))))) (Nomm.n6 (Nomm.n5 (Nomm.n0 5) (Nomm.n0 61)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 29) (Nomm.n0 3)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 8).fol) (some (Prod.mk (bellAt store table 8) (Prod.mk none Sock.dunno))))) (Nomm.n1 (A 1))))
noncomputable def n39 : Nomm := (Nomm.n7 n37 n38)
noncomputable def x504 : Noun := link_no_info% C (C (A 254) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 2147483647)))) (C (A 9) (C (A 340) (C (A 10) (C (C (A 6) (C (A 0) (A 1022))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 121)) (C (A 0) (A 125)))) (C (A 0) (A 2))))))))) (C (A 10) (C (C (A 6) (C (A 0) (A 29))) (C (A 0) (A 3))))
noncomputable def x505 : Noun := link_no_info% C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 1073741823)))) Pill.nh0aff3869235a)) Pill.comp.h0a2180086881)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C (C (A 9) (C (A 2) (C (A 10) x504))) (C (A 6) (C (C (A 5) (C (C (A 0) (A 5)) (C (A 0) (A 61)))) (C Pill.nh7fa572d8b8e3 (C (A 1) (A 1))))))))
noncomputable def x506 : Noun := link_no_info% C (C (A 8) (C (C (A 9) (C (A 1502) (C (A 0) (A 16383)))) Pill.nh7eced90ac04a)) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 2042) (C (A 0) (A 131061))) (C (A 10) (C (C (A 6) (C (A 0) (A 254))) (C (A 0) (A 63)))))))) (C (A 8) x505))))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))
noncomputable def x507 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C (C (A 1) (A 1)) (C (A 8) (C (C (A 8) (C (C (C (A 0) (A 13)) (C (A 0) (A 22))) (C (A 8) (C (C (A 1) (C (A 6) x503)) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C (C (A 1) (A 1)) (C (A 8) x506)))))))
noncomputable def x508 : Noun := link_no_info% C (C (A 9) (C (A 2) (C (A 10) (C (C (A 2042) (C (A 0) (A 8181))) (C (A 0) (A 3)))))) (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 67108863)))) (C (A 9) (C (A 764) (C (A 10) (C (C (A 6) (C (A 0) (A 4092))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 16372))) (C (A 0) (A 2)))))))) (C (A 6) x507)))
noncomputable def x509 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2042)))) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 33554431)))) Pill.nh1ec4662f4830)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 8180))) (C (A 0) (A 2)))))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) x508)))))
noncomputable def x510 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 7369578)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 6714218)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7237476)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 11) (C (C (A 1936945012) (C (A 5) (C (C (A 1) (A 7171938)) (C (A 0) (A 2))))) (C (A 1) (A 0)))))))))))
noncomputable def x511 : Noun := link_no_info% C (C (C (A 0) (A 14)) (C (C (A 0) (A 15)) (C (A 1) (A 0)))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7368552)) (C (A 0) (A 2)))) (C (C (C (A 0) (A 3)) (C (A 1) (A 0))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7368042)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 6712682)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 6) x510))))))))))
noncomputable def x512 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 7434597)) (C (A 0) (A 2)))) (C (C (C (A 0) (A 30)) (C (C (A 0) (A 31)) (C (A 1) (A 0)))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7238242)) (C (A 0) (A 2)))) (C (C (C (A 0) (A 14)) (C (C (A 0) (A 15)) (C (A 1) (A 0)))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 8024674)) (C (A 0) (A 2)))) x511))))))
noncomputable def n49 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 33554431) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.get.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7628135) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 8180) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 23).fol) (some (Prod.mk (bellAt store table 23) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n50 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 67108863) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 4092) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.get.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7628135) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 16372) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 23).fol) (some (Prod.mk (bellAt store table 23) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n51 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 16383) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 7171938) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 7) (C (C (A 0) (A 6)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7433315)) (C (A 0) (A 2)))) (C (C (C (A 0) (A 14)) (C (C (A 0) (A 15)) (C (A 1) (A 0)))) (C (A 6) x512))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 119) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 6) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7433315)) (Nomm.n0 2)) (Nomm.cons (Nomm.n0 14) (Nomm.cons (Nomm.n0 15) (Nomm.n1 (A 0)))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7434597)) (Nomm.n0 2)) (Nomm.cons (Nomm.n0 30) (Nomm.cons (Nomm.n0 31) (Nomm.n1 (A 0)))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7238242)) (Nomm.n0 2)) (Nomm.cons (Nomm.n0 14) (Nomm.cons (Nomm.n0 15) (Nomm.n1 (A 0)))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 8024674)) (Nomm.n0 2)) (Nomm.cons (Nomm.n0 14) (Nomm.cons (Nomm.n0 15) (Nomm.n1 (A 0)))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7368552)) (Nomm.n0 2)) (Nomm.cons (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7368042)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6712682)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7369578)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6714218)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7237476)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (Nomm.n11d 1936945012 (Nomm.n5 (Nomm.n1 (A 7171938)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (store.env 0)))))))))))))))) (Nomm.n0 1))
noncomputable def n52 : Nomm := (Nomm.n7 n51 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 2042) (C (A 0) (A 131061))) (C (A 10) (C (C (A 6) (C (A 0) (A 254))) (C (A 0) (A 63)))))))) (C (A 8) x505))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 8).fol) (some (Prod.mk (bellAt store table 8) (Prod.mk none Sock.dunno)))))))
noncomputable def n53 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 2)) (Nomm.n1 (A 1)) n52)
noncomputable def n54 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.cons (Nomm.n0 13) (Nomm.n0 22)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) x503)) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 7).fol) (some (Prod.mk (bellAt store table 7) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1)) n53)
noncomputable def n55 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 2)) (Nomm.n1 (A 1)) n54)
noncomputable def n56 : Nomm := (Nomm.n7 n50 n55)
noncomputable def n57 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 2)) (Nomm.n7 (Nomm.n10 2042 (Nomm.n0 8181) (Nomm.n0 3)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 9).fol) (some (Prod.mk (bellAt store table 9) (Prod.mk none Sock.dunno))))) n56)
noncomputable def n58 : Nomm := (Nomm.n7 n49 n57)
noncomputable def x513 : Noun := link_no_info% C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 67108863)))) Pill.nh55e64f917d5f)) Pill.comp.h9ec1dc9ce37c)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 1) (C (C (A 500152823659) (C (A 0) (A 0))) (C (A 0) (A 0)))) (C (C (A 1) (C (A 8) (C (C (A 9) (C (A 598) (C (A 0) (A 536870911)))) Pill.nh1545b036b4c0))) (C (A 0) (A 1)))))))) (C (A 0) (A 2))))))
noncomputable def x514 : Noun := link_no_info% C (C (C (A 6) (C (C (A 5) (C (C (A 0) (A 12)) (C (A 1) (A 1702194275)))) (C (C (A 1) (A 1702194275)) (C (A 0) (A 0))))) (C x31 (C (A 8) (C (C (A 9) (C (A 40415) (C (A 0) (A 524287)))) Pill.nh8aed65c21f24)))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 491327481188)) (C (A 0) (A 12)))) (C x33 (C (C (A 6) (C (C (A 5) (C (C (A 0) (A 12)) (C (A 1) (A 500152823659)))) (C (C (A 1) (A 500152823659)) (C (A 0) (A 0))))) (C (C (A 0) (A 26)) (C (A 0) (A 27)))))))
noncomputable def n61 : Nomm := (Nomm.n10 508 (Nomm.n6 (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 8024674)) (Nomm.n0 502)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7368552)) (Nomm.n0 502)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7434597)) (Nomm.n0 502)) (Nomm.n1 (A 0)) (Nomm.n5 (Nomm.n1 (A 7433315)) (Nomm.n0 502))))) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 134217727) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 1020) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n0 6) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.uni.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6909557) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 134217727) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 30) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 28).fol) (some (Prod.mk (bellAt store table 28) (Prod.mk none Sock.dunno))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 29).fol) (some (Prod.mk (bellAt store table 29) (Prod.mk none Sock.dunno)))))) (Nomm.n0 508)) (Nomm.n0 1))
noncomputable def n62 : Nomm := (Nomm.n7 (Nomm.n10 250 (Nomm.n0 16373) (Nomm.n10 13 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 134217727) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 1021) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.put.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7632240) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 32756) (Nomm.n0 30)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 24).fol) (some (Prod.mk (bellAt store table 24) (Prod.mk none Sock.dunno)))))) (Nomm.n0 63))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 15).fol) (some (Prod.mk (bellAt store table 15) (Prod.mk none Sock.dunno)))))
noncomputable def n63 : Nomm := (Nomm.n7 n61 n62)
noncomputable def n64 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n5 (Nomm.n1 (A 7368040)) (Nomm.n0 12)) (Nomm.n1 (A 1))) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n1 (A 491327481188)) (Nomm.cons (Nomm.n0 26) (Nomm.cons (Nomm.n0 54) (Nomm.n0 55)))))) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n5 (Nomm.n1 (A 6647144)) (Nomm.n0 12)) (Nomm.n1 (A 1))) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n1 (A 1)) (Nomm.cons (Nomm.n1 (A 491327481188)) (Nomm.cons (Nomm.n0 26) (Nomm.cons (Nomm.n0 54) (Nomm.n0 55)))))) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n5 (Nomm.n1 (A 7365480)) (Nomm.n0 12)) (Nomm.n1 (A 1))) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n1 (A 500152823659)) (Nomm.cons (Nomm.n0 26) (Nomm.n0 27))))) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n5 (Nomm.n1 (A 6644584)) (Nomm.n0 12)) (Nomm.n1 (A 1))) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n1 (A 1)) (Nomm.cons (Nomm.n1 (A 500152823659)) (Nomm.cons (Nomm.n0 26) (Nomm.n0 27))))) (Nomm.n11d 1936945012 (Nomm.n1 (A 0)) (Nomm.n1 (A 0)) (store.env 0))))))
noncomputable def n65 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6644840)) (Nomm.n0 12)) (Nomm.n6 (Nomm.n3 (Nomm.n0 13)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1851876717)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n5 (Nomm.n1 (A 1953460339)) (Nomm.n0 26))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n1 (A 1)) (Nomm.cons (Nomm.n1 (A 1702194275)) (Nomm.cons (Nomm.n0 26) (Nomm.n0 54))))) n64)
noncomputable def n66 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7365736)) (Nomm.n0 12)) (Nomm.n6 (Nomm.n3 (Nomm.n0 13)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1851876717)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n5 (Nomm.n1 (A 1953460339)) (Nomm.n0 26))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n1 (A 1702194275)) (Nomm.cons (Nomm.n0 26) (Nomm.n0 54))))) n65)
noncomputable def n67 : Nomm := (Nomm.n7 (Nomm.n0 1) n66)
noncomputable def n68 : Nomm := (Nomm.n7 (Nomm.n10 6 (Nomm.n0 6) (Nomm.n0 2)) n67)
noncomputable def n69 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 1022) (Nomm.n0 1)) n68)
noncomputable def n70 : Nomm := (Nomm.cons n69 (Nomm.n0 1))
noncomputable def n71 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7761773)) (Nomm.n0 12)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7368040)) (Nomm.n0 12)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7102836)) (Nomm.n0 12)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7696741)) (Nomm.n0 12)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7369576)) (Nomm.n0 12)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7365480)) (Nomm.n0 12)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7365736)) (Nomm.n0 12)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6647144)) (Nomm.n0 12)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7237475)) (Nomm.n0 12)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6579560)) (Nomm.n0 12)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6648680)) (Nomm.n0 12)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7171433)) (Nomm.n0 12)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6644840)) (Nomm.n0 12)) (Nomm.n1 (A 0)) (Nomm.n5 (Nomm.n1 (A 6644584)) (Nomm.n0 12)))))))))))))))
noncomputable def n72 : Nomm := (Nomm.n7 (Nomm.n10 508 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 536870911) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 4092) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n0 6) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.uni.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6909557) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 536870911) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 126) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 28).fol) (some (Prod.mk (bellAt store table 28) (Prod.mk none Sock.dunno))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 29).fol) (some (Prod.mk (bellAt store table 29) (Prod.mk none Sock.dunno)))))) (Nomm.n10 6 (Nomm.n0 61) (Nomm.n0 7))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 14).fol) (some (Prod.mk (bellAt store table 14) (Prod.mk none Sock.dunno)))))
noncomputable def n73 : Nomm := (Nomm.n6 n71 (Nomm.n7 (Nomm.n10 6 (Nomm.n0 61) (Nomm.n0 7)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 14).fol) (some (Prod.mk (bellAt store table 14) (Prod.mk none Sock.dunno))))) n72)
noncomputable def n74 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 536870911) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 126) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.gut.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 27) (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 26).fol) (some (Prod.mk (bellAt store table 26) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n75 : Nomm := (Nomm.n7 (Nomm.n10 14 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1073741823) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 254) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.put.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7632240) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 59) (Nomm.n7 (Nomm.n0 3) (Nomm.n4 (Nomm.n0 2)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 24).fol) (some (Prod.mk (bellAt store table 24) (Prod.mk none Sock.dunno)))))) (Nomm.n10 6 (Nomm.n0 125) (Nomm.n0 15))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 14).fol) (some (Prod.mk (bellAt store table 14) (Prod.mk none Sock.dunno)))))
noncomputable def n76 : Nomm := (Nomm.n10 4092 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 2)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1073741823) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 8188) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.put.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7632240) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 59) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 20).fol) (some (Prod.mk (bellAt store table 20) (Prod.mk none Sock.dunno)))))) (Nomm.n0 4092)) (Nomm.n0 1))
noncomputable def n77 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 2147483647) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.lte.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6648940) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 6) (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 1)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 30).fol) (some (Prod.mk (bellAt store table 30) (Prod.mk none Sock.dunno))))))
noncomputable def n78 : Nomm := (Nomm.n7 (Nomm.n10 14 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1073741823) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 254) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.del.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7103844) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 59) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 31).fol) (some (Prod.mk (bellAt store table 31) (Prod.mk none Sock.dunno)))))) (Nomm.n10 6 (Nomm.n0 125) (Nomm.n0 15))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 14).fol) (some (Prod.mk (bellAt store table 14) (Prod.mk none Sock.dunno)))))
noncomputable def n79 : Nomm := (Nomm.n7 (Nomm.n10 14 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1073741823) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 254) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.put.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7632240) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 59) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 2147483647) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.dec.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6514020) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 6) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 32).fol) (some (Prod.mk (bellAt store table 32) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 24).fol) (some (Prod.mk (bellAt store table 24) (Prod.mk none Sock.dunno)))))) (Nomm.n10 6 (Nomm.n0 125) (Nomm.n0 15))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 14).fol) (some (Prod.mk (bellAt store table 14) (Prod.mk none Sock.dunno)))))
noncomputable def n80 : Nomm := (Nomm.n6 n77 n78 n79)
noncomputable def n81 : Nomm := (Nomm.n7 n76 n80)
noncomputable def n82 : Nomm := (Nomm.n6 (Nomm.n0 26) n75 n81)
noncomputable def n83 : Nomm := (Nomm.n7 n74 n82)
noncomputable def n84 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 2)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) n73 n83)
noncomputable def n85 : Nomm := (Nomm.n7 n70 n84)
noncomputable def n86 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 12) (Nomm.n0 1)) n85)
noncomputable def n87 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 252) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.got.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 1012) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 33).fol) (some (Prod.mk (bellAt store table 33) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n88 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 8388607) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 15)) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.turn.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1852994932) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 8388607) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ja.battery) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 1019) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ju.get.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 2036) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 34).fol) (some (Prod.mk (bellAt store table 34) (Prod.mk none Sock.dunno))))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 33554431)))) (C (A 9) (C (A 1531) (C (A 10) (C (C (A 6) (C (A 0) (A 253))) (C (A 0) (A 2)))))))) Pill.nh1623529c1fd0))) (Nomm.n0 1))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 35).fol) (some (Prod.mk (bellAt store table 35) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n89 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 16777215) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 13)) (C (C (A 0) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.roll.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1819045746) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 6) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) x513)) (Nomm.n0 1))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 36).fol) (some (Prod.mk (bellAt store table 36) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n90 : Nomm := (Nomm.n7 (Nomm.n10 124 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 33554431) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 6) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 13)) (C (C (A 0) (A 0)) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.rep.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7366002) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.cons (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 500152823659) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1702194275)) (C (A 0) (A 12)))) x514)) Pill.comp.hbc3df32630ef))) (Nomm.n0 1)))) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 13).fol) (some (Prod.mk (bellAt store table 13) (Prod.mk none Sock.dunno)))))) (Nomm.n1 (A 0))) (Nomm.n0 124)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) x35)) (Nomm.n0 1)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 37).fol) (some (Prod.mk (bellAt store table 37) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 58) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C Pill.comp.ha5658211f050 Pill.nh8cf3a1c2de17))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 14).fol) (some (Prod.mk (bellAt store table 14) (Prod.mk none Sock.dunno))))))))
noncomputable def n91 : Nomm := (Nomm.n7 n89 n90)
noncomputable def n92 : Nomm := (Nomm.n7 n88 n91)
noncomputable def n93 : Nomm := (Nomm.n7 n87 n92)
noncomputable def n94 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 2097151) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 124) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 13)) (C (C (A 0) (A 0)) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.rep.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7366002) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (C (A 0) (C (A 0) (C (A 7171938) (A 0))))) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 3128828) (C (A 0) (A 8388607)))) (C (A 9) (C (A 2) (C (A 10) x41)))))) (Nomm.n0 1)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 38).fol) (some (Prod.mk (bellAt store table 38) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n95 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 8388607) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.put.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7632240) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 24).fol) (some (Prod.mk (bellAt store table 24) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) x509)) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 9).fol) (some (Prod.mk (bellAt store table 9) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1))
noncomputable def n96 : Nomm := (Nomm.n6 (Nomm.n0 2) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 16777215) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 1020) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 15)) (C (A 0) (C (A 0) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.run.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7239026) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 7171938) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 10) (C (C (A 6) (C (A 8) (C (C (A 9) (C (A 200245087) (C (A 0) (A 67108863)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) x499) (C (A 0) (A 2))))))))) (C (A 0) (A 6))))) (Nomm.n0 1)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 39).fol) (some (Prod.mk (bellAt store table 39) (Prod.mk none Sock.dunno)))))) (Nomm.n0 508))
noncomputable def n97 : Nomm := (Nomm.n7 n95 n96)
noncomputable def n98 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 500152823659) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) x43)) (Nomm.n0 1))) (Nomm.n0 1)) n97)
noncomputable def n99 : Nomm := (Nomm.n7 n94 n98)
noncomputable def n100 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 250)))) (C (C (A 0) (A 12)) (C (A 8) (C (C (A 8) (C Pill.nhc0dff7d8e9b7 Pill.nh2df1222b8a79)) (C (A 8) Pill.nh2af545f01982))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 15).fol) (some (Prod.mk (bellAt store table 15) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1)) n99)
noncomputable def n101 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 7172963) (C (C (C (A 1) (A 0)) (C (A 0) (A 0))) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 7365736)) (C (A 0) (A 12)))) Pill.nh397dab186dbb)) (C (A 1) (A 1))))) x39))) (Nomm.n0 1))) (Nomm.n0 1)) n100)

attribute [link_gen] n0 n1 n2 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14 n15 n16 n17 n18 n19 n21 n22
attribute [link_gen] n23 n24 n25 n26 n27 n28 n29 n30 n31 n32 n37 n38 n39 n49 n50 n51 n52 n53 n54 n55
attribute [link_gen] n56 n57 n58 n61 n62 n63 n64 n65 n66 n67 n68 n69 n70 n71 n72 n73 n74 n75 n76 n77
attribute [link_gen] n78 n79 n80 n81 n82 n83 n84 n85 n86 n87 n88 n89 n90 n91 n92 n93 n94 n95 n96 n97
attribute [link_gen] n98 n99 n100 n101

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
noncomputable def formula0 : Noun := (C (A 8) (C x146 Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell0_formula : (bellAt store table 0).fol = formula0 := by kernel_rfl

/-- the formula of row 17: None -/
noncomputable def formula17 : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell17_formula : (bellAt store table 17).fol = formula17 := by kernel_rfl

/-- The row of `s7/pole/$`. -/
noncomputable abbrev «s7/pole/$».row : Row := row1

theorem «s7/pole/$».row_at : table.get 1 = some «s7/pole/$».row := by kernel_rfl

/-- The nomm of `s7/pole/$`, as the dump has it. -/
noncomputable def «s7/pole/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.cons (Nomm.n1 (A 7172963)) (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1) (A 0)) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ident_mold.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n1 (C (C (A 1) (A 0)) (C (A 0) (A 0)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 18).fol) (some (Prod.mk (bellAt store table 18) (Prod.mk none Sock.dunno)))))) (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 32767) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.nhb302757eb34e) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 1702000245))) (Nomm.n1 (A 0))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n1 (A 0))))) (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 32767) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.nhb302757eb34e) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 1702000245))) (Nomm.n1 (A 0))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n1 (A 0))))) (Nomm.n1 (A 0)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n5 (Nomm.n1 (C (A 7172963) (C (C (C (A 1) (A 0)) (C (A 0) (A 0))) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 2)) (Nomm.n0 1)) (Nomm.n0 6)))

theorem «s7/pole/$».nomm_eq : nommOf store table «s7/pole/$».row.c = «s7/pole/$».nomm := by kernel_rfl

/-- **The first fact of `s7/pole/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s7/pole/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s7/pole/$».row.k x) :
    minkR lib gul t x (store.env «s7/pole/$».row.f) = nommG lib gul t x «s7/pole/$».nomm :=
  «s7/pole/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s7/pole/$».row_at row1_checked gul t hx

/-- the formula of row 1: s7/pole/$ -/
noncomputable def formula1 : Noun := (C (A 8) x498)

@[link_gen] theorem bell1_formula : (bellAt store table 1).fol = formula1 := by kernel_rfl

/-- the formula of row 18: s9/bell/$ -/
noncomputable def formula18 : Noun := Pill.ident_mold.battery

@[link_gen] theorem bell18_formula : (bellAt store table 18).fol = formula18 := by kernel_rfl

/-- The row of `s5/trim-trace-hints/$/^3/$`. -/
noncomputable abbrev «s5/trim-trace-hints/$/^3/$».row : Row := row2

theorem «s5/trim-trace-hints/$/^3/$».row_at : table.get 2 = some «s5/trim-trace-hints/$/^3/$».row := by kernel_rfl

/-- The nomm of `s5/trim-trace-hints/$/^3/$`, as the dump has it. -/
noncomputable def «s5/trim-trace-hints/$/^3/$».nomm : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 16777215) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 62) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.has.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7561576) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 19).fol) (some (Prod.mk (bellAt store table 19) (Prod.mk none Sock.dunno)))))) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 16777215) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 30) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.has.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7561576) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 19).fol) (some (Prod.mk (bellAt store table 19) (Prod.mk none Sock.dunno)))))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))

theorem «s5/trim-trace-hints/$/^3/$».nomm_eq : nommOf store table «s5/trim-trace-hints/$/^3/$».row.c = «s5/trim-trace-hints/$/^3/$».nomm := by kernel_rfl

/-- **The first fact of `s5/trim-trace-hints/$/^3/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/trim-trace-hints/$/^3/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/trim-trace-hints/$/^3/$».row.k x) :
    minkR lib gul t x (store.env «s5/trim-trace-hints/$/^3/$».row.f) = nommG lib gul t x «s5/trim-trace-hints/$/^3/$».nomm :=
  «s5/trim-trace-hints/$/^3/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/trim-trace-hints/$/^3/$».row_at row2_checked gul t hx

/-- the formula of row 2: s5/trim-trace-hints/$/^3/$ -/
noncomputable def formula2 : Noun := (C (A 6) x43)

@[link_gen] theorem bell2_formula : (bellAt store table 2).fol = formula2 := by kernel_rfl

/-- the formula of row 19: None -/
noncomputable def formula19 : Noun := Pill.in.has.battery

@[link_gen] theorem bell19_formula : (bellAt store table 19).fol = formula19 := by kernel_rfl

/-- The row of `s5/trim-trace-hints/$/^2/$/^0/$`. -/
noncomputable abbrev «s5/trim-trace-hints/$/^2/$/^0/$».row : Row := row3

theorem «s5/trim-trace-hints/$/^2/$/^0/$».row_at : table.get 3 = some «s5/trim-trace-hints/$/^2/$/^0/$».row := by kernel_rfl

/-- The nomm of `s5/trim-trace-hints/$/^2/$/^0/$`, as the dump has it. -/
noncomputable def «s5/trim-trace-hints/$/^2/$/^0/$».nomm : Nomm := (Nomm.n7 n11 n12)

theorem «s5/trim-trace-hints/$/^2/$/^0/$».nomm_eq : nommOf store table «s5/trim-trace-hints/$/^2/$/^0/$».row.c = «s5/trim-trace-hints/$/^2/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s5/trim-trace-hints/$/^2/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/trim-trace-hints/$/^2/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/trim-trace-hints/$/^2/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s5/trim-trace-hints/$/^2/$/^0/$».row.f) = nommG lib gul t x «s5/trim-trace-hints/$/^2/$/^0/$».nomm :=
  «s5/trim-trace-hints/$/^2/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/trim-trace-hints/$/^2/$/^0/$».row_at row3_checked gul t hx

/-- the formula of row 3: s5/trim-trace-hints/$/^2/$/^0/$ -/
noncomputable def formula3 : Noun := (C (A 8) (C (C (A 8) (C (C (A 0) (A 126)) Pill.comp.h9ec1dc9ce37c)) x40))

@[link_gen] theorem bell3_formula : (bellAt store table 3).fol = formula3 := by kernel_rfl

/-- the formula of row 20: None -/
noncomputable def formula20 : Noun := Pill.in.put.battery

@[link_gen] theorem bell20_formula : (bellAt store table 20).fol = formula20 := by kernel_rfl

/-- The row of `s5/trim-trace-hints/$/^2/$`. -/
noncomputable abbrev «s5/trim-trace-hints/$/^2/$».row : Row := row4

theorem «s5/trim-trace-hints/$/^2/$».row_at : table.get 4 = some «s5/trim-trace-hints/$/^2/$».row := by kernel_rfl

/-- The nomm of `s5/trim-trace-hints/$/^2/$`, as the dump has it. -/
noncomputable def «s5/trim-trace-hints/$/^2/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 8388607) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 13)) (C (C (A 0) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.roll.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1819045746) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 230) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 511) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 7172963) (C (C (C (A 1) (A 0)) (C (A 0) (A 0))) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) x498)) (Nomm.n0 1))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 1).fol) (some (Prod.mk (bellAt store table 1) (Prod.mk none Sock.dunno)))))) (Nomm.n0 13)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 8) (C (C (A 0) (A 126)) Pill.comp.h9ec1dc9ce37c)) x40))) (Nomm.n0 1))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 21).fol) (some (Prod.mk (bellAt store table 21) (Prod.mk none Sock.dunno))))))

theorem «s5/trim-trace-hints/$/^2/$».nomm_eq : nommOf store table «s5/trim-trace-hints/$/^2/$».row.c = «s5/trim-trace-hints/$/^2/$».nomm := by kernel_rfl

/-- **The first fact of `s5/trim-trace-hints/$/^2/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/trim-trace-hints/$/^2/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/trim-trace-hints/$/^2/$».row.k x) :
    minkR lib gul t x (store.env «s5/trim-trace-hints/$/^2/$».row.f) = nommG lib gul t x «s5/trim-trace-hints/$/^2/$».nomm :=
  «s5/trim-trace-hints/$/^2/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/trim-trace-hints/$/^2/$».row_at row4_checked gul t hx

/-- the formula of row 4: s5/trim-trace-hints/$/^2/$ -/
noncomputable def formula4 : Noun := (C (A 8) (C (C (A 9) (C (A 3128828) (C (A 0) (A 8388607)))) (C (A 9) (C (A 2) (C (A 10) x41)))))

@[link_gen] theorem bell4_formula : (bellAt store table 4).fol = formula4 := by kernel_rfl

/-- the formula of row 21: s15/roll/$ -/
noncomputable def formula21 : Noun := Pill.roll.battery

@[link_gen] theorem bell21_formula : (bellAt store table 21).fol = formula21 := by kernel_rfl

/-- The row of `s5/trim-trace-hints/$/^5/$/^0/$`. -/
noncomputable abbrev «s5/trim-trace-hints/$/^5/$/^0/$».row : Row := row5

theorem «s5/trim-trace-hints/$/^5/$/^0/$».row_at : table.get 5 = some «s5/trim-trace-hints/$/^5/$/^0/$».row := by kernel_rfl

/-- The nomm of `s5/trim-trace-hints/$/^5/$/^0/$`, as the dump has it. -/
noncomputable def «s5/trim-trace-hints/$/^5/$/^0/$».nomm : Nomm := (Nomm.n7 n19 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 2)) (Nomm.n1 (A 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 254) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 27) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno))))))))

theorem «s5/trim-trace-hints/$/^5/$/^0/$».nomm_eq : nommOf store table «s5/trim-trace-hints/$/^5/$/^0/$».row.c = «s5/trim-trace-hints/$/^5/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s5/trim-trace-hints/$/^5/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/trim-trace-hints/$/^5/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/trim-trace-hints/$/^5/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s5/trim-trace-hints/$/^5/$/^0/$».row.f) = nommG lib gul t x «s5/trim-trace-hints/$/^5/$/^0/$».nomm :=
  «s5/trim-trace-hints/$/^5/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/trim-trace-hints/$/^5/$/^0/$».row_at row5_checked gul t hx

/-- the formula of row 5: s5/trim-trace-hints/$/^5/$/^0/$ -/
noncomputable def formula5 : Noun := (C (A 8) (C (C (A 8) (C (C (A 0) (A 1022)) Pill.comp.hc5808a113229)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C (C (A 1) (A 1)) (C (A 8) (C (C (A 0) (A 254)) Pill.nh65c492622572)))))))

@[link_gen] theorem bell5_formula : (bellAt store table 5).fol = formula5 := by kernel_rfl

/-- The row of `s5/trim-trace-hints/$/^5/$`. -/
noncomputable abbrev «s5/trim-trace-hints/$/^5/$».row : Row := row6

theorem «s5/trim-trace-hints/$/^5/$».row_at : table.get 6 = some «s5/trim-trace-hints/$/^5/$».row := by kernel_rfl

/-- The nomm of `s5/trim-trace-hints/$/^5/$`, as the dump has it. -/
noncomputable def «s5/trim-trace-hints/$/^5/$».nomm : Nomm := (Nomm.n10 6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 67108863) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 15)) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.skip.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1885956979) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 58) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 7172963) (C (C (C (A 1) (A 0)) (C (A 0) (A 0))) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 8) (C (C (A 0) (A 1022)) Pill.comp.hc5808a113229)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C (C (A 1) (A 1)) (C (A 8) (C (C (A 0) (A 254)) Pill.nh65c492622572)))))))) (Nomm.n0 1))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 22).fol) (some (Prod.mk (bellAt store table 22) (Prod.mk none Sock.dunno)))))) (Nomm.n0 6))

theorem «s5/trim-trace-hints/$/^5/$».nomm_eq : nommOf store table «s5/trim-trace-hints/$/^5/$».row.c = «s5/trim-trace-hints/$/^5/$».nomm := by kernel_rfl

/-- **The first fact of `s5/trim-trace-hints/$/^5/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/trim-trace-hints/$/^5/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/trim-trace-hints/$/^5/$».row.k x) :
    minkR lib gul t x (store.env «s5/trim-trace-hints/$/^5/$».row.f) = nommG lib gul t x «s5/trim-trace-hints/$/^5/$».nomm :=
  «s5/trim-trace-hints/$/^5/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/trim-trace-hints/$/^5/$».row_at row6_checked gul t hx

/-- the formula of row 6: s5/trim-trace-hints/$/^5/$ -/
noncomputable def formula6 : Noun := (C (A 10) (C (C (A 6) (C (A 8) (C (C (A 9) (C (A 200245087) (C (A 0) (A 67108863)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) x499) (C (A 0) (A 2))))))))) (C (A 0) (A 6))))

@[link_gen] theorem bell6_formula : (bellAt store table 6).fol = formula6 := by kernel_rfl

/-- the formula of row 22: s15/skip/$ -/
noncomputable def formula22 : Noun := Pill.skip.battery

@[link_gen] theorem bell22_formula : (bellAt store table 22).fol = formula22 := by kernel_rfl

/-- The row of `s5/trim-trace-hints/$/^4/$/^0/$`. -/
noncomputable abbrev «s5/trim-trace-hints/$/^4/$/^0/$».row : Row := row7

theorem «s5/trim-trace-hints/$/^4/$/^0/$».row_at : table.get 7 = some «s5/trim-trace-hints/$/^4/$/^0/$».row := by kernel_rfl

/-- The nomm of `s5/trim-trace-hints/$/^4/$/^0/$`, as the dump has it. -/
noncomputable def «s5/trim-trace-hints/$/^4/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 13)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 12)) n32)

theorem «s5/trim-trace-hints/$/^4/$/^0/$».nomm_eq : nommOf store table «s5/trim-trace-hints/$/^4/$/^0/$».row.c = «s5/trim-trace-hints/$/^4/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s5/trim-trace-hints/$/^4/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/trim-trace-hints/$/^4/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/trim-trace-hints/$/^4/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s5/trim-trace-hints/$/^4/$/^0/$».row.f) = nommG lib gul t x «s5/trim-trace-hints/$/^4/$/^0/$».nomm :=
  «s5/trim-trace-hints/$/^4/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/trim-trace-hints/$/^4/$/^0/$».row_at row7_checked gul t hx

/-- the formula of row 7: s5/trim-trace-hints/$/^4/$/^0/$ -/
noncomputable def formula7 : Noun := (C (A 6) x503)

@[link_gen] theorem bell7_formula : (bellAt store table 7).fol = formula7 := by kernel_rfl

/-- The row of `s5/trim-trace-hints/$/^4/$/^1/$`. -/
noncomputable abbrev «s5/trim-trace-hints/$/^4/$/^1/$».row : Row := row8

theorem «s5/trim-trace-hints/$/^4/$/^1/$».row_at : table.get 8 = some «s5/trim-trace-hints/$/^4/$/^1/$».row := by kernel_rfl

/-- The nomm of `s5/trim-trace-hints/$/^4/$/^1/$`, as the dump has it. -/
noncomputable def «s5/trim-trace-hints/$/^4/$/^1/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 6)) (Nomm.n7 (Nomm.n10 2042 (Nomm.n0 131061) (Nomm.n10 6 (Nomm.n0 254) (Nomm.n0 63))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 9).fol) (some (Prod.mk (bellAt store table 9) (Prod.mk none Sock.dunno))))) n39)

theorem «s5/trim-trace-hints/$/^4/$/^1/$».nomm_eq : nommOf store table «s5/trim-trace-hints/$/^4/$/^1/$».row.c = «s5/trim-trace-hints/$/^4/$/^1/$».nomm := by kernel_rfl

/-- **The first fact of `s5/trim-trace-hints/$/^4/$/^1/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/trim-trace-hints/$/^4/$/^1/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/trim-trace-hints/$/^4/$/^1/$».row.k x) :
    minkR lib gul t x (store.env «s5/trim-trace-hints/$/^4/$/^1/$».row.f) = nommG lib gul t x «s5/trim-trace-hints/$/^4/$/^1/$».nomm :=
  «s5/trim-trace-hints/$/^4/$/^1/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/trim-trace-hints/$/^4/$/^1/$».row_at row8_checked gul t hx

/-- the formula of row 8: s5/trim-trace-hints/$/^4/$/^1/$ -/
noncomputable def formula8 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 2042) (C (A 0) (A 131061))) (C (A 10) (C (C (A 6) (C (A 0) (A 254))) (C (A 0) (A 63)))))))) (C (A 8) x505))))

@[link_gen] theorem bell8_formula : (bellAt store table 8).fol = formula8 := by kernel_rfl

/-- the formula of row 9: s5/trim-trace-hints/$/^4/$ -/
noncomputable def formula9 : Noun := (C (A 6) x509)

@[link_gen] theorem bell9_formula : (bellAt store table 9).fol = formula9 := by kernel_rfl

/-- the formula of row 23: None -/
noncomputable def formula23 : Noun := Pill.by.get.battery

@[link_gen] theorem bell23_formula : (bellAt store table 23).fol = formula23 := by kernel_rfl

/-- the formula of row 24: None -/
noncomputable def formula24 : Noun := Pill.by.put.battery

@[link_gen] theorem bell24_formula : (bellAt store table 24).fol = formula24 := by kernel_rfl

/-- The row of `s5/trim-trace-hints/$/^4/$`. -/
noncomputable abbrev «s5/trim-trace-hints/$/^4/$».row : Row := row9

theorem «s5/trim-trace-hints/$/^4/$».row_at : table.get 9 = some «s5/trim-trace-hints/$/^4/$».row := by kernel_rfl

/-- The nomm of `s5/trim-trace-hints/$/^4/$`, as the dump has it. -/
noncomputable def «s5/trim-trace-hints/$/^4/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 2042)) (Nomm.n1 (A 0)) n58)

theorem «s5/trim-trace-hints/$/^4/$».nomm_eq : nommOf store table «s5/trim-trace-hints/$/^4/$».row.c = «s5/trim-trace-hints/$/^4/$».nomm := by kernel_rfl

/-- **The first fact of `s5/trim-trace-hints/$/^4/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/trim-trace-hints/$/^4/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/trim-trace-hints/$/^4/$».row.k x) :
    minkR lib gul t x (store.env «s5/trim-trace-hints/$/^4/$».row.f) = nommG lib gul t x «s5/trim-trace-hints/$/^4/$».nomm :=
  «s5/trim-trace-hints/$/^4/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/trim-trace-hints/$/^4/$».row_at row9_checked gul t hx

/-- The row of `s5/trim-trace-hints/$/^1/$/^1/$/^0/$`. -/
noncomputable abbrev «s5/trim-trace-hints/$/^1/$/^1/$/^0/$».row : Row := row10

theorem «s5/trim-trace-hints/$/^1/$/^1/$/^0/$».row_at : table.get 10 = some «s5/trim-trace-hints/$/^1/$/^1/$/^0/$».row := by kernel_rfl

/-- The nomm of `s5/trim-trace-hints/$/^1/$/^1/$/^0/$`, as the dump has it. -/
noncomputable def «s5/trim-trace-hints/$/^1/$/^1/$/^0/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 536870911) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.max.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7889261) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 58) (Nomm.n0 59)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 25).fol) (some (Prod.mk (bellAt store table 25) (Prod.mk none Sock.dunno))))))

theorem «s5/trim-trace-hints/$/^1/$/^1/$/^0/$».nomm_eq : nommOf store table «s5/trim-trace-hints/$/^1/$/^1/$/^0/$».row.c = «s5/trim-trace-hints/$/^1/$/^1/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s5/trim-trace-hints/$/^1/$/^1/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/trim-trace-hints/$/^1/$/^1/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/trim-trace-hints/$/^1/$/^1/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s5/trim-trace-hints/$/^1/$/^1/$/^0/$».row.f) = nommG lib gul t x «s5/trim-trace-hints/$/^1/$/^1/$/^0/$».nomm :=
  «s5/trim-trace-hints/$/^1/$/^1/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/trim-trace-hints/$/^1/$/^1/$/^0/$».row_at row10_checked gul t hx

/-- the formula of row 10: s5/trim-trace-hints/$/^1/$/^1/$/^0/$ -/
noncomputable def formula10 : Noun := (C (A 8) (C (C (A 9) (C (A 598) (C (A 0) (A 536870911)))) Pill.nh1545b036b4c0))

@[link_gen] theorem bell10_formula : (bellAt store table 10).fol = formula10 := by kernel_rfl

/-- the formula of row 25: s16/max/$ -/
noncomputable def formula25 : Noun := Pill.max.battery

@[link_gen] theorem bell25_formula : (bellAt store table 25).fol = formula25 := by kernel_rfl

/-- The row of `s5/trim-trace-hints/$/^1/$/^0/$`. -/
noncomputable abbrev «s5/trim-trace-hints/$/^1/$/^0/$».row : Row := row11

theorem «s5/trim-trace-hints/$/^1/$/^0/$».row_at : table.get 11 = some «s5/trim-trace-hints/$/^1/$/^0/$».row := by kernel_rfl

/-- The nomm of `s5/trim-trace-hints/$/^1/$/^0/$`, as the dump has it. -/
noncomputable def «s5/trim-trace-hints/$/^1/$/^0/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 33554431) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 253) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.gut.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 14) (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 26).fol) (some (Prod.mk (bellAt store table 26) (Prod.mk none Sock.dunno))))))

theorem «s5/trim-trace-hints/$/^1/$/^0/$».nomm_eq : nommOf store table «s5/trim-trace-hints/$/^1/$/^0/$».row.c = «s5/trim-trace-hints/$/^1/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s5/trim-trace-hints/$/^1/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/trim-trace-hints/$/^1/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/trim-trace-hints/$/^1/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s5/trim-trace-hints/$/^1/$/^0/$».row.f) = nommG lib gul t x «s5/trim-trace-hints/$/^1/$/^0/$».nomm :=
  «s5/trim-trace-hints/$/^1/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/trim-trace-hints/$/^1/$/^0/$».row_at row11_checked gul t hx

/-- the formula of row 11: s5/trim-trace-hints/$/^1/$/^0/$ -/
noncomputable def formula11 : Noun := (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 33554431)))) (C (A 9) (C (A 1531) (C (A 10) (C (C (A 6) (C (A 0) (A 253))) (C (A 0) (A 2)))))))) Pill.nh1623529c1fd0))

@[link_gen] theorem bell11_formula : (bellAt store table 11).fol = formula11 := by kernel_rfl

/-- the formula of row 26: None -/
noncomputable def formula26 : Noun := Pill.by.gut.battery

@[link_gen] theorem bell26_formula : (bellAt store table 26).fol = formula26 := by kernel_rfl

/-- The row of `s5/trim-trace-hints/$/^1/$/^1/$`. -/
noncomputable abbrev «s5/trim-trace-hints/$/^1/$/^1/$».row : Row := row12

theorem «s5/trim-trace-hints/$/^1/$/^1/$».row_at : table.get 12 = some «s5/trim-trace-hints/$/^1/$/^1/$».row := by kernel_rfl

/-- The nomm of `s5/trim-trace-hints/$/^1/$/^1/$`, as the dump has it. -/
noncomputable def «s5/trim-trace-hints/$/^1/$/^1/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 67108863) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 29) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n0 6) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 1) (C (C (A 0) (A 15)) (C (C (A 0) (C (A 0) (A 0))) (C (C (A 0) (C (A 0) (A 0))) (A 0))))) (C (C (A 1) (C (A 8) x242)) (C (A 0) (A 1)))))) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 28) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 15)) (C (C (A 0) (C (A 0) (A 0))) (C (C (A 0) (C (A 0) (A 0))) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) x242)) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 500152823659) (C (A 0) (A 0))) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 598) (C (A 0) (A 536870911)))) Pill.nh1545b036b4c0))) (Nomm.n0 1)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 27).fol) (some (Prod.mk (bellAt store table 27) (Prod.mk none Sock.dunno))))))

theorem «s5/trim-trace-hints/$/^1/$/^1/$».nomm_eq : nommOf store table «s5/trim-trace-hints/$/^1/$/^1/$».row.c = «s5/trim-trace-hints/$/^1/$/^1/$».nomm := by kernel_rfl

/-- **The first fact of `s5/trim-trace-hints/$/^1/$/^1/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/trim-trace-hints/$/^1/$/^1/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/trim-trace-hints/$/^1/$/^1/$».row.k x) :
    minkR lib gul t x (store.env «s5/trim-trace-hints/$/^1/$/^1/$».row.f) = nommG lib gul t x «s5/trim-trace-hints/$/^1/$/^1/$».nomm :=
  «s5/trim-trace-hints/$/^1/$/^1/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/trim-trace-hints/$/^1/$/^1/$».row_at row12_checked gul t hx

/-- the formula of row 12: s5/trim-trace-hints/$/^1/$/^1/$ -/
noncomputable def formula12 : Noun := (C (A 8) x513)

@[link_gen] theorem bell12_formula : (bellAt store table 12).fol = formula12 := by kernel_rfl

/-- the formula of row 27: None -/
noncomputable def formula27 : Noun := (C (A 8) x242)

@[link_gen] theorem bell27_formula : (bellAt store table 27).fol = formula27 := by kernel_rfl

/-- The row of `s5/trim-trace-hints/$/^1/$/^2/$`. -/
noncomputable abbrev «s5/trim-trace-hints/$/^1/$/^2/$».row : Row := row13

theorem «s5/trim-trace-hints/$/^1/$/^2/$».row_at : table.get 13 = some «s5/trim-trace-hints/$/^1/$/^2/$».row := by kernel_rfl

/-- The nomm of `s5/trim-trace-hints/$/^1/$/^2/$`, as the dump has it. -/
noncomputable def «s5/trim-trace-hints/$/^1/$/^2/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 500152823659) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (C (A 500152823659) (C (A 0) (A 0))))))

theorem «s5/trim-trace-hints/$/^1/$/^2/$».nomm_eq : nommOf store table «s5/trim-trace-hints/$/^1/$/^2/$».row.c = «s5/trim-trace-hints/$/^1/$/^2/$».nomm := by kernel_rfl

/-- **The first fact of `s5/trim-trace-hints/$/^1/$/^2/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/trim-trace-hints/$/^1/$/^2/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/trim-trace-hints/$/^1/$/^2/$».row.k x) :
    minkR lib gul t x (store.env «s5/trim-trace-hints/$/^1/$/^2/$».row.f) = nommG lib gul t x «s5/trim-trace-hints/$/^1/$/^2/$».nomm :=
  «s5/trim-trace-hints/$/^1/$/^2/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/trim-trace-hints/$/^1/$/^2/$».row_at row13_checked gul t hx

/-- the formula of row 13: s5/trim-trace-hints/$/^1/$/^2/$ -/
noncomputable def formula13 : Noun := (C (A 8) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1702194275)) (C (A 0) (A 12)))) x514)) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell13_formula : (bellAt store table 13).fol = formula13 := by kernel_rfl

/-- The row of `s5/trim-trace-hints/$/^1/$/^3/$`. -/
noncomputable abbrev «s5/trim-trace-hints/$/^1/$/^3/$».row : Row := row14

theorem «s5/trim-trace-hints/$/^1/$/^3/$».row_at : table.get 14 = some «s5/trim-trace-hints/$/^1/$/^3/$».row := by kernel_rfl

/-- The nomm of `s5/trim-trace-hints/$/^1/$/^3/$`, as the dump has it. -/
noncomputable def «s5/trim-trace-hints/$/^1/$/^3/$».nomm : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) n63 n86)

theorem «s5/trim-trace-hints/$/^1/$/^3/$».nomm_eq : nommOf store table «s5/trim-trace-hints/$/^1/$/^3/$».row.c = «s5/trim-trace-hints/$/^1/$/^3/$».nomm := by kernel_rfl

/-- **The first fact of `s5/trim-trace-hints/$/^1/$/^3/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/trim-trace-hints/$/^1/$/^3/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/trim-trace-hints/$/^1/$/^3/$».row.k x) :
    minkR lib gul t x (store.env «s5/trim-trace-hints/$/^1/$/^3/$».row.f) = nommG lib gul t x «s5/trim-trace-hints/$/^1/$/^3/$».nomm :=
  «s5/trim-trace-hints/$/^1/$/^3/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/trim-trace-hints/$/^1/$/^3/$».row_at row14_checked gul t hx

/-- the formula of row 14: s5/trim-trace-hints/$/^1/$/^3/$ -/
noncomputable def formula14 : Noun := (C (A 6) (C Pill.comp.ha5658211f050 Pill.nh8cf3a1c2de17))

@[link_gen] theorem bell14_formula : (bellAt store table 14).fol = formula14 := by kernel_rfl

/-- the formula of row 15: s5/trim-trace-hints/$/^1/$ -/
noncomputable def formula15 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 250)))) (C (C (A 0) (A 12)) (C (A 8) (C (C (A 8) (C Pill.nhc0dff7d8e9b7 Pill.nh2df1222b8a79)) (C (A 8) Pill.nh2af545f01982))))))

@[link_gen] theorem bell15_formula : (bellAt store table 15).fol = formula15 := by kernel_rfl

/-- the formula of row 28: s15/by/key -/
noncomputable def formula28 : Noun := Pill.by.key.arm

@[link_gen] theorem bell28_formula : (bellAt store table 28).fol = formula28 := by kernel_rfl

/-- the formula of row 29: None -/
noncomputable def formula29 : Noun := Pill.in.uni.battery

@[link_gen] theorem bell29_formula : (bellAt store table 29).fol = formula29 := by kernel_rfl

/-- the formula of row 30: s16/lte/$ -/
noncomputable def formula30 : Noun := Pill.lte.battery

@[link_gen] theorem bell30_formula : (bellAt store table 30).fol = formula30 := by kernel_rfl

/-- the formula of row 31: None -/
noncomputable def formula31 : Noun := Pill.by.del.battery

@[link_gen] theorem bell31_formula : (bellAt store table 31).fol = formula31 := by kernel_rfl

/-- the formula of row 32: s16/dec/$ -/
noncomputable def formula32 : Noun := Pill.dec.battery

@[link_gen] theorem bell32_formula : (bellAt store table 32).fol = formula32 := by kernel_rfl

/-- The row of `s5/trim-trace-hints/$/^1/$`. -/
noncomputable abbrev «s5/trim-trace-hints/$/^1/$».row : Row := row15

theorem «s5/trim-trace-hints/$/^1/$».row_at : table.get 15 = some «s5/trim-trace-hints/$/^1/$».row := by kernel_rfl

/-- The nomm of `s5/trim-trace-hints/$/^1/$`, as the dump has it. -/
noncomputable def «s5/trim-trace-hints/$/^1/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 250)) (Nomm.n0 12) n93)

theorem «s5/trim-trace-hints/$/^1/$».nomm_eq : nommOf store table «s5/trim-trace-hints/$/^1/$».row.c = «s5/trim-trace-hints/$/^1/$».nomm := by kernel_rfl

/-- **The first fact of `s5/trim-trace-hints/$/^1/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/trim-trace-hints/$/^1/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/trim-trace-hints/$/^1/$».row.k x) :
    minkR lib gul t x (store.env «s5/trim-trace-hints/$/^1/$».row.f) = nommG lib gul t x «s5/trim-trace-hints/$/^1/$».nomm :=
  «s5/trim-trace-hints/$/^1/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/trim-trace-hints/$/^1/$».row_at row15_checked gul t hx

/-- the formula of row 33: None -/
noncomputable def formula33 : Noun := Pill.by.got.battery

@[link_gen] theorem bell33_formula : (bellAt store table 33).fol = formula33 := by kernel_rfl

/-- the formula of row 34: None -/
noncomputable def formula34 : Noun := Pill.ju.get.battery

@[link_gen] theorem bell34_formula : (bellAt store table 34).fol = formula34 := by kernel_rfl

/-- the formula of row 35: s15/turn/$ -/
noncomputable def formula35 : Noun := Pill.turn.battery

@[link_gen] theorem bell35_formula : (bellAt store table 35).fol = formula35 := by kernel_rfl

/-- the formula of row 36: s15/roll/$ -/
noncomputable def formula36 : Noun := Pill.roll.battery

@[link_gen] theorem bell36_formula : (bellAt store table 36).fol = formula36 := by kernel_rfl

/-- the formula of row 37: None -/
noncomputable def formula37 : Noun := Pill.by.rep.battery

@[link_gen] theorem bell37_formula : (bellAt store table 37).fol = formula37 := by kernel_rfl

/-- The row of `s5/trim-trace-hints/$`. -/
noncomputable abbrev «s5/trim-trace-hints/$».row : Row := row16

theorem «s5/trim-trace-hints/$».row_at : table.get 16 = some «s5/trim-trace-hints/$».row := by kernel_rfl

/-- The nomm of `s5/trim-trace-hints/$`, as the dump has it. -/
noncomputable def «s5/trim-trace-hints/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) n101)

theorem «s5/trim-trace-hints/$».nomm_eq : nommOf store table «s5/trim-trace-hints/$».row.c = «s5/trim-trace-hints/$».nomm := by kernel_rfl

/-- **The first fact of `s5/trim-trace-hints/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/trim-trace-hints/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/trim-trace-hints/$».row.k x) :
    minkR lib gul t x (store.env «s5/trim-trace-hints/$».row.f) = nommG lib gul t x «s5/trim-trace-hints/$».nomm :=
  «s5/trim-trace-hints/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/trim-trace-hints/$».row_at row16_checked gul t hx

/-- the formula of row 16: s5/trim-trace-hints/$ -/
noncomputable def formula16 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 8) (C Pill.comp.hd6e6363b4320 (C (C (A 1) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 7365736)) (C (A 0) (A 12)))) Pill.nh397dab186dbb)) (C (A 1) (A 1))))) x39))) (C (A 0) (A 1))))) x45))))

@[link_gen] theorem bell16_formula : (bellAt store table 16).fol = formula16 := by kernel_rfl

/-- the formula of row 38: None -/
noncomputable def formula38 : Noun := Pill.by.rep.battery

@[link_gen] theorem bell38_formula : (bellAt store table 38).fol = formula38 := by kernel_rfl

/-- the formula of row 39: None -/
noncomputable def formula39 : Noun := Pill.by.run.battery

@[link_gen] theorem bell39_formula : (bellAt store table 39).fol = formula39 := by kernel_rfl

/-- The row of `row17/`. -/
noncomputable abbrev «row17/».row : Row := row17

theorem «row17/».row_at : table.get 17 = some «row17/».row := by kernel_rfl

/-- The nomm of `row17/`, as the dump has it. -/
noncomputable def «row17/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row17/».nomm_eq : nommOf store table «row17/».row.c = «row17/».nomm := by kernel_rfl

/-- **The first fact of `row17/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row17/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row17/».row.k x) :
    minkR lib gul t x (store.env «row17/».row.f) = nommG lib gul t x «row17/».nomm :=
  «row17/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row17/».row_at row17_checked gul t hx

end Gen.TrimTraceHints
end Link
end Formalization
