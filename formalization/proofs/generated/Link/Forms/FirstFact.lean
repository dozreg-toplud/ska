import proofs.generated.Link.Forms.Checked
import proofs.Link.Checker.Attr

/-
The first fact of each arm of this table (`ARM.runs_nomm`): `+mink` on the arm's formula in the pill returns what the
Lean evaluator of nomm returns on the arm's nomm.  It follows from the row's check by the theorem of the checker.
Arms: s6/form-meet/$ s6/form-slot/$ s6/form-edit/$ s6/form-cap/$ s6/form-rets/$ s6/rets-form/$ s6/rets-size/$ s6/rets-trim/$ s6/form-know/$ s6/form-test/$ s6/form-of/$/^0/$ s6/form-of/$ s6/nomm-callees/$/^0/$ s6/nomm-callees/$ s6/scc-of/$ s6/rets-scc/$/^0/$/^0/$ s6/rets-scc/$/^0/$ s6/inlined/$/^0/$ s6/rets-scc/$/^2/$ s6/rets-scc/$/^3/$/^0/$ s6/rets-scc/$/^3/$/^1/$ s6/rets-scc/$/^3/$ s6/rets-scc/$ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.Forms

open Nock

open SkaModel

noncomputable def x517 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 97)) (C (A 0) (A 6)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C (A 5) (C (C (A 1) (A 107)) (C (A 0) (A 12)))) (C (A 1) (A 1))))) (C (C (A 6) (C Pill.nh7e4730c92183 (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))))
noncomputable def x518 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 110)) (C (A 0) (A 12)))) (C (C (C (A 1) (A 0)) (C (C (A 0) (A 26)) (C (A 0) (A 27)))) (C (A 11) (C (C (A 1936945012) (C (A 5) (C (C (A 1) (A 107)) (C (A 0) (A 12))))) (C (A 6) (C Pill.nh7e4730c92183 (C (C (A 1) (A 0)) (C (C (A 1) (A 0)) (C (C (C (A 1) (A 107)) (C (A 0) (A 26))) (C (C (A 1) (A 107)) (C (A 0) (A 27)))))))))))
noncomputable def n2 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 6647407)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) x517)) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 28) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 97)) (Nomm.n0 6)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n5 (Nomm.n1 (A 107)) (Nomm.n0 12)) (Nomm.n1 (A 1))) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 13)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))))))) (Nomm.n0 1))
noncomputable def n3 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 6647407)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) x517)) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 122) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 97)) (Nomm.n0 6)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n5 (Nomm.n1 (A 107)) (Nomm.n0 12)) (Nomm.n1 (A 1))) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 13)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))))))) (Nomm.n0 1))
noncomputable def n4 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 31) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 6647407)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C Pill.comp.ha5658211f050 (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 99)) (C (A 0) (A 12)))) (C (C (C (A 1) (A 0)) (C (C (A 0) (A 26)) (C (A 0) (A 27)))) (C (A 6) x518)))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 124) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 99)) (Nomm.n0 12)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n0 26) (Nomm.n0 27))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 110)) (Nomm.n0 12)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n0 26) (Nomm.n0 27))) (Nomm.n11d 1936945012 (Nomm.n5 (Nomm.n1 (A 107)) (Nomm.n0 12)) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 13)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.cons (Nomm.n1 (A 107)) (Nomm.n0 26)) (Nomm.cons (Nomm.n1 (A 107)) (Nomm.n0 27))))) (store.env 1178)))))))) (Nomm.n0 1))
noncomputable def n5 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 6647407)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C Pill.comp.ha5658211f050 (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 99)) (C (A 0) (A 12)))) (C (C (C (A 1) (A 0)) (C (C (A 0) (A 26)) (C (A 0) (A 27)))) (C (A 6) x518)))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 506) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 99)) (Nomm.n0 12)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n0 26) (Nomm.n0 27))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 110)) (Nomm.n0 12)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n0 26) (Nomm.n0 27))) (Nomm.n11d 1936945012 (Nomm.n5 (Nomm.n1 (A 107)) (Nomm.n0 12)) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 13)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.cons (Nomm.n1 (A 107)) (Nomm.n0 26)) (Nomm.cons (Nomm.n1 (A 107)) (Nomm.n0 27))))) (store.env 1178)))))))) (Nomm.n0 1))
noncomputable def n6 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 26) (Nomm.cons (Nomm.n0 10) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 8388607) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.dec.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6514020) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 1019) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 29).fol) (some (Prod.mk (bellAt store table 29) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 31)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno))))) (Nomm.n0 1))
noncomputable def n7 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 59) (Nomm.cons (Nomm.n0 27) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 16777215) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.dec.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6514020) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 2043) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 29).fol) (some (Prod.mk (bellAt store table 29) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 63)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 511) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 6647407) (A 6647407)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 0) (A 12)) (C (C (C (A 1) (A 99)) (C (C (A 0) (A 26)) (C (A 0) (A 27)))) (C (C (A 1) (A 110)) (C (C (A 0) (A 26)) (C (A 0) (A 27)))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 1020)) (Nomm.n5 (Nomm.n1 (A 99)) (Nomm.n0 2040)) (Nomm.n1 (A 1))) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 2042)) (Nomm.n5 (Nomm.n1 (A 99)) (Nomm.n0 4084)) (Nomm.n1 (A 1))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))))) (Nomm.cons (Nomm.n0 14) (Nomm.n0 6))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n0 12) (Nomm.cons (Nomm.n1 (A 99)) (Nomm.cons (Nomm.n0 26) (Nomm.n0 27))) (Nomm.cons (Nomm.n1 (A 110)) (Nomm.cons (Nomm.n0 26) (Nomm.n0 27))))))))
noncomputable def n8 : Nomm := (Nomm.n7 n6 n7)
noncomputable def n9 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 2)) (Nomm.n1 (A 6647407)) n8)
noncomputable def n10 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 6)) (Nomm.n1 (A 6647407)) n9)
noncomputable def n11 : Nomm := (Nomm.n7 n5 n10)
noncomputable def n12 : Nomm := (Nomm.n7 n4 n11)
noncomputable def n13 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 123)) (Nomm.n1 (A 6647407)) n12)
noncomputable def n14 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6647407)) (Nomm.n0 60)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6647407)) (Nomm.n0 122)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))) (Nomm.n1 (A 6647407)) n13)
noncomputable def n15 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n0 6) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n0 2) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))) (Nomm.n1 (A 6647407)) n14)
noncomputable def n16 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n0 6) (Nomm.n6 (Nomm.n0 2) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 97)) n15)
noncomputable def n17 : Nomm := (Nomm.n7 n3 n16)
noncomputable def n18 : Nomm := (Nomm.n7 n2 n17)
noncomputable def n19 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n0 12) (Nomm.n0 26)) (Nomm.n0 12) n18)
noncomputable def n20 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7368564)) (Nomm.n0 26)) (Nomm.n0 12) n19)
noncomputable def x519 : Noun := link_no_info% C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 1020))) (C (C (A 5) (C (C (A 1) (A 99)) (C (A 0) (A 2040)))) (C (A 1) (A 1))))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 2042))) (C (C (A 5) (C (C (A 1) (A 99)) (C (A 0) (A 4084)))) (C (A 1) (A 1))))) (C (C (A 1) (A 0)) (C (A 1) (A 1)))))))
noncomputable def x520 : Noun := link_no_info% C (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 59)) (C (C (A 0) (A 27)) (C (A 8) (C (C (A 9) (C (A 2398) (C (A 0) (A 16777215)))) Pill.comp.h3127f12a6875))))) (C (A 0) (A 63)))))) (C (A 8) (C (C (A 9) (C (A 195323) (C (A 0) (A 511)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) x519)) (C (C (A 0) (A 14)) (C (A 0) (A 6))))) (C (A 0) (A 2))))))))
noncomputable def x521 : Noun := link_no_info% C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C (C (A 1) (A 6647407)) (C (A 8) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 26)) (C (C (A 0) (A 10)) (C (A 8) (C (C (A 9) (C (A 2398) (C (A 0) (A 8388607)))) Pill.comp.h47dda269512b))))) (C (A 0) (A 31)))))) (C (A 8) x520)))))
noncomputable def x522 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 123)))) (C (C (A 1) (A 6647407)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 89942) (C (A 0) (A 31)))) Pill.comp.h2ea7983ea251)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 89942) (C (A 0) (A 63)))) Pill.nh8c00581c20cd)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 1) (A 6647407)) x521))))))))
noncomputable def x523 : Noun := link_no_info% C (A 6) (C Pill.nhffd52aa46ce2 (C (C (A 1) (A 6647407)) (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 6647407)) (C (A 0) (A 60)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 6647407)) (C (A 0) (A 122)))) (C (C (A 1) (A 0)) (C (A 1) (A 1)))))))) (C (C (A 1) (A 6647407)) (C (A 6) x522))))))
noncomputable def x524 : Noun := link_no_info% C (C (A 5) (C (C (A 0) (A 12)) (C (A 0) (A 26)))) (C (C (A 0) (A 12)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 22516) (C (A 0) (A 7)))) Pill.comp.h9ec1dc9ce37c)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 22516) (C (A 0) (A 15)))) Pill.comp.hfb68a35652b8)) (C (A 6) (C (C (A 6) (C (C (A 0) (A 6)) Pill.nhaeebb9b5be0b)) (C (C (A 1) (A 97)) x523))))))))
noncomputable def n27 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 6647407)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C Pill.comp.ha5658211f050 (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 99)) (C (A 0) (A 12)))) (C (C (C (A 1) (A 0)) (C (C (A 0) (A 26)) (C (A 0) (A 27)))) (C (A 6) x518)))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 29) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 99)) (Nomm.n0 12)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n0 26) (Nomm.n0 27))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 110)) (Nomm.n0 12)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n0 26) (Nomm.n0 27))) (Nomm.n11d 1936945012 (Nomm.n5 (Nomm.n1 (A 107)) (Nomm.n0 12)) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 13)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.cons (Nomm.n1 (A 107)) (Nomm.n0 26)) (Nomm.cons (Nomm.n1 (A 107)) (Nomm.n0 27))))) (store.env 1178)))))))) (Nomm.n0 1))
noncomputable def n28 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1048575) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.cap.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7364963) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 60) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 36).fol) (some (Prod.mk (bellAt store table 36) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n29 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 2)) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1048575) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.mas.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7561581) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 60) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 37).fol) (some (Prod.mk (bellAt store table 37) (Prod.mk none Sock.dunno)))))) (Nomm.n0 10)) (Nomm.n0 3)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 1).fol) (some (Prod.mk (bellAt store table 1) (Prod.mk none Sock.dunno)))))) (Nomm.n11d 1936945012 (Nomm.n5 (Nomm.n1 (A 3)) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1048575) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.mas.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7561581) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 60) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 37).fol) (some (Prod.mk (bellAt store table 37) (Prod.mk none Sock.dunno)))))) (Nomm.n0 11)) (Nomm.n0 3)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 1).fol) (some (Prod.mk (bellAt store table 1) (Prod.mk none Sock.dunno)))))) (store.env 1278)))
noncomputable def n30 : Nomm := (Nomm.n7 n28 n29)
noncomputable def n31 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 2)) (Nomm.n1 (A 7368564)) n30)
noncomputable def n32 : Nomm := (Nomm.n7 n27 n31)
noncomputable def n33 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 13)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n0 13) n32)
noncomputable def n34 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 97)) (Nomm.n0 13)) (Nomm.n1 (A 7368564)) n33)
noncomputable def x525 : Noun := link_no_info% C (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C Pill.nh0e8b07275f6e (C (A 0) (A 10)))) (C (A 0) (A 3)))))))) (C (A 11) (C (C (A 1936945012) (C (A 5) (C (C (A 1) (A 3)) (C (A 0) (A 2))))) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C Pill.nh0e8b07275f6e (C (A 0) (A 11)))) (C (A 0) (A 3))))))))))
noncomputable def x526 : Noun := link_no_info% C Pill.nh7e4730c92183 (C (C (A 0) (A 13)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 89942) (C (A 0) (A 7)))) Pill.comp.h71fd9e0501bb)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C (C (A 1) (A 7368564)) (C (A 8) (C Pill.nh17a312f5f21e (C (A 6) (C (C (A 5) (C (C (A 1) (A 2)) (C (A 0) (A 2)))) x525))))))))))
noncomputable def n37 : Nomm := (Nomm.cons (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6647407)) (Nomm.n0 27)) (Nomm.n1 (C (A 0) (C (A 6647407) (A 6647407)))) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 6647407)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C Pill.comp.ha5658211f050 (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 99)) (C (A 0) (A 12)))) (C (C (C (A 1) (A 0)) (C (C (A 0) (A 26)) (C (A 0) (A 27)))) (C (A 6) x518)))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 59) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 99)) (Nomm.n0 12)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n0 26) (Nomm.n0 27))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 110)) (Nomm.n0 12)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n0 26) (Nomm.n0 27))) (Nomm.n11d 1936945012 (Nomm.n5 (Nomm.n1 (A 107)) (Nomm.n0 12)) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 13)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.cons (Nomm.n1 (A 107)) (Nomm.n0 26)) (Nomm.cons (Nomm.n1 (A 107)) (Nomm.n0 27))))) (store.env 1178))))))))) (Nomm.n0 1))
noncomputable def n38 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1048575) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.cap.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7364963) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 60) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 36).fol) (some (Prod.mk (bellAt store table 36) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n39 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 2)) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n1 (A 99)) (Nomm.cons (Nomm.n7 (Nomm.n10 27 (Nomm.n0 10) (Nomm.n10 12 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1048575) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.mas.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7561581) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 60) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 37).fol) (some (Prod.mk (bellAt store table 37) (Prod.mk none Sock.dunno)))))) (Nomm.n0 3))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno))))) (Nomm.n0 11)))) (Nomm.n11d 1936945012 (Nomm.n5 (Nomm.n1 (A 3)) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n1 (A 99)) (Nomm.cons (Nomm.n0 10) (Nomm.n7 (Nomm.n10 27 (Nomm.n0 11) (Nomm.n10 12 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1048575) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.mas.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7561581) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 60) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 37).fol) (some (Prod.mk (bellAt store table 37) (Prod.mk none Sock.dunno)))))) (Nomm.n0 3))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno)))))))) (store.env 825)))
noncomputable def n40 : Nomm := (Nomm.n7 n38 n39)
noncomputable def n41 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 2)) (Nomm.n1 (A 7368564)) n40)
noncomputable def n42 : Nomm := (Nomm.n7 n37 n41)
noncomputable def n43 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 97)) (Nomm.n0 27)) (Nomm.n1 (A 0)) (Nomm.n5 (Nomm.n1 (A 7368564)) (Nomm.n0 27))) (Nomm.n1 (A 7368564)) n42)
noncomputable def x527 : Noun := link_no_info% C (C (A 7) (C (C (A 0) (A 3)) (C (C (A 1) (A 99)) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 27) (C (A 0) (A 10))) Pill.nhf057c2a153bb)))) (C (A 0) (A 11)))))) (C (A 11) (C (C (A 1936945012) (C (A 5) (C (C (A 1) (A 3)) (C (A 0) (A 2))))) (C (A 7) (C (C (A 0) (A 3)) (C (C (A 1) (A 99)) (C (C (A 0) (A 10)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 27) (C (A 0) (A 11))) Pill.nhf057c2a153bb))))))))))
noncomputable def x528 : Noun := link_no_info% C (C (A 6) (C (C (A 5) (C (C (A 1) (A 6647407)) (C (A 0) (A 27)))) (C (C (A 1) (C (A 0) (C (A 6647407) (A 6647407)))) (C (A 8) (C (C (A 9) (C (A 89942) (C (A 0) (A 7)))) Pill.comp.h33e37faac32a))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C (C (A 1) (A 7368564)) (C (A 8) (C Pill.nh17a312f5f21e (C (A 6) (C (C (A 5) (C (C (A 1) (A 2)) (C (A 0) (A 2)))) x527)))))))
noncomputable def n46 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 50) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 524287) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.dec.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6514020) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 29) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 29).fol) (some (Prod.mk (bellAt store table 29) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 3).fol) (some (Prod.mk (bellAt store table 3) (Prod.mk none Sock.dunno))))) (Nomm.n0 1))
noncomputable def n47 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 115) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1048575) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.dec.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6514020) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 61) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 29).fol) (some (Prod.mk (bellAt store table 29) (Prod.mk none Sock.dunno))))))) (Nomm.n0 3)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 3).fol) (some (Prod.mk (bellAt store table 3) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 31) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 6647407) (A 6647407)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 0) (A 12)) (C (C (C (A 1) (A 99)) (C (C (A 0) (A 26)) (C (A 0) (A 27)))) (C (C (A 1) (A 110)) (C (C (A 0) (A 26)) (C (A 0) (A 27)))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n5 (Nomm.n1 (A 99)) (Nomm.n0 120))) (Nomm.cons (Nomm.n0 14) (Nomm.n0 6))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n0 12) (Nomm.cons (Nomm.n1 (A 99)) (Nomm.cons (Nomm.n0 26) (Nomm.n0 27))) (Nomm.cons (Nomm.n1 (A 110)) (Nomm.cons (Nomm.n0 26) (Nomm.n0 27))))))))
noncomputable def n48 : Nomm := (Nomm.n7 n46 n47)
noncomputable def n49 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 13)) (Nomm.n1 (A 6647407)) n48)
noncomputable def n50 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 107)) (Nomm.n0 24)) (Nomm.n0 12) n49)
noncomputable def x529 : Noun := link_no_info% C (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 115)) (C (A 8) (C (C (A 9) (C (A 2398) (C (A 0) (A 1048575)))) Pill.comp.h1fb266ca8b2c)))) (C (A 0) (A 3)))))) (C (A 8) (C (C (A 9) (C (A 195323) (C (A 0) (A 31)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 5) (C (C (A 1) (A 99)) (C (A 0) (A 120)))))) (C (C (A 0) (A 14)) (C (A 0) (A 6))))) (C (A 0) (A 2))))))))
noncomputable def x530 : Noun := link_no_info% C Pill.comp.ha5658211f050 (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 110)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 107)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 11) (C (C (A 1936945012) (C (A 5) (C (C (A 1) (A 99)) (C (A 0) (A 12))))) Pill.nhdd3d393253e3)))))))))
noncomputable def n53 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 524287) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.lth.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6845548) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 29) (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 2)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 39).fol) (some (Prod.mk (bellAt store table 39) (Prod.mk none Sock.dunno))))))
noncomputable def n54 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 50) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 524287) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.dec.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6514020) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 29) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 29).fol) (some (Prod.mk (bellAt store table 29) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 7).fol) (some (Prod.mk (bellAt store table 7) (Prod.mk none Sock.dunno))))) (Nomm.n0 1))
noncomputable def n55 : Nomm := (Nomm.cons (Nomm.n1 (A 99)) (Nomm.cons (Nomm.n0 2) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 115) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1048575) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.sub.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6452595) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 61) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 1) (A 1)) Pill.nha70461879b8f)))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 6) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 6).fol) (some (Prod.mk (bellAt store table 6) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 40).fol) (some (Prod.mk (bellAt store table 40) (Prod.mk none Sock.dunno))))))) (Nomm.n0 3)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 7).fol) (some (Prod.mk (bellAt store table 7) (Prod.mk none Sock.dunno)))))))
noncomputable def n56 : Nomm := (Nomm.n7 n54 n55)
noncomputable def n57 : Nomm := (Nomm.n6 n53 (Nomm.n1 (A 0)) n56)
noncomputable def x531 : Noun := link_no_info% C (A 10) (C (C (A 6) (C (C (A 0) (A 115)) (C (A 8) (C (C (A 9) (C (A 79) (C (A 0) (A 1048575)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 61)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 5620) (C (A 0) (A 15)))) Pill.comp.hfccb6ab58cc1)))))) (C (A 0) (A 2)))))))))) (C (A 0) (A 3)))
noncomputable def x532 : Noun := link_no_info% C (C (A 8) (C (C (A 9) (C (A 2399) (C (A 0) (A 524287)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 29)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 2)))))) (C (A 0) (A 2)))))))) (C (C (A 1) (A 0)) (C (A 8) (C Pill.nhe0b5ec08b45a (C (C (A 1) (A 99)) (C (C (A 0) (A 2)) (C (A 9) (C (A 2) x531)))))))
noncomputable def n60 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1048575) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.cap.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7364963) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 60) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 36).fol) (some (Prod.mk (bellAt store table 36) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n61 : Nomm := (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 6647407) (A 6647407)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 0) (A 12)) (C (C (C (A 1) (A 99)) (C (C (A 0) (A 26)) (C (A 0) (A 27)))) (C (C (A 1) (A 110)) (C (C (A 0) (A 26)) (C (A 0) (A 27)))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 12) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 26 (Nomm.n0 10) (Nomm.n10 12 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1048575) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.mas.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7561581) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 60) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 37).fol) (some (Prod.mk (bellAt store table 37) (Prod.mk none Sock.dunno)))))) (Nomm.n0 3))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 8).fol) (some (Prod.mk (bellAt store table 8) (Prod.mk none Sock.dunno)))))) (Nomm.n0 27))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n0 12) (Nomm.cons (Nomm.n1 (A 99)) (Nomm.cons (Nomm.n0 26) (Nomm.n0 27))) (Nomm.cons (Nomm.n1 (A 110)) (Nomm.cons (Nomm.n0 26) (Nomm.n0 27))))))))
noncomputable def n62 : Nomm := (Nomm.n11d 1936945012 (Nomm.n5 (Nomm.n1 (A 3)) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 6647407) (A 6647407)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 0) (A 12)) (C (C (C (A 1) (A 99)) (C (C (A 0) (A 26)) (C (A 0) (A 27)))) (C (C (A 1) (A 110)) (C (C (A 0) (A 26)) (C (A 0) (A 27)))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 12) (Nomm.cons (Nomm.n0 26) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 26 (Nomm.n0 11) (Nomm.n10 12 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1048575) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.mas.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7561581) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 60) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 37).fol) (some (Prod.mk (bellAt store table 37) (Prod.mk none Sock.dunno)))))) (Nomm.n0 3))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 8).fol) (some (Prod.mk (bellAt store table 8) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n0 12) (Nomm.cons (Nomm.n1 (A 99)) (Nomm.cons (Nomm.n0 26) (Nomm.n0 27))) (Nomm.cons (Nomm.n1 (A 110)) (Nomm.cons (Nomm.n0 26) (Nomm.n0 27)))))))) (store.env 947))
noncomputable def n63 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 2)) (Nomm.n0 2)) n61 n62)
noncomputable def n64 : Nomm := (Nomm.n7 n60 n63)
noncomputable def n65 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6647407)) (Nomm.n0 26)) (Nomm.n1 (C (A 1) (C (A 6647407) (A 6647407)))) (Nomm.cons (Nomm.n5 (Nomm.n1 (A 99)) (Nomm.n0 52)) (Nomm.cons (Nomm.n0 106) (Nomm.n0 107)))) (Nomm.n0 1)) n64)
noncomputable def n66 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 12)) (Nomm.n6 (Nomm.n0 27) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 6647407)) (Nomm.n0 26)) (Nomm.n1 (C (A 110) (C (A 6647407) (A 6647407)))) (Nomm.n0 26)) (Nomm.n0 26)) n65)
noncomputable def n67 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 26)) (Nomm.n5 (Nomm.n1 (A 107)) (Nomm.n0 52)) (Nomm.n1 (A 1))) (Nomm.n0 26) n66)
noncomputable def n68 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 97)) (Nomm.n0 26)) (Nomm.n6 (Nomm.n6 (Nomm.n0 27) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 12)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))) (Nomm.n1 (A 7368564)) (Nomm.n1 (A 97))) n67)
noncomputable def x533 : Noun := link_no_info% C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 195323) (C (A 0) (A 15)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 12)) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 26) (C (A 0) (A 10))) Pill.nhf057c2a153bb)))))) (C (A 0) (A 27))))) (C (A 0) (A 2)))))))))
noncomputable def x534 : Noun := link_no_info% C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 195323) (C (A 0) (A 15)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 12)) (C (C (A 0) (A 26)) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 26) (C (A 0) (A 11))) Pill.nhf057c2a153bb))))))))) (C (A 0) (A 2)))))))))
noncomputable def x535 : Noun := link_no_info% C (C (A 6) (C (C (A 5) (C (C (A 1) (A 6647407)) (C (A 0) (A 26)))) (C (C (A 1) (C (A 1) (C (A 6647407) (A 6647407)))) (C (C (A 5) (C (C (A 1) (A 99)) (C (A 0) (A 52)))) (C (C (A 0) (A 106)) (C (A 0) (A 107))))))) (C (A 8) (C Pill.nh17a312f5f21e (C (A 6) (C (C (A 5) (C (C (A 1) (A 2)) (C (A 0) (A 2)))) (C x533 (C (A 11) (C (C (A 1936945012) (C (A 5) (C (C (A 1) (A 3)) (C (A 0) (A 2))))) x534)))))))
noncomputable def x536 : Noun := link_no_info% C (C (A 6) (C (C (A 3) (C (A 0) (A 26))) (C (C (A 5) (C (C (A 1) (A 107)) (C (A 0) (A 52)))) (C (A 1) (A 1))))) (C (C (A 0) (A 26)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 12)))) (C (C (A 6) (C (C (A 0) (A 27)) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 6647407)) (C (A 0) (A 26)))) (C (C (A 1) (C (A 110) (C (A 6647407) (A 6647407)))) (C (A 0) (A 26))))) (C (A 0) (A 26))))) (C (A 8) x535)))))
noncomputable def x537 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 97)) (C (A 0) (A 26)))) (C (C (A 6) (C (C (A 6) (C (C (A 0) (A 27)) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 12)))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 1) (A 0)) (C (A 1) (A 1)))))))) (C (C (A 1) (A 7368564)) (C (A 1) (A 97))))) (C (A 6) x536))
noncomputable def x538 : Noun := link_no_info% C (C (A 6) (C (C (A 3) (C (A 0) (A 12))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 3)) (C (A 0) (A 24)))) (C (C (A 6) (C (C (A 3) (C (A 0) (A 25))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 50)))) Pill.nh1833d4ce82d7)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 51)))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1)))
noncomputable def n75 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n10 28 (Nomm.n0 56) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 10).fol) (some (Prod.mk (bellAt store table 10) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n10 58 (Nomm.n0 5) (Nomm.n10 28 (Nomm.n0 121) (Nomm.n0 3))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 10).fol) (some (Prod.mk (bellAt store table 10) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.cons (Nomm.cons (Nomm.n1 (A 99)) (Nomm.cons (Nomm.n0 12) (Nomm.n0 4))) (Nomm.n0 5))))
noncomputable def n76 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 57)) (Nomm.n1 (C (A 7368564) (A 7368564))) (Nomm.n7 (Nomm.n10 58 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 6647407) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 7368564)) (C (A 0) (A 26)))) (C (C (A 1) (A 7368564)) (C (A 6) x537))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 121) (Nomm.cons (Nomm.n0 122) (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 1))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 8).fol) (some (Prod.mk (bellAt store table 8) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 6647407))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 12)))) (C (C (A 0) (A 13)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 97)) (C (A 0) (A 13)))) (C (C (A 1) (A 7368564)) (C (A 6) x526)))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 121) (Nomm.n0 122)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 1).fol) (some (Prod.mk (bellAt store table 1) (Prod.mk none Sock.dunno)))))) (Nomm.n0 58))))
noncomputable def n77 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 2097151) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 1014) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.has.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7561576) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 8094) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 41).fol) (some (Prod.mk (bellAt store table 41) (Prod.mk none Sock.dunno))))))
noncomputable def n78 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 2097151) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 2030) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.gut.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 8094) (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 7368564)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 42).fol) (some (Prod.mk (bellAt store table 42) (Prod.mk none Sock.dunno))))))
noncomputable def n79 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 1) (A 6647407)) Pill.nhdd3d393253e3)))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 2097151) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 2031) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.gut.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 8094) (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 42).fol) (some (Prod.mk (bellAt store table 42) (Prod.mk none Sock.dunno))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 5).fol) (some (Prod.mk (bellAt store table 5) (Prod.mk none Sock.dunno))))))
noncomputable def n80 : Nomm := (Nomm.n6 n77 n78 n79)
noncomputable def n81 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 7998)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) n80 (Nomm.n1 (A 6647407)))
noncomputable def n82 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 999)) (Nomm.n1 (A 6647407)) n81)
noncomputable def n83 : Nomm := (Nomm.cons n82 (Nomm.n0 5))
noncomputable def n84 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n10 58 (Nomm.n0 5) (Nomm.n10 28 (Nomm.n0 486) (Nomm.n0 3))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 10).fol) (some (Prod.mk (bellAt store table 10) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) n83)
noncomputable def n85 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n10 28 (Nomm.n0 114) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 10).fol) (some (Prod.mk (bellAt store table 10) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) n84)
noncomputable def n86 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n10 28 (Nomm.n0 114) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 10).fol) (some (Prod.mk (bellAt store table 10) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (A 97)) (Nomm.n7 (Nomm.n7 (Nomm.n10 58 (Nomm.n0 5) (Nomm.n10 28 (Nomm.n0 243) (Nomm.n0 3))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 10).fol) (some (Prod.mk (bellAt store table 10) (Prod.mk none Sock.dunno))))) (Nomm.n0 3))))
noncomputable def n87 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 31) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 0)) (A 6647407))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 6) x538) (C (C (C (A 8) (C (C (A 9) (C (A 89940) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 115)) (C (C (A 0) (A 29)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0))))))) (C (A 0) (A 2)))))))) (C (A 0) (A 13))) (C (C (A 0) (A 13)) (C (A 0) (A 13))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 498) (Nomm.n0 13)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 9).fol) (some (Prod.mk (bellAt store table 9) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n10 58 (Nomm.n0 4) (Nomm.n10 28 (Nomm.n0 998) (Nomm.n0 7))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 10).fol) (some (Prod.mk (bellAt store table 10) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n10 58 (Nomm.n0 13) (Nomm.n10 28 (Nomm.n0 2023) (Nomm.n0 15))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 10).fol) (some (Prod.mk (bellAt store table 10) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7368564)) (Nomm.n0 12)) (Nomm.n0 2) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7368564)) (Nomm.n0 4)) (Nomm.n0 6) (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6647407) (C (A 6647407) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 7368564)) (C (A 0) (A 12)))) (C (C (A 0) (A 26)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7368564)) (C (A 0) (A 26)))) (C (C (A 0) (A 12)) (C (A 6) x524)))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 28) (Nomm.cons (Nomm.n0 12) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n1 (A 4))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno)))))) (Nomm.n0 61)))))))
noncomputable def n88 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n10 28 (Nomm.n0 114) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 10).fol) (some (Prod.mk (bellAt store table 10) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) n87)
noncomputable def n89 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n10 28 (Nomm.n0 114) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 10).fol) (some (Prod.mk (bellAt store table 10) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n10 58 (Nomm.n0 4) (Nomm.n10 28 (Nomm.n0 243) (Nomm.n0 3))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 10).fol) (some (Prod.mk (bellAt store table 10) (Prod.mk none Sock.dunno))))) (Nomm.n0 2)) (Nomm.n0 5)))
noncomputable def n90 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n10 28 (Nomm.n0 229) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 10).fol) (some (Prod.mk (bellAt store table 10) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n10 58 (Nomm.n0 5) (Nomm.n10 28 (Nomm.n0 243) (Nomm.n0 3))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 10).fol) (some (Prod.mk (bellAt store table 10) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 6647407) (A 6647407)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 12)))) (C (C (A 0) (A 26)) (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 97)) (C (A 0) (A 27)))) (C (C (A 1) (A 0)) (C (A 5) (C (C (A 1) (A 7368564)) (C (A 0) (A 27))))))) (C (C (A 1) (A 7368564)) (C (A 8) x528)))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 2020) (Nomm.cons (Nomm.n0 28) (Nomm.n0 12))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno)))))) (Nomm.n0 5))))
noncomputable def n91 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 114)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n7 (Nomm.n10 28 (Nomm.n0 230) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 10).fol) (some (Prod.mk (bellAt store table 10) (Prod.mk none Sock.dunno))))) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n10 28 (Nomm.n0 229) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 10).fol) (some (Prod.mk (bellAt store table 10) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 58 (Nomm.n0 5) (Nomm.n10 28 (Nomm.n0 486) (Nomm.n0 3))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 10).fol) (some (Prod.mk (bellAt store table 10) (Prod.mk none Sock.dunno)))))))
noncomputable def n92 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 28)) (Nomm.n5 (Nomm.n1 (A 12)) (Nomm.n0 56)) (Nomm.n1 (A 1))) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n10 28 (Nomm.n0 114) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 10).fol) (some (Prod.mk (bellAt store table 10) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (A 6647407)) (Nomm.n7 (Nomm.n7 (Nomm.n10 58 (Nomm.n0 5) (Nomm.n10 28 (Nomm.n0 243) (Nomm.n0 3))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 10).fol) (some (Prod.mk (bellAt store table 10) (Prod.mk none Sock.dunno))))) (Nomm.n0 3)))) (Nomm.n11d 1936945012 (Nomm.n6 (Nomm.n3 (Nomm.n0 28)) (Nomm.n5 (Nomm.n1 (A 1851876717)) (Nomm.n0 56)) (Nomm.n1 (A 1))) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n10 28 (Nomm.n0 114) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 10).fol) (some (Prod.mk (bellAt store table 10) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 58 (Nomm.n0 5) (Nomm.n10 28 (Nomm.n0 974) (Nomm.n0 3))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 10).fol) (some (Prod.mk (bellAt store table 10) (Prod.mk none Sock.dunno)))))) (store.env 716)))
noncomputable def n93 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 28)) (Nomm.n5 (Nomm.n1 (A 11)) (Nomm.n0 56)) (Nomm.n1 (A 1))) n91 n92)
noncomputable def n94 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 28)) (Nomm.n5 (Nomm.n1 (A 10)) (Nomm.n0 56)) (Nomm.n1 (A 1))) n90 n93)
noncomputable def n95 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 28)) (Nomm.n5 (Nomm.n1 (A 7)) (Nomm.n0 56)) (Nomm.n1 (A 1))) n89 n94)
noncomputable def n96 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 28)) (Nomm.n5 (Nomm.n1 (A 6)) (Nomm.n0 56)) (Nomm.n1 (A 1))) n88 n95)
noncomputable def n97 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 28)) (Nomm.n5 (Nomm.n1 (A 5)) (Nomm.n0 56)) (Nomm.n1 (A 1))) n86 n96)
noncomputable def n98 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 28)) (Nomm.n5 (Nomm.n1 (A 4)) (Nomm.n0 56)) (Nomm.n1 (A 1))) (Nomm.cons (Nomm.n1 (A 97)) (Nomm.n7 (Nomm.n7 (Nomm.n10 28 (Nomm.n0 57) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 10).fol) (some (Prod.mk (bellAt store table 10) (Prod.mk none Sock.dunno))))) (Nomm.n0 3))) n97)
noncomputable def n99 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 28)) (Nomm.n5 (Nomm.n1 (A 3)) (Nomm.n0 56)) (Nomm.n1 (A 1))) (Nomm.cons (Nomm.n1 (A 97)) (Nomm.n7 (Nomm.n7 (Nomm.n10 28 (Nomm.n0 57) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 10).fol) (some (Prod.mk (bellAt store table 10) (Prod.mk none Sock.dunno))))) (Nomm.n0 3))) n98)
noncomputable def n100 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 28)) (Nomm.n5 (Nomm.n1 (A 2)) (Nomm.n0 56)) (Nomm.n1 (A 1))) n85 n99)
noncomputable def n101 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 28)) (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 56)) (Nomm.n1 (A 1))) (Nomm.cons (Nomm.cons (Nomm.n1 (A 107)) (Nomm.n0 57)) (Nomm.n0 58)) n100)
noncomputable def n102 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 28)) (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 56)) (Nomm.n1 (A 1))) n76 n101)
noncomputable def x539 : Noun := link_no_info% C (C (A 10) (C (C (A 58) (C (A 8) (C (C (A 9) (C (A 89940) (C (A 0) (A 15)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 121)) (C (C (A 0) (A 122)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 1))))))) (C (A 0) (A 2))))))))) (C (A 0) (A 1)))) (C (C (A 8) (C (C (A 9) (C (A 5622) (C (A 0) (A 15)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 121)) (C (A 0) (A 122)))) (C (A 0) (A 2)))))))) (C (A 0) (A 58)))
noncomputable def x540 : Noun := link_no_info% C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 57)))) (C (C (A 1) (C (A 7368564) (A 7368564))) (C (A 7) x539)))) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 28))) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 56)))) (C (A 1) (A 1))))) (C (C (C (C (A 1) (A 107)) (C (A 0) (A 57))) (C (A 0) (A 58))) (C (A 6) (C Pill.nha793c08b769e Pill.nhaaa920ac3315)))))
noncomputable def x541 : Noun := link_no_info% C Pill.nh05999bc092a0 (C (C (A 8) (C Pill.nhcc87f8874c47 (C (A 8) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 58) (C (A 0) (A 5))) (C (A 10) (C (C (A 28) (C (A 0) (A 121))) (C (A 0) (A 3)))))))) (C (C (C (A 1) (A 99)) (C (C (A 0) (A 12)) (C (A 0) (A 4)))) (C (A 0) (A 5))))))) (C (A 6) (C Pill.nh3e4869789666 x540)))
noncomputable def n106 : Nomm := (Nomm.n7 (Nomm.n10 6 (Nomm.n6 (Nomm.n3 (Nomm.n0 247)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1048575) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.put.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7632240) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 2014) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 43).fol) (some (Prod.mk (bellAt store table 43) (Prod.mk none Sock.dunno)))))) (Nomm.n0 6)) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 30 (Nomm.n0 246) (Nomm.n10 6 (Nomm.n7 (Nomm.n10 30 (Nomm.n0 122) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 12).fol) (some (Prod.mk (bellAt store table 12) (Prod.mk none Sock.dunno))))) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 12).fol) (some (Prod.mk (bellAt store table 12) (Prod.mk none Sock.dunno))))))
noncomputable def n107 : Nomm := (Nomm.n7 (Nomm.n10 30 (Nomm.n0 247) (Nomm.n10 6 (Nomm.n7 (Nomm.n10 30 (Nomm.n0 246) (Nomm.n10 6 (Nomm.n7 (Nomm.n10 30 (Nomm.n0 122) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 12).fol) (some (Prod.mk (bellAt store table 12) (Prod.mk none Sock.dunno))))) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 12).fol) (some (Prod.mk (bellAt store table 12) (Prod.mk none Sock.dunno))))) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 12).fol) (some (Prod.mk (bellAt store table 12) (Prod.mk none Sock.dunno)))))
noncomputable def n108 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 122)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n7 (Nomm.n10 30 (Nomm.n0 246) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 12).fol) (some (Prod.mk (bellAt store table 12) (Prod.mk none Sock.dunno))))) (Nomm.n7 (Nomm.n10 30 (Nomm.n0 246) (Nomm.n10 6 (Nomm.n7 (Nomm.n10 30 (Nomm.n0 245) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 12).fol) (some (Prod.mk (bellAt store table 12) (Prod.mk none Sock.dunno))))) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 12).fol) (some (Prod.mk (bellAt store table 12) (Prod.mk none Sock.dunno))))))
noncomputable def n109 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 30)) (Nomm.n5 (Nomm.n1 (A 12)) (Nomm.n0 60)) (Nomm.n1 (A 1))) (Nomm.n7 (Nomm.n10 30 (Nomm.n0 123) (Nomm.n10 6 (Nomm.n7 (Nomm.n10 30 (Nomm.n0 122) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 12).fol) (some (Prod.mk (bellAt store table 12) (Prod.mk none Sock.dunno))))) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 12).fol) (some (Prod.mk (bellAt store table 12) (Prod.mk none Sock.dunno))))) (Nomm.n11d 1936945012 (Nomm.n6 (Nomm.n3 (Nomm.n0 30)) (Nomm.n5 (Nomm.n1 (A 1851876717)) (Nomm.n0 60)) (Nomm.n1 (A 1))) (Nomm.n7 (Nomm.n10 30 (Nomm.n0 494) (Nomm.n10 6 (Nomm.n7 (Nomm.n10 30 (Nomm.n0 122) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 12).fol) (some (Prod.mk (bellAt store table 12) (Prod.mk none Sock.dunno))))) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 12).fol) (some (Prod.mk (bellAt store table 12) (Prod.mk none Sock.dunno))))) (store.env 1117)))
noncomputable def n110 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 30)) (Nomm.n5 (Nomm.n1 (A 11)) (Nomm.n0 60)) (Nomm.n1 (A 1))) n108 n109)
noncomputable def n111 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 30)) (Nomm.n5 (Nomm.n1 (A 10)) (Nomm.n0 60)) (Nomm.n1 (A 1))) (Nomm.n7 (Nomm.n10 30 (Nomm.n0 123) (Nomm.n10 6 (Nomm.n7 (Nomm.n10 30 (Nomm.n0 245) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 12).fol) (some (Prod.mk (bellAt store table 12) (Prod.mk none Sock.dunno))))) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 12).fol) (some (Prod.mk (bellAt store table 12) (Prod.mk none Sock.dunno))))) n110)
noncomputable def n112 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 30)) (Nomm.n5 (Nomm.n1 (A 7)) (Nomm.n0 60)) (Nomm.n1 (A 1))) (Nomm.n7 (Nomm.n10 30 (Nomm.n0 123) (Nomm.n10 6 (Nomm.n7 (Nomm.n10 30 (Nomm.n0 122) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 12).fol) (some (Prod.mk (bellAt store table 12) (Prod.mk none Sock.dunno))))) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 12).fol) (some (Prod.mk (bellAt store table 12) (Prod.mk none Sock.dunno))))) n111)
noncomputable def n113 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 30)) (Nomm.n5 (Nomm.n1 (A 6)) (Nomm.n0 60)) (Nomm.n1 (A 1))) n107 n112)
noncomputable def n114 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 30)) (Nomm.n5 (Nomm.n1 (A 5)) (Nomm.n0 60)) (Nomm.n1 (A 1))) (Nomm.n7 (Nomm.n10 30 (Nomm.n0 123) (Nomm.n10 6 (Nomm.n7 (Nomm.n10 30 (Nomm.n0 122) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 12).fol) (some (Prod.mk (bellAt store table 12) (Prod.mk none Sock.dunno))))) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 12).fol) (some (Prod.mk (bellAt store table 12) (Prod.mk none Sock.dunno))))) n113)
noncomputable def n115 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 30)) (Nomm.n5 (Nomm.n1 (A 4)) (Nomm.n0 60)) (Nomm.n1 (A 1))) (Nomm.n7 (Nomm.n10 30 (Nomm.n0 61) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 12).fol) (some (Prod.mk (bellAt store table 12) (Prod.mk none Sock.dunno))))) n114)
noncomputable def n116 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 30)) (Nomm.n5 (Nomm.n1 (A 3)) (Nomm.n0 60)) (Nomm.n1 (A 1))) (Nomm.n7 (Nomm.n10 30 (Nomm.n0 61) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 12).fol) (some (Prod.mk (bellAt store table 12) (Prod.mk none Sock.dunno))))) n115)
noncomputable def n117 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 30)) (Nomm.n5 (Nomm.n1 (A 2)) (Nomm.n0 60)) (Nomm.n1 (A 1))) n106 n116)
noncomputable def n118 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 30)) (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 60)) (Nomm.n1 (A 1))) (Nomm.n0 6) n117)
noncomputable def n119 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 30)) (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 60)) (Nomm.n1 (A 1))) (Nomm.n0 6) n118)
noncomputable def x542 : Noun := link_no_info% C (A 6) (C Pill.nh7c0b3d045915 (C (C (A 7) (C (C (A 10) (C (C (A 6) (C (A 6) (C (C (A 3) (C (A 0) (A 247))) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 1048575)))) Pill.nh06f7b558016d)) Pill.nh9c31a4f59afa)) (C (A 0) (A 6)))))) (C (A 0) (A 1)))) Pill.nhc2149f59e7c9)) Pill.nh9abe6099209f))
noncomputable def n121 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 262143) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 59) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.get.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7628135) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 28) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 44).fol) (some (Prod.mk (bellAt store table 44) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n122 : Nomm := (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 7) (C (C (A 0) (A 1)) (C (A 7) (C (C (A 0) (A 1)) (C (A 7) (C (C (A 8) (C Pill.nhda92f6e5656d (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) x498)))) (C (A 0) (A 2)))))))) (C (A 0) (A 31))))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 6) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 46).fol) (some (Prod.mk (bellAt store table 46) (Prod.mk none Sock.dunno))))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1048575) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.nh0475cec5e96d) (Nomm.n0 1))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) (C (A 8) (C (C (A 8) (C Pill.nh00482bf2b034 (C (A 6) (C (C (A 8) (C x207 Pill.comp.hfccb6ab58cc1)) (C (C (A 0) (A 2)) (C (A 0) (A 0))))))) Pill.comp.hbc3df32630ef))) (C (A 0) (A 1)))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n0 511) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1) (A 0)) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ident_mold.battery) (Nomm.n0 1)))))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 8) (C Pill.nh00482bf2b034 (C (A 6) (C (C (A 8) (C x207 Pill.comp.hfccb6ab58cc1)) (C (C (A 0) (A 2)) (C (A 0) (A 0))))))) Pill.comp.hbc3df32630ef))) (Nomm.n0 1)))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 47).fol) (some (Prod.mk (bellAt store table 47) (Prod.mk none Sock.dunno)))))) (Nomm.n0 123)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 4194303)))) (C (A 9) (C (A 383) (C (A 10) (C (C (A 6) (C (A 0) (A 28))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) x127) (C (A 0) (A 2))))))))) (Nomm.n0 1))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 48).fol) (some (Prod.mk (bellAt store table 48) (Prod.mk none Sock.dunno)))))
noncomputable def n123 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1048575) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 13)) (C (C (A 0) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.roll.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1819045746) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) n122)
noncomputable def n124 : Nomm := (Nomm.n10 123 n123 (Nomm.n0 1))
noncomputable def n125 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1048575) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 251) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.got.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 124) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 23).fol) (some (Prod.mk (bellAt store table 23) (Prod.mk none Sock.dunno)))))) (Nomm.n0 123))
noncomputable def n126 : Nomm := (Nomm.n7 n124 n125)
noncomputable def n127 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.cons (Nomm.n0 60) (Nomm.n1 (A 0))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 0) (A 14)) (C (A 6) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 4194303)))) (C (A 9) (C (A 3061) (C (A 10) (C (C (A 6) (C (A 0) (A 30))) (C (A 0) (A 2)))))))) Pill.comp.h9ec1dc9ce37c)) x126)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 45).fol) (some (Prod.mk (bellAt store table 45) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 1)) n126)
noncomputable def n128 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 2)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) n127 (Nomm.cons (Nomm.n0 5) (Nomm.n0 59)))
noncomputable def x543 : Noun := link_no_info% C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 0) (A 14)) (C (A 6) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 4194303)))) (C (A 9) (C (A 3061) (C (A 10) (C (C (A 6) (C (A 0) (A 30))) (C (A 0) (A 2)))))))) Pill.comp.h9ec1dc9ce37c)) x126)))))) (C (A 9) (C (A 2) (C (A 0) (A 1))))
noncomputable def x544 : Noun := link_no_info% C (C (C (A 7) (C (C (A 8) (C (C (A 9) (C (A 6098) (C (A 0) (A 1048575)))) Pill.nha9dab657c65d)) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) (C (A 0) (A 123))) (C (C (A 1) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 4194303)))) (C (A 9) (C (A 383) (C (A 10) (C (C (A 6) (C (A 0) (A 28))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) x127) (C (A 0) (A 2))))))))) (C (A 0) (A 1)))
noncomputable def x545 : Noun := link_no_info% C (C (A 123) (C (A 8) (C (C (A 9) (C (A 3128828) (C (A 0) (A 1048575)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 2815) (C (A 0) (A 255)))) Pill.comp.hfccb6ab58cc1)))) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) x544))))) (C (A 0) (A 2))))))))) (C (A 0) (A 1))
noncomputable def x546 : Noun := link_no_info% C (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (C (A 0) (A 60)) (C (A 1) (A 0))) (C (A 8) x543))))) (C (A 7) (C (C (A 10) x545) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 1048575)))) (C (A 9) (C (A 701) (C (A 10) (C (C (A 6) (C (A 0) (A 251))) (C (A 0) (A 2)))))))) Pill.comp.h2ea7983ea251)) (C (A 0) (A 123)))))
noncomputable def n133 : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 16777215) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 2044) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.has.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7561576) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 28) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 41).fol) (some (Prod.mk (bellAt store table 41) (Prod.mk none Sock.dunno)))))) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 16777215) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 478) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.has.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7561576) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 28) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 49).fol) (some (Prod.mk (bellAt store table 49) (Prod.mk none Sock.dunno)))))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))))
noncomputable def n134 : Nomm := (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 511) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (C (A 1) (A 0)) (C (A 0) (A 0))) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 262143)))) Pill.nh54e99c6896a2)) Pill.comp.h9ec1dc9ce37c)) (C (A 6) (C Pill.comp.hea6e60cb1a1d (C (C (A 8) x546) (C (C (A 0) (A 5)) (C (A 0) (A 59))))))))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 112627688891251) (C (C (A 0) (A 32767)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 28) (Nomm.cons (Nomm.n0 32726) (Nomm.n0 238))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 14).fol) (some (Prod.mk (bellAt store table 14) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 238 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.n7 (Nomm.n10 55 (Nomm.n0 29) (Nomm.n10 12 (Nomm.n0 2) (Nomm.n0 255))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 22).fol) (some (Prod.mk (bellAt store table 22) (Prod.mk none Sock.dunno)))))))))
noncomputable def x547 : Noun := link_no_info% C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 16777215)))) Pill.nhe392c95973a3)) Pill.comp.h9ec1dc9ce37c)) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 16777215)))) (C (A 9) (C (A 3061) (C (A 10) (C (C (A 6) (C (A 0) (A 478))) (C (A 0) (A 2)))))))) Pill.comp.h9ec1dc9ce37c)) (C (C (A 1) (A 0)) (C (A 1) (A 1))))))
noncomputable def x548 : Noun := link_no_info% C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 6111) (C (A 0) (A 511)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (C (A 0) (A 32726)) (C (A 0) (A 238))))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 10) (C (C (A 238) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 55) (C (A 0) (A 29))) (C (A 10) (C (C (A 12) (C (A 0) (A 2))) (C (A 0) (A 255))))))))))))
noncomputable def x549 : Noun := link_no_info% C (A 8) (C (C (A 9) (C (A 12220) (C (A 0) (A 524287)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 6)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 524287)))) (C (A 9) (C (A 3061) (C (A 10) (C (C (A 6) (C (A 0) (A 3966))) (C (A 0) (A 2)))))))))))) (C (A 0) (A 2)))))))
noncomputable def x550 : Noun := link_no_info% C (C (A 7) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 1048575)))) (C (A 9) (C (A 701) (C (A 10) (C (C (A 6) (C (A 0) (A 500))) (C (A 0) (A 2)))))))) Pill.comp.h2ea7983ea251)) (C (A 0) (A 2)))) (C (A 6) (C (C (A 9) (C (A 348) (C (A 0) (A 63)))) (C (C (C (A 0) (A 2)) (C (A 0) (A 503))) (C (A 8) (C (C (A 1) (C (A 6) (C Pill.nh973050ddd303 Pill.nh7cd9c9fdb70e))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))
noncomputable def x551 : Noun := link_no_info% C (C (A 0) (A 4)) (C (A 10) (C (C (A 62) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 2097151)))) (C (A 9) (C (A 340) (C (A 10) (C (C (A 6) (C (A 0) (A 446))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 252)) (C (A 0) (A 12)))) (C (A 0) (A 2))))))))) (C (A 0) (A 5))))
noncomputable def x552 : Noun := link_no_info% C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 262143)))) (C (A 9) (C (A 764) (C (A 10) (C (C (A 6) (C (A 0) (A 3838))) (C (A 0) (A 2)))))))) Pill.comp.h9ec1dc9ce37c)) (C (A 6) (C Pill.comp.hea6e60cb1a1d (C (C (A 8) (C Pill.nh00179d5bea99 (C (A 8) (C (C (A 8) x550) x551)))) (C (C (A 0) (A 5)) (C (A 0) (A 119))))))
noncomputable def n141 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (C (A 1) (A 0)) (C (A 0) (A 0))) Pill.nh4e58af1ca8af)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x552)))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28259022560587369) (C (C (A 0) (A 32767)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 28) (Nomm.cons (Nomm.n0 506) (Nomm.cons (Nomm.n0 1014) (Nomm.n0 29)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 24).fol) (some (Prod.mk (bellAt store table 24) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1))
noncomputable def n142 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (C (A 6) (C Pill.nhe5558cbc3f39 (C Pill.nh94cf20715145 (C (A 6) (C Pill.nh0131720f9ff1 (C (C (A 0) (A 6)) (C (A 6) (C Pill.nhaf48f8ce9108 (C (C (A 0) (A 6)) x542)))))))))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 6) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 13).fol) (some (Prod.mk (bellAt store table 13) (Prod.mk none Sock.dunno))))))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n0 6) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.uni.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6909557) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1))
noncomputable def n143 : Nomm := (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (C (A 6) (C Pill.nhe5558cbc3f39 (C Pill.nh94cf20715145 (C (A 6) (C Pill.nh0131720f9ff1 (C (C (A 0) (A 6)) (C (A 6) (C Pill.nhaf48f8ce9108 (C (C (A 0) (A 6)) x542)))))))))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 2036) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.got.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 60) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 23).fol) (some (Prod.mk (bellAt store table 23) (Prod.mk none Sock.dunno)))))) (Nomm.n0 2))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 13).fol) (some (Prod.mk (bellAt store table 13) (Prod.mk none Sock.dunno))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 26).fol) (some (Prod.mk (bellAt store table 26) (Prod.mk none Sock.dunno)))))
noncomputable def n144 : Nomm := (Nomm.n7 n142 n143)
noncomputable def n145 : Nomm := (Nomm.n7 (Nomm.n0 3) n144)
noncomputable def n146 : Nomm := (Nomm.n10 6 n145 (Nomm.n0 2))
noncomputable def n147 : Nomm := (Nomm.n7 n146 (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 13)) (C (C (A 0) (A 0)) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.rep.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7366002) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))
noncomputable def n148 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) n147)
noncomputable def n149 : Nomm := (Nomm.cons n148 (Nomm.n0 1))
noncomputable def n150 : Nomm := (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 2047) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1) (A 0)) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ident_mold.battery) (Nomm.n0 1))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 25).fol) (some (Prod.mk (bellAt store table 25) (Prod.mk none Sock.dunno)))))) (Nomm.n0 29)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 6) x547) (C (C (A 0) (A 13)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x548))))))) (Nomm.n0 1)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 27).fol) (some (Prod.mk (bellAt store table 27) (Prod.mk none Sock.dunno)))))
noncomputable def n151 : Nomm := (Nomm.n7 n149 n150)
noncomputable def n152 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n151)
noncomputable def n153 : Nomm := (Nomm.n7 (Nomm.n10 29 (Nomm.n0 5) (Nomm.n0 1)) n152)
noncomputable def n154 : Nomm := (Nomm.n7 n141 n153)
noncomputable def x553 : Noun := link_no_info% C (C (A 9) (C (A 359764) (C (A 0) (A 127)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 7) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 4194303)))) (C (A 9) (C (A 701) (C (A 10) (C (C (A 6) (C (A 0) (A 2036))) (C (A 0) (A 2)))))))) Pill.comp.hfbe169f1d98a)) (C (A 0) (A 2))))))) (C (A 0) (A 2))))))
noncomputable def x554 : Noun := link_no_info% C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 4194303)))) (C (A 9) (C (A 174) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 359764) (C (A 0) (A 127)))) Pill.comp.hfccb6ab58cc1))))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) x553)))) (C (A 0) (A 2))))))
noncomputable def x555 : Noun := link_no_info% C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 4194303)))) (C (A 9) (C (A 383) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) x554)))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C Pill.nh5ae918f9f25d (C (A 0) (A 29))) (C (C (A 1) (C (A 6) (C (C (A 6) x547) (C (C (A 0) (A 13)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x548))))))) (C (A 0) (A 1)))))))) (C (A 0) (A 2))))))
noncomputable def x556 : Noun := link_no_info% C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 1526) (C (A 0) (A 63)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (C (A 0) (A 506)) (C (C (A 0) (A 1014)) (C (A 0) (A 29)))))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 10) (C (C (A 29) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 8) x555)))))
noncomputable def n159 : Nomm := (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 2097151) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 129726) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.get.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7628135) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 44).fol) (some (Prod.mk (bellAt store table 44) (Prod.mk none Sock.dunno))))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 2097151) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 1014) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.get.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7628135) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 50).fol) (some (Prod.mk (bellAt store table 50) (Prod.mk none Sock.dunno)))))
noncomputable def n160 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 2097151) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 15)) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.biff.battery) (Nomm.n0 1))))) (Nomm.n0 1)) n159)
noncomputable def n161 : Nomm := (Nomm.cons n160 (Nomm.n0 1))
noncomputable def x557 : Noun := link_no_info% C (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 2097151)))) (C (A 9) (C (A 764) (C (A 10) (C (C (A 6) (C (A 0) (A 129726))) (C (A 0) (A 2)))))))) Pill.comp.hc5808a113229)))) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 2097151)))) (C (A 9) (C (A 764) (C (A 10) (C (C (A 6) (C (A 0) (A 1014))) (C (A 0) (A 2))))))))))
noncomputable def n163 : Nomm := (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1023) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 0)) (C (A 6647407) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 7) (C (C (A 8) (C (C (A 1) (C (A 6) x541)) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) (C (A 0) (A 2))))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28832688524914534) (C (C (A 0) (A 32767)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 33554431) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 524030) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.got.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 28) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 23).fol) (some (Prod.mk (bellAt store table 23) (Prod.mk none Sock.dunno))))))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 6647407))) (Nomm.cons (Nomm.n0 4092) (Nomm.cons (Nomm.n0 59) (Nomm.n0 262014))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 11).fol) (some (Prod.mk (bellAt store table 11) (Prod.mk none Sock.dunno))))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n0 1023) (Nomm.n7 (Nomm.n0 1) (Nomm.n1 (A 4)))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 3).fol) (some (Prod.mk (bellAt store table 3) (Prod.mk none Sock.dunno)))))
noncomputable def n164 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1023) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6647407) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C Pill.nhc636118663aa (C (C (A 0) (A 12)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 107)) (C (A 0) (A 24)))) (C (C (A 0) (A 12)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 13)))) (C (C (A 1) (A 6647407)) (C (A 8) (C Pill.nhe0b5ec08b45a (C (A 8) x529))))))))))))) (Nomm.n0 1))))) (Nomm.n0 1)) n163)
noncomputable def n165 : Nomm := (Nomm.cons n164 (Nomm.n0 1))
noncomputable def n166 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n0 2) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 67108863) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 123) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.gut.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 60) (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 7368564)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 42).fol) (some (Prod.mk (bellAt store table 42) (Prod.mk none Sock.dunno))))))) (Nomm.cons (Nomm.n0 58) (Nomm.n0 59)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 67108863) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 123) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.put.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7632240) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 60) (Nomm.n0 6)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 51).fol) (some (Prod.mk (bellAt store table 51) (Prod.mk none Sock.dunno))))))))
noncomputable def n167 : Nomm := (Nomm.n7 n165 n166)
noncomputable def x558 : Noun := link_no_info% C (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 33554431)))) (C (A 9) (C (A 701) (C (A 10) (C (C (A 6) (C (A 0) (A 524030))) (C (A 0) (A 2)))))))) Pill.comp.h9ec1dc9ce37c)))) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 6647407)))) (C (C (A 0) (A 4092)) (C (C (A 0) (A 59)) (C (A 0) (A 262014)))))
noncomputable def x559 : Noun := link_no_info% C (C (A 9) (C (A 359775) (C (A 0) (A 1023)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 350) (C (A 0) (A 1023)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) x558) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 24406) (C (A 0) (A 1023)))))))) (C (A 0) (A 2))))))
noncomputable def x560 : Noun := link_no_info% C (C (A 0) (A 2)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 67108863)))) (C (A 9) (C (A 1531) (C (A 10) (C (C (A 6) (C (A 0) (A 123))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 60)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 7368564)))))) (C (A 0) (A 2))))))))
noncomputable def x561 : Noun := link_no_info% C (C (A 8) (C (C (A 0) (A 126)) Pill.comp.h9ec1dc9ce37c)) (C (C (C (A 0) (A 26)) (C (A 0) (A 27))) (C (A 8) (C (C (A 8) x559) (C (A 6) (C (C (A 5) x560) (C (C (C (A 0) (A 58)) (C (A 0) (A 59))) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 67108863)))) Pill.nhda338e12add7)) Pill.comp.h9e43c122f1d5)))))))))
noncomputable def x562 : Noun := link_no_info% C (C (A 0) (A 3)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 67108863)))) (C (A 9) (C (A 1531) (C (A 10) (C (C (A 6) (C (A 0) (A 61))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 14)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 7368564)))))) (C (A 0) (A 2))))))))
noncomputable def x563 : Noun := link_no_info% C (C (A 9) (C (A 44987) (C (A 0) (A 2047)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 5599) (C (A 0) (A 2047)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) x562)) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 5589) (C (A 0) (A 2047)))))))) (C (A 0) (A 2))))))
noncomputable def n174 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 8388607) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 13)) (C (C (A 0) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.roll.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1819045746) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 126) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 4095) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1) (A 0)) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ident_mold.battery) (Nomm.n0 1))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 25).fol) (some (Prod.mk (bellAt store table 25) (Prod.mk none Sock.dunno)))))) (Nomm.cons (Nomm.n1 (A 1)) (Nomm.n0 14))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) x561)) (Nomm.n0 1))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 31).fol) (some (Prod.mk (bellAt store table 31) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n175 : Nomm := (Nomm.n7 (Nomm.n10 14 (Nomm.n0 5) (Nomm.n10 6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 33554431) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.dec.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6514020) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 30) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 29).fol) (some (Prod.mk (bellAt store table 29) (Prod.mk none Sock.dunno)))))) (Nomm.n0 3))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 21).fol) (some (Prod.mk (bellAt store table 21) (Prod.mk none Sock.dunno)))))
noncomputable def n176 : Nomm := (Nomm.n7 (Nomm.n10 5 (Nomm.n6 (Nomm.n0 4) (Nomm.n1 (A 0)) (Nomm.n0 5)) (Nomm.n0 1)) (Nomm.n10 30 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 16777215) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 130942) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.gas.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7561575) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 16777215) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 15)) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.turn.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1852994932) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 254) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1) (A 0)) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (C (A 0) (A 6)) (C (A 8) x563))) (Nomm.n0 1))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 28).fol) (some (Prod.mk (bellAt store table 28) (Prod.mk none Sock.dunno))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 30).fol) (some (Prod.mk (bellAt store table 30) (Prod.mk none Sock.dunno)))))) (Nomm.n0 4087)))
noncomputable def n177 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n0 4) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 14)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) n175 n176)
noncomputable def x564 : Noun := link_no_info% C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 782206) (C (A 0) (A 16777215)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 254)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 1) (C (C (A 1) (A 0)) (C (A 0) (A 0)))) (C (C (A 1) (C (C (A 0) (A 6)) (C (A 8) x563))) (C (A 0) (A 1))))))))) (C (A 0) (A 2))))))))
noncomputable def x565 : Noun := link_no_info% C (C (A 10) (C (C (A 5) (C (A 6) (C (C (A 0) (A 4)) (C (C (A 1) (A 0)) (C (A 0) (A 5)))))) (C (A 0) (A 1)))) (C (A 10) (C (C (A 30) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 16777215)))) (C (A 9) (C (A 378) (C (A 10) (C (C (A 6) (C (A 0) (A 130942))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) x564)) (C (A 0) (A 2))))))))) (C (A 0) (A 4087))))
noncomputable def x566 : Noun := link_no_info% C (C (A 6) (C (C (A 0) (A 4)) (C (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 14)))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 14) (C (A 0) (A 5))) (C (A 10) (C (C (A 6) (C (A 8) (C (C (A 9) (C (A 2398) (C (A 0) (A 33554431)))) Pill.comp.h8db95583458a))) (C (A 0) (A 3)))))))) (C (A 7) x565))
noncomputable def x567 : Noun := link_no_info% C (C (A 8) (C (C (A 9) (C (A 3128828) (C (A 0) (A 8388607)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 126)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C Pill.nh4f2a30887622 (C (C (A 1) (A 1)) (C (A 0) (A 14)))) (C (C (A 1) (C (A 6) x561)) (C (A 0) (A 1))))))))) (C (A 0) (A 2)))))))) (C (A 6) x566)
noncomputable def n182 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 262143) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 28) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 32).fol) (some (Prod.mk (bellAt store table 32) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n183 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 524287) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 15)) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.levy.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2037802348) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 6) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 524287) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 3966) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.has.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7561576) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 35).fol) (some (Prod.mk (bellAt store table 35) (Prod.mk none Sock.dunno))))))
noncomputable def n184 : Nomm := (Nomm.n10 119 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 524287) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 13)) (C (C (A 0) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.roll.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1819045746) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 6) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1) (A 0)) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ident_mold.battery) (Nomm.n0 1))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 25).fol) (some (Prod.mk (bellAt store table 25) (Prod.mk none Sock.dunno)))))) (Nomm.n0 119)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x556)))) (Nomm.n0 1))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 33).fol) (some (Prod.mk (bellAt store table 33) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n185 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1048575) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.gas.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7561575) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1048575) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 15)) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.murn.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1852994925) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 14) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1) (A 0)) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C Pill.nh194d7371d45e (C (C (C (A 1) (A 0)) (C (C (A 0) (A 6)) (C (A 1) (A 6647407)))) (C (A 1) (A 0)))))) (Nomm.n0 1))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 34).fol) (some (Prod.mk (bellAt store table 34) (Prod.mk none Sock.dunno))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 30).fol) (some (Prod.mk (bellAt store table 30) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 32)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 8) x567)) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 21).fol) (some (Prod.mk (bellAt store table 21) (Prod.mk none Sock.dunno))))))))
noncomputable def n186 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1) (A 0)) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 92) (C (A 0) (A 2097151)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) x557) (C (A 0) (A 2)))))))) (C (A 3) (C (A 0) (A 2)))))) (Nomm.n0 1))) (Nomm.n0 1)) n185)
noncomputable def n187 : Nomm := (Nomm.n7 n184 n186)
noncomputable def n188 : Nomm := (Nomm.n6 n183 (Nomm.n0 119) n187)
noncomputable def n189 : Nomm := (Nomm.n7 n182 n188)

attribute [link_gen] n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14 n15 n16 n17 n18 n19 n20 n27
attribute [link_gen] n28 n29 n30 n31 n32 n33 n34 n37 n38 n39 n40 n41 n42 n43 n46 n47 n48 n49 n50 n53
attribute [link_gen] n54 n55 n56 n57 n60 n61 n62 n63 n64 n65 n66 n67 n68 n75 n76 n77 n78 n79 n80 n81
attribute [link_gen] n82 n83 n84 n85 n86 n87 n88 n89 n90 n91 n92 n93 n94 n95 n96 n97 n98 n99 n100 n101
attribute [link_gen] n102 n106 n107 n108 n109 n110 n111 n112 n113 n114 n115 n116 n117 n118 n119 n121 n122 n123 n124 n125
attribute [link_gen] n126 n127 n128 n133 n134 n141 n142 n143 n144 n145 n146 n147 n148 n149 n150 n151 n152 n153 n154 n159
attribute [link_gen] n160 n161 n163 n164 n165 n166 n167 n174 n175 n176 n177 n182 n183 n184 n185 n186 n187 n188 n189

/-- The row of `s6/form-meet/$`. -/
noncomputable abbrev «s6/form-meet/$».row : Row := row0

theorem «s6/form-meet/$».row_at : table.get 0 = some «s6/form-meet/$».row := by kernel_rfl

/-- The nomm of `s6/form-meet/$`, as the dump has it. -/
noncomputable def «s6/form-meet/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7368564)) (Nomm.n0 12)) (Nomm.n0 26) n20)

theorem «s6/form-meet/$».nomm_eq : nommOf store table «s6/form-meet/$».row.c = «s6/form-meet/$».nomm := by kernel_rfl

/-- **The first fact of `s6/form-meet/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/form-meet/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/form-meet/$».row.k x) :
    minkR lib gul t x (store.env «s6/form-meet/$».row.f) = nommG lib gul t x «s6/form-meet/$».nomm :=
  «s6/form-meet/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/form-meet/$».row_at row0_checked gul t hx

/-- the formula of row 0: s6/form-meet/$ -/
noncomputable def formula0 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 7368564)) (C (A 0) (A 12)))) (C (C (A 0) (A 26)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7368564)) (C (A 0) (A 26)))) (C (C (A 0) (A 12)) (C (A 6) x524)))))))

@[link_gen] theorem bell0_formula : (bellAt store table 0).fol = formula0 := by kernel_rfl

/-- the formula of row 29: s16/dec/$ -/
noncomputable def formula29 : Noun := Pill.dec.battery

@[link_gen] theorem bell29_formula : (bellAt store table 29).fol = formula29 := by kernel_rfl

/-- The row of `s6/form-slot/$`. -/
noncomputable abbrev «s6/form-slot/$».row : Row := row1

theorem «s6/form-slot/$».row_at : table.get 1 = some «s6/form-slot/$».row := by kernel_rfl

/-- The nomm of `s6/form-slot/$`, as the dump has it. -/
noncomputable def «s6/form-slot/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 12)) (Nomm.n0 13) n34)

theorem «s6/form-slot/$».nomm_eq : nommOf store table «s6/form-slot/$».row.c = «s6/form-slot/$».nomm := by kernel_rfl

/-- **The first fact of `s6/form-slot/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/form-slot/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/form-slot/$».row.k x) :
    minkR lib gul t x (store.env «s6/form-slot/$».row.f) = nommG lib gul t x «s6/form-slot/$».nomm :=
  «s6/form-slot/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/form-slot/$».row_at row1_checked gul t hx

/-- the formula of row 1: s6/form-slot/$ -/
noncomputable def formula1 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 12)))) (C (C (A 0) (A 13)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 97)) (C (A 0) (A 13)))) (C (C (A 1) (A 7368564)) (C (A 6) x526)))))))

@[link_gen] theorem bell1_formula : (bellAt store table 1).fol = formula1 := by kernel_rfl

/-- the formula of row 36: s16/cap/$ -/
noncomputable def formula36 : Noun := Pill.cap.battery

@[link_gen] theorem bell36_formula : (bellAt store table 36).fol = formula36 := by kernel_rfl

/-- the formula of row 37: s16/mas/$ -/
noncomputable def formula37 : Noun := Pill.mas.battery

@[link_gen] theorem bell37_formula : (bellAt store table 37).fol = formula37 := by kernel_rfl

/-- The row of `s6/form-edit/$`. -/
noncomputable abbrev «s6/form-edit/$».row : Row := row2

theorem «s6/form-edit/$».row_at : table.get 2 = some «s6/form-edit/$».row := by kernel_rfl

/-- The nomm of `s6/form-edit/$`, as the dump has it. -/
noncomputable def «s6/form-edit/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 12)) (Nomm.n0 26) n43)

theorem «s6/form-edit/$».nomm_eq : nommOf store table «s6/form-edit/$».row.c = «s6/form-edit/$».nomm := by kernel_rfl

/-- **The first fact of `s6/form-edit/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/form-edit/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/form-edit/$».row.k x) :
    minkR lib gul t x (store.env «s6/form-edit/$».row.f) = nommG lib gul t x «s6/form-edit/$».nomm :=
  «s6/form-edit/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/form-edit/$».row_at row2_checked gul t hx

/-- the formula of row 2: s6/form-edit/$ -/
noncomputable def formula2 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 12)))) (C (C (A 0) (A 26)) (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 97)) (C (A 0) (A 27)))) (C (C (A 1) (A 0)) (C (A 5) (C (C (A 1) (A 7368564)) (C (A 0) (A 27))))))) (C (C (A 1) (A 7368564)) (C (A 8) x528)))))))

@[link_gen] theorem bell2_formula : (bellAt store table 2).fol = formula2 := by kernel_rfl

/-- The row of `s6/form-cap/$`. -/
noncomputable abbrev «s6/form-cap/$».row : Row := row3

theorem «s6/form-cap/$».row_at : table.get 3 = some «s6/form-cap/$».row := by kernel_rfl

/-- The nomm of `s6/form-cap/$`, as the dump has it. -/
noncomputable def «s6/form-cap/$».nomm : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n0 12) n50)

theorem «s6/form-cap/$».nomm_eq : nommOf store table «s6/form-cap/$».row.c = «s6/form-cap/$».nomm := by kernel_rfl

/-- **The first fact of `s6/form-cap/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/form-cap/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/form-cap/$».row.k x) :
    minkR lib gul t x (store.env «s6/form-cap/$».row.f) = nommG lib gul t x «s6/form-cap/$».nomm :=
  «s6/form-cap/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/form-cap/$».row_at row3_checked gul t hx

/-- the formula of row 3: s6/form-cap/$ -/
noncomputable def formula3 : Noun := (C (A 6) (C Pill.nhc636118663aa (C (C (A 0) (A 12)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 107)) (C (A 0) (A 24)))) (C (C (A 0) (A 12)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 13)))) (C (C (A 1) (A 6647407)) (C (A 8) (C Pill.nhe0b5ec08b45a (C (A 8) x529))))))))))))

@[link_gen] theorem bell3_formula : (bellAt store table 3).fol = formula3 := by kernel_rfl

/-- The row of `s6/form-rets/$`. -/
noncomputable abbrev «s6/form-rets/$».row : Row := row4

theorem «s6/form-rets/$».row_at : table.get 4 = some «s6/form-rets/$».row := by kernel_rfl

/-- The nomm of `s6/form-rets/$`, as the dump has it. -/
noncomputable def «s6/form-rets/$».nomm : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 110)) (Nomm.n0 12)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 107)) (Nomm.n0 12)) (Nomm.n1 (A 0)) (Nomm.n11d 1936945012 (Nomm.n5 (Nomm.n1 (A 99)) (Nomm.n0 12)) (Nomm.cons (Nomm.n1 (A 99)) (Nomm.cons (Nomm.n7 (Nomm.n10 6 (Nomm.n0 26) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 4).fol) (some (Prod.mk (bellAt store table 4) (Prod.mk none Sock.dunno))))) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 27) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 4).fol) (some (Prod.mk (bellAt store table 4) (Prod.mk none Sock.dunno))))))) (store.env 297)))))

theorem «s6/form-rets/$».nomm_eq : nommOf store table «s6/form-rets/$».row.c = «s6/form-rets/$».nomm := by kernel_rfl

/-- **The first fact of `s6/form-rets/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/form-rets/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/form-rets/$».row.k x) :
    minkR lib gul t x (store.env «s6/form-rets/$».row.f) = nommG lib gul t x «s6/form-rets/$».nomm :=
  «s6/form-rets/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/form-rets/$».row_at row4_checked gul t hx

/-- the formula of row 4: s6/form-rets/$ -/
noncomputable def formula4 : Noun := (C (A 6) x530)

@[link_gen] theorem bell4_formula : (bellAt store table 4).fol = formula4 := by kernel_rfl

/-- The row of `s6/rets-form/$`. -/
noncomputable abbrev «s6/rets-form/$».row : Row := row5

theorem «s6/rets-form/$».row_at : table.get 5 = some «s6/rets-form/$».row := by kernel_rfl

/-- The nomm of `s6/rets-form/$`, as the dump has it. -/
noncomputable def «s6/rets-form/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 6)) (Nomm.n1 (A 6647407)) (Nomm.cons (Nomm.n1 (A 99)) (Nomm.cons (Nomm.n7 (Nomm.n10 6 (Nomm.n0 26) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 5).fol) (some (Prod.mk (bellAt store table 5) (Prod.mk none Sock.dunno))))) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 27) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 5).fol) (some (Prod.mk (bellAt store table 5) (Prod.mk none Sock.dunno))))))))

theorem «s6/rets-form/$».nomm_eq : nommOf store table «s6/rets-form/$».row.c = «s6/rets-form/$».nomm := by kernel_rfl

/-- **The first fact of `s6/rets-form/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/rets-form/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/rets-form/$».row.k x) :
    minkR lib gul t x (store.env «s6/rets-form/$».row.f) = nommG lib gul t x «s6/rets-form/$».nomm :=
  «s6/rets-form/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/rets-form/$».row_at row5_checked gul t hx

/-- the formula of row 5: s6/rets-form/$ -/
noncomputable def formula5 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 1) (A 6647407)) Pill.nhdd3d393253e3)))

@[link_gen] theorem bell5_formula : (bellAt store table 5).fol = formula5 := by kernel_rfl

/-- The row of `s6/rets-size/$`. -/
noncomputable abbrev «s6/rets-size/$».row : Row := row6

theorem «s6/rets-size/$».row_at : table.get 6 = some «s6/rets-size/$».row := by kernel_rfl

/-- The nomm of `s6/rets-size/$`, as the dump has it. -/
noncomputable def «s6/rets-size/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 6)) (Nomm.n1 (A 1)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 524287) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.add.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6579297) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 26) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 6).fol) (some (Prod.mk (bellAt store table 6) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 27) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 6).fol) (some (Prod.mk (bellAt store table 6) (Prod.mk none Sock.dunno))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 38).fol) (some (Prod.mk (bellAt store table 38) (Prod.mk none Sock.dunno)))))))

theorem «s6/rets-size/$».nomm_eq : nommOf store table «s6/rets-size/$».row.c = «s6/rets-size/$».nomm := by kernel_rfl

/-- **The first fact of `s6/rets-size/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/rets-size/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/rets-size/$».row.k x) :
    minkR lib gul t x (store.env «s6/rets-size/$».row.f) = nommG lib gul t x «s6/rets-size/$».nomm :=
  «s6/rets-size/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/rets-size/$».row_at row6_checked gul t hx

/-- the formula of row 6: s6/rets-size/$ -/
noncomputable def formula6 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 1) (A 1)) Pill.nha70461879b8f)))

@[link_gen] theorem bell6_formula : (bellAt store table 6).fol = formula6 := by kernel_rfl

/-- the formula of row 38: s16/add/$ -/
noncomputable def formula38 : Noun := Pill.add.battery

@[link_gen] theorem bell38_formula : (bellAt store table 38).fol = formula38 := by kernel_rfl

/-- The row of `s6/rets-trim/$`. -/
noncomputable abbrev «s6/rets-trim/$».row : Row := row7

theorem «s6/rets-trim/$».row_at : table.get 7 = some «s6/rets-trim/$».row := by kernel_rfl

/-- The nomm of `s6/rets-trim/$`, as the dump has it. -/
noncomputable def «s6/rets-trim/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 12)) (Nomm.n1 (A 0)) n57)

theorem «s6/rets-trim/$».nomm_eq : nommOf store table «s6/rets-trim/$».row.c = «s6/rets-trim/$».nomm := by kernel_rfl

/-- **The first fact of `s6/rets-trim/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/rets-trim/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/rets-trim/$».row.k x) :
    minkR lib gul t x (store.env «s6/rets-trim/$».row.f) = nommG lib gul t x «s6/rets-trim/$».nomm :=
  «s6/rets-trim/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/rets-trim/$».row_at row7_checked gul t hx

/-- the formula of row 7: s6/rets-trim/$ -/
noncomputable def formula7 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 6) x532))))

@[link_gen] theorem bell7_formula : (bellAt store table 7).fol = formula7 := by kernel_rfl

/-- the formula of row 39: s16/lth/$ -/
noncomputable def formula39 : Noun := Pill.lth.battery

@[link_gen] theorem bell39_formula : (bellAt store table 39).fol = formula39 := by kernel_rfl

/-- the formula of row 40: s16/sub/$ -/
noncomputable def formula40 : Noun := Pill.sub.battery

@[link_gen] theorem bell40_formula : (bellAt store table 40).fol = formula40 := by kernel_rfl

/-- The row of `s6/form-know/$`. -/
noncomputable abbrev «s6/form-know/$».row : Row := row8

theorem «s6/form-know/$».row_at : table.get 8 = some «s6/form-know/$».row := by kernel_rfl

/-- The nomm of `s6/form-know/$`, as the dump has it. -/
noncomputable def «s6/form-know/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7368564)) (Nomm.n0 26)) (Nomm.n1 (A 7368564)) n68)

theorem «s6/form-know/$».nomm_eq : nommOf store table «s6/form-know/$».row.c = «s6/form-know/$».nomm := by kernel_rfl

/-- **The first fact of `s6/form-know/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/form-know/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/form-know/$».row.k x) :
    minkR lib gul t x (store.env «s6/form-know/$».row.f) = nommG lib gul t x «s6/form-know/$».nomm :=
  «s6/form-know/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/form-know/$».row_at row8_checked gul t hx

/-- the formula of row 8: s6/form-know/$ -/
noncomputable def formula8 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 7368564)) (C (A 0) (A 26)))) (C (C (A 1) (A 7368564)) (C (A 6) x537))))

@[link_gen] theorem bell8_formula : (bellAt store table 8).fol = formula8 := by kernel_rfl

/-- The row of `s6/form-test/$`. -/
noncomputable abbrev «s6/form-test/$».row : Row := row9

theorem «s6/form-test/$».row_at : table.get 9 = some «s6/form-test/$».row := by kernel_rfl

/-- The nomm of `s6/form-test/$`, as the dump has it. -/
noncomputable def «s6/form-test/$».nomm : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 3)) (Nomm.n0 24)) (Nomm.n6 (Nomm.n3 (Nomm.n0 25)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 50)) (Nomm.n6 (Nomm.n3 (Nomm.n0 51)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 51)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 6647407) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 7368564)) (C (A 0) (A 26)))) (C (C (A 1) (A 7368564)) (C (A 6) x537))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 115) (Nomm.cons (Nomm.n0 29) (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 8).fol) (some (Prod.mk (bellAt store table 8) (Prod.mk none Sock.dunno)))))) (Nomm.n0 13)) (Nomm.cons (Nomm.n0 13) (Nomm.n0 13)))

theorem «s6/form-test/$».nomm_eq : nommOf store table «s6/form-test/$».row.c = «s6/form-test/$».nomm := by kernel_rfl

/-- **The first fact of `s6/form-test/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/form-test/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/form-test/$».row.k x) :
    minkR lib gul t x (store.env «s6/form-test/$».row.f) = nommG lib gul t x «s6/form-test/$».nomm :=
  «s6/form-test/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/form-test/$».row_at row9_checked gul t hx

/-- the formula of row 9: s6/form-test/$ -/
noncomputable def formula9 : Noun := (C (A 6) (C (C (A 6) x538) (C (C (C (A 8) (C (C (A 9) (C (A 89940) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 115)) (C (C (A 0) (A 29)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0))))))) (C (A 0) (A 2)))))))) (C (A 0) (A 13))) (C (C (A 0) (A 13)) (C (A 0) (A 13))))))

@[link_gen] theorem bell9_formula : (bellAt store table 9).fol = formula9 := by kernel_rfl

/-- The row of `s6/form-of/$/^0/$`. -/
noncomputable abbrev «s6/form-of/$/^0/$».row : Row := row10

theorem «s6/form-of/$/^0/$».row_at : table.get 10 = some «s6/form-of/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/form-of/$/^0/$`, as the dump has it. -/
noncomputable def «s6/form-of/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 28)) (Nomm.n3 (Nomm.n0 56)) (Nomm.n1 (A 1))) n75 n102)

theorem «s6/form-of/$/^0/$».nomm_eq : nommOf store table «s6/form-of/$/^0/$».row.c = «s6/form-of/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/form-of/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/form-of/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/form-of/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/form-of/$/^0/$».row.f) = nommG lib gul t x «s6/form-of/$/^0/$».nomm :=
  «s6/form-of/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/form-of/$/^0/$».row_at row10_checked gul t hx

/-- the formula of row 10: s6/form-of/$/^0/$ -/
noncomputable def formula10 : Noun := (C (A 6) x541)

@[link_gen] theorem bell10_formula : (bellAt store table 10).fol = formula10 := by kernel_rfl

/-- the formula of row 41: None -/
noncomputable def formula41 : Noun := Pill.in.has.battery

@[link_gen] theorem bell41_formula : (bellAt store table 41).fol = formula41 := by kernel_rfl

/-- the formula of row 42: None -/
noncomputable def formula42 : Noun := Pill.by.gut.battery

@[link_gen] theorem bell42_formula : (bellAt store table 42).fol = formula42 := by kernel_rfl

/-- The row of `s6/form-of/$`. -/
noncomputable abbrev «s6/form-of/$».row : Row := row11

theorem «s6/form-of/$».row_at : table.get 11 = some «s6/form-of/$».row := by kernel_rfl

/-- The nomm of `s6/form-of/$`, as the dump has it. -/
noncomputable def «s6/form-of/$».nomm : Nomm := (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) x541)) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 10).fol) (some (Prod.mk (bellAt store table 10) (Prod.mk none Sock.dunno)))))) (Nomm.n0 2))

theorem «s6/form-of/$».nomm_eq : nommOf store table «s6/form-of/$».row.c = «s6/form-of/$».nomm := by kernel_rfl

/-- **The first fact of `s6/form-of/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/form-of/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/form-of/$».row.k x) :
    minkR lib gul t x (store.env «s6/form-of/$».row.f) = nommG lib gul t x «s6/form-of/$».nomm :=
  «s6/form-of/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/form-of/$».row_at row11_checked gul t hx

/-- the formula of row 11: s6/form-of/$ -/
noncomputable def formula11 : Noun := (C (A 7) (C (C (A 8) (C (C (A 1) (C (A 6) x541)) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) (C (A 0) (A 2))))

@[link_gen] theorem bell11_formula : (bellAt store table 11).fol = formula11 := by kernel_rfl

/-- The row of `s6/nomm-callees/$/^0/$`. -/
noncomputable abbrev «s6/nomm-callees/$/^0/$».row : Row := row12

theorem «s6/nomm-callees/$/^0/$».row_at : table.get 12 = some «s6/nomm-callees/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/nomm-callees/$/^0/$`, as the dump has it. -/
noncomputable def «s6/nomm-callees/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 30)) (Nomm.n3 (Nomm.n0 60)) (Nomm.n1 (A 1))) (Nomm.n7 (Nomm.n10 30 (Nomm.n0 61) (Nomm.n10 6 (Nomm.n7 (Nomm.n10 30 (Nomm.n0 60) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 12).fol) (some (Prod.mk (bellAt store table 12) (Prod.mk none Sock.dunno))))) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 12).fol) (some (Prod.mk (bellAt store table 12) (Prod.mk none Sock.dunno))))) n119)

theorem «s6/nomm-callees/$/^0/$».nomm_eq : nommOf store table «s6/nomm-callees/$/^0/$».row.c = «s6/nomm-callees/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/nomm-callees/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/nomm-callees/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/nomm-callees/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/nomm-callees/$/^0/$».row.f) = nommG lib gul t x «s6/nomm-callees/$/^0/$».nomm :=
  «s6/nomm-callees/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/nomm-callees/$/^0/$».row_at row12_checked gul t hx

/-- the formula of row 12: s6/nomm-callees/$/^0/$ -/
noncomputable def formula12 : Noun := (C (A 6) (C Pill.nhe5558cbc3f39 (C Pill.nh94cf20715145 (C (A 6) (C Pill.nh0131720f9ff1 (C (C (A 0) (A 6)) (C (A 6) (C Pill.nhaf48f8ce9108 (C (C (A 0) (A 6)) x542)))))))))

@[link_gen] theorem bell12_formula : (bellAt store table 12).fol = formula12 := by kernel_rfl

/-- the formula of row 43: None -/
noncomputable def formula43 : Noun := Pill.in.put.battery

@[link_gen] theorem bell43_formula : (bellAt store table 43).fol = formula43 := by kernel_rfl

/-- The row of `s6/nomm-callees/$`. -/
noncomputable abbrev «s6/nomm-callees/$».row : Row := row13

theorem «s6/nomm-callees/$».row_at : table.get 13 = some «s6/nomm-callees/$».row := by kernel_rfl

/-- The nomm of `s6/nomm-callees/$`, as the dump has it. -/
noncomputable def «s6/nomm-callees/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C Pill.nhe5558cbc3f39 (C Pill.nh94cf20715145 (C (A 6) (C Pill.nh0131720f9ff1 (C (C (A 0) (A 6)) (C (A 6) (C Pill.nhaf48f8ce9108 (C (C (A 0) (A 6)) x542)))))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 12).fol) (some (Prod.mk (bellAt store table 12) (Prod.mk none Sock.dunno)))))))

theorem «s6/nomm-callees/$».nomm_eq : nommOf store table «s6/nomm-callees/$».row.c = «s6/nomm-callees/$».nomm := by kernel_rfl

/-- **The first fact of `s6/nomm-callees/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/nomm-callees/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/nomm-callees/$».row.k x) :
    minkR lib gul t x (store.env «s6/nomm-callees/$».row.f) = nommG lib gul t x «s6/nomm-callees/$».nomm :=
  «s6/nomm-callees/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/nomm-callees/$».row_at row13_checked gul t hx

/-- the formula of row 13: s6/nomm-callees/$ -/
noncomputable def formula13 : Noun := (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (C (A 6) (C Pill.nhe5558cbc3f39 (C Pill.nh94cf20715145 (C (A 6) (C Pill.nh0131720f9ff1 (C (C (A 0) (A 6)) (C (A 6) (C Pill.nhaf48f8ce9108 (C (C (A 0) (A 6)) x542)))))))))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))

@[link_gen] theorem bell13_formula : (bellAt store table 13).fol = formula13 := by kernel_rfl

/-- The row of `s6/scc-of/$`. -/
noncomputable abbrev «s6/scc-of/$».row : Row := row14

theorem «s6/scc-of/$».row_at : table.get 14 = some «s6/scc-of/$».row := by kernel_rfl

/-- The nomm of `s6/scc-of/$`, as the dump has it. -/
noncomputable def «s6/scc-of/$».nomm : Nomm := (Nomm.n7 n121 n128)

theorem «s6/scc-of/$».nomm_eq : nommOf store table «s6/scc-of/$».row.c = «s6/scc-of/$».nomm := by kernel_rfl

/-- **The first fact of `s6/scc-of/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/scc-of/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/scc-of/$».row.k x) :
    minkR lib gul t x (store.env «s6/scc-of/$».row.f) = nommG lib gul t x «s6/scc-of/$».nomm :=
  «s6/scc-of/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/scc-of/$».row_at row14_checked gul t hx

/-- the formula of row 14: s6/scc-of/$ -/
noncomputable def formula14 : Noun := (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 262143)))) Pill.nh54e99c6896a2)) Pill.comp.h9ec1dc9ce37c)) (C (A 6) (C Pill.comp.hea6e60cb1a1d (C (C (A 8) x546) (C (C (A 0) (A 5)) (C (A 0) (A 59))))))))

@[link_gen] theorem bell14_formula : (bellAt store table 14).fol = formula14 := by kernel_rfl

/-- the formula of row 23: None -/
noncomputable def formula23 : Noun := Pill.by.got.battery

@[link_gen] theorem bell23_formula : (bellAt store table 23).fol = formula23 := by kernel_rfl

/-- the formula of row 44: None -/
noncomputable def formula44 : Noun := Pill.by.get.battery

@[link_gen] theorem bell44_formula : (bellAt store table 44).fol = formula44 := by kernel_rfl

/-- the formula of row 45: s6/scc-of/$/^0/$ -/
noncomputable def formula45 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 0) (A 14)) (C (A 6) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 4194303)))) (C (A 9) (C (A 3061) (C (A 10) (C (C (A 6) (C (A 0) (A 30))) (C (A 0) (A 2)))))))) Pill.comp.h9ec1dc9ce37c)) x126)))))

@[link_gen] theorem bell45_formula : (bellAt store table 45).fol = formula45 := by kernel_rfl

/-- the formula of row 46: s8/tarjan/$ -/
noncomputable def formula46 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 7) (C (C (A 0) (A 1)) (C (A 7) (C (C (A 8) (C Pill.nhda92f6e5656d (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) x498)))) (C (A 0) (A 2)))))))) (C (A 0) (A 31))))))))

@[link_gen] theorem bell46_formula : (bellAt store table 46).fol = formula46 := by kernel_rfl

/-- the formula of row 47: s15/set/$/^0/$ -/
noncomputable def formula47 : Noun := (C (A 8) (C (C (A 8) (C Pill.nh00482bf2b034 (C (A 6) (C (C (A 8) (C x207 Pill.comp.hfccb6ab58cc1)) (C (C (A 0) (A 2)) (C (A 0) (A 0))))))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell47_formula : (bellAt store table 47).fol = formula47 := by kernel_rfl

/-- the formula of row 48: s15/roll/$ -/
noncomputable def formula48 : Noun := Pill.roll.battery

@[link_gen] theorem bell48_formula : (bellAt store table 48).fol = formula48 := by kernel_rfl

/-- The row of `s6/rets-scc/$/^0/$/^0/$`. -/
noncomputable abbrev «s6/rets-scc/$/^0/$/^0/$».row : Row := row15

theorem «s6/rets-scc/$/^0/$/^0/$».row_at : table.get 15 = some «s6/rets-scc/$/^0/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/rets-scc/$/^0/$/^0/$`, as the dump has it. -/
noncomputable def «s6/rets-scc/$/^0/$/^0/$».nomm : Nomm := (Nomm.n6 n133 (Nomm.n0 13) n134)

theorem «s6/rets-scc/$/^0/$/^0/$».nomm_eq : nommOf store table «s6/rets-scc/$/^0/$/^0/$».row.c = «s6/rets-scc/$/^0/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/rets-scc/$/^0/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/rets-scc/$/^0/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/rets-scc/$/^0/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/rets-scc/$/^0/$/^0/$».row.f) = nommG lib gul t x «s6/rets-scc/$/^0/$/^0/$».nomm :=
  «s6/rets-scc/$/^0/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/rets-scc/$/^0/$/^0/$».row_at row15_checked gul t hx

/-- the formula of row 15: s6/rets-scc/$/^0/$/^0/$ -/
noncomputable def formula15 : Noun := (C (A 6) (C (C (A 6) x547) (C (C (A 0) (A 13)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x548))))))

@[link_gen] theorem bell15_formula : (bellAt store table 15).fol = formula15 := by kernel_rfl

/-- the formula of row 22: s6/rets-scc/$ -/
noncomputable def formula22 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C Pill.nhba470cdef286 (C (A 6) (C x549 (C (C (A 0) (A 119)) (C (A 7) Pill.nh64f701e5c1e2))))))))

@[link_gen] theorem bell22_formula : (bellAt store table 22).fol = formula22 := by kernel_rfl

/-- the formula of row 49: None -/
noncomputable def formula49 : Noun := Pill.by.has.battery

@[link_gen] theorem bell49_formula : (bellAt store table 49).fol = formula49 := by kernel_rfl

/-- The row of `s6/rets-scc/$/^0/$`. -/
noncomputable abbrev «s6/rets-scc/$/^0/$».row : Row := row16

theorem «s6/rets-scc/$/^0/$».row_at : table.get 16 = some «s6/rets-scc/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/rets-scc/$/^0/$`, as the dump has it. -/
noncomputable def «s6/rets-scc/$/^0/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) n154)

theorem «s6/rets-scc/$/^0/$».nomm_eq : nommOf store table «s6/rets-scc/$/^0/$».row.c = «s6/rets-scc/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/rets-scc/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/rets-scc/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/rets-scc/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/rets-scc/$/^0/$».row.f) = nommG lib gul t x «s6/rets-scc/$/^0/$».nomm :=
  «s6/rets-scc/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/rets-scc/$/^0/$».row_at row16_checked gul t hx

/-- the formula of row 16: s6/rets-scc/$/^0/$ -/
noncomputable def formula16 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x556)))

@[link_gen] theorem bell16_formula : (bellAt store table 16).fol = formula16 := by kernel_rfl

/-- the formula of row 24: s6/inlined/$ -/
noncomputable def formula24 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x552)))

@[link_gen] theorem bell24_formula : (bellAt store table 24).fol = formula24 := by kernel_rfl

/-- the formula of row 25: s9/bell/$ -/
noncomputable def formula25 : Noun := Pill.ident_mold.battery

@[link_gen] theorem bell25_formula : (bellAt store table 25).fol = formula25 := by kernel_rfl

/-- the formula of row 26: None -/
noncomputable def formula26 : Noun := Pill.in.uni.battery

@[link_gen] theorem bell26_formula : (bellAt store table 26).fol = formula26 := by kernel_rfl

/-- the formula of row 27: None -/
noncomputable def formula27 : Noun := Pill.by.rep.battery

@[link_gen] theorem bell27_formula : (bellAt store table 27).fol = formula27 := by kernel_rfl

/-- The row of `s6/inlined/$/^0/$`. -/
noncomputable abbrev «s6/inlined/$/^0/$».row : Row := row17

theorem «s6/inlined/$/^0/$».row_at : table.get 17 = some «s6/inlined/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/inlined/$/^0/$`, as the dump has it. -/
noncomputable def «s6/inlined/$/^0/$».nomm : Nomm := (Nomm.n7 n161 (Nomm.n3 (Nomm.n0 2)))

theorem «s6/inlined/$/^0/$».nomm_eq : nommOf store table «s6/inlined/$/^0/$».row.c = «s6/inlined/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/inlined/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/inlined/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/inlined/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/inlined/$/^0/$».row.f) = nommG lib gul t x «s6/inlined/$/^0/$».nomm :=
  «s6/inlined/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/inlined/$/^0/$».row_at row17_checked gul t hx

/-- the formula of row 17: s6/inlined/$/^0/$ -/
noncomputable def formula17 : Noun := (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 92) (C (A 0) (A 2097151)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) x557) (C (A 0) (A 2)))))))) (C (A 3) (C (A 0) (A 2)))))

@[link_gen] theorem bell17_formula : (bellAt store table 17).fol = formula17 := by kernel_rfl

/-- the formula of row 50: s15/biff/$ -/
noncomputable def formula50 : Noun := Pill.biff.battery

@[link_gen] theorem bell50_formula : (bellAt store table 50).fol = formula50 := by kernel_rfl

/-- The row of `s6/rets-scc/$/^2/$`. -/
noncomputable abbrev «s6/rets-scc/$/^2/$».row : Row := row18

theorem «s6/rets-scc/$/^2/$».row_at : table.get 18 = some «s6/rets-scc/$/^2/$».row := by kernel_rfl

/-- The nomm of `s6/rets-scc/$/^2/$`, as the dump has it. -/
noncomputable def «s6/rets-scc/$/^2/$».nomm : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n0 14) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 17).fol) (some (Prod.mk (bellAt store table 17) (Prod.mk none Sock.dunno)))))) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n0 6) (Nomm.n1 (A 6647407)))) (Nomm.n1 (A 0)))

theorem «s6/rets-scc/$/^2/$».nomm_eq : nommOf store table «s6/rets-scc/$/^2/$».row.c = «s6/rets-scc/$/^2/$».nomm := by kernel_rfl

/-- **The first fact of `s6/rets-scc/$/^2/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/rets-scc/$/^2/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/rets-scc/$/^2/$».row.k x) :
    minkR lib gul t x (store.env «s6/rets-scc/$/^2/$».row.f) = nommG lib gul t x «s6/rets-scc/$/^2/$».nomm :=
  «s6/rets-scc/$/^2/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/rets-scc/$/^2/$».row_at row18_checked gul t hx

/-- the formula of row 18: s6/rets-scc/$/^2/$ -/
noncomputable def formula18 : Noun := (C (A 6) (C Pill.nh194d7371d45e (C (C (C (A 1) (A 0)) (C (C (A 0) (A 6)) (C (A 1) (A 6647407)))) (C (A 1) (A 0)))))

@[link_gen] theorem bell18_formula : (bellAt store table 18).fol = formula18 := by kernel_rfl

/-- The row of `s6/rets-scc/$/^3/$/^0/$`. -/
noncomputable abbrev «s6/rets-scc/$/^3/$/^0/$».row : Row := row19

theorem «s6/rets-scc/$/^3/$/^0/$».row_at : table.get 19 = some «s6/rets-scc/$/^3/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/rets-scc/$/^3/$/^0/$`, as the dump has it. -/
noncomputable def «s6/rets-scc/$/^3/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n0 126) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 28) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 17).fol) (some (Prod.mk (bellAt store table 17) (Prod.mk none Sock.dunno)))))) (Nomm.cons (Nomm.n0 26) (Nomm.n0 27)) n167)

theorem «s6/rets-scc/$/^3/$/^0/$».nomm_eq : nommOf store table «s6/rets-scc/$/^3/$/^0/$».row.c = «s6/rets-scc/$/^3/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/rets-scc/$/^3/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/rets-scc/$/^3/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/rets-scc/$/^3/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/rets-scc/$/^3/$/^0/$».row.f) = nommG lib gul t x «s6/rets-scc/$/^3/$/^0/$».nomm :=
  «s6/rets-scc/$/^3/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/rets-scc/$/^3/$/^0/$».row_at row19_checked gul t hx

/-- the formula of row 19: s6/rets-scc/$/^3/$/^0/$ -/
noncomputable def formula19 : Noun := (C (A 6) x561)

@[link_gen] theorem bell19_formula : (bellAt store table 19).fol = formula19 := by kernel_rfl

/-- the formula of row 51: None -/
noncomputable def formula51 : Noun := Pill.by.put.battery

@[link_gen] theorem bell51_formula : (bellAt store table 51).fol = formula51 := by kernel_rfl

/-- The row of `s6/rets-scc/$/^3/$/^1/$`. -/
noncomputable abbrev «s6/rets-scc/$/^3/$/^1/$».row : Row := row20

theorem «s6/rets-scc/$/^3/$/^1/$».row_at : table.get 20 = some «s6/rets-scc/$/^3/$/^1/$».row := by kernel_rfl

/-- The nomm of `s6/rets-scc/$/^3/$/^1/$`, as the dump has it. -/
noncomputable def «s6/rets-scc/$/^3/$/^1/$».nomm : Nomm := (Nomm.cons (Nomm.n0 6) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 2047) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 6) x532))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 2047) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 6647407)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) x530)) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 67108863) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 61) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.gut.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 14) (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 7368564)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 42).fol) (some (Prod.mk (bellAt store table 42) (Prod.mk none Sock.dunno))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 4).fol) (some (Prod.mk (bellAt store table 4) (Prod.mk none Sock.dunno))))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n0 2047) (Nomm.n7 (Nomm.n0 1) (Nomm.n1 (A 6)))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 7).fol) (some (Prod.mk (bellAt store table 7) (Prod.mk none Sock.dunno)))))))

theorem «s6/rets-scc/$/^3/$/^1/$».nomm_eq : nommOf store table «s6/rets-scc/$/^3/$/^1/$».row.c = «s6/rets-scc/$/^3/$/^1/$».nomm := by kernel_rfl

/-- **The first fact of `s6/rets-scc/$/^3/$/^1/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/rets-scc/$/^3/$/^1/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/rets-scc/$/^3/$/^1/$».row.k x) :
    minkR lib gul t x (store.env «s6/rets-scc/$/^3/$/^1/$».row.f) = nommG lib gul t x «s6/rets-scc/$/^3/$/^1/$».nomm :=
  «s6/rets-scc/$/^3/$/^1/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/rets-scc/$/^3/$/^1/$».row_at row20_checked gul t hx

/-- the formula of row 20: s6/rets-scc/$/^3/$/^1/$ -/
noncomputable def formula20 : Noun := (C (C (A 0) (A 6)) (C (A 8) x563))

@[link_gen] theorem bell20_formula : (bellAt store table 20).fol = formula20 := by kernel_rfl

/-- The row of `s6/rets-scc/$/^3/$`. -/
noncomputable abbrev «s6/rets-scc/$/^3/$».row : Row := row21

theorem «s6/rets-scc/$/^3/$».row_at : table.get 21 = some «s6/rets-scc/$/^3/$».row := by kernel_rfl

/-- The nomm of `s6/rets-scc/$/^3/$`, as the dump has it. -/
noncomputable def «s6/rets-scc/$/^3/$».nomm : Nomm := (Nomm.n7 n174 n177)

theorem «s6/rets-scc/$/^3/$».nomm_eq : nommOf store table «s6/rets-scc/$/^3/$».row.c = «s6/rets-scc/$/^3/$».nomm := by kernel_rfl

/-- **The first fact of `s6/rets-scc/$/^3/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/rets-scc/$/^3/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/rets-scc/$/^3/$».row.k x) :
    minkR lib gul t x (store.env «s6/rets-scc/$/^3/$».row.f) = nommG lib gul t x «s6/rets-scc/$/^3/$».nomm :=
  «s6/rets-scc/$/^3/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/rets-scc/$/^3/$».row_at row21_checked gul t hx

/-- the formula of row 21: s6/rets-scc/$/^3/$ -/
noncomputable def formula21 : Noun := (C (A 8) x567)

@[link_gen] theorem bell21_formula : (bellAt store table 21).fol = formula21 := by kernel_rfl

/-- the formula of row 28: s15/turn/$ -/
noncomputable def formula28 : Noun := Pill.turn.battery

@[link_gen] theorem bell28_formula : (bellAt store table 28).fol = formula28 := by kernel_rfl

/-- the formula of row 30: None -/
noncomputable def formula30 : Noun := Pill.by.gas.battery

@[link_gen] theorem bell30_formula : (bellAt store table 30).fol = formula30 := by kernel_rfl

/-- the formula of row 31: s15/roll/$ -/
noncomputable def formula31 : Noun := Pill.roll.battery

@[link_gen] theorem bell31_formula : (bellAt store table 31).fol = formula31 := by kernel_rfl

/-- The row of `s6/rets-scc/$`. -/
noncomputable abbrev «s6/rets-scc/$».row : Row := row22

theorem «s6/rets-scc/$».row_at : table.get 22 = some «s6/rets-scc/$».row := by kernel_rfl

/-- The nomm of `s6/rets-scc/$`, as the dump has it. -/
noncomputable def «s6/rets-scc/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) n189)

theorem «s6/rets-scc/$».nomm_eq : nommOf store table «s6/rets-scc/$».row.c = «s6/rets-scc/$».nomm := by kernel_rfl

/-- **The first fact of `s6/rets-scc/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/rets-scc/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/rets-scc/$».row.k x) :
    minkR lib gul t x (store.env «s6/rets-scc/$».row.f) = nommG lib gul t x «s6/rets-scc/$».nomm :=
  «s6/rets-scc/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/rets-scc/$».row_at row22_checked gul t hx

/-- the formula of row 32: s15/by/tap -/
noncomputable def formula32 : Noun := Pill.by.tap.arm

@[link_gen] theorem bell32_formula : (bellAt store table 32).fol = formula32 := by kernel_rfl

/-- the formula of row 33: s15/roll/$ -/
noncomputable def formula33 : Noun := Pill.roll.battery

@[link_gen] theorem bell33_formula : (bellAt store table 33).fol = formula33 := by kernel_rfl

/-- the formula of row 34: s15/murn/$ -/
noncomputable def formula34 : Noun := Pill.murn.battery

@[link_gen] theorem bell34_formula : (bellAt store table 34).fol = formula34 := by kernel_rfl

/-- the formula of row 35: s15/levy/$ -/
noncomputable def formula35 : Noun := Pill.levy.battery

@[link_gen] theorem bell35_formula : (bellAt store table 35).fol = formula35 := by kernel_rfl

end Gen.Forms
end Link
end Formalization
