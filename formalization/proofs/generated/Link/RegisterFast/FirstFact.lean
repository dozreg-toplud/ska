import proofs.generated.Link.RegisterFast.Checked
import proofs.Link.Checker.Attr

/-
The first fact of each arm of this table (`ARM.runs_nomm`): `+mink` on the arm's formula in the pill returns what the
Lean evaluator of nomm returns on the arm's nomm.  It follows from the row's check by the theorem of the checker.
Arms: s8/index-arms/$/^0/$+ s8/index-arms/$+ s8/register-template/$/^0/$+ s8/register-template/$+ s8/safe/$ s8/fast-parent/$ s8/register-fast/$/^9/$/^1/$+ s8/register-fast/$/^9/$+ s8/register-fast/$+ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.RegisterFast

open Nock

open SkaModel

noncomputable def x356 : Noun := link_no_info% C (C (A 10) (C (C (A 59) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 760) (C (A 0) (A 65535)))) (C (A 9) (C (A 4) (C (A 10) (C (C (A 6) (C (A 0) (A 123))) (C (A 0) (A 2)))))))) Pill.nhaccc557b31bb))) (C (A 0) (A 1)))) (C (A 6) (C Pill.nh05999bc092a0 (C (C (A 7) (C (C (A 10) (C (C (A 59) Pill.nhcc87f8874c47) (C (A 0) (A 1)))) (C (A 6) (C (C (A 3) (C (A 0) (A 57))) (C Pill.nh9c93846cf902 (C (A 0) (A 59))))))) (C (A 0) (A 59)))))
noncomputable def x357 : Noun := link_no_info% C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 12)))) (C (C (A 1) (C (A 1) (A 0))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) (C (C (A 0) (A 6)) (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) (C (A 8) (C Pill.nh1039f6d1c8a4 (C (A 8) (C Pill.nh1a5d1190efef Pill.nh76b6e7d47bfe)))))))))))
noncomputable def n2 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 32767) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ju.battery) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 478) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ju.has.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 28) (Nomm.n0 58)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 16).fol) (some (Prod.mk (bellAt store table 16) (Prod.mk none Sock.dunno))))))
noncomputable def n3 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 31) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.so.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28531) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.so.hed.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6579560) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 58) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n0 6) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 12)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 13)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))) (Nomm.n1 (C (A 1) (A 0))) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 26)) (Nomm.cons (Nomm.n0 24) (Nomm.n0 26)))))))) (Nomm.n0 1))
noncomputable def n4 : Nomm := (Nomm.n6 (Nomm.n3 (Nomm.n0 2)) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.ca.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 24931) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 1)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ca.all.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7105633) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 12) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 18).fol) (some (Prod.mk (bellAt store table 18) (Prod.mk none Sock.dunno)))))) (Nomm.n6 (Nomm.n3 (Nomm.n0 5)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))
noncomputable def n5 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 28)) (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 57)) (Nomm.n1 (A 1))) (Nomm.n6 (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.ca.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 24931) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 1)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ca.all.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7105633) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 244) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 18).fol) (some (Prod.mk (bellAt store table 18) (Prod.mk none Sock.dunno)))))) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))
noncomputable def n6 : Nomm := (Nomm.n10 478 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 65535) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ju.battery) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 990) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ju.put.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 60) (Nomm.n0 122)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 15).fol) (some (Prod.mk (bellAt store table 15) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n7 : Nomm := (Nomm.n10 1918 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 0)) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 760) (C (A 0) (A 32767)))) (C (A 9) (C (A 47) (C (A 10) (C (C (A 6) (C (A 0) (A 59))) (C (A 0) (A 2)))))))) Pill.comp.h45709c436243)) (C (C (A 0) (A 27)) (C (A 8) (C (C (A 1) (C (A 7) x356)) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 13) (Nomm.cons (Nomm.n0 60) (Nomm.n0 3966))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 1).fol) (some (Prod.mk (bellAt store table 1) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n8 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 28)) (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 57)) (Nomm.n1 (A 1))) (Nomm.n10 2 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 65535) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ju.battery) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 494) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ju.put.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 245) (Nomm.n0 60)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 15).fol) (some (Prod.mk (bellAt store table 15) (Prod.mk none Sock.dunno)))))) (Nomm.n0 119)) (Nomm.n10 14 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 65535) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ju.battery) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 1982) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ju.put.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 13) (Nomm.n0 60)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 15).fol) (some (Prod.mk (bellAt store table 15) (Prod.mk none Sock.dunno)))))) (Nomm.n0 119)))
noncomputable def n9 : Nomm := (Nomm.n7 n7 n8)
noncomputable def n10 : Nomm := (Nomm.n7 n6 n9)
noncomputable def n11 : Nomm := (Nomm.n7 (Nomm.n10 1919 (Nomm.cons (Nomm.cons (Nomm.n0 28) (Nomm.cons (Nomm.n0 58) (Nomm.n0 118))) (Nomm.n0 1919)) (Nomm.n0 1)) n10)
noncomputable def n12 : Nomm := (Nomm.n6 n5 (Nomm.n0 119) n11)
noncomputable def n13 : Nomm := (Nomm.n6 n4 n12 (Nomm.n0 119))
noncomputable def n14 : Nomm := (Nomm.n7 n3 n13)
noncomputable def n15 : Nomm := (Nomm.n6 n2 (Nomm.n0 55) n14)
noncomputable def n16 : Nomm := (Nomm.n7 (Nomm.n10 26 (Nomm.n7 (Nomm.cons (Nomm.n0 26) (Nomm.n0 63)) (Nomm.n7 (Nomm.cons (Nomm.n1 x357) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1)) n15)
noncomputable def x358 : Noun := link_no_info% C (C (A 10) (C (C (A 2) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 760) (C (A 0) (A 65535)))) (C (A 9) (C (A 4) (C (A 10) (C (C (A 6) (C (A 0) (A 494))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 245)) (C (A 0) (A 60)))) (C (A 0) (A 2))))))))) (C (A 0) (A 119)))) (C (A 10) (C (C (A 14) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 760) (C (A 0) (A 65535)))) (C (A 9) (C (A 4) (C (A 10) (C (C (A 6) (C (A 0) (A 1982))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 13)) (C (A 0) (A 60)))) (C (A 0) (A 2))))))))) (C (A 0) (A 119))))
noncomputable def x359 : Noun := link_no_info% C (C (A 10) (C (C (A 478) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 760) (C (A 0) (A 65535)))) (C (A 9) (C (A 4) (C (A 10) (C (C (A 6) (C (A 0) (A 990))) (C (A 0) (A 2)))))))) Pill.nhaccc557b31bb))) (C (A 0) (A 1)))) (C (A 7) (C (C (A 10) (C (C (A 1918) (C (A 8) (C (C (A 9) (C (A 350) (C (A 0) (A 15)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 13)) (C (C (A 0) (A 60)) (C (A 0) (A 3966))))) (C (A 0) (A 2))))))))) (C (A 0) (A 1)))) (C (A 6) (C Pill.nh57d2a2c06a38 x358))))
noncomputable def x360 : Noun := link_no_info% C (C (A 6) (C Pill.nh57d2a2c06a38 (C (C (A 6) (C (C (A 6) (C (C (A 8) (C Pill.nhb3c0ed548edb Pill.nh464a7f14220f)) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 0) (A 119)) (C (A 7) (C (C (A 10) (C (C (A 1919) (C (C (C (A 0) (A 28)) (C (C (A 0) (A 58)) (C (A 0) (A 118)))) (C (A 0) (A 1919)))) (C (A 0) (A 1)))) (C (A 7) x359))))
noncomputable def x361 : Noun := link_no_info% C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 760) (C (A 0) (A 32767)))) (C (A 9) (C (A 47) (C (A 10) (C (C (A 6) (C (A 0) (A 478))) (C (A 0) (A 2)))))))) Pill.comp.h45709c436243)) (C (C (A 0) (A 55)) (C (A 8) (C (C (A 8) (C Pill.nhb44b593c5c41 Pill.comp.h718d5d81c994)) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 2))) (C (C (A 6) (C Pill.nh8809304c1093 Pill.nhe58eee2f3143)) (C (A 1) (A 1))))) (C (C (A 6) x360) (C (A 0) (A 119))))))))
noncomputable def n21 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 28) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 4).fol) (some (Prod.mk (bellAt store table 4) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n0 3) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 61) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 4).fol) (some (Prod.mk (bellAt store table 4) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.cons (Nomm.n0 26) (Nomm.n0 10)) (Nomm.cons (Nomm.n0 27) (Nomm.n0 11))))))))
noncomputable def n22 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1802401128)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1684955496)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1851876717)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1702063980)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n5 (Nomm.n1 (A 1953460339)) (Nomm.n0 26)))))) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 59) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 4).fol) (some (Prod.mk (bellAt store table 4) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.cons (Nomm.n1 (A 11)) (Nomm.cons (Nomm.n0 58) (Nomm.cons (Nomm.n0 10) (Nomm.n0 59)))) (Nomm.n0 11))))) (Nomm.n1 (A 0)))
noncomputable def n23 : Nomm := (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 11)) (Nomm.n0 12)) (Nomm.n6 (Nomm.n3 (Nomm.n0 13)) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 26)) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 52)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n3 (Nomm.n0 53)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n3 (Nomm.n0 27)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))
noncomputable def n24 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1802401128)) (Nomm.n0 52)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1684955496)) (Nomm.n0 52)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1851876717)) (Nomm.n0 52)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1702063980)) (Nomm.n0 52)) (Nomm.n1 (A 0)) (Nomm.n5 (Nomm.n1 (A 1953460339)) (Nomm.n0 52)))))) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 117) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 4).fol) (some (Prod.mk (bellAt store table 4) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n0 3) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 123) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 4).fol) (some (Prod.mk (bellAt store table 4) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.cons (Nomm.n1 (A 11)) (Nomm.cons (Nomm.cons (Nomm.n0 244) (Nomm.n0 26)) (Nomm.cons (Nomm.n0 10) (Nomm.n0 123)))) (Nomm.n0 11))))))) (Nomm.n1 (A 0)))
noncomputable def n25 : Nomm := (Nomm.n6 n23 n24 (Nomm.n11d 1936945012 (Nomm.n1 (A 0)) (Nomm.n1 (A 0)) (store.env 0)))
noncomputable def n26 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 11)) (Nomm.n0 12)) (Nomm.n6 (Nomm.n3 (Nomm.n0 13)) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 26)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n3 (Nomm.n0 27)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) n22 n25)
noncomputable def n27 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 12)) (Nomm.n1 (A 1))) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n0 6) (Nomm.n0 13))) n26)
noncomputable def n28 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n3 (Nomm.n0 13)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) n21 n27)
noncomputable def x362 : Noun := link_no_info% C Pill.nhd51924552588 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 8) (C Pill.nhbf23edb6ec6f (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (C (A 1) (A 0)) (C (C (C (A 0) (A 26)) (C (A 0) (A 10))) (C (C (A 0) (A 27)) (C (A 0) (A 11)))))))))))))
noncomputable def x363 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 1684955496)) (C (A 0) (A 26)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1851876717)) (C (A 0) (A 26)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1702063980)) (C (A 0) (A 26)))) (C (C (A 1) (A 0)) (C (A 5) (C (C (A 1) (A 1953460339)) (C (A 0) (A 26)))))))))))
noncomputable def x364 : Noun := link_no_info% C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1802401128)) (C (A 0) (A 26)))) (C (C (A 1) (A 0)) (C (A 6) x363)))) (C (C (A 8) (C (C (A 8) (C (C (A 0) (A 1)) Pill.comp.h33e37faac32a)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (C (A 1) (A 0)) (C (C (C (A 1) (A 11)) (C (C (A 0) (A 58)) (C (C (A 0) (A 10)) (C (A 0) (A 59))))) (C (A 0) (A 11))))))))) (C (A 1) (A 0)))
noncomputable def x365 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 1684955496)) (C (A 0) (A 52)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1851876717)) (C (A 0) (A 52)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1702063980)) (C (A 0) (A 52)))) (C (C (A 1) (A 0)) (C (A 5) (C (C (A 1) (A 1953460339)) (C (A 0) (A 52)))))))))))
noncomputable def x366 : Noun := link_no_info% C (C (A 1) (A 0)) (C (A 8) (C (C (A 8) (C (C (A 0) (A 3)) Pill.comp.hd5a26f548382)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (C (A 1) (A 0)) (C (C (C (A 1) (A 11)) (C (C (C (A 0) (A 244)) (C (A 0) (A 26))) (C (C (A 0) (A 10)) (C (A 0) (A 123))))) (C (A 0) (A 11)))))))))
noncomputable def x367 : Noun := link_no_info% C (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1802401128)) (C (A 0) (A 52)))) (C (C (A 1) (A 0)) (C (A 6) x365)))) (C (C (A 8) (C (C (A 8) (C (C (A 0) (A 1)) Pill.comp.hfe5621f2f444)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) x366)))) (C (A 1) (A 0))))) (C (A 11) (C (C (A 1936945012) (C (A 1) (A 0))) (C (A 1) (A 0))))
noncomputable def n35 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 11)) (Nomm.n0 12)) (Nomm.n6 (Nomm.n3 (Nomm.n0 13)) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 26)) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 52)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n3 (Nomm.n0 53)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n3 (Nomm.n0 27)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C Pill.nh4c108981eb0c (C (C (A 8) x362) (C (A 6) (C Pill.nh81492a56dd8f (C (C (C (A 1) (A 0)) (C (C (A 0) (A 6)) (C (A 0) (A 13)))) (C (A 6) (C Pill.nhbc2ad4403feb (C (C (A 6) x364) (C (A 6) (C Pill.nhabad6a5aac69 x367)))))))))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 117) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 4).fol) (some (Prod.mk (bellAt store table 4) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 27) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 5).fol) (some (Prod.mk (bellAt store table 5) (Prod.mk none Sock.dunno)))))))) (Nomm.n11d 1936945012 (Nomm.n1 (A 0)) (Nomm.n1 (A 0)) (store.env 0)))
noncomputable def n36 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 11)) (Nomm.n0 12)) (Nomm.n6 (Nomm.n3 (Nomm.n0 13)) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 26)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n3 (Nomm.n0 27)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 27) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 5).fol) (some (Prod.mk (bellAt store table 5) (Prod.mk none Sock.dunno))))) n35)
noncomputable def n37 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 12)) (Nomm.n6 (Nomm.n3 (Nomm.n0 13)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 13))) n36)
noncomputable def x368 : Noun := link_no_info% C Pill.nhabad6a5aac69 (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 2810) (C (A 0) (A 7)))) Pill.comp.hfe5621f2f444)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))) Pill.nhb5e053a041f5))))) (C (A 11) (C (C (A 1936945012) (C (A 1) (A 0))) (C (A 1) (A 0)))))
noncomputable def x369 : Noun := link_no_info% C (C (A 1) (C (A 0) (A 0))) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) Pill.nha9483fc76bab)) (C (A 1) (A 1))))) (C (C (C (A 1) (A 0)) (C (C (A 1) (A 0)) (C (A 0) (A 13)))) (C (A 6) (C Pill.nhbc2ad4403feb (C Pill.nhe8e02a7195de (C (A 6) x368)))))))
noncomputable def n40 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n0 4194302) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 2))) (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 10238) (C (A 0) (A 33554431)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) x345)))) (C (A 0) (A 2))))))))) (Nomm.n0 1)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 13).fol) (some (Prod.mk (bellAt store table 13) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 125) (Nomm.n0 15)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 7).fol) (some (Prod.mk (bellAt store table 7) (Prod.mk none Sock.dunno)))))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n0 6))))
noncomputable def n41 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 131071) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.so.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28531) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1) (A 0)) (C (A 1) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.so.fits.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1937008998) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 28) (Nomm.n0 254)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 19).fol) (some (Prod.mk (bellAt store table 19) (Prod.mk none Sock.dunno))))))
noncomputable def n42 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 131071) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.so.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28531) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1) (A 0)) (C (A 0) (C (A 1) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.so.darn.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1852989796) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n1 (C (A 0) (A 1))) (Nomm.cons (Nomm.n0 509) (Nomm.n1 (A 0))))) (Nomm.cons (Nomm.n0 1022) (Nomm.n0 28))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 20).fol) (some (Prod.mk (bellAt store table 20) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n43 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n0 8388606) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 1))) (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 10238) (C (A 0) (A 67108863)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) x346)))) (C (A 0) (A 2))))))))) (Nomm.n0 1)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 13).fol) (some (Prod.mk (bellAt store table 13) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n1 (A 1)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 65535) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 1) (A 0)) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (A 0))))))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C Pill.nh2ccd3337bdf2 (C (C (A 0) (A 55)) (C (A 7) (C (C (A 10) (C (C (A 26) (C (A 7) (C (C (C (A 0) (A 26)) (C (A 0) (A 63))) (C (A 8) (C (C (A 1) x357) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))) (C (A 0) (A 1)))) (C (A 6) x361))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 62) (Nomm.cons (Nomm.n0 6) (Nomm.cons (Nomm.n0 16382) (Nomm.n0 65533)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 3).fol) (some (Prod.mk (bellAt store table 3) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n0 6))))
noncomputable def n44 : Nomm := (Nomm.n7 n42 n43)
noncomputable def n45 : Nomm := (Nomm.n6 n41 n44 (Nomm.n7 (Nomm.n10 6 (Nomm.n0 13) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 6).fol) (some (Prod.mk (bellAt store table 6) (Prod.mk none Sock.dunno))))))
noncomputable def n46 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 6)) n40 n45)
noncomputable def x370 : Noun := link_no_info% C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 2)))) (C (A 7) (C (C (A 0) (A 3)) (C (C (A 1) (C (A 8) (C (C (A 9) (C (A 10238) (C (A 0) (A 33554431)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) x345)))) (C (A 0) (A 2))))))))) (C (A 0) (A 1))))))) (C (A 0) (A 2))
noncomputable def x371 : Noun := link_no_info% C (A 8) (C (C (A 7) (C (C (A 9) (C (A 11) (C (A 0) (A 131071)))) (C (A 9) (C (A 22) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (C (A 1) (C (A 0) (A 1))) (C (C (A 0) (A 509)) (C (A 1) (A 0)))))) (C (C (A 0) (A 1022)) (C (A 0) (A 28))))) (C (A 0) (A 2)))))))
noncomputable def x372 : Noun := link_no_info% C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 1)))) (C (A 7) (C (C (A 0) (A 3)) (C (C (A 1) (C (A 8) (C (C (A 9) (C (A 10238) (C (A 0) (A 67108863)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) x346)))) (C (A 0) (A 2))))))))) (C (A 0) (A 1))))))) (C (A 0) (A 2))
noncomputable def x373 : Noun := link_no_info% C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (C (A 0) (A 32764)) (C (A 8) (C (C (A 9) (C (A 10987) (C (A 0) (A 65535)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 62)) (C (C (A 0) (A 6)) (C (C (A 0) (A 16382)) (C (A 0) (A 65533)))))) (C (A 0) (A 2)))))))))))) (C (A 0) (A 2))))
noncomputable def x374 : Noun := link_no_info% C (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 11) (C (A 0) (A 131071)))) (C (A 9) (C (A 46) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 0) (A 254)))) (C (A 0) (A 2)))))))) (C (C (A 8) (C x371 (C (A 8) (C (C (A 8) (C (C (A 0) (A 8388606)) (C (A 9) (C (A 2) (C (A 10) x372))))) (C (A 9) x373))))) Pill.comp.h07541e01ff6d)
noncomputable def x375 : Noun := link_no_info% C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 8) (C (C (A 8) (C (C (A 0) (A 4194302)) (C (A 9) (C (A 2) (C (A 10) x370))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) Pill.nh7f614a7fe9e0))) (C (A 0) (A 2)))))))) (C (A 6) x374)))))
noncomputable def n53 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n0 524286) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 2))) (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 10238) (C (A 0) (A 4194303)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) x344)))) (C (A 0) (A 2))))))))) (Nomm.n0 1)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 13).fol) (some (Prod.mk (bellAt store table 13) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n10 2 (Nomm.n1 (A 0)) (Nomm.n0 1022))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n0 6))))
noncomputable def n54 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.cons (Nomm.n0 254) (Nomm.n0 12)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 33554431) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 33554431) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ju.battery) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 32758) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ju.get.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 60) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 9).fol) (some (Prod.mk (bellAt store table 9) (Prod.mk none Sock.dunno))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 21).fol) (some (Prod.mk (bellAt store table 21) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 x375) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 6).fol) (some (Prod.mk (bellAt store table 6) (Prod.mk none Sock.dunno))))))))
noncomputable def n55 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 6)) n53 n54)
noncomputable def x376 : Noun := link_no_info% C (C (A 6) (C (C (A 5) (C (C (A 1) (A 45)) (C (A 0) (A 2)))) (C (C (A 6) (C Pill.nh7093f2757685 (C (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 0) (A 29)) (C (A 0) (A 28)))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 6) (C Pill.nhaa2ff2169650 (C (C (A 6) (C Pill.nh7093f2757685 (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))))
noncomputable def x377 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 7561588)) (C (A 0) (A 62)))) (C (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 0) (A 12)) (C (A 0) (A 13)))) (C (C (A 1) (A 0)) (C (A 8) (C Pill.nh02e6fbd432d2 (C (A 6) (C (C (A 6) (C Pill.nh122435cb7aae (C (C (A 1) (A 0)) (C (A 6) x376)))) Pill.nh51932a1a8aec)))))))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) (C (A 6) x144))
noncomputable def x378 : Noun := link_no_info% C (C (A 1) (A 0)) (C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 116)) (C (A 8) (C (C (A 9) (C (A 10711) (C (A 0) (A 127)))) Pill.nh10f6cbb48ef9)))) (C (C (A 8) (C (C (C (A 1) (A 0)) (C (A 8) (C (C (A 9) (C (A 10710) (C (A 0) (A 127)))) Pill.nha16abb88f5dd))) (C (A 6) x377))) (C (A 1) (A 0)))))) (C (A 0) (A 1)))
noncomputable def n59 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.ca.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 24931) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 1)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ca.all.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7105633) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 120) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 18).fol) (some (Prod.mk (bellAt store table 18) (Prod.mk none Sock.dunno))))))
noncomputable def n60 : Nomm := (Nomm.n6 (Nomm.n3 (Nomm.n0 2)) (Nomm.n6 (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 4)) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 8)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n6 (Nomm.n3 (Nomm.n0 9)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n3 (Nomm.n0 4)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0)))) (Nomm.n6 (Nomm.n3 (Nomm.n0 5)) (Nomm.n3 (Nomm.n0 10)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))
noncomputable def n61 : Nomm := (Nomm.cons (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 4)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n0 4) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 131071) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.cat.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7627107) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 3))) (Nomm.cons (Nomm.n0 24) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 32767) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 20) (C (A 0) (A 7)))) Pill.nh1503a2a4fdb1))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1953457011) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 25717))) (Nomm.n0 25)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 22).fol) (some (Prod.mk (bellAt store table 22) (Prod.mk none Sock.dunno))))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 23).fol) (some (Prod.mk (bellAt store table 23) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1))
noncomputable def n62 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 65535) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) x378)) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 7561588))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 116)) (C (A 8) (C (C (A 9) (C (A 10711) (C (A 0) (A 127)))) Pill.nh10f6cbb48ef9)))) (C (C (A 8) (C (C (C (A 1) (A 0)) (C (A 8) (C (C (A 9) (C (A 10710) (C (A 0) (A 127)))) Pill.nha16abb88f5dd))) (C (A 6) x377))) (C (A 1) (A 0)))))) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 6) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 11).fol) (some (Prod.mk (bellAt store table 11) (Prod.mk none Sock.dunno))))))
noncomputable def n63 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n0 16382) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 3))) (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 10238) (C (A 0) (A 131071)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 158) (C (A 0) (A 131071)))) (C (A 9) (C (A 2) x342))))))) (C (A 0) (A 2))))))))) (Nomm.n0 1)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 13).fol) (some (Prod.mk (bellAt store table 13) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 62) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n0 6))))
noncomputable def n64 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 511) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.ca.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 24931) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 1)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ca.all.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7105633) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 2036) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 18).fol) (some (Prod.mk (bellAt store table 18) (Prod.mk none Sock.dunno))))))
noncomputable def n65 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 1013)) (Nomm.n3 (Nomm.n0 2026)) (Nomm.n1 (A 1))) (Nomm.cons (Nomm.n1 (A 1)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 1) (A 0)) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (A 0))))))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C Pill.nh2ccd3337bdf2 (C (C (A 0) (A 55)) (C (A 7) (C (C (A 10) (C (C (A 26) (C (A 7) (C (C (C (A 0) (A 26)) (C (A 0) (A 63))) (C (A 8) (C (C (A 1) x357) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))) (C (A 0) (A 1)))) (C (A 6) x361))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n0 6) (Nomm.n1 (A 0)))) (Nomm.cons (Nomm.n0 1018) (Nomm.cons (Nomm.n0 30) (Nomm.n0 125)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 3).fol) (some (Prod.mk (bellAt store table 3) (Prod.mk none Sock.dunno))))))) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n0 16382) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 3))) (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 10238) (C (A 0) (A 131071)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 158) (C (A 0) (A 131071)))) x343))))) (C (A 0) (A 2))))))))) (Nomm.n0 1)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 13).fol) (some (Prod.mk (bellAt store table 13) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 62) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n0 6)))))
noncomputable def n66 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n0 16382) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 3))) (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n1 (C (A 1) (A 2361588330930965348048782497112422))) (Nomm.n0 1)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 13).fol) (some (Prod.mk (bellAt store table 13) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 62) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n0 6))))
noncomputable def n67 : Nomm := (Nomm.n6 n64 n65 n66)
noncomputable def n68 : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 2097151) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.gth.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6845543) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 6) (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 1)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 24).fol) (some (Prod.mk (bellAt store table 24) (Prod.mk none Sock.dunno)))))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 3)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 2097151) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.cap.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7364963) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 6) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 25).fol) (some (Prod.mk (bellAt store table 25) (Prod.mk none Sock.dunno))))))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))
noncomputable def n69 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 1023) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.so.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28531) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1) (A 0)) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.so.pull.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1819047280) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 2042) (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 2)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 26).fol) (some (Prod.mk (bellAt store table 26) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n70 : Nomm := (Nomm.n6 (Nomm.n3 (Nomm.n0 2)) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 2047) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.ca.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 24931) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 1)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ca.all.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7105633) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 12) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 18).fol) (some (Prod.mk (bellAt store table 18) (Prod.mk none Sock.dunno)))))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))
noncomputable def n71 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 2047) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.so.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28531) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1) (A 0)) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.so.pull.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1819047280) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 4090) (Nomm.n0 14)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 26).fol) (some (Prod.mk (bellAt store table 26) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n72 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 2042) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.has.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7561576) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 13) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 12).fol) (some (Prod.mk (bellAt store table 12) (Prod.mk none Sock.dunno))))))
noncomputable def n73 : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 4095) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.ca.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 24931) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 1)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ca.all.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7105633) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 12) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 18).fol) (some (Prod.mk (bellAt store table 18) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ju.battery) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 2042) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ju.get.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 13) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 9).fol) (some (Prod.mk (bellAt store table 9) (Prod.mk none Sock.dunno)))))) (Nomm.n1 (A 0)))
noncomputable def n74 : Nomm := (Nomm.n6 n72 n73 (Nomm.n1 (A 0)))
noncomputable def n75 : Nomm := (Nomm.n7 (Nomm.n0 3) n74)
noncomputable def n76 : Nomm := (Nomm.n10 6 n75 (Nomm.n0 2))
noncomputable def n77 : Nomm := (Nomm.n7 n76 (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n0 6) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.uni.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6909557) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))
noncomputable def n78 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) n77)
noncomputable def n79 : Nomm := (Nomm.cons n78 (Nomm.n0 1))
noncomputable def n80 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 4095) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.so.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28531) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1) (A 0)) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.so.pull.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1819047280) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 6) (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 2)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 26).fol) (some (Prod.mk (bellAt store table 26) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n81 : Nomm := (Nomm.n6 (Nomm.n3 (Nomm.n0 2)) (Nomm.n6 (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 8191) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.ca.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 24931) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 1)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ca.all.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7105633) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 12) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 18).fol) (some (Prod.mk (bellAt store table 18) (Prod.mk none Sock.dunno)))))) (Nomm.n6 (Nomm.n3 (Nomm.n0 5)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 8388607) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ju.battery) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 16366) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ju.get.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 13) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 9).fol) (some (Prod.mk (bellAt store table 9) (Prod.mk none Sock.dunno)))))) (Nomm.n1 (A 0))) (Nomm.n1 (A 0)))
noncomputable def n82 : Nomm := (Nomm.n7 n80 n81)
noncomputable def n83 : Nomm := (Nomm.n7 (Nomm.n0 3) n82)
noncomputable def n84 : Nomm := (Nomm.n10 6 n83 (Nomm.n0 2))
noncomputable def n85 : Nomm := (Nomm.n7 n84 (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 10).fol) (some (Prod.mk (bellAt store table 10) (Prod.mk none Sock.dunno)))))
noncomputable def n86 : Nomm := (Nomm.n7 n79 n85)
noncomputable def n87 : Nomm := (Nomm.n7 (Nomm.n0 3) n86)
noncomputable def n88 : Nomm := (Nomm.n10 6 n87 (Nomm.n0 2))
noncomputable def n89 : Nomm := (Nomm.n7 n88 (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 21).fol) (some (Prod.mk (bellAt store table 21) (Prod.mk none Sock.dunno)))))
noncomputable def n90 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) n89)
noncomputable def n91 : Nomm := (Nomm.cons n90 (Nomm.n0 1))
noncomputable def n92 : Nomm := (Nomm.n7 n91 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) Pill.nh6b58c50802ab))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 7).fol) (some (Prod.mk (bellAt store table 7) (Prod.mk none Sock.dunno)))))))
noncomputable def n93 : Nomm := (Nomm.n6 (Nomm.n3 (Nomm.n0 2)) n92 (Nomm.n0 0))
noncomputable def n94 : Nomm := (Nomm.n7 n71 n93)
noncomputable def n95 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n0 65534) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 3))) (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 10238) (C (A 0) (A 524287)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 158) (C (A 0) (A 524287)))) (C (A 9) (C (A 2) x347))))))) (C (A 0) (A 2))))))))) (Nomm.n0 1)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 13).fol) (some (Prod.mk (bellAt store table 13) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 254) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n0 6))))
noncomputable def n96 : Nomm := (Nomm.n6 (Nomm.n3 (Nomm.n0 5)) n94 n95)
noncomputable def n97 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n0 65534) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 3))) (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 10238) (C (A 0) (A 524287)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 158) (C (A 0) (A 524287)))) x348))))) (C (A 0) (A 2))))))))) (Nomm.n0 1)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 13).fol) (some (Prod.mk (bellAt store table 13) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 254) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n0 6))))
noncomputable def n98 : Nomm := (Nomm.n6 n70 n96 n97)
noncomputable def n99 : Nomm := (Nomm.n7 n69 n98)
noncomputable def n100 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n0 32766) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 3))) (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 10238) (C (A 0) (A 262143)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 158) (C (A 0) (A 262143)))) (C (A 9) (C (A 2) x349))))))) (C (A 0) (A 2))))))))) (Nomm.n0 1)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 13).fol) (some (Prod.mk (bellAt store table 13) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 126) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n0 6))))
noncomputable def n101 : Nomm := (Nomm.n6 n68 n99 n100)
noncomputable def n102 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 11) (Nomm.n0 1)) n101)
noncomputable def n103 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 5)) n67 n102)
noncomputable def n104 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 2)) n63 n103)
noncomputable def n105 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 12)))) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 13)))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) x369))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 58) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 5).fol) (some (Prod.mk (bellAt store table 5) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) n104)
noncomputable def n106 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n0 8190) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 3))) (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 10238) (C (A 0) (A 65535)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 158) (C (A 0) (A 65535)))) (C (A 9) x350)))))) (C (A 0) (A 2))))))))) (Nomm.n0 1)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 13).fol) (some (Prod.mk (bellAt store table 13) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 30) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n0 6))))
noncomputable def n107 : Nomm := (Nomm.n6 n62 n105 n106)
noncomputable def n108 : Nomm := (Nomm.n7 n61 n107)
noncomputable def n109 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n0 4094) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 3))) (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n1 (C (A 1) (A 8038385192429932307775313109350))) (Nomm.n0 1)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 13).fol) (some (Prod.mk (bellAt store table 13) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n0 6))))
noncomputable def n110 : Nomm := (Nomm.n6 n60 n108 n109)
noncomputable def n111 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 57) (Nomm.n0 1)) n110)
noncomputable def n112 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n0 2046) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 3))) (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n1 (C (A 1) (A 2057826609262359119460491196588390))) (Nomm.n0 1)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 13).fol) (some (Prod.mk (bellAt store table 13) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 6) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n0 6))))
noncomputable def n113 : Nomm := (Nomm.n6 n59 n111 n112)
noncomputable def n114 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1684631414)) (Nomm.n0 28)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1684631414)) (Nomm.n0 58)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))) (Nomm.n0 2) n113)
noncomputable def n115 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 511) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 1) (A 1)) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.cut.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7632227) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 3))) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n0 12) (Nomm.n1 (A 1)))) (Nomm.n0 62))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 29).fol) (some (Prod.mk (bellAt store table 29) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n116 : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 2047) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.gte.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6648935) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 6) (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 97)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 30).fol) (some (Prod.mk (bellAt store table 30) (Prod.mk none Sock.dunno)))))) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 2047) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.lte.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6648940) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 6) (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 122)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 31).fol) (some (Prod.mk (bellAt store table 31) (Prod.mk none Sock.dunno)))))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))
noncomputable def n117 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 2047) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.gte.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6648935) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 6) (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 48)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 30).fol) (some (Prod.mk (bellAt store table 30) (Prod.mk none Sock.dunno)))))) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 2047) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.lte.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6648940) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 6) (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 57)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 31).fol) (some (Prod.mk (bellAt store table 31) (Prod.mk none Sock.dunno)))))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 28)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))
noncomputable def n118 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 45)) (Nomm.n0 2)) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 28)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n0 29) (Nomm.n0 28)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 0)) n117)
noncomputable def n119 : Nomm := (Nomm.n6 n116 (Nomm.n1 (A 0)) n118)
noncomputable def n120 : Nomm := (Nomm.n6 n119 (Nomm.n6 (Nomm.n7 (Nomm.n10 12 (Nomm.n4 (Nomm.n0 28)) (Nomm.n0 3)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 14).fol) (some (Prod.mk (bellAt store table 14) (Prod.mk none Sock.dunno))))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))
noncomputable def n121 : Nomm := (Nomm.n7 n115 n120)

attribute [link_gen] n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14 n15 n16 n21 n22 n23 n24 n25
attribute [link_gen] n26 n27 n28 n35 n36 n37 n40 n41 n42 n43 n44 n45 n46 n53 n54 n55 n59 n60 n61 n62
attribute [link_gen] n63 n64 n65 n66 n67 n68 n69 n70 n71 n72 n73 n74 n75 n76 n77 n78 n79 n80 n81 n82
attribute [link_gen] n83 n84 n85 n86 n87 n88 n89 n90 n91 n92 n93 n94 n95 n96 n97 n98 n99 n100 n101 n102
attribute [link_gen] n103 n104 n105 n106 n107 n108 n109 n110 n111 n112 n113 n114 n115 n116 n117 n118 n119 n120 n121

/-- The row of `s8/index-arms/$/^0/$`. -/
noncomputable abbrev «s8/index-arms/$/^0/$».row : Row := row0

theorem «s8/index-arms/$/^0/$».row_at : table.get 0 = some «s8/index-arms/$/^0/$».row := by kernel_rfl

/-- The nomm of `s8/index-arms/$/^0/$`, as the dump has it. -/
noncomputable def «s8/index-arms/$/^0/$».nomm : Nomm := (Nomm.n7 (Nomm.n10 59 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 65535) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ju.battery) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 123) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ju.put.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 60) (Nomm.n0 122)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 15).fol) (some (Prod.mk (bellAt store table 15) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 28)) (Nomm.n3 (Nomm.n0 56)) (Nomm.n1 (A 1))) (Nomm.n7 (Nomm.n10 59 (Nomm.n7 (Nomm.n10 28 (Nomm.n0 56) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.n6 (Nomm.n3 (Nomm.n0 57)) (Nomm.n7 (Nomm.n10 28 (Nomm.n0 57) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno))))) (Nomm.n0 59))) (Nomm.n0 59)))

theorem «s8/index-arms/$/^0/$».nomm_eq : nommOf store table «s8/index-arms/$/^0/$».row.c = «s8/index-arms/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s8/index-arms/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/index-arms/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/index-arms/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s8/index-arms/$/^0/$».row.f) = nommG lib gul t x «s8/index-arms/$/^0/$».nomm :=
  «s8/index-arms/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/index-arms/$/^0/$».row_at row0_checked gul t hx

/-- the formula of row 0: s8/index-arms/$/^0/$ -/
noncomputable def formula0 : Noun := (C (A 7) x356)

@[link_gen] theorem bell0_formula : (bellAt store table 0).fol = formula0 := by kernel_rfl

/-- the formula of row 15: None -/
noncomputable def formula15 : Noun := Pill.ju.put.battery

@[link_gen] theorem bell15_formula : (bellAt store table 15).fol = formula15 := by kernel_rfl

/-- The row of `s8/index-arms/$`. -/
noncomputable abbrev «s8/index-arms/$».row : Row := row1

theorem «s8/index-arms/$».row_at : table.get 1 = some «s8/index-arms/$».row := by kernel_rfl

/-- The nomm of `s8/index-arms/$`, as the dump has it. -/
noncomputable def «s8/index-arms/$».nomm : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 32767) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ju.battery) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 59) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ju.has.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 28) (Nomm.n0 58)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 16).fol) (some (Prod.mk (bellAt store table 16) (Prod.mk none Sock.dunno)))))) (Nomm.n0 27) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 7) x356)) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno)))))))

theorem «s8/index-arms/$».nomm_eq : nommOf store table «s8/index-arms/$».row.c = «s8/index-arms/$».nomm := by kernel_rfl

/-- **The first fact of `s8/index-arms/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/index-arms/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/index-arms/$».row.k x) :
    minkR lib gul t x (store.env «s8/index-arms/$».row.f) = nommG lib gul t x «s8/index-arms/$».nomm :=
  «s8/index-arms/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/index-arms/$».row_at row1_checked gul t hx

/-- the formula of row 1: s8/index-arms/$ -/
noncomputable def formula1 : Noun := (C (A 6) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 760) (C (A 0) (A 32767)))) (C (A 9) (C (A 47) (C (A 10) (C (C (A 6) (C (A 0) (A 59))) (C (A 0) (A 2)))))))) Pill.comp.h45709c436243)) (C (C (A 0) (A 27)) (C (A 8) (C (C (A 1) (C (A 7) x356)) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))

@[link_gen] theorem bell1_formula : (bellAt store table 1).fol = formula1 := by kernel_rfl

/-- the formula of row 16: None -/
noncomputable def formula16 : Noun := Pill.ju.has.battery

@[link_gen] theorem bell16_formula : (bellAt store table 16).fol = formula16 := by kernel_rfl

/-- The row of `s8/register-template/$/^0/$`. -/
noncomputable abbrev «s8/register-template/$/^0/$».row : Row := row2

theorem «s8/register-template/$/^0/$».row_at : table.get 2 = some «s8/register-template/$/^0/$».row := by kernel_rfl

/-- The nomm of `s8/register-template/$/^0/$`, as the dump has it. -/
noncomputable def «s8/register-template/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 12)) (Nomm.n1 (C (A 1) (A 0))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 12)) (Nomm.n0 6) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (C (A 8) (C Pill.nh1039f6d1c8a4 (C (A 8) (C Pill.nh1a5d1190efef Pill.nh76b6e7d47bfe))))) (some (Prod.mk (bellAt store table 17) (Prod.mk (some (A 0)) Sock.dunno))))))

theorem «s8/register-template/$/^0/$».nomm_eq : nommOf store table «s8/register-template/$/^0/$».row.c = «s8/register-template/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s8/register-template/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/register-template/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/register-template/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s8/register-template/$/^0/$».row.f) = nommG lib gul t x «s8/register-template/$/^0/$».nomm :=
  «s8/register-template/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/register-template/$/^0/$».row_at row2_checked gul t hx

/-- the formula of row 2: s8/register-template/$/^0/$ -/
noncomputable def formula2 : Noun := x357

@[link_gen] theorem bell2_formula : (bellAt store table 2).fol = formula2 := by kernel_rfl

/-- the formula of row 17: None -/
noncomputable def formula17 : Noun := (C (A 8) (C Pill.nh1039f6d1c8a4 (C (A 8) (C Pill.nh1a5d1190efef Pill.nh76b6e7d47bfe))))

@[link_gen] theorem bell17_formula : (bellAt store table 17).fol = formula17 := by kernel_rfl

/-- The row of `s8/register-template/$`. -/
noncomputable abbrev «s8/register-template/$».row : Row := row3

theorem «s8/register-template/$».row_at : table.get 3 = some «s8/register-template/$».row := by kernel_rfl

/-- The nomm of `s8/register-template/$`, as the dump has it. -/
noncomputable def «s8/register-template/$».nomm : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 26)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n0 55) n16)

theorem «s8/register-template/$».nomm_eq : nommOf store table «s8/register-template/$».row.c = «s8/register-template/$».nomm := by kernel_rfl

/-- **The first fact of `s8/register-template/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/register-template/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/register-template/$».row.k x) :
    minkR lib gul t x (store.env «s8/register-template/$».row.f) = nommG lib gul t x «s8/register-template/$».nomm :=
  «s8/register-template/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/register-template/$».row_at row3_checked gul t hx

/-- the formula of row 3: s8/register-template/$ -/
noncomputable def formula3 : Noun := (C (A 6) (C Pill.nh2ccd3337bdf2 (C (C (A 0) (A 55)) (C (A 7) (C (C (A 10) (C (C (A 26) (C (A 7) (C (C (C (A 0) (A 26)) (C (A 0) (A 63))) (C (A 8) (C (C (A 1) x357) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))) (C (A 0) (A 1)))) (C (A 6) x361))))))

@[link_gen] theorem bell3_formula : (bellAt store table 3).fol = formula3 := by kernel_rfl

/-- the formula of row 18: s10/ca/all/$ -/
noncomputable def formula18 : Noun := Pill.ca.all.battery

@[link_gen] theorem bell18_formula : (bellAt store table 18).fol = formula18 := by kernel_rfl

/-- The row of `s8/safe/$`. -/
noncomputable abbrev «s8/safe/$».row : Row := row4

theorem «s8/safe/$».row_at : table.get 4 = some «s8/safe/$».row := by kernel_rfl

/-- The nomm of `s8/safe/$`, as the dump has it. -/
noncomputable def «s8/safe/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) n28)

theorem «s8/safe/$».nomm_eq : nommOf store table «s8/safe/$».row.c = «s8/safe/$».nomm := by kernel_rfl

/-- **The first fact of `s8/safe/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/safe/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/safe/$».row.k x) :
    minkR lib gul t x (store.env «s8/safe/$».row.f) = nommG lib gul t x «s8/safe/$».nomm :=
  «s8/safe/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/safe/$».row_at row4_checked gul t hx

/-- the formula of row 4: s8/safe/$ -/
noncomputable def formula4 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C Pill.nh4c108981eb0c (C (C (A 8) x362) (C (A 6) (C Pill.nh81492a56dd8f (C (C (C (A 1) (A 0)) (C (C (A 0) (A 6)) (C (A 0) (A 13)))) (C (A 6) (C Pill.nhbc2ad4403feb (C (C (A 6) x364) (C (A 6) (C Pill.nhabad6a5aac69 x367)))))))))))))

@[link_gen] theorem bell4_formula : (bellAt store table 4).fol = formula4 := by kernel_rfl

/-- The row of `s8/fast-parent/$`. -/
noncomputable abbrev «s8/fast-parent/$».row : Row := row5

theorem «s8/fast-parent/$».row_at : table.get 5 = some «s8/fast-parent/$».row := by kernel_rfl

/-- The nomm of `s8/fast-parent/$`, as the dump has it. -/
noncomputable def «s8/fast-parent/$».nomm : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 12)) (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 13)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (C (A 0) (A 0))) n37)

theorem «s8/fast-parent/$».nomm_eq : nommOf store table «s8/fast-parent/$».row.c = «s8/fast-parent/$».nomm := by kernel_rfl

/-- **The first fact of `s8/fast-parent/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/fast-parent/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/fast-parent/$».row.k x) :
    minkR lib gul t x (store.env «s8/fast-parent/$».row.f) = nommG lib gul t x «s8/fast-parent/$».nomm :=
  «s8/fast-parent/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/fast-parent/$».row_at row5_checked gul t hx

/-- the formula of row 5: s8/fast-parent/$ -/
noncomputable def formula5 : Noun := (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 12)))) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 13)))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) x369))

@[link_gen] theorem bell5_formula : (bellAt store table 5).fol = formula5 := by kernel_rfl

/-- The row of `s8/register-fast/$/^9/$/^1/$`. -/
noncomputable abbrev «s8/register-fast/$/^9/$/^1/$».row : Row := row6

theorem «s8/register-fast/$/^9/$/^1/$».row_at : table.get 6 = some «s8/register-fast/$/^9/$/^1/$».row := by kernel_rfl

/-- The nomm of `s8/register-fast/$/^9/$/^1/$`, as the dump has it. -/
noncomputable def «s8/register-fast/$/^9/$/^1/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) n46)

theorem «s8/register-fast/$/^9/$/^1/$».nomm_eq : nommOf store table «s8/register-fast/$/^9/$/^1/$».row.c = «s8/register-fast/$/^9/$/^1/$».nomm := by kernel_rfl

/-- **The first fact of `s8/register-fast/$/^9/$/^1/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/register-fast/$/^9/$/^1/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/register-fast/$/^9/$/^1/$».row.k x) :
    minkR lib gul t x (store.env «s8/register-fast/$/^9/$/^1/$».row.f) = nommG lib gul t x «s8/register-fast/$/^9/$/^1/$».nomm :=
  «s8/register-fast/$/^9/$/^1/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/register-fast/$/^9/$/^1/$».row_at row6_checked gul t hx

/-- the formula of row 6: s8/register-fast/$/^9/$/^1/$ -/
noncomputable def formula6 : Noun := x375

@[link_gen] theorem bell6_formula : (bellAt store table 6).fol = formula6 := by kernel_rfl

/-- the formula of row 7: s8/register-fast/$/^9/$ -/
noncomputable def formula7 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) Pill.nh6b58c50802ab))))

@[link_gen] theorem bell7_formula : (bellAt store table 7).fol = formula7 := by kernel_rfl

/-- the formula of row 13: None -/
noncomputable def formula13 : Noun := (C (A 9) (C (A 97710) (C (A 0) (A 255))))

@[link_gen] theorem bell13_formula : (bellAt store table 13).fol = formula13 := by kernel_rfl

/-- the formula of row 19: s10/so/fits/$ -/
noncomputable def formula19 : Noun := Pill.so.fits.battery

@[link_gen] theorem bell19_formula : (bellAt store table 19).fol = formula19 := by kernel_rfl

/-- the formula of row 20: s10/so/darn/$ -/
noncomputable def formula20 : Noun := Pill.so.darn.battery

@[link_gen] theorem bell20_formula : (bellAt store table 20).fol = formula20 := by kernel_rfl

/-- The row of `s8/register-fast/$/^9/$`. -/
noncomputable abbrev «s8/register-fast/$/^9/$».row : Row := row7

theorem «s8/register-fast/$/^9/$».row_at : table.get 7 = some «s8/register-fast/$/^9/$».row := by kernel_rfl

/-- The nomm of `s8/register-fast/$/^9/$`, as the dump has it. -/
noncomputable def «s8/register-fast/$/^9/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) n55)

theorem «s8/register-fast/$/^9/$».nomm_eq : nommOf store table «s8/register-fast/$/^9/$».row.c = «s8/register-fast/$/^9/$».nomm := by kernel_rfl

/-- **The first fact of `s8/register-fast/$/^9/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/register-fast/$/^9/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/register-fast/$/^9/$».row.k x) :
    minkR lib gul t x (store.env «s8/register-fast/$/^9/$».row.f) = nommG lib gul t x «s8/register-fast/$/^9/$».nomm :=
  «s8/register-fast/$/^9/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/register-fast/$/^9/$».row_at row7_checked gul t hx

/-- the formula of row 9: None -/
noncomputable def formula9 : Noun := Pill.ju.get.battery

@[link_gen] theorem bell9_formula : (bellAt store table 9).fol = formula9 := by kernel_rfl

/-- the formula of row 21: s15/by/tap -/
noncomputable def formula21 : Noun := Pill.by.tap.arm

@[link_gen] theorem bell21_formula : (bellAt store table 21).fol = formula21 := by kernel_rfl

/-- The row of `s8/register-fast/$`. -/
noncomputable abbrev «s8/register-fast/$».row : Row := row8

theorem «s8/register-fast/$».row_at : table.get 8 = some «s8/register-fast/$».row := by kernel_rfl

/-- The nomm of `s8/register-fast/$`, as the dump has it. -/
noncomputable def «s8/register-fast/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.cons (Nomm.n1 (A 1)) (Nomm.n0 27)) (Nomm.n0 1)) n114)

theorem «s8/register-fast/$».nomm_eq : nommOf store table «s8/register-fast/$».row.c = «s8/register-fast/$».nomm := by kernel_rfl

/-- **The first fact of `s8/register-fast/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/register-fast/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/register-fast/$».row.k x) :
    minkR lib gul t x (store.env «s8/register-fast/$».row.f) = nommG lib gul t x «s8/register-fast/$».nomm :=
  «s8/register-fast/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/register-fast/$».row_at row8_checked gul t hx

/-- the formula of row 8: s8/register-fast/$ -/
noncomputable def formula8 : Noun := Pill.register_fast.battery

@[link_gen] theorem bell8_formula : (bellAt store table 8).fol = formula8 := by kernel_rfl

/-- the formula of row 10: None -/
noncomputable def formula10 : Noun := Pill.in.uni.battery

@[link_gen] theorem bell10_formula : (bellAt store table 10).fol = formula10 := by kernel_rfl

/-- the formula of row 11: None -/
noncomputable def formula11 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 116)) (C (A 8) (C (C (A 9) (C (A 10711) (C (A 0) (A 127)))) Pill.nh10f6cbb48ef9)))) (C (C (A 8) (C (C (C (A 1) (A 0)) (C (A 8) (C (C (A 9) (C (A 10710) (C (A 0) (A 127)))) Pill.nha16abb88f5dd))) (C (A 6) x377))) (C (A 1) (A 0)))))

@[link_gen] theorem bell11_formula : (bellAt store table 11).fol = formula11 := by kernel_rfl

/-- the formula of row 12: None -/
noncomputable def formula12 : Noun := Pill.by.has.battery

@[link_gen] theorem bell12_formula : (bellAt store table 12).fol = formula12 := by kernel_rfl

/-- the formula of row 22: s13/scot/$ -/
noncomputable def formula22 : Noun := (C (A 8) (C (C (A 9) (C (A 20) (C (A 0) (A 7)))) Pill.nh1503a2a4fdb1))

@[link_gen] theorem bell22_formula : (bellAt store table 22).fol = formula22 := by kernel_rfl

/-- the formula of row 23: s15/cat/$ -/
noncomputable def formula23 : Noun := Pill.cat.battery

@[link_gen] theorem bell23_formula : (bellAt store table 23).fol = formula23 := by kernel_rfl

/-- the formula of row 24: s16/gth/$ -/
noncomputable def formula24 : Noun := Pill.gth.battery

@[link_gen] theorem bell24_formula : (bellAt store table 24).fol = formula24 := by kernel_rfl

/-- the formula of row 25: s16/cap/$ -/
noncomputable def formula25 : Noun := Pill.cap.battery

@[link_gen] theorem bell25_formula : (bellAt store table 25).fol = formula25 := by kernel_rfl

/-- the formula of row 26: s10/so/pull/$ -/
noncomputable def formula26 : Noun := Pill.so.pull.battery

@[link_gen] theorem bell26_formula : (bellAt store table 26).fol = formula26 := by kernel_rfl

/-- The row of `row11/`. -/
noncomputable abbrev «row11/».row : Row := row11

theorem «row11/».row_at : table.get 11 = some «row11/».row := by kernel_rfl

/-- The nomm of `row11/`, as the dump has it. -/
noncomputable def «row11/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 116)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.end.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6581861) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 3))) (Nomm.n1 (A 7561588))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 27).fol) (some (Prod.mk (bellAt store table 27) (Prod.mk none Sock.dunno))))))) (Nomm.n7 (Nomm.cons (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.met.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7628141) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 3))) (Nomm.n0 14)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 28).fol) (some (Prod.mk (bellAt store table 28) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 0) (A 12)) (C (A 0) (A 13)))) (C (C (A 1) (A 0)) (C (A 8) (C Pill.nh02e6fbd432d2 (C (A 6) (C (C (A 6) (C Pill.nh122435cb7aae (C (C (A 1) (A 0)) (C (A 6) x376)))) Pill.nh51932a1a8aec)))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 14).fol) (some (Prod.mk (bellAt store table 14) (Prod.mk none Sock.dunno))))))) (Nomm.n1 (A 0)))

theorem «row11/».nomm_eq : nommOf store table «row11/».row.c = «row11/».nomm := by kernel_rfl

/-- **The first fact of `row11/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row11/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row11/».row.k x) :
    minkR lib gul t x (store.env «row11/».row.f) = nommG lib gul t x «row11/».nomm :=
  «row11/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row11/».row_at row11_checked gul t hx

/-- the formula of row 14: None -/
noncomputable def formula14 : Noun := (C (A 6) (C (C (A 5) (C (C (A 0) (A 12)) (C (A 0) (A 13)))) (C (C (A 1) (A 0)) (C (A 8) (C Pill.nh02e6fbd432d2 (C (A 6) (C (C (A 6) (C Pill.nh122435cb7aae (C (C (A 1) (A 0)) (C (A 6) x376)))) Pill.nh51932a1a8aec)))))))

@[link_gen] theorem bell14_formula : (bellAt store table 14).fol = formula14 := by kernel_rfl

/-- the formula of row 27: s15/end/$ -/
noncomputable def formula27 : Noun := Pill.end.battery

@[link_gen] theorem bell27_formula : (bellAt store table 27).fol = formula27 := by kernel_rfl

/-- the formula of row 28: s15/met/$ -/
noncomputable def formula28 : Noun := Pill.met.battery

@[link_gen] theorem bell28_formula : (bellAt store table 28).fol = formula28 := by kernel_rfl

/-- The row of `row13/`. -/
noncomputable abbrev «row13/».row : Row := row13

theorem «row13/».row_at : table.get 13 = some «row13/».row := by kernel_rfl

/-- The nomm of `row13/`, as the dump has it. -/
noncomputable def «row13/».nomm : Nomm := (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 0) (A 6))) (Nomm.n0 1)))))

theorem «row13/».nomm_eq : nommOf store table «row13/».row.c = «row13/».nomm := by kernel_rfl

/-- **The first fact of `row13/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row13/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row13/».row.k x) :
    minkR lib gul t x (store.env «row13/».row.f) = nommG lib gul t x «row13/».nomm :=
  «row13/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row13/».row_at row13_checked gul t hx

/-- The row of `row14/`. -/
noncomputable abbrev «row14/».row : Row := row14

theorem «row14/».row_at : table.get 14 = some «row14/».row := by kernel_rfl

/-- The nomm of `row14/`, as the dump has it. -/
noncomputable def «row14/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n0 12) (Nomm.n0 13)) (Nomm.n1 (A 0)) n121)

theorem «row14/».nomm_eq : nommOf store table «row14/».row.c = «row14/».nomm := by kernel_rfl

/-- **The first fact of `row14/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row14/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row14/».row.k x) :
    minkR lib gul t x (store.env «row14/».row.f) = nommG lib gul t x «row14/».nomm :=
  «row14/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row14/».row_at row14_checked gul t hx

/-- the formula of row 29: s15/cut/$ -/
noncomputable def formula29 : Noun := Pill.cut.battery

@[link_gen] theorem bell29_formula : (bellAt store table 29).fol = formula29 := by kernel_rfl

/-- the formula of row 30: s16/gte/$ -/
noncomputable def formula30 : Noun := Pill.gte.battery

@[link_gen] theorem bell30_formula : (bellAt store table 30).fol = formula30 := by kernel_rfl

/-- the formula of row 31: s16/lte/$ -/
noncomputable def formula31 : Noun := Pill.lte.battery

@[link_gen] theorem bell31_formula : (bellAt store table 31).fol = formula31 := by kernel_rfl

/-- The row of `row17/`. -/
noncomputable abbrev «row17/».row : Row := row17

theorem «row17/».row_at : table.get 17 = some «row17/».row := by kernel_rfl

/-- The nomm of `row17/`, as the dump has it. -/
noncomputable def «row17/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 24) (Nomm.n0 26)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 57) (Nomm.n0 59)) (Nomm.n0 3)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 12)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 4)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (C (A 1) (A 0))) (Nomm.cons (Nomm.n6 (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n6 (Nomm.n5 (Nomm.n0 12) (Nomm.n0 4)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n0 12) (Nomm.cons (Nomm.n0 12) (Nomm.n0 4))) (Nomm.cons (Nomm.n0 13) (Nomm.n0 5))))))

theorem «row17/».nomm_eq : nommOf store table «row17/».row.c = «row17/».nomm := by kernel_rfl

/-- **The first fact of `row17/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row17/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row17/».row.k x) :
    minkR lib gul t x (store.env «row17/».row.f) = nommG lib gul t x «row17/».nomm :=
  «row17/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row17/».row_at row17_checked gul t hx

end Gen.RegisterFast
end Link
end Formalization
