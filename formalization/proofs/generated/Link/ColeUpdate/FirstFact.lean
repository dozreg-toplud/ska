import proofs.generated.Link.ColeUpdate.Checked
import proofs.Link.Checker.Attr

/-
The first fact of each arm of this table (`ARM.runs_nomm`): `+mink` on the arm's formula in the pill returns what the
Lean evaluator of nomm returns on the arm's nomm.  It follows from the row's check by the theorem of the checker.
Arms: s8/cole-match/$/^0/$/^0/$/^0/$ s8/cole-match/$/^0/$/^0/$ s8/cole-match/$/^0/$ s8/cole-match/$+ s8/cole-put/$ s8/ska-cole-update/$/^0/$ s8/ska-cole-update/$+ s8/ska-cole-restore/$ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.ColeUpdate

open Nock

open SkaModel

noncomputable def n0 : Nomm := (Nomm.n6 (Nomm.n3 (Nomm.n0 14)) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 16383) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.ca.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 24931) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 1)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ca.all.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7105633) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 60) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 12).fol) (some (Prod.mk (bellAt store table 12) (Prod.mk none Sock.dunno)))))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))
noncomputable def n1 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 16383) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.so.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28531) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.so.hed.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6579560) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 30) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n0 6) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 12)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 13)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))) (Nomm.n1 (C (A 1) (A 0))) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 26)) (Nomm.cons (Nomm.n0 24) (Nomm.n0 26))))))))
noncomputable def n2 : Nomm := (Nomm.n10 6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 33554431) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.peg.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6776176) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 14) (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 2)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 13).fol) (some (Prod.mk (bellAt store table 13) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n3 : Nomm := (Nomm.n10 14 n1 n2)
noncomputable def n4 : Nomm := (Nomm.n7 n3 (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno)))))
noncomputable def n5 : Nomm := (Nomm.cons n4 (Nomm.n0 1))
noncomputable def n6 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 32767) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.so.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28531) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.so.tel.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7103860) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 62) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n0 6) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 12)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 13)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))) (Nomm.n1 (C (A 1) (A 0))) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 27)) (Nomm.cons (Nomm.n0 25) (Nomm.n0 27))))))))
noncomputable def n7 : Nomm := (Nomm.n10 6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 67108863) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.peg.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6776176) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 30) (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 3)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 13).fol) (some (Prod.mk (bellAt store table 13) (Prod.mk none Sock.dunno)))))) (Nomm.n0 3))
noncomputable def n8 : Nomm := (Nomm.n10 14 n6 n7)
noncomputable def n9 : Nomm := (Nomm.n7 n8 (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno)))))
noncomputable def n10 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 2)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) n9 (Nomm.n0 2))
noncomputable def n11 : Nomm := (Nomm.n7 n5 n10)
noncomputable def n12 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 29)) (Nomm.n3 (Nomm.n0 58)) (Nomm.n1 (A 1))) n11 (Nomm.n1 (A 0)))
noncomputable def n13 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n0 29) (Nomm.n0 16377)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 6)) n12)
noncomputable def n14 : Nomm := (Nomm.n6 n0 n13 (Nomm.n1 (A 0)))
noncomputable def x385 : Noun := link_no_info% C (C (A 9) (C (A 2) (C (A 10) (C (C (A 14) (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 11) (C (A 0) (A 16383)))) (C (A 9) (C (A 686) (C (A 0) (A 1)))))) Pill.comp.h8db95583458a))) (C (A 10) (C (C (A 6) (C (A 8) (C (C (A 9) (C (A 46) (C (A 0) (A 33554431)))) Pill.comp.hc3d61a35fe6a))) (C (A 0) (A 1)))))))) (C (A 6) (C Pill.comp.hea6e60cb1a1d (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 14) (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 11) (C (A 0) (A 32767)))) (C (A 9) (C (A 94) (C (A 0) (A 1)))))) Pill.comp.hde8f0ee2c325))) Pill.comp.h45abc66e8760)))) (C (A 0) (A 2)))))
noncomputable def x386 : Noun := link_no_info% C (C (A 6) (C (C (A 3) (C (A 0) (A 14))) (C (C (A 6) (C (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 42) (C (A 0) (A 16383)))) (C (A 9) (C (A 22) (C (A 0) (A 1)))))) Pill.comp.hfbe169f1d98a)) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 6) (C (C (A 5) (C (C (A 0) (A 29)) (C (A 0) (A 16377)))) (C (C (C (A 1) (A 0)) (C (A 0) (A 6))) (C (A 6) (C Pill.nhc1fa321c151d (C (C (A 8) x385) (C (A 1) (A 0)))))))) (C (A 1) (A 0)))
noncomputable def n17 : Nomm := (Nomm.n6 (Nomm.n3 (Nomm.n0 2)) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 1023) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.ca.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 24931) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 1)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ca.yea.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6382969) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 1023) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.ca.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 24931) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (A 1))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ca.int.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7630441) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 2042) (Nomm.n0 12)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 14).fol) (some (Prod.mk (bellAt store table 14) (Prod.mk none Sock.dunno))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 15).fol) (some (Prod.mk (bellAt store table 15) (Prod.mk none Sock.dunno))))))) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))
noncomputable def n18 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 1023) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.so.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28531) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1) (A 0)) (C (A 1) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.so.huge.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1701279080) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 2040) (Nomm.n0 6)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 16).fol) (some (Prod.mk (bellAt store table 16) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n19 : Nomm := (Nomm.n6 (Nomm.n0 2) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 2047) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.so.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28531) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1) (A 0)) (C (A 1) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.so.jibe.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 4088) (Nomm.n0 14)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 17).fol) (some (Prod.mk (bellAt store table 17) (Prod.mk none Sock.dunno)))))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))))
noncomputable def n20 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 2047) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.so.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28531) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.so.hed.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6579560) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n0 6) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 12)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 13)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))) (Nomm.n1 (C (A 1) (A 0))) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 26)) (Nomm.cons (Nomm.n0 24) (Nomm.n0 26)))))))) (Nomm.n0 1))
noncomputable def n21 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 2)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 7) (C (C (A 0) (A 1)) (C (A 6) x386)))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n6 (Nomm.n6 (Nomm.n0 30) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))) (Nomm.n0 2) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 16777215) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 131055) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.has.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7561576) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n0 131032) (Nomm.n0 5))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 18).fol) (some (Prod.mk (bellAt store table 18) (Prod.mk none Sock.dunno)))))) (Nomm.n0 2) (Nomm.n1 (A 0))))))
noncomputable def n22 : Nomm := (Nomm.n7 n20 n21)
noncomputable def n23 : Nomm := (Nomm.n6 n19 n22 (Nomm.n1 (A 0)))
noncomputable def n24 : Nomm := (Nomm.n7 n18 n23)
noncomputable def n25 : Nomm := (Nomm.n6 n17 (Nomm.n1 (A 0)) n24)
noncomputable def n26 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 12) (Nomm.n0 1)) n25)
noncomputable def n27 : Nomm := (Nomm.cons n26 (Nomm.n0 1))
noncomputable def n28 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 2)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n10 6 (Nomm.n0 58) (Nomm.n0 3)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 1).fol) (some (Prod.mk (bellAt store table 1) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 2)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 123) (Nomm.n0 7)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 1).fol) (some (Prod.mk (bellAt store table 1) (Prod.mk none Sock.dunno))))) (Nomm.n0 2))) (Nomm.n0 2))
noncomputable def n29 : Nomm := (Nomm.n7 n27 n28)
noncomputable def n30 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 6)) (Nomm.n1 (A 0)) n29)
noncomputable def x387 : Noun := link_no_info% C (C (A 7) (C (C (A 9) (C (A 42) (C (A 0) (A 1023)))) (C (A 9) (C (A 86) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 42) (C (A 0) (A 1023)))) (C (A 9) (C (A 340) (C (A 0) (A 1)))))) Pill.nh1ae371116c28))))) (C (A 0) (A 2))))))
noncomputable def x388 : Noun := link_no_info% C (A 6) (C (C (A 0) (A 2)) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 11) (C (A 0) (A 2047)))) (C (A 9) (C (A 4) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 4088)) (C (A 0) (A 14)))) (C (A 0) (A 2)))))))) (C (C (A 1) (A 0)) (C (A 1) (A 1)))))))
noncomputable def x389 : Noun := link_no_info% C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 16777215)))) (C (A 9) (C (A 381) (C (A 10) (C (C (A 6) (C (A 0) (A 131055))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (C (A 0) (A 131032)) (C (A 0) (A 5)))))) (C (A 0) (A 2)))))))) (C (C (A 0) (A 2)) (C (A 1) (A 0)))
noncomputable def x390 : Noun := link_no_info% C (C (A 8) (C (C (A 1) (C (A 7) (C (C (A 0) (A 1)) (C (A 6) x386)))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) (C (A 6) (C (C (A 6) (C (C (A 0) (A 30)) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 1) (A 1)))))))) (C (C (A 0) (A 2)) (C (A 6) x389))))
noncomputable def x391 : Noun := link_no_info% C (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 11) (C (A 0) (A 1023)))) (C (A 9) (C (A 84) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 2040)) (C (A 0) (A 6)))) (C (A 0) (A 2)))))))) (C (A 6) (C x388 (C (C (A 8) (C Pill.nhc61f8b2a2860 (C (A 8) (C (C (A 1) (A 2)) (C (A 8) x390))))) (C (A 1) (A 0)))))
noncomputable def x392 : Noun := link_no_info% C (C (A 8) (C (C (A 0) (A 12)) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 2))) (C (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 8) x387))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 1) (A 0)) (C (A 8) x391)))))) (C (A 6) (C Pill.comp.hea6e60cb1a1d (C (C (A 8) (C Pill.nhc5c259fae36d (C (A 6) (C Pill.comp.hea6e60cb1a1d (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 123))) (C (A 0) (A 7)))))) (C (A 0) (A 2))))))) (C (A 0) (A 2)))))
noncomputable def n37 : Nomm := (Nomm.cons (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 131071) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.has.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7561576) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 2008) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 18).fol) (some (Prod.mk (bellAt store table 18) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.cons (Nomm.n0 985) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 1) (A 0)) (C (A 8) x392))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 1).fol) (some (Prod.mk (bellAt store table 1) (Prod.mk none Sock.dunno))))))) (Nomm.n1 (A 0))) (Nomm.n0 1))
noncomputable def n38 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 2)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n10 246 (Nomm.n0 2010) (Nomm.n0 3)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 2)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n7 (Nomm.n10 246 (Nomm.n0 4059) (Nomm.n0 7)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno))))) (Nomm.n0 2))) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n0 2008) (Nomm.n0 5))))
noncomputable def n39 : Nomm := (Nomm.n7 n37 n38)
noncomputable def n40 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 246)) (Nomm.n1 (A 0)) n39)
noncomputable def x393 : Noun := link_no_info% C Pill.comp.hea6e60cb1a1d (C (C (A 8) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 246) (C (A 0) (A 2010))) (C (A 0) (A 3)))))) (C (A 6) (C Pill.comp.hea6e60cb1a1d (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 246) (C (A 0) (A 4059))) (C (A 0) (A 7)))))) (C (A 0) (A 2))))))) (C (C (A 1) (A 0)) (C (C (A 0) (A 2008)) (C (A 0) (A 5)))))
noncomputable def x394 : Noun := link_no_info% C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 246)))) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 6) Pill.nhbb97952808a1) (C (A 6) x393))))))))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))
noncomputable def x395 : Noun := link_no_info% C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 32767)))) (C (A 9) (C (A 340) (C (A 10) (C (C (A 6) (C (A 0) (A 118))) (C (A 0) (A 2)))))))) Pill.comp.h45709c436243)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 760) (C (A 0) (A 32767)))) (C (A 9) (C (A 4) (C (A 10) (C (C (A 6) (C (A 0) (A 119))) (C (A 0) (A 2)))))))) Pill.nhfa3695d3bc7e))
noncomputable def n44 : Nomm := (Nomm.cons (Nomm.n11d 1851876717 (Nomm.n1 (A 7738703080063069043)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 131071) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 7999) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.got.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 28) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 21).fol) (some (Prod.mk (bellAt store table 21) (Prod.mk none Sock.dunno)))))) (store.env 774)) (Nomm.n0 1))
noncomputable def n45 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (C (A 1) (A 0)) (C (A 0) (A 0))) (C (A 1) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 760) (C (A 0) (A 32767)))) (C (A 9) (C (A 46) (C (A 10) (C (C (A 6) (C (A 0) (A 238))) (C (A 0) (A 2)))))))) Pill.comp.h0a2180086881)) x394))))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 492960727985763230969699) (C (C (A 0) (A 4095)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 60) (Nomm.cons (Nomm.n0 6) (Nomm.cons (Nomm.n0 2018) (Nomm.cons (Nomm.n0 8078) (Nomm.n0 507))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 3).fol) (some (Prod.mk (bellAt store table 3) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 2)) (Nomm.n0 61) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (C (A 1) (A 0)) (C (A 0) (A 0))) (C (C (A 0) (A 0)) (C (A 0) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 x395) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 124) (Nomm.cons (Nomm.n0 13) (Nomm.n0 125))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 4).fol) (some (Prod.mk (bellAt store table 4) (Prod.mk none Sock.dunno))))))))
noncomputable def x396 : Noun := link_no_info% C (C (A 8) (C (C (A 9) (C (A 179924) (C (A 0) (A 63)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 60)) (C (C (A 0) (A 6)) (C (C (A 0) (A 2018)) (C (C (A 0) (A 8078)) (C (A 0) (A 507))))))) (C (A 0) (A 2)))))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C (C (A 0) (A 61)) (C (A 8) (C (C (A 9) (C (A 5629) (C (A 0) (A 127)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 124)) (C (C (A 0) (A 13)) (C (A 0) (A 125))))) (C (A 0) (A 2)))))))))))
noncomputable def x397 : Noun := link_no_info% C (C (A 1) (C (A 8) (C (C (A 11) (C (C (A 1851876717) (C (A 1) (A 7738703080063069043))) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 131071)))) (C (A 9) (C (A 701) (C (A 10) (C (C (A 6) (C (A 0) (A 7999))) (C (A 0) (A 2)))))))) Pill.comp.h9ec1dc9ce37c)))) (C (A 8) x396)))) (C (A 0) (A 1))
noncomputable def x398 : Noun := link_no_info% C (C (A 10) (C (C (A 799) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 32767)))) Pill.nh293ffe95addb)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C Pill.nhdd155bceb29f (C (A 0) (A 799))) x397))))) (C (A 0) (A 2))))))))) (C (A 0) (A 1)))) (C (A 0) (A 12))

attribute [link_gen] n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14 n17 n18 n19 n20 n21
attribute [link_gen] n22 n23 n24 n25 n26 n27 n28 n29 n30 n37 n38 n39 n40 n44 n45

/-- The row of `s8/cole-match/$/^0/$/^0/$/^0/$`. -/
noncomputable abbrev «s8/cole-match/$/^0/$/^0/$/^0/$».row : Row := row0

theorem «s8/cole-match/$/^0/$/^0/$/^0/$».row_at : table.get 0 = some «s8/cole-match/$/^0/$/^0/$/^0/$».row := by kernel_rfl

/-- The nomm of `s8/cole-match/$/^0/$/^0/$/^0/$`, as the dump has it. -/
noncomputable def «s8/cole-match/$/^0/$/^0/$/^0/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) n14)

theorem «s8/cole-match/$/^0/$/^0/$/^0/$».nomm_eq : nommOf store table «s8/cole-match/$/^0/$/^0/$/^0/$».row.c = «s8/cole-match/$/^0/$/^0/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s8/cole-match/$/^0/$/^0/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/cole-match/$/^0/$/^0/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/cole-match/$/^0/$/^0/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s8/cole-match/$/^0/$/^0/$/^0/$».row.f) = nommG lib gul t x «s8/cole-match/$/^0/$/^0/$/^0/$».nomm :=
  «s8/cole-match/$/^0/$/^0/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/cole-match/$/^0/$/^0/$/^0/$».row_at row0_checked gul t hx

/-- the formula of row 0: s8/cole-match/$/^0/$/^0/$/^0/$ -/
noncomputable def formula0 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 6) x386)))

@[link_gen] theorem bell0_formula : (bellAt store table 0).fol = formula0 := by kernel_rfl

/-- the formula of row 12: s10/ca/all/$ -/
noncomputable def formula12 : Noun := Pill.ca.all.battery

@[link_gen] theorem bell12_formula : (bellAt store table 12).fol = formula12 := by kernel_rfl

/-- the formula of row 13: s16/peg/$ -/
noncomputable def formula13 : Noun := Pill.peg.battery

@[link_gen] theorem bell13_formula : (bellAt store table 13).fol = formula13 := by kernel_rfl

/-- The row of `s8/cole-match/$/^0/$/^0/$`. -/
noncomputable abbrev «s8/cole-match/$/^0/$/^0/$».row : Row := row1

theorem «s8/cole-match/$/^0/$/^0/$».row_at : table.get 1 = some «s8/cole-match/$/^0/$/^0/$».row := by kernel_rfl

/-- The nomm of `s8/cole-match/$/^0/$/^0/$`, as the dump has it. -/
noncomputable def «s8/cole-match/$/^0/$/^0/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) n30)

theorem «s8/cole-match/$/^0/$/^0/$».nomm_eq : nommOf store table «s8/cole-match/$/^0/$/^0/$».row.c = «s8/cole-match/$/^0/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s8/cole-match/$/^0/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/cole-match/$/^0/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/cole-match/$/^0/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s8/cole-match/$/^0/$/^0/$».row.f) = nommG lib gul t x «s8/cole-match/$/^0/$/^0/$».nomm :=
  «s8/cole-match/$/^0/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/cole-match/$/^0/$/^0/$».row_at row1_checked gul t hx

/-- the formula of row 1: s8/cole-match/$/^0/$/^0/$ -/
noncomputable def formula1 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 1) (A 0)) (C (A 8) x392))))))

@[link_gen] theorem bell1_formula : (bellAt store table 1).fol = formula1 := by kernel_rfl

/-- the formula of row 14: s10/ca/int/$ -/
noncomputable def formula14 : Noun := Pill.ca.int.battery

@[link_gen] theorem bell14_formula : (bellAt store table 14).fol = formula14 := by kernel_rfl

/-- the formula of row 15: s10/ca/yea/$ -/
noncomputable def formula15 : Noun := Pill.ca.yea.battery

@[link_gen] theorem bell15_formula : (bellAt store table 15).fol = formula15 := by kernel_rfl

/-- the formula of row 16: s10/so/huge/$ -/
noncomputable def formula16 : Noun := Pill.so.huge.battery

@[link_gen] theorem bell16_formula : (bellAt store table 16).fol = formula16 := by kernel_rfl

/-- the formula of row 17: s10/so/jibe/$ -/
noncomputable def formula17 : Noun := Pill.so.jibe.battery

@[link_gen] theorem bell17_formula : (bellAt store table 17).fol = formula17 := by kernel_rfl

/-- the formula of row 18: None -/
noncomputable def formula18 : Noun := Pill.in.has.battery

@[link_gen] theorem bell18_formula : (bellAt store table 18).fol = formula18 := by kernel_rfl

/-- The row of `s8/cole-match/$/^0/$`. -/
noncomputable abbrev «s8/cole-match/$/^0/$».row : Row := row2

theorem «s8/cole-match/$/^0/$».row_at : table.get 2 = some «s8/cole-match/$/^0/$».row := by kernel_rfl

/-- The nomm of `s8/cole-match/$/^0/$`, as the dump has it. -/
noncomputable def «s8/cole-match/$/^0/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) n40)

theorem «s8/cole-match/$/^0/$».nomm_eq : nommOf store table «s8/cole-match/$/^0/$».row.c = «s8/cole-match/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s8/cole-match/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/cole-match/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/cole-match/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s8/cole-match/$/^0/$».row.f) = nommG lib gul t x «s8/cole-match/$/^0/$».nomm :=
  «s8/cole-match/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/cole-match/$/^0/$».row_at row2_checked gul t hx

/-- the formula of row 2: s8/cole-match/$/^0/$ -/
noncomputable def formula2 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 246)))) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 6) Pill.nhbb97952808a1) (C (A 6) x393))))))))

@[link_gen] theorem bell2_formula : (bellAt store table 2).fol = formula2 := by kernel_rfl

/-- The row of `s8/cole-match/$`. -/
noncomputable abbrev «s8/cole-match/$».row : Row := row3

theorem «s8/cole-match/$».row_at : table.get 3 = some «s8/cole-match/$».row := by kernel_rfl

/-- The nomm of `s8/cole-match/$`, as the dump has it. -/
noncomputable def «s8/cole-match/$».nomm : Nomm := (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 760) (C (A 0) (A 32767)))) (C (A 9) (C (A 46) (C (A 10) (C (C (A 6) (C (A 0) (A 238))) (C (A 0) (A 2)))))))) Pill.comp.h0a2180086881)) x394))) (some (Prod.mk (bellAt store table 9) (Prod.mk (some (A 0)) Sock.dunno))))

theorem «s8/cole-match/$».nomm_eq : nommOf store table «s8/cole-match/$».row.c = «s8/cole-match/$».nomm := by kernel_rfl

/-- **The first fact of `s8/cole-match/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/cole-match/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/cole-match/$».row.k x) :
    minkR lib gul t x (store.env «s8/cole-match/$».row.f) = nommG lib gul t x «s8/cole-match/$».nomm :=
  «s8/cole-match/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/cole-match/$».row_at row3_checked gul t hx

/-- the formula of row 3: s8/cole-match/$ -/
noncomputable def formula3 : Noun := (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 760) (C (A 0) (A 32767)))) (C (A 9) (C (A 46) (C (A 10) (C (C (A 6) (C (A 0) (A 238))) (C (A 0) (A 2)))))))) Pill.comp.h0a2180086881)) x394))))

@[link_gen] theorem bell3_formula : (bellAt store table 3).fol = formula3 := by kernel_rfl

/-- the formula of row 9: None -/
noncomputable def formula9 : Noun := (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 760) (C (A 0) (A 32767)))) (C (A 9) (C (A 46) (C (A 10) (C (C (A 6) (C (A 0) (A 238))) (C (A 0) (A 2)))))))) Pill.comp.h0a2180086881)) x394))

@[link_gen] theorem bell9_formula : (bellAt store table 9).fol = formula9 := by kernel_rfl

/-- The row of `s8/cole-put/$`. -/
noncomputable abbrev «s8/cole-put/$».row : Row := row4

theorem «s8/cole-put/$».row_at : table.get 4 = some «s8/cole-put/$».row := by kernel_rfl

/-- The nomm of `s8/cole-put/$`, as the dump has it. -/
noncomputable def «s8/cole-put/$».nomm : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 32767) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 118) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.put.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7632240) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 28) (Nomm.n0 58)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 19).fol) (some (Prod.mk (bellAt store table 19) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 32767) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ju.battery) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 119) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ju.put.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 58) (Nomm.n0 28)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 20).fol) (some (Prod.mk (bellAt store table 20) (Prod.mk none Sock.dunno)))))))

theorem «s8/cole-put/$».nomm_eq : nommOf store table «s8/cole-put/$».row.c = «s8/cole-put/$».nomm := by kernel_rfl

/-- **The first fact of `s8/cole-put/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/cole-put/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/cole-put/$».row.k x) :
    minkR lib gul t x (store.env «s8/cole-put/$».row.f) = nommG lib gul t x «s8/cole-put/$».nomm :=
  «s8/cole-put/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/cole-put/$».row_at row4_checked gul t hx

/-- the formula of row 4: s8/cole-put/$ -/
noncomputable def formula4 : Noun := x395

@[link_gen] theorem bell4_formula : (bellAt store table 4).fol = formula4 := by kernel_rfl

/-- the formula of row 19: None -/
noncomputable def formula19 : Noun := Pill.by.put.battery

@[link_gen] theorem bell19_formula : (bellAt store table 19).fol = formula19 := by kernel_rfl

/-- the formula of row 20: None -/
noncomputable def formula20 : Noun := Pill.ju.put.battery

@[link_gen] theorem bell20_formula : (bellAt store table 20).fol = formula20 := by kernel_rfl

/-- The row of `s8/ska-cole-update/$/^0/$`. -/
noncomputable abbrev «s8/ska-cole-update/$/^0/$».row : Row := row5

theorem «s8/ska-cole-update/$/^0/$».row_at : table.get 5 = some «s8/ska-cole-update/$/^0/$».row := by kernel_rfl

/-- The nomm of `s8/ska-cole-update/$/^0/$`, as the dump has it. -/
noncomputable def «s8/ska-cole-update/$/^0/$».nomm : Nomm := (Nomm.n7 n44 n45)

theorem «s8/ska-cole-update/$/^0/$».nomm_eq : nommOf store table «s8/ska-cole-update/$/^0/$».row.c = «s8/ska-cole-update/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s8/ska-cole-update/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/ska-cole-update/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/ska-cole-update/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s8/ska-cole-update/$/^0/$».row.f) = nommG lib gul t x «s8/ska-cole-update/$/^0/$».nomm :=
  «s8/ska-cole-update/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/ska-cole-update/$/^0/$».row_at row5_checked gul t hx

/-- the formula of row 5: s8/ska-cole-update/$/^0/$ -/
noncomputable def formula5 : Noun := (C (A 8) (C (C (A 11) (C (C (A 1851876717) (C (A 1) (A 7738703080063069043))) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 131071)))) (C (A 9) (C (A 701) (C (A 10) (C (C (A 6) (C (A 0) (A 7999))) (C (A 0) (A 2)))))))) Pill.comp.h9ec1dc9ce37c)))) (C (A 8) x396)))

@[link_gen] theorem bell5_formula : (bellAt store table 5).fol = formula5 := by kernel_rfl

/-- the formula of row 21: None -/
noncomputable def formula21 : Noun := Pill.by.got.battery

@[link_gen] theorem bell21_formula : (bellAt store table 21).fol = formula21 := by kernel_rfl

/-- The row of `s8/ska-cole-update/$`. -/
noncomputable abbrev «s8/ska-cole-update/$».row : Row := row6

theorem «s8/ska-cole-update/$».row_at : table.get 6 = some «s8/ska-cole-update/$».row := by kernel_rfl

/-- The nomm of `s8/ska-cole-update/$`, as the dump has it. -/
noncomputable def «s8/ska-cole-update/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 799 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 32767) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 58) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 13)) (C (C (A 0) (A 0)) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.rep.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7366002) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1) (A 0)) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ident_mold.battery) (Nomm.n0 1))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 11).fol) (some (Prod.mk (bellAt store table 11) (Prod.mk none Sock.dunno)))))) (Nomm.n0 799)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 11) (C (C (A 1851876717) (C (A 1) (A 7738703080063069043))) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 131071)))) (C (A 9) (C (A 701) (C (A 10) (C (C (A 6) (C (A 0) (A 7999))) (C (A 0) (A 2)))))))) Pill.comp.h9ec1dc9ce37c)))) (C (A 8) x396)))) (Nomm.n0 1)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 8).fol) (some (Prod.mk (bellAt store table 8) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n0 12)))

theorem «s8/ska-cole-update/$».nomm_eq : nommOf store table «s8/ska-cole-update/$».row.c = «s8/ska-cole-update/$».nomm := by kernel_rfl

/-- **The first fact of `s8/ska-cole-update/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/ska-cole-update/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/ska-cole-update/$».row.k x) :
    minkR lib gul t x (store.env «s8/ska-cole-update/$».row.f) = nommG lib gul t x «s8/ska-cole-update/$».nomm :=
  «s8/ska-cole-update/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/ska-cole-update/$».row_at row6_checked gul t hx

/-- the formula of row 6: s8/ska-cole-update/$ -/
noncomputable def formula6 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 7) x398)))

@[link_gen] theorem bell6_formula : (bellAt store table 6).fol = formula6 := by kernel_rfl

/-- the formula of row 8: None -/
noncomputable def formula8 : Noun := Pill.by.rep.battery

@[link_gen] theorem bell8_formula : (bellAt store table 8).fol = formula8 := by kernel_rfl

/-- the formula of row 11: s9/bell/$ -/
noncomputable def formula11 : Noun := Pill.ident_mold.battery

@[link_gen] theorem bell11_formula : (bellAt store table 11).fol = formula11 := by kernel_rfl

/-- The row of `s8/ska-cole-restore/$`. -/
noncomputable abbrev «s8/ska-cole-restore/$».row : Row := row7

theorem «s8/ska-cole-restore/$».row_at : table.get 7 = some «s8/ska-cole-restore/$».row := by kernel_rfl

/-- The nomm of `s8/ska-cole-restore/$`, as the dump has it. -/
noncomputable def «s8/ska-cole-restore/$».nomm : Nomm := (Nomm.n7 (Nomm.n10 799 (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 798 (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C Pill.nh357a86362011 (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 7) (C (C (A 0) (A 1)) (C (A 7) x398)))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 526782458442259096113167756697889651) (C (C (A 0) (A 4095)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 28) (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 32767) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 230) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 22).fol) (some (Prod.mk (bellAt store table 22) (Prod.mk none Sock.dunno))))))) (Nomm.n0 29))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 6).fol) (some (Prod.mk (bellAt store table 6) (Prod.mk none Sock.dunno))))))))

theorem «s8/ska-cole-restore/$».nomm_eq : nommOf store table «s8/ska-cole-restore/$».row.c = «s8/ska-cole-restore/$».nomm := by kernel_rfl

/-- **The first fact of `s8/ska-cole-restore/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/ska-cole-restore/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/ska-cole-restore/$».row.k x) :
    minkR lib gul t x (store.env «s8/ska-cole-restore/$».row.f) = nommG lib gul t x «s8/ska-cole-restore/$».nomm :=
  «s8/ska-cole-restore/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/ska-cole-restore/$».row_at row7_checked gul t hx

/-- the formula of row 7: s8/ska-cole-restore/$ -/
noncomputable def formula7 : Noun := (C (A 7) (C (C (A 10) (C (C (A 799) (C (A 1) (C (A 0) (A 0)))) (C (A 0) (A 1)))) (C (A 7) (C (C (A 10) (C (C (A 798) (C (A 1) (A 0))) (C (A 0) (A 1)))) (C (A 8) x318)))))

@[link_gen] theorem bell7_formula : (bellAt store table 7).fol = formula7 := by kernel_rfl

/-- the formula of row 22: s15/by/key -/
noncomputable def formula22 : Noun := Pill.by.key.arm

@[link_gen] theorem bell22_formula : (bellAt store table 22).fol = formula22 := by kernel_rfl

/-- The row of `row9/`. -/
noncomputable abbrev «row9/».row : Row := row9

theorem «row9/».row_at : table.get 9 = some «row9/».row := by kernel_rfl

/-- The nomm of `row9/`, as the dump has it. -/
noncomputable def «row9/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 32767) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ju.battery) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 238) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ju.get.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 57) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 10).fol) (some (Prod.mk (bellAt store table 10) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 2)) (Nomm.n1 (A 0)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 246)))) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 6) Pill.nhbb97952808a1) (C (A 6) x393))))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno))))))))

theorem «row9/».nomm_eq : nommOf store table «row9/».row.c = «row9/».nomm := by kernel_rfl

/-- **The first fact of `row9/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row9/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row9/».row.k x) :
    minkR lib gul t x (store.env «row9/».row.f) = nommG lib gul t x «row9/».nomm :=
  «row9/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row9/».row_at row9_checked gul t hx

/-- the formula of row 10: None -/
noncomputable def formula10 : Noun := Pill.ju.get.battery

@[link_gen] theorem bell10_formula : (bellAt store table 10).fol = formula10 := by kernel_rfl

end Gen.ColeUpdate
end Link
end Formalization
