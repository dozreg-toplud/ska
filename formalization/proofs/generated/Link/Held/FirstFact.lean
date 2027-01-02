import proofs.generated.Link.Held.Checked
import proofs.Link.Checker.Attr

/-
The first fact of each arm of this table (`ARM.runs_nomm`): `+mink` on the arm's formula in the pill returns what the
Lean evaluator of nomm returns on the arm's nomm.  It follows from the row's check by the theorem of the checker.
Arms: s8/slot-held/$ s8/meet-held/$ s8/cut-held/$/^0/$ s8/cut-held/$ s8/edit-held/$ s8/heft-konst/$/^0/$ s8/heft-konst/$ s8/heft/$+ s8/heft-sites/$/^0/$ s8/heft-sites/$ s8/held-graph/$/^0/$/^0/$ s8/held-graph/$/^0/$ s8/held-graph/$ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.Held

open Nock

open SkaModel

noncomputable def n0 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 65535) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.cap.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7364963) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 29) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 21).fol) (some (Prod.mk (bellAt store table 21) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n1 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 2)) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 24) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 65535) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.mas.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7561581) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 29) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 22).fol) (some (Prod.mk (bellAt store table 22) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno)))))) (Nomm.n11d 1936945012 (Nomm.n5 (Nomm.n1 (A 3)) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 25) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 65535) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.mas.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7561581) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 29) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 22).fol) (some (Prod.mk (bellAt store table 22) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno)))))) (store.env 1431)))
noncomputable def n2 : Nomm := (Nomm.n7 n0 n1)
noncomputable def n3 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n0 12) n2)
noncomputable def x348 : Noun := link_no_info% C (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 24)) Pill.nh455cae61a674)) (C (A 0) (A 1)))))))) (C (A 11) (C (C (A 1936945012) (C (A 5) (C (C (A 1) (A 3)) (C (A 0) (A 2))))) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 25)) Pill.nh455cae61a674)) (C (A 0) (A 1))))))))))
noncomputable def x349 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 13)))) (C (C (A 0) (A 12)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) (C (C (A 8) (C (C (A 0) (A 13)) (C (A 8) (C (C (A 1) (C (A 6) (C Pill.comp.ha5658211f050 (C (C (A 1) (A 1)) Pill.nh5965d0df588d)))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))) Pill.nh6827927682ab))))
noncomputable def n6 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 131071) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.cap.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7364963) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 122) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 21).fol) (some (Prod.mk (bellAt store table 21) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n7 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 2)) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n7 (Nomm.n10 26 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 131071) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.mas.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7561581) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 122) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 22).fol) (some (Prod.mk (bellAt store table 22) (Prod.mk none Sock.dunno)))))) (Nomm.n10 12 (Nomm.n0 4) (Nomm.n0 3))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 4).fol) (some (Prod.mk (bellAt store table 4) (Prod.mk none Sock.dunno))))) (Nomm.n0 5))) (Nomm.n11d 1936945012 (Nomm.n5 (Nomm.n1 (A 3)) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n0 4) (Nomm.n7 (Nomm.n10 26 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 131071) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.mas.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7561581) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 122) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 22).fol) (some (Prod.mk (bellAt store table 22) (Prod.mk none Sock.dunno)))))) (Nomm.n10 12 (Nomm.n0 5) (Nomm.n0 3))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 4).fol) (some (Prod.mk (bellAt store table 4) (Prod.mk none Sock.dunno))))))) (store.env 1394)))
noncomputable def n8 : Nomm := (Nomm.n7 n6 n7)
noncomputable def n9 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.cons (Nomm.n0 12) (Nomm.n0 12)) (Nomm.n0 12)) (Nomm.n0 1)) n8)
noncomputable def x350 : Noun := link_no_info% C (C (A 7) (C (C (A 0) (A 3)) (C (C (A 9) (C (A 2) (C (A 10) (C Pill.nh30f2ec19b8d4 (C (A 10) (C (C (A 12) (C (A 0) (A 4))) (C (A 0) (A 3)))))))) (C (A 0) (A 5))))) (C (A 11) (C (C (A 1936945012) (C (A 5) (C (C (A 1) (A 3)) (C (A 0) (A 2))))) (C (A 7) (C (C (A 0) (A 3)) (C (C (A 0) (A 4)) (C (A 9) (C (A 2) (C (A 10) (C Pill.nh30f2ec19b8d4 (C (A 10) (C (C (A 12) (C (A 0) (A 5))) (C (A 0) (A 3)))))))))))))
noncomputable def x351 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 26)))) (C (C (A 0) (A 27)) (C (A 8) (C (C (A 6) (C Pill.nhc636118663aa (C (C (C (A 0) (A 12)) (C (A 0) (A 12))) (C (A 0) (A 12))))) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 22) (C (A 0) (A 131071)))) Pill.comp.hfb68a35652b8)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 2)) (C (A 0) (A 2)))) x350)))))))
noncomputable def x352 : Noun := link_no_info% C (C (A 6) (C Pill.nh6e35092b047e (C (C (A 1) (A 0)) (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 75) (C (A 0) (A 262143)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 14)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 5)))))) (C (A 0) (A 2)))))))) (C (C (A 1) (A 0)) (C (A 1) (A 1)))))))) (C (C (A 1) (A 1)) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 30) (C (A 0) (A 60))) (C (A 10) (C (C (A 6) (C (A 4) (C (A 0) (A 6)))) (C (A 0) (A 1)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 30) (C (A 0) (A 61))) (C (A 10) (C (C (A 6) (C (A 4) (C (A 0) (A 6)))) (C (A 0) (A 1))))))))))
noncomputable def x353 : Noun := link_no_info% C (C (A 8) (C (C (A 9) (C (A 1524) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C Pill.nhc29cb330849f (C (C (A 0) (A 228)) (C (A 7) (C (C (A 0) (A 3)) Pill.nhbbcbbf7a4727))))) (C (A 0) (A 2)))))))) (C (A 6) (C Pill.nh97a67b029862 (C Pill.comp.hf02468fd1c47 (C (A 6) (C Pill.nh826e445e6ca0 (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 12) (C (A 0) (A 206))) (C (A 0) (A 1)))))) (C (A 11) (C (C (A 1936945012) (C (A 1) (A 0))) (C (A 1) (A 1))))))))))
noncomputable def x354 : Noun := link_no_info% C (C (A 8) (C (C (A 9) (C (A 3066) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) Pill.comp.hf02468fd1c47)) (C (A 7) (C (C (A 0) (A 3)) Pill.nh473bf9995ab5)))) (C (A 0) (A 2)))))))) (C (A 6) (C Pill.nh8cff52c71f44 (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 51)) Pill.nh79d60c1deedd)) (C (A 0) (A 1)))))) (C (A 6) (C Pill.nh51915e62ebd8 x353)))))
noncomputable def x355 : Noun := link_no_info% C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 25)))) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 9) (C (A 3051) (C (A 0) (A 7)))) Pill.comp.h9e698cb7a10b))))) (C (A 6) (C Pill.nhcadcf37a4f6d (C (C (A 8) (C (C (A 9) (C (A 11244) (C (A 0) (A 7)))) Pill.comp.h0a2180086881)) (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) (C (A 6) (C Pill.nhf430edaa3c3b (C (C Pill.nh2473897a4bd6 Pill.nhed2e9afe1c92) (C (A 6) (C Pill.nh9250d6a469a5 x354))))))))))
noncomputable def n16 : Nomm := (Nomm.n7 (Nomm.n10 252 (Nomm.n0 2023) (Nomm.n10 30 (Nomm.n7 (Nomm.n10 252 (Nomm.n0 2022) (Nomm.n10 30 (Nomm.n7 (Nomm.n10 252 (Nomm.n0 1010) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 8).fol) (some (Prod.mk (bellAt store table 8) (Prod.mk none Sock.dunno))))) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 8).fol) (some (Prod.mk (bellAt store table 8) (Prod.mk none Sock.dunno))))) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 8).fol) (some (Prod.mk (bellAt store table 8) (Prod.mk none Sock.dunno)))))
noncomputable def n17 : Nomm := (Nomm.n7 (Nomm.n10 252 (Nomm.n0 1011) (Nomm.n10 30 (Nomm.n7 (Nomm.n10 252 (Nomm.n0 1010) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 8).fol) (some (Prod.mk (bellAt store table 8) (Prod.mk none Sock.dunno))))) (Nomm.n10 14 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 0)) (A 1))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C Pill.nh79b839f36a69 x355))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1952867688) (C (C (A 0) (A 4095)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 2034) (Nomm.n0 30)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 7).fol) (some (Prod.mk (bellAt store table 7) (Prod.mk none Sock.dunno)))))) (Nomm.n10 6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 0)) (A 1))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C Pill.nh79b839f36a69 x355))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1952867688) (C (C (A 0) (A 4095)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 2034) (Nomm.n0 14)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 7).fol) (some (Prod.mk (bellAt store table 7) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 8).fol) (some (Prod.mk (bellAt store table 8) (Prod.mk none Sock.dunno)))))
noncomputable def n18 : Nomm := (Nomm.n7 (Nomm.n10 30 (Nomm.n7 (Nomm.n10 252 (Nomm.n0 2022) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 8).fol) (some (Prod.mk (bellAt store table 8) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 2023)) (Nomm.n0 30) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 16190)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 32380)) (Nomm.n3 (Nomm.n0 32381)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.cons (Nomm.cons (Nomm.n0 8094) (Nomm.n1 (C (A 1) (A 1)))) (Nomm.n0 30)) (Nomm.cons (Nomm.cons (Nomm.n0 8094) (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 0)) (A 1))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C Pill.nh79b839f36a69 x355))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1952867688) (C (C (A 0) (A 4095)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 2034) (Nomm.n0 30)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 7).fol) (some (Prod.mk (bellAt store table 7) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 0)) (A 1))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C Pill.nh79b839f36a69 x355))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1952867688) (C (C (A 0) (A 4095)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 2034) (Nomm.n0 14)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 7).fol) (some (Prod.mk (bellAt store table 7) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 30)))))
noncomputable def n19 : Nomm := (Nomm.n7 (Nomm.n10 30 (Nomm.n7 (Nomm.n10 252 (Nomm.n0 1010) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 8).fol) (some (Prod.mk (bellAt store table 8) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) n18)
noncomputable def n20 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 1010)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n7 (Nomm.n10 252 (Nomm.n0 2022) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 8).fol) (some (Prod.mk (bellAt store table 8) (Prod.mk none Sock.dunno))))) (Nomm.n7 (Nomm.n10 252 (Nomm.n0 2022) (Nomm.n10 30 (Nomm.n7 (Nomm.n10 252 (Nomm.n0 2021) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 8).fol) (some (Prod.mk (bellAt store table 8) (Prod.mk none Sock.dunno))))) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 8).fol) (some (Prod.mk (bellAt store table 8) (Prod.mk none Sock.dunno))))))
noncomputable def n21 : Nomm := (Nomm.n11d 1936945012 (Nomm.n6 (Nomm.n3 (Nomm.n0 252)) (Nomm.n5 (Nomm.n1 (A 1851876717)) (Nomm.n0 504)) (Nomm.n1 (A 1))) (Nomm.n7 (Nomm.n10 30 (Nomm.n7 (Nomm.n10 252 (Nomm.n0 1010) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 8).fol) (some (Prod.mk (bellAt store table 8) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 30 (Nomm.cons (Nomm.cons (Nomm.n0 2022) (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 0)) (A 1))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C Pill.nh79b839f36a69 x355))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1952867688) (C (C (A 0) (A 4095)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 2034) (Nomm.n0 30)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 7).fol) (some (Prod.mk (bellAt store table 7) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 0)) (A 1))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C Pill.nh79b839f36a69 x355))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1952867688) (C (C (A 0) (A 4095)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 2034) (Nomm.n0 14)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 7).fol) (some (Prod.mk (bellAt store table 7) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 30)) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 252 (Nomm.n0 4046) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 8).fol) (some (Prod.mk (bellAt store table 8) (Prod.mk none Sock.dunno))))))) (store.env 1266))
noncomputable def n22 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 252)) (Nomm.n5 (Nomm.n1 (A 11)) (Nomm.n0 504)) (Nomm.n1 (A 1))) n20 n21)
noncomputable def n23 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 252)) (Nomm.n5 (Nomm.n1 (A 2)) (Nomm.n0 504)) (Nomm.n1 (A 1))) n19 n22)
noncomputable def n24 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 252)) (Nomm.n5 (Nomm.n1 (A 12)) (Nomm.n0 504)) (Nomm.n1 (A 1))) (Nomm.n7 (Nomm.n10 252 (Nomm.n0 1011) (Nomm.n10 30 (Nomm.n7 (Nomm.n10 252 (Nomm.n0 1010) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 8).fol) (some (Prod.mk (bellAt store table 8) (Prod.mk none Sock.dunno))))) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 8).fol) (some (Prod.mk (bellAt store table 8) (Prod.mk none Sock.dunno))))) n23)
noncomputable def n25 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 252)) (Nomm.n5 (Nomm.n1 (A 10)) (Nomm.n0 504)) (Nomm.n1 (A 1))) (Nomm.n7 (Nomm.n10 252 (Nomm.n0 1011) (Nomm.n10 30 (Nomm.n7 (Nomm.n10 252 (Nomm.n0 2021) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 8).fol) (some (Prod.mk (bellAt store table 8) (Prod.mk none Sock.dunno))))) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 8).fol) (some (Prod.mk (bellAt store table 8) (Prod.mk none Sock.dunno))))) n24)
noncomputable def n26 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 252)) (Nomm.n5 (Nomm.n1 (A 7)) (Nomm.n0 504)) (Nomm.n1 (A 1))) n17 n25)
noncomputable def n27 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 252)) (Nomm.n5 (Nomm.n1 (A 6)) (Nomm.n0 504)) (Nomm.n1 (A 1))) n16 n26)
noncomputable def n28 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 252)) (Nomm.n5 (Nomm.n1 (A 5)) (Nomm.n0 504)) (Nomm.n1 (A 1))) (Nomm.n7 (Nomm.n10 252 (Nomm.n0 1011) (Nomm.n10 30 (Nomm.n7 (Nomm.n10 252 (Nomm.n0 1010) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 8).fol) (some (Prod.mk (bellAt store table 8) (Prod.mk none Sock.dunno))))) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 8).fol) (some (Prod.mk (bellAt store table 8) (Prod.mk none Sock.dunno))))) n27)
noncomputable def n29 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 252)) (Nomm.n5 (Nomm.n1 (A 4)) (Nomm.n0 504)) (Nomm.n1 (A 1))) (Nomm.n7 (Nomm.n10 252 (Nomm.n0 505) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 8).fol) (some (Prod.mk (bellAt store table 8) (Prod.mk none Sock.dunno))))) n28)
noncomputable def n30 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 252)) (Nomm.n5 (Nomm.n1 (A 3)) (Nomm.n0 504)) (Nomm.n1 (A 1))) (Nomm.n7 (Nomm.n10 252 (Nomm.n0 505) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 8).fol) (some (Prod.mk (bellAt store table 8) (Prod.mk none Sock.dunno))))) n29)
noncomputable def n31 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 252)) (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 504)) (Nomm.n1 (A 1))) (Nomm.n0 30) n30)
noncomputable def n32 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 252)) (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 504)) (Nomm.n1 (A 1))) (Nomm.n0 30) n31)
noncomputable def x356 : Noun := link_no_info% C (C (A 6) (C (C (A 3) (C (A 0) (A 16190))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 32380)))) (C (C (A 3) (C (A 0) (A 32381))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (C (C (A 0) (A 8094)) (C (A 1) (C (A 1) (A 1)))) (C (A 0) (A 30))) (C (C (C (A 0) (A 8094)) Pill.nh8b32b1d1304e) (C (A 0) (A 30))))
noncomputable def x357 : Noun := link_no_info% C (C (A 6) (C Pill.nhe77fedcc9e89 (C Pill.nhd477dda2e164 (C (A 9) (C (A 2) (C (A 10) (C (C (A 252) (C (A 0) (A 2022))) Pill.nhe41514862788))))))) (C (A 11) (C Pill.nhb897b7bcdd5d (C (A 7) (C Pill.nhd24183431a34 (C (A 7) (C (C (A 10) (C (C (A 30) (C (C (C (A 0) (A 2022)) Pill.nh8b32b1d1304e) (C (A 0) (A 30)))) (C (A 0) (A 1)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 252) (C (A 0) (A 4046))) (C (A 0) (A 1))))))))))))
noncomputable def x358 : Noun := link_no_info% C Pill.nh53aaa1f101ff (C (A 6) (C Pill.nhe9534bfaccb2 (C (C (A 7) (C Pill.nhd24183431a34 (C (A 7) (C (C (A 10) (C (C (A 30) Pill.nhd477dda2e164) (C (A 0) (A 1)))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2023)))) (C (C (A 0) (A 30)) (C (A 6) x356)))))))) (C (A 6) (C Pill.nh202332bb988d x357)))))
noncomputable def x359 : Noun := link_no_info% C (C (A 9) (C (A 2) (C (A 10) (C (C (A 252) (C (A 0) (A 1011))) (C (A 10) (C Pill.nhceb3a73549aa (C (A 10) (C (C (A 14) Pill.nhcda1cc907462) (C (A 10) (C (C (A 6) Pill.nh98384d6e8df6) (C (A 0) (A 1)))))))))))) (C (A 6) (C Pill.nhba625f6f9996 (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 252) (C (A 0) (A 1011))) Pill.nhe41514862788)))) (C (A 6) (C Pill.nhe1b0e5d0a09a x358)))))
noncomputable def x360 : Noun := link_no_info% C Pill.nhd8cd353197dc (C Pill.nh53aaa1f101ff (C (A 6) (C Pill.nh94f120ca9b51 (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 252) (C (A 0) (A 2023))) (C (A 10) (C (C (A 30) (C (A 9) (C (A 2) (C (A 10) (C (C (A 252) (C (A 0) (A 2022))) Pill.nhd24183431a34))))) (C (A 0) (A 1)))))))) (C (A 6) (C Pill.nh1eb1a4c1dd92 x359))))))
noncomputable def x361 : Noun := link_no_info% C (C (A 9) (C (A 2) (C (A 10) (C (C (A 252) (C (A 0) (A 505))) (C (A 10) (C (C (A 30) Pill.nh0ec79f21e587) (C (A 0) (A 1)))))))) (C (A 6) (C Pill.nh01876c541fe5 (C (C (A 0) (A 30)) (C (A 6) (C Pill.nhd9f0a5afb4f0 (C (C (A 0) (A 30)) (C (A 6) (C Pill.nh4cf01b2ff5b3 (C Pill.nh93a3bc1891a2 (C (A 6) (C Pill.nh7b0b09923c4c (C Pill.nh93a3bc1891a2 (C (A 6) x360)))))))))))))
noncomputable def n39 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 59) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.get.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7628135) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 56) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 18).fol) (some (Prod.mk (bellAt store table 18) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n40 : Nomm := (Nomm.cons (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 2)) (Nomm.cons (Nomm.n0 114) (Nomm.n0 115)) (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 2047) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (A 1))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) x349)) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 26) (Nomm.n0 242)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 3).fol) (some (Prod.mk (bellAt store table 3) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 2047) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (A 1))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) x349)) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 27) (Nomm.n0 243)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 3).fol) (some (Prod.mk (bellAt store table 3) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 1))
noncomputable def n41 : Nomm := (Nomm.cons (Nomm.n0 122) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 16777215) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 251) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.put.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7632240) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 248) (Nomm.n0 6)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 24).fol) (some (Prod.mk (bellAt store table 24) (Prod.mk none Sock.dunno)))))))
noncomputable def n42 : Nomm := (Nomm.cons (Nomm.cons (Nomm.n0 120) (Nomm.n0 122)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 16777215) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 251) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.put.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7632240) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 248) (Nomm.n0 6)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 24).fol) (some (Prod.mk (bellAt store table 24) (Prod.mk none Sock.dunno)))))))
noncomputable def n43 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n6 (Nomm.n5 (Nomm.n0 4) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) n41 n42)
noncomputable def n44 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 2)) (Nomm.n0 6)) (Nomm.cons (Nomm.n0 122) (Nomm.n0 123)) n43)
noncomputable def n45 : Nomm := (Nomm.n7 n40 n44)
noncomputable def n46 : Nomm := (Nomm.n7 n39 n45)
noncomputable def n47 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 262143) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 253) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.get.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7628135) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 28) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 18).fol) (some (Prod.mk (bellAt store table 18) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n48 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 0)) (A 1))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 0) (A 29)) (C (A 8) (C (C (A 1) (A 1)) (C (A 8) (C (C (A 1) (C (A 6) (C Pill.nh7478fc857569 x361))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))))))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 544943655043873882137960) (C (C (A 0) (A 4095)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 26) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 524287) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 62) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.gut.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 60) (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (C (A 1) (A 1))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 19).fol) (some (Prod.mk (bellAt store table 19) (Prod.mk none Sock.dunno)))))) (Nomm.n0 2)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 9).fol) (some (Prod.mk (bellAt store table 9) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n49 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 511) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1) (A 0)) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ident_mold.battery) (Nomm.n0 1))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 17).fol) (some (Prod.mk (bellAt store table 17) (Prod.mk none Sock.dunno)))))) (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 2047) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 1)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nhc6d8fa39cc43 (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 22) (C (A 0) (A 1)))))) Pill.comp.h71fd9e0501bb))) Pill.nh88192b6eceeb))) Pill.comp.hbc3df32630ef))) (Nomm.n0 1))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 14).fol) (some (Prod.mk (bellAt store table 14) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.n7 (Nomm.n0 2047) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 1)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nhc6d8fa39cc43 (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 22) (C (A 0) (A 1)))))) Pill.comp.h71fd9e0501bb))) Pill.nh88192b6eceeb))) Pill.comp.hbc3df32630ef))) (Nomm.n0 1))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 14).fol) (some (Prod.mk (bellAt store table 14) (Prod.mk none Sock.dunno))))))))
noncomputable def n50 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 2097151) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.nh0475cec5e96d) (Nomm.n0 1))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))) (C (A 0) (A 1)))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n0 511) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1) (A 0)) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ident_mold.battery) (Nomm.n0 1)))))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))) (Nomm.n0 1)))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 16).fol) (some (Prod.mk (bellAt store table 16) (Prod.mk none Sock.dunno)))))) (Nomm.n0 62))
noncomputable def n51 : Nomm := (Nomm.cons n49 n50)
noncomputable def n52 : Nomm := (Nomm.cons n51 (Nomm.n0 1))
noncomputable def n53 : Nomm := (Nomm.n7 n52 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 0) (A 24)) (C (A 0) (A 2044)))) (C (C (C (A 0) (A 26)) (C (A 0) (A 27))) (C (A 8) x280))))) (Nomm.n0 1)))
noncomputable def n54 : Nomm := (Nomm.n7 (Nomm.n0 3) n53)
noncomputable def n55 : Nomm := (Nomm.cons (Nomm.n0 6) n54)
noncomputable def n56 : Nomm := (Nomm.n10 6 n55 (Nomm.n0 2))
noncomputable def n57 : Nomm := (Nomm.n7 n56 (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 15).fol) (some (Prod.mk (bellAt store table 15) (Prod.mk none Sock.dunno)))))
noncomputable def n58 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1048575) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 13)) (C (C (A 0) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.roll.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1819045746) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) n57)
noncomputable def n59 : Nomm := (Nomm.n7 (Nomm.n0 1) n58)
noncomputable def n60 : Nomm := (Nomm.cons n59 (Nomm.n0 1))
noncomputable def n61 : Nomm := (Nomm.n7 (Nomm.n10 126 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 2097151) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.weld.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1684825463) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 253) (Nomm.n0 6)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 20).fol) (some (Prod.mk (bellAt store table 20) (Prod.mk none Sock.dunno)))))) (Nomm.n0 15)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 11).fol) (some (Prod.mk (bellAt store table 11) (Prod.mk none Sock.dunno)))))))
noncomputable def n62 : Nomm := (Nomm.n7 n60 n61)
noncomputable def n63 : Nomm := (Nomm.n7 (Nomm.n0 1) n62)
noncomputable def n64 : Nomm := (Nomm.n7 n48 n63)
noncomputable def n65 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 2)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 29) (Nomm.n0 3)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 11).fol) (some (Prod.mk (bellAt store table 11) (Prod.mk none Sock.dunno))))) n64)
noncomputable def n66 : Nomm := (Nomm.n7 n47 n65)
noncomputable def n67 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (A 1))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) (C (C (A 0) (A 13)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 13)))) (C (C (A 0) (A 12)) Pill.nh6827927682ab))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 12 (Nomm.n0 102) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 7).fol) (some (Prod.mk (bellAt store table 7) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 12 (Nomm.n0 103) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 7).fol) (some (Prod.mk (bellAt store table 7) (Prod.mk none Sock.dunno))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 1).fol) (some (Prod.mk (bellAt store table 1) (Prod.mk none Sock.dunno))))))
noncomputable def n68 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n5 (Nomm.n1 (A 10)) (Nomm.n0 24)) (Nomm.n1 (A 1))) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (C (A 0) (A 1)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) x351)) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 12 (Nomm.n0 51) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 7).fol) (some (Prod.mk (bellAt store table 7) (Prod.mk none Sock.dunno)))))) (Nomm.cons (Nomm.n0 228) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 12 (Nomm.n0 101) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 7).fol) (some (Prod.mk (bellAt store table 7) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 4).fol) (some (Prod.mk (bellAt store table 4) (Prod.mk none Sock.dunno)))))) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n5 (Nomm.n1 (A 11)) (Nomm.n0 24)) (Nomm.n1 (A 1))) (Nomm.n7 (Nomm.n10 12 (Nomm.n0 102) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 7).fol) (some (Prod.mk (bellAt store table 7) (Prod.mk none Sock.dunno))))) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n5 (Nomm.n1 (A 1851876717)) (Nomm.n0 24)) (Nomm.n1 (A 1))) (Nomm.n7 (Nomm.n10 12 (Nomm.n0 206) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 7).fol) (some (Prod.mk (bellAt store table 7) (Prod.mk none Sock.dunno))))) (Nomm.n11d 1936945012 (Nomm.n1 (A 0)) (Nomm.n1 (A 1)) (store.env 18)))))
noncomputable def n69 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n5 (Nomm.n1 (A 7)) (Nomm.n0 24)) (Nomm.n1 (A 1))) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 51) (Nomm.n7 (Nomm.n10 12 (Nomm.n0 50) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 7).fol) (some (Prod.mk (bellAt store table 7) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 7).fol) (some (Prod.mk (bellAt store table 7) (Prod.mk none Sock.dunno))))) n68)
noncomputable def n70 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n5 (Nomm.n1 (A 6)) (Nomm.n0 24)) (Nomm.n1 (A 1))) n67 n69)

attribute [link_gen] n0 n1 n2 n3 n6 n7 n8 n9 n16 n17 n18 n19 n20 n21 n22 n23 n24 n25 n26 n27
attribute [link_gen] n28 n29 n30 n31 n32 n39 n40 n41 n42 n43 n44 n45 n46 n47 n48 n49 n50 n51 n52 n53
attribute [link_gen] n54 n55 n56 n57 n58 n59 n60 n61 n62 n63 n64 n65 n66 n67 n68 n69 n70

/-- The row of `s8/slot-held/$`. -/
noncomputable abbrev «s8/slot-held/$».row : Row := row0

theorem «s8/slot-held/$».row_at : table.get 0 = some «s8/slot-held/$».row := by kernel_rfl

/-- The nomm of `s8/slot-held/$`, as the dump has it. -/
noncomputable def «s8/slot-held/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 13)) (Nomm.n0 12) n3)

theorem «s8/slot-held/$».nomm_eq : nommOf store table «s8/slot-held/$».row.c = «s8/slot-held/$».nomm := by kernel_rfl

/-- **The first fact of `s8/slot-held/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/slot-held/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/slot-held/$».row.k x) :
    minkR lib gul t x (store.env «s8/slot-held/$».row.f) = nommG lib gul t x «s8/slot-held/$».nomm :=
  «s8/slot-held/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/slot-held/$».row_at row0_checked gul t hx

/-- the formula of row 0: s8/slot-held/$ -/
noncomputable def formula0 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 13)))) (C (C (A 0) (A 12)) (C (A 6) (C Pill.nhc636118663aa (C (C (A 0) (A 12)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 22) (C (A 0) (A 65535)))) Pill.comp.h71fd9e0501bb)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 2)) (C (A 0) (A 2)))) x348))))))))))

@[link_gen] theorem bell0_formula : (bellAt store table 0).fol = formula0 := by kernel_rfl

/-- the formula of row 21: s16/cap/$ -/
noncomputable def formula21 : Noun := Pill.cap.battery

@[link_gen] theorem bell21_formula : (bellAt store table 21).fol = formula21 := by kernel_rfl

/-- the formula of row 22: s16/mas/$ -/
noncomputable def formula22 : Noun := Pill.mas.battery

@[link_gen] theorem bell22_formula : (bellAt store table 22).fol = formula22 := by kernel_rfl

/-- The row of `s8/meet-held/$`. -/
noncomputable abbrev «s8/meet-held/$».row : Row := row1

theorem «s8/meet-held/$».row_at : table.get 1 = some «s8/meet-held/$».row := by kernel_rfl

/-- The nomm of `s8/meet-held/$`, as the dump has it. -/
noncomputable def «s8/meet-held/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 12)) (Nomm.n0 13) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 13)) (Nomm.n0 12) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 12)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 13)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))) (Nomm.n1 (A 1)) (Nomm.cons (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 24) (Nomm.n0 26)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 1).fol) (some (Prod.mk (bellAt store table 1) (Prod.mk none Sock.dunno))))) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 25) (Nomm.n0 27)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 1).fol) (some (Prod.mk (bellAt store table 1) (Prod.mk none Sock.dunno)))))))))

theorem «s8/meet-held/$».nomm_eq : nommOf store table «s8/meet-held/$».row.c = «s8/meet-held/$».nomm := by kernel_rfl

/-- **The first fact of `s8/meet-held/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/meet-held/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/meet-held/$».row.k x) :
    minkR lib gul t x (store.env «s8/meet-held/$».row.f) = nommG lib gul t x «s8/meet-held/$».nomm :=
  «s8/meet-held/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/meet-held/$».row_at row1_checked gul t hx

/-- the formula of row 1: s8/meet-held/$ -/
noncomputable def formula1 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) (C (C (A 0) (A 13)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 13)))) (C (C (A 0) (A 12)) Pill.nh6827927682ab))))))

@[link_gen] theorem bell1_formula : (bellAt store table 1).fol = formula1 := by kernel_rfl

/-- The row of `s8/cut-held/$/^0/$`. -/
noncomputable abbrev «s8/cut-held/$/^0/$».row : Row := row2

theorem «s8/cut-held/$/^0/$».row_at : table.get 2 = some «s8/cut-held/$/^0/$».row := by kernel_rfl

/-- The nomm of `s8/cut-held/$/^0/$`, as the dump has it. -/
noncomputable def «s8/cut-held/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (A 1)) (Nomm.cons (Nomm.n7 (Nomm.n10 6 (Nomm.n0 12) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno))))) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 13) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno)))))))

theorem «s8/cut-held/$/^0/$».nomm_eq : nommOf store table «s8/cut-held/$/^0/$».row.c = «s8/cut-held/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s8/cut-held/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/cut-held/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/cut-held/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s8/cut-held/$/^0/$».row.f) = nommG lib gul t x «s8/cut-held/$/^0/$».nomm :=
  «s8/cut-held/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/cut-held/$/^0/$».row_at row2_checked gul t hx

/-- the formula of row 2: s8/cut-held/$/^0/$ -/
noncomputable def formula2 : Noun := (C (A 6) (C Pill.comp.ha5658211f050 (C (C (A 1) (A 1)) Pill.nh5965d0df588d)))

@[link_gen] theorem bell2_formula : (bellAt store table 2).fol = formula2 := by kernel_rfl

/-- The row of `s8/cut-held/$`. -/
noncomputable abbrev «s8/cut-held/$».row : Row := row3

theorem «s8/cut-held/$».row_at : table.get 3 = some «s8/cut-held/$».row := by kernel_rfl

/-- The nomm of `s8/cut-held/$`, as the dump has it. -/
noncomputable def «s8/cut-held/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 13)) (Nomm.n0 12) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 12)) (Nomm.n7 (Nomm.cons (Nomm.n0 13) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C Pill.comp.ha5658211f050 (C (C (A 1) (A 1)) Pill.nh5965d0df588d)))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno))))))) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 12)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 13)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))) (Nomm.n1 (A 1)) (Nomm.cons (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 24) (Nomm.n0 26)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 3).fol) (some (Prod.mk (bellAt store table 3) (Prod.mk none Sock.dunno))))) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 25) (Nomm.n0 27)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 3).fol) (some (Prod.mk (bellAt store table 3) (Prod.mk none Sock.dunno)))))))))

theorem «s8/cut-held/$».nomm_eq : nommOf store table «s8/cut-held/$».row.c = «s8/cut-held/$».nomm := by kernel_rfl

/-- **The first fact of `s8/cut-held/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/cut-held/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/cut-held/$».row.k x) :
    minkR lib gul t x (store.env «s8/cut-held/$».row.f) = nommG lib gul t x «s8/cut-held/$».nomm :=
  «s8/cut-held/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/cut-held/$».row_at row3_checked gul t hx

/-- the formula of row 3: s8/cut-held/$ -/
noncomputable def formula3 : Noun := (C (A 6) x349)

@[link_gen] theorem bell3_formula : (bellAt store table 3).fol = formula3 := by kernel_rfl

/-- The row of `s8/edit-held/$`. -/
noncomputable abbrev «s8/edit-held/$».row : Row := row4

theorem «s8/edit-held/$».row_at : table.get 4 = some «s8/edit-held/$».row := by kernel_rfl

/-- The nomm of `s8/edit-held/$`, as the dump has it. -/
noncomputable def «s8/edit-held/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 26)) (Nomm.n0 27) n9)

theorem «s8/edit-held/$».nomm_eq : nommOf store table «s8/edit-held/$».row.c = «s8/edit-held/$».nomm := by kernel_rfl

/-- **The first fact of `s8/edit-held/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/edit-held/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/edit-held/$».row.k x) :
    minkR lib gul t x (store.env «s8/edit-held/$».row.f) = nommG lib gul t x «s8/edit-held/$».nomm :=
  «s8/edit-held/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/edit-held/$».row_at row4_checked gul t hx

/-- the formula of row 4: s8/edit-held/$ -/
noncomputable def formula4 : Noun := (C (A 6) x351)

@[link_gen] theorem bell4_formula : (bellAt store table 4).fol = formula4 := by kernel_rfl

/-- The row of `s8/heft-konst/$/^0/$`. -/
noncomputable abbrev «s8/heft-konst/$/^0/$».row : Row := row5

theorem «s8/heft-konst/$/^0/$».row_at : table.get 5 = some «s8/heft-konst/$/^0/$».row := by kernel_rfl

/-- The nomm of `s8/heft-konst/$/^0/$`, as the dump has it. -/
noncomputable def «s8/heft-konst/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 30)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 262143) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.gth.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6845543) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 14) (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 5)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 23).fol) (some (Prod.mk (bellAt store table 23) (Prod.mk none Sock.dunno)))))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))) (Nomm.n1 (A 1)) (Nomm.cons (Nomm.n7 (Nomm.n10 30 (Nomm.n0 60) (Nomm.n10 6 (Nomm.n4 (Nomm.n0 6)) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 5).fol) (some (Prod.mk (bellAt store table 5) (Prod.mk none Sock.dunno))))) (Nomm.n7 (Nomm.n10 30 (Nomm.n0 61) (Nomm.n10 6 (Nomm.n4 (Nomm.n0 6)) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 5).fol) (some (Prod.mk (bellAt store table 5) (Prod.mk none Sock.dunno)))))))

theorem «s8/heft-konst/$/^0/$».nomm_eq : nommOf store table «s8/heft-konst/$/^0/$».row.c = «s8/heft-konst/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s8/heft-konst/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/heft-konst/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/heft-konst/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s8/heft-konst/$/^0/$».row.f) = nommG lib gul t x «s8/heft-konst/$/^0/$».nomm :=
  «s8/heft-konst/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/heft-konst/$/^0/$».row_at row5_checked gul t hx

/-- the formula of row 5: s8/heft-konst/$/^0/$ -/
noncomputable def formula5 : Noun := (C (A 6) x352)

@[link_gen] theorem bell5_formula : (bellAt store table 5).fol = formula5 := by kernel_rfl

/-- the formula of row 23: s16/gth/$ -/
noncomputable def formula23 : Noun := Pill.gth.battery

@[link_gen] theorem bell23_formula : (bellAt store table 23).fol = formula23 := by kernel_rfl

/-- The row of `s8/heft-konst/$`. -/
noncomputable abbrev «s8/heft-konst/$».row : Row := row6

theorem «s8/heft-konst/$».row_at : table.get 6 = some «s8/heft-konst/$».row := by kernel_rfl

/-- The nomm of `s8/heft-konst/$`, as the dump has it. -/
noncomputable def «s8/heft-konst/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) x352)) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 5).fol) (some (Prod.mk (bellAt store table 5) (Prod.mk none Sock.dunno)))))))

theorem «s8/heft-konst/$».nomm_eq : nommOf store table «s8/heft-konst/$».row.c = «s8/heft-konst/$».nomm := by kernel_rfl

/-- **The first fact of `s8/heft-konst/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/heft-konst/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/heft-konst/$».row.k x) :
    minkR lib gul t x (store.env «s8/heft-konst/$».row.f) = nommG lib gul t x «s8/heft-konst/$».nomm :=
  «s8/heft-konst/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/heft-konst/$».row_at row6_checked gul t hx

/-- the formula of row 6: s8/heft-konst/$ -/
noncomputable def formula6 : Noun := (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (C (A 6) x352)) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))

@[link_gen] theorem bell6_formula : (bellAt store table 6).fol = formula6 := by kernel_rfl

/-- The row of `s8/heft/$`. -/
noncomputable abbrev «s8/heft/$».row : Row := row7

theorem «s8/heft/$».row_at : table.get 7 = some «s8/heft/$».row := by kernel_rfl

/-- The nomm of `s8/heft/$`, as the dump has it. -/
noncomputable def «s8/heft/$».nomm : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 24)) (Nomm.n1 (A 1))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 25)) (Nomm.n1 (A 0)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 13)))) (C (C (A 0) (A 12)) (C (A 6) (C Pill.nhc636118663aa (C (C (A 0) (A 12)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 22) (C (A 0) (A 65535)))) Pill.comp.h71fd9e0501bb)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 2)) (C (A 0) (A 2)))) x348))))))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 29) (Nomm.n0 57)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno))))))) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 24)) (Nomm.n1 (A 1))) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (C (A 6) x352)) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 57) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 6).fol) (some (Prod.mk (bellAt store table 6) (Prod.mk none Sock.dunno)))))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (C (A 6) (C Pill.nhf430edaa3c3b (C (C Pill.nh2473897a4bd6 Pill.nhed2e9afe1c92) (C (A 6) (C Pill.nh9250d6a469a5 x354)))))) (some (Prod.mk (bellAt store table 13) (Prod.mk (some (A 0)) Sock.dunno))))))

theorem «s8/heft/$».nomm_eq : nommOf store table «s8/heft/$».row.c = «s8/heft/$».nomm := by kernel_rfl

/-- **The first fact of `s8/heft/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/heft/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/heft/$».row.k x) :
    minkR lib gul t x (store.env «s8/heft/$».row.f) = nommG lib gul t x «s8/heft/$».nomm :=
  «s8/heft/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/heft/$».row_at row7_checked gul t hx

/-- the formula of row 7: s8/heft/$ -/
noncomputable def formula7 : Noun := (C (A 6) (C Pill.nh79b839f36a69 x355))

@[link_gen] theorem bell7_formula : (bellAt store table 7).fol = formula7 := by kernel_rfl

/-- the formula of row 13: None -/
noncomputable def formula13 : Noun := (C (A 6) (C Pill.nhf430edaa3c3b (C (C Pill.nh2473897a4bd6 Pill.nhed2e9afe1c92) (C (A 6) (C Pill.nh9250d6a469a5 x354)))))

@[link_gen] theorem bell13_formula : (bellAt store table 13).fol = formula13 := by kernel_rfl

/-- The row of `s8/heft-sites/$/^0/$`. -/
noncomputable abbrev «s8/heft-sites/$/^0/$».row : Row := row8

theorem «s8/heft-sites/$/^0/$».row_at : table.get 8 = some «s8/heft-sites/$/^0/$».row := by kernel_rfl

/-- The nomm of `s8/heft-sites/$/^0/$`, as the dump has it. -/
noncomputable def «s8/heft-sites/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 252)) (Nomm.n3 (Nomm.n0 504)) (Nomm.n1 (A 1))) (Nomm.n7 (Nomm.n10 252 (Nomm.n0 505) (Nomm.n10 30 (Nomm.n7 (Nomm.n10 252 (Nomm.n0 504) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 8).fol) (some (Prod.mk (bellAt store table 8) (Prod.mk none Sock.dunno))))) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 8).fol) (some (Prod.mk (bellAt store table 8) (Prod.mk none Sock.dunno))))) n32)

theorem «s8/heft-sites/$/^0/$».nomm_eq : nommOf store table «s8/heft-sites/$/^0/$».row.c = «s8/heft-sites/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s8/heft-sites/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/heft-sites/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/heft-sites/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s8/heft-sites/$/^0/$».row.f) = nommG lib gul t x «s8/heft-sites/$/^0/$».nomm :=
  «s8/heft-sites/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/heft-sites/$/^0/$».row_at row8_checked gul t hx

/-- the formula of row 8: s8/heft-sites/$/^0/$ -/
noncomputable def formula8 : Noun := (C (A 6) (C Pill.nh7478fc857569 x361))

@[link_gen] theorem bell8_formula : (bellAt store table 8).fol = formula8 := by kernel_rfl

/-- The row of `s8/heft-sites/$`. -/
noncomputable abbrev «s8/heft-sites/$».row : Row := row9

theorem «s8/heft-sites/$».row_at : table.get 9 = some «s8/heft-sites/$».row := by kernel_rfl

/-- The nomm of `s8/heft-sites/$`, as the dump has it. -/
noncomputable def «s8/heft-sites/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 29) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 1)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C Pill.nh7478fc857569 x361))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 8).fol) (some (Prod.mk (bellAt store table 8) (Prod.mk none Sock.dunno)))))))))

theorem «s8/heft-sites/$».nomm_eq : nommOf store table «s8/heft-sites/$».row.c = «s8/heft-sites/$».nomm := by kernel_rfl

/-- **The first fact of `s8/heft-sites/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/heft-sites/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/heft-sites/$».row.k x) :
    minkR lib gul t x (store.env «s8/heft-sites/$».row.f) = nommG lib gul t x «s8/heft-sites/$».nomm :=
  «s8/heft-sites/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/heft-sites/$».row_at row9_checked gul t hx

/-- the formula of row 9: s8/heft-sites/$ -/
noncomputable def formula9 : Noun := (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 0) (A 29)) (C (A 8) (C (C (A 1) (A 1)) (C (A 8) (C (C (A 1) (C (A 6) (C Pill.nh7478fc857569 x361))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))))))

@[link_gen] theorem bell9_formula : (bellAt store table 9).fol = formula9 := by kernel_rfl

/-- The row of `s8/held-graph/$/^0/$/^0/$`. -/
noncomputable abbrev «s8/held-graph/$/^0/$/^0/$».row : Row := row10

theorem «s8/held-graph/$/^0/$/^0/$».row_at : table.get 10 = some «s8/held-graph/$/^0/$/^0/$».row := by kernel_rfl

/-- The nomm of `s8/held-graph/$/^0/$/^0/$`, as the dump has it. -/
noncomputable def «s8/held-graph/$/^0/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n0 24) (Nomm.n0 2044)) (Nomm.cons (Nomm.n0 26) (Nomm.n0 27)) n46)

theorem «s8/held-graph/$/^0/$/^0/$».nomm_eq : nommOf store table «s8/held-graph/$/^0/$/^0/$».row.c = «s8/held-graph/$/^0/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s8/held-graph/$/^0/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/held-graph/$/^0/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/held-graph/$/^0/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s8/held-graph/$/^0/$/^0/$».row.f) = nommG lib gul t x «s8/held-graph/$/^0/$/^0/$».nomm :=
  «s8/held-graph/$/^0/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/held-graph/$/^0/$/^0/$».row_at row10_checked gul t hx

/-- the formula of row 10: s8/held-graph/$/^0/$/^0/$ -/
noncomputable def formula10 : Noun := (C (A 6) (C (C (A 5) (C (C (A 0) (A 24)) (C (A 0) (A 2044)))) (C (C (C (A 0) (A 26)) (C (A 0) (A 27))) (C (A 8) x280))))

@[link_gen] theorem bell10_formula : (bellAt store table 10).fol = formula10 := by kernel_rfl

/-- the formula of row 18: None -/
noncomputable def formula18 : Noun := Pill.by.get.battery

@[link_gen] theorem bell18_formula : (bellAt store table 18).fol = formula18 := by kernel_rfl

/-- the formula of row 24: None -/
noncomputable def formula24 : Noun := Pill.by.put.battery

@[link_gen] theorem bell24_formula : (bellAt store table 24).fol = formula24 := by kernel_rfl

/-- The row of `s8/held-graph/$/^0/$`. -/
noncomputable abbrev «s8/held-graph/$/^0/$».row : Row := row11

theorem «s8/held-graph/$/^0/$».row_at : table.get 11 = some «s8/held-graph/$/^0/$».row := by kernel_rfl

/-- The nomm of `s8/held-graph/$/^0/$`, as the dump has it. -/
noncomputable def «s8/held-graph/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 6)) (Nomm.n0 14) n66)

theorem «s8/held-graph/$/^0/$».nomm_eq : nommOf store table «s8/held-graph/$/^0/$».row.c = «s8/held-graph/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s8/held-graph/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/held-graph/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/held-graph/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s8/held-graph/$/^0/$».row.f) = nommG lib gul t x «s8/held-graph/$/^0/$».nomm :=
  «s8/held-graph/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/held-graph/$/^0/$».row_at row11_checked gul t hx

/-- the formula of row 11: s8/held-graph/$/^0/$ -/
noncomputable def formula11 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) x284))

@[link_gen] theorem bell11_formula : (bellAt store table 11).fol = formula11 := by kernel_rfl

/-- the formula of row 14: s11/cape/$ -/
noncomputable def formula14 : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nhc6d8fa39cc43 (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 22) (C (A 0) (A 1)))))) Pill.comp.h71fd9e0501bb))) Pill.nh88192b6eceeb))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell14_formula : (bellAt store table 14).fol = formula14 := by kernel_rfl

/-- the formula of row 15: s15/roll/$ -/
noncomputable def formula15 : Noun := Pill.roll.battery

@[link_gen] theorem bell15_formula : (bellAt store table 15).fol = formula15 := by kernel_rfl

/-- the formula of row 16: None -/
noncomputable def formula16 : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell16_formula : (bellAt store table 16).fol = formula16 := by kernel_rfl

/-- the formula of row 17: s9/bell/$ -/
noncomputable def formula17 : Noun := Pill.ident_mold.battery

@[link_gen] theorem bell17_formula : (bellAt store table 17).fol = formula17 := by kernel_rfl

/-- the formula of row 19: None -/
noncomputable def formula19 : Noun := Pill.by.gut.battery

@[link_gen] theorem bell19_formula : (bellAt store table 19).fol = formula19 := by kernel_rfl

/-- the formula of row 20: s15/weld/$ -/
noncomputable def formula20 : Noun := Pill.weld.battery

@[link_gen] theorem bell20_formula : (bellAt store table 20).fol = formula20 := by kernel_rfl

/-- The row of `s8/held-graph/$`. -/
noncomputable abbrev «s8/held-graph/$».row : Row := row12

theorem «s8/held-graph/$».row_at : table.get 12 = some «s8/held-graph/$».row := by kernel_rfl

/-- The nomm of `s8/held-graph/$`, as the dump has it. -/
noncomputable def «s8/held-graph/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.cons (Nomm.cons (Nomm.n0 12) (Nomm.n1 (C (A 1) (A 1)))) (Nomm.n1 (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.cons (Nomm.n0 28) (Nomm.n1 (A 0))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) x284))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 11).fol) (some (Prod.mk (bellAt store table 11) (Prod.mk none Sock.dunno))))))))

theorem «s8/held-graph/$».nomm_eq : nommOf store table «s8/held-graph/$».row.c = «s8/held-graph/$».nomm := by kernel_rfl

/-- **The first fact of `s8/held-graph/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/held-graph/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/held-graph/$».row.k x) :
    minkR lib gul t x (store.env «s8/held-graph/$».row.f) = nommG lib gul t x «s8/held-graph/$».nomm :=
  «s8/held-graph/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/held-graph/$».row_at row12_checked gul t hx

/-- the formula of row 12: s8/held-graph/$ -/
noncomputable def formula12 : Noun := (C (A 8) (C (C (C (C (A 0) (A 12)) (C (A 1) (C (A 1) (A 1)))) (C (A 1) (C (A 0) (A 0)))) (C (A 8) (C (C (C (A 0) (A 28)) (C (A 1) (A 0))) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) x284))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))))

@[link_gen] theorem bell12_formula : (bellAt store table 12).fol = formula12 := by kernel_rfl

/-- The row of `row13/`. -/
noncomputable abbrev «row13/».row : Row := row13

theorem «row13/».row_at : table.get 13 = some «row13/».row := by kernel_rfl

/-- The nomm of `row13/`, as the dump has it. -/
noncomputable def «row13/».nomm : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n3 (Nomm.n0 24)) (Nomm.n1 (A 1))) (Nomm.cons (Nomm.n7 (Nomm.n10 12 (Nomm.n0 24) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 7).fol) (some (Prod.mk (bellAt store table 7) (Prod.mk none Sock.dunno))))) (Nomm.n7 (Nomm.n10 12 (Nomm.n0 25) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 7).fol) (some (Prod.mk (bellAt store table 7) (Prod.mk none Sock.dunno)))))) n70)

theorem «row13/».nomm_eq : nommOf store table «row13/».row.c = «row13/».nomm := by kernel_rfl

/-- **The first fact of `row13/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row13/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row13/».row.k x) :
    minkR lib gul t x (store.env «row13/».row.f) = nommG lib gul t x «row13/».nomm :=
  «row13/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row13/».row_at row13_checked gul t hx

/-- The row of `row16/`. -/
noncomputable abbrev «row16/».row : Row := row16

theorem «row16/».row_at : table.get 16 = some «row16/».row := by kernel_rfl

/-- The nomm of `row16/`, as the dump has it. -/
noncomputable def «row16/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row16/».nomm_eq : nommOf store table «row16/».row.c = «row16/».nomm := by kernel_rfl

/-- **The first fact of `row16/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row16/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row16/».row.k x) :
    minkR lib gul t x (store.env «row16/».row.f) = nommG lib gul t x «row16/».nomm :=
  «row16/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row16/».row_at row16_checked gul t hx

end Gen.Held
end Link
end Formalization
