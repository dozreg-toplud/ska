import proofs.generated.Link.Inlined.Checked
import proofs.Link.Checker.Attr

/-
The first fact of each arm of this table (`ARM.runs_nomm`): `+mink` on the arm's formula in the pill returns what the
Lean evaluator of nomm returns on the arm's nomm.  It follows from the row's check by the theorem of the checker.
Arms: s6/nomm-size/$/^0/$ s6/nomm-size/$ s8/safe-nomm/$ s8/safe-fol-fol/$ s6/scc-of/$ s6/inlined/$/^0/$ s6/inlined/$/^1/$ s6/inlined/$ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.Inlined

open Nock

open SkaModel

noncomputable def n0 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 2097151) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.gth.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6845543) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 14) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n0 31) (Nomm.n7 (Nomm.n0 1) (Nomm.n1 (A 48)))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 8).fol) (some (Prod.mk (bellAt store table 8) (Prod.mk none Sock.dunno))))))
noncomputable def n1 : Nomm := (Nomm.n7 (Nomm.n10 30 (Nomm.n0 247) (Nomm.n10 6 (Nomm.n7 (Nomm.n10 30 (Nomm.n0 246) (Nomm.n10 6 (Nomm.n7 (Nomm.n10 30 (Nomm.n0 122) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno))))) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno))))) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno)))))
noncomputable def n2 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 122)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n7 (Nomm.n10 30 (Nomm.n0 246) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno))))) (Nomm.n7 (Nomm.n10 30 (Nomm.n0 246) (Nomm.n10 6 (Nomm.n7 (Nomm.n10 30 (Nomm.n0 245) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno))))) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno))))))
noncomputable def n3 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 30)) (Nomm.n5 (Nomm.n1 (A 12)) (Nomm.n0 60)) (Nomm.n1 (A 1))) (Nomm.n7 (Nomm.n10 30 (Nomm.n0 123) (Nomm.n10 6 (Nomm.n7 (Nomm.n10 30 (Nomm.n0 122) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno))))) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno))))) (Nomm.n11d 1936945012 (Nomm.n6 (Nomm.n3 (Nomm.n0 30)) (Nomm.n5 (Nomm.n1 (A 1851876717)) (Nomm.n0 60)) (Nomm.n1 (A 1))) (Nomm.n7 (Nomm.n10 30 (Nomm.n0 494) (Nomm.n10 6 (Nomm.n7 (Nomm.n10 30 (Nomm.n0 122) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno))))) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno))))) (store.env 456)))
noncomputable def n4 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 30)) (Nomm.n5 (Nomm.n1 (A 11)) (Nomm.n0 60)) (Nomm.n1 (A 1))) n2 n3)
noncomputable def n5 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 30)) (Nomm.n5 (Nomm.n1 (A 10)) (Nomm.n0 60)) (Nomm.n1 (A 1))) (Nomm.n7 (Nomm.n10 30 (Nomm.n0 123) (Nomm.n10 6 (Nomm.n7 (Nomm.n10 30 (Nomm.n0 245) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno))))) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno))))) n4)
noncomputable def n6 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 30)) (Nomm.n5 (Nomm.n1 (A 7)) (Nomm.n0 60)) (Nomm.n1 (A 1))) (Nomm.n7 (Nomm.n10 30 (Nomm.n0 123) (Nomm.n10 6 (Nomm.n7 (Nomm.n10 30 (Nomm.n0 122) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno))))) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno))))) n5)
noncomputable def n7 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 30)) (Nomm.n5 (Nomm.n1 (A 6)) (Nomm.n0 60)) (Nomm.n1 (A 1))) n1 n6)
noncomputable def n8 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 30)) (Nomm.n5 (Nomm.n1 (A 5)) (Nomm.n0 60)) (Nomm.n1 (A 1))) (Nomm.n7 (Nomm.n10 30 (Nomm.n0 123) (Nomm.n10 6 (Nomm.n7 (Nomm.n10 30 (Nomm.n0 122) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno))))) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno))))) n7)
noncomputable def n9 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 30)) (Nomm.n5 (Nomm.n1 (A 4)) (Nomm.n0 60)) (Nomm.n1 (A 1))) (Nomm.n7 (Nomm.n10 30 (Nomm.n0 61) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno))))) n8)
noncomputable def n10 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 30)) (Nomm.n5 (Nomm.n1 (A 3)) (Nomm.n0 60)) (Nomm.n1 (A 1))) (Nomm.n7 (Nomm.n10 30 (Nomm.n0 61) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno))))) n9)
noncomputable def n11 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 30)) (Nomm.n5 (Nomm.n1 (A 2)) (Nomm.n0 60)) (Nomm.n1 (A 1))) (Nomm.n7 (Nomm.n10 30 (Nomm.n0 246) (Nomm.n10 6 (Nomm.n7 (Nomm.n10 30 (Nomm.n0 122) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno))))) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno))))) n10)
noncomputable def n12 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 30)) (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 60)) (Nomm.n1 (A 1))) (Nomm.n0 6) n11)
noncomputable def n13 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 30)) (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 60)) (Nomm.n1 (A 1))) (Nomm.n0 6) n12)
noncomputable def n14 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 30)) (Nomm.n3 (Nomm.n0 60)) (Nomm.n1 (A 1))) (Nomm.n7 (Nomm.n10 30 (Nomm.n0 61) (Nomm.n10 6 (Nomm.n7 (Nomm.n10 30 (Nomm.n0 60) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno))))) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno))))) n13)
noncomputable def n15 : Nomm := (Nomm.n7 (Nomm.n10 6 (Nomm.n4 (Nomm.n0 6)) (Nomm.n0 1)) n14)
noncomputable def x488 : Noun := link_no_info% C (C (A 6) (C (C (A 3) (C (A 0) (A 30))) (C (C (A 5) (C (C (A 1) (A 12)) (C (A 0) (A 60)))) (C (A 1) (A 1))))) (C Pill.nh477b85ac7027 (C (A 11) (C (C (A 1936945012) (C (A 6) (C (C (A 3) (C (A 0) (A 30))) (C (C (A 5) (C (C (A 1) (A 1851876717)) (C (A 0) (A 60)))) (C (A 1) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 30) (C (A 0) (A 494))) Pill.nhcd2a5a11f7c9)))))))
noncomputable def x489 : Noun := link_no_info% C (C (A 6) (C (C (A 3) (C (A 0) (A 30))) (C (C (A 5) (C (C (A 1) (A 11)) (C (A 0) (A 60)))) (C (A 1) (A 1))))) (C (C (A 6) (C Pill.nh1aae1ff5b144 (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 30) (C (A 0) (A 246))) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 30) (C (A 0) (A 246))) Pill.nhdadf207a8752))))))) (C (A 6) x488))
noncomputable def x490 : Noun := link_no_info% C (C (A 6) (C (C (A 3) (C (A 0) (A 30))) (C (C (A 5) (C (C (A 1) (A 7)) (C (A 0) (A 60)))) (C (A 1) (A 1))))) (C Pill.nh477b85ac7027 (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 30))) (C (C (A 5) (C (C (A 1) (A 10)) (C (A 0) (A 60)))) (C (A 1) (A 1))))) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 30) (C (A 0) (A 123))) Pill.nhdadf207a8752)))) (C (A 6) x489)))))
noncomputable def x491 : Noun := link_no_info% C (C (A 6) (C (C (A 3) (C (A 0) (A 30))) (C (C (A 5) (C (C (A 1) (A 5)) (C (A 0) (A 60)))) (C (A 1) (A 1))))) (C Pill.nh477b85ac7027 (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 30))) (C (C (A 5) (C (C (A 1) (A 6)) (C (A 0) (A 60)))) (C (A 1) (A 1))))) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 30) (C (A 0) (A 247))) (C (A 10) (C (C (A 6) Pill.nhc2149f59e7c9) (C (A 0) (A 1)))))))) (C (A 6) x490)))))
noncomputable def x492 : Noun := link_no_info% C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 30))) (C (C (A 5) (C (C (A 1) (A 3)) (C (A 0) (A 60)))) (C (A 1) (A 1))))) (C Pill.nh047c3d9f4b53 (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 30))) (C (C (A 5) (C (C (A 1) (A 4)) (C (A 0) (A 60)))) (C (A 1) (A 1))))) (C Pill.nh047c3d9f4b53 (C (A 6) x491))))))
noncomputable def x493 : Noun := link_no_info% C (C (A 0) (A 6)) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 30))) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 60)))) (C (A 1) (A 1))))) (C (C (A 0) (A 6)) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 30))) (C (C (A 5) (C (C (A 1) (A 2)) (C (A 0) (A 60)))) (C (A 1) (A 1))))) (C Pill.nhc2149f59e7c9 x492))))))
noncomputable def x494 : Noun := link_no_info% C (C (A 9) (C (A 2) (C (A 10) (C (C (A 30) (C (A 0) (A 61))) (C (A 10) (C (C (A 6) (C (A 9) (C (A 2) (C (A 10) (C (C (A 30) (C (A 0) (A 60))) (C (A 0) (A 1))))))) (C (A 0) (A 1)))))))) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 30))) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 60)))) (C (A 1) (A 1))))) x493))
noncomputable def x495 : Noun := link_no_info% C (C (A 8) (C (C (A 9) (C (A 75) (C (A 0) (A 2097151)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 14)) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 195324) (C (A 0) (A 31)))))))) (C (A 0) (A 2)))))))) (C (C (A 0) (A 6)) (C (A 7) (C (C (A 10) (C (C (A 6) (C (A 4) (C (A 0) (A 6)))) (C (A 0) (A 1)))) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 30))) (C (C (A 3) (C (A 0) (A 60))) (C (A 1) (A 1))))) x494)))))
noncomputable def n24 : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 28) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno)))))) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 29) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno)))))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))
noncomputable def n25 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1802401128)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1684955496)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1851876717)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1702063980)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n5 (Nomm.n1 (A 1953460339)) (Nomm.n0 26)))))) (Nomm.n1 (A 0)) (Nomm.n5 (Nomm.n1 (A 1869440365)) (Nomm.n0 26))) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 118) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno)))))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))
noncomputable def n26 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1802401128)) (Nomm.n0 52)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1684955496)) (Nomm.n0 52)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1851876717)) (Nomm.n0 52)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1702063980)) (Nomm.n0 52)) (Nomm.n1 (A 0)) (Nomm.n5 (Nomm.n1 (A 1953460339)) (Nomm.n0 52)))))) (Nomm.n1 (A 0)) (Nomm.n5 (Nomm.n1 (A 1869440365)) (Nomm.n0 52))) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 117) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno)))))) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 118) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno)))))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))
noncomputable def n27 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n5 (Nomm.n1 (A 1851876717)) (Nomm.n0 12)) (Nomm.n1 (A 1))) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 58) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno)))))) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 238) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno)))))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n11d 1936945012 (Nomm.n1 (A 0)) (Nomm.n1 (A 1)) (store.env 20)))
noncomputable def n28 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 11)) (Nomm.n0 12)) (Nomm.n6 (Nomm.n3 (Nomm.n0 13)) (Nomm.n6 (Nomm.n3 (Nomm.n0 26)) (Nomm.n6 (Nomm.n3 (Nomm.n0 52)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) n26 n27)
noncomputable def n29 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 11)) (Nomm.n0 12)) (Nomm.n6 (Nomm.n3 (Nomm.n0 13)) (Nomm.n6 (Nomm.n3 (Nomm.n0 26)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) n25 n28)
noncomputable def n30 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 12)) (Nomm.n1 (A 1))) (Nomm.n1 (A 0)) n29)
noncomputable def n31 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n3 (Nomm.n0 13)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) n24 n30)
noncomputable def n32 : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 28) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 3).fol) (some (Prod.mk (bellAt store table 3) (Prod.mk none Sock.dunno)))))) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 29) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 3).fol) (some (Prod.mk (bellAt store table 3) (Prod.mk none Sock.dunno)))))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))
noncomputable def n33 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1802401128)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1684955496)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1851876717)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1702063980)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n5 (Nomm.n1 (A 1953460339)) (Nomm.n0 26)))))) (Nomm.n1 (A 0)) (Nomm.n5 (Nomm.n1 (A 1869440365)) (Nomm.n0 26))) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 118) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 3).fol) (some (Prod.mk (bellAt store table 3) (Prod.mk none Sock.dunno)))))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))
noncomputable def n34 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1802401128)) (Nomm.n0 52)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1684955496)) (Nomm.n0 52)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1851876717)) (Nomm.n0 52)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1702063980)) (Nomm.n0 52)) (Nomm.n1 (A 0)) (Nomm.n5 (Nomm.n1 (A 1953460339)) (Nomm.n0 52)))))) (Nomm.n1 (A 0)) (Nomm.n5 (Nomm.n1 (A 1869440365)) (Nomm.n0 52))) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.safe_nomm.battery) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 117) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno)))))) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 118) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 3).fol) (some (Prod.mk (bellAt store table 3) (Prod.mk none Sock.dunno)))))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))
noncomputable def n35 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n5 (Nomm.n1 (A 1851876717)) (Nomm.n0 12)) (Nomm.n1 (A 1))) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.safe_nomm.battery) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 58) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno)))))) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 238) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 3).fol) (some (Prod.mk (bellAt store table 3) (Prod.mk none Sock.dunno)))))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n11d 1936945012 (Nomm.n1 (A 0)) (Nomm.n1 (A 1)) (store.env 20)))
noncomputable def n36 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 11)) (Nomm.n0 12)) (Nomm.n6 (Nomm.n3 (Nomm.n0 13)) (Nomm.n6 (Nomm.n3 (Nomm.n0 26)) (Nomm.n6 (Nomm.n3 (Nomm.n0 52)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) n34 n35)
noncomputable def n37 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 11)) (Nomm.n0 12)) (Nomm.n6 (Nomm.n3 (Nomm.n0 13)) (Nomm.n6 (Nomm.n3 (Nomm.n0 26)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) n33 n36)
noncomputable def n38 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 12)) (Nomm.n1 (A 1))) (Nomm.n1 (A 0)) n37)
noncomputable def n39 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n3 (Nomm.n0 13)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) n32 n38)
noncomputable def n40 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 12)) (Nomm.n6 (Nomm.n3 (Nomm.n0 13)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 13)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) n39)
noncomputable def n41 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 262143) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 59) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.get.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7628135) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 28) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 9).fol) (some (Prod.mk (bellAt store table 9) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n42 : Nomm := (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 7) (C (C (A 0) (A 1)) (C (A 7) (C (C (A 0) (A 1)) (C (A 7) (C (C (A 8) (C Pill.nhda92f6e5656d (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) x474)))) (C (A 0) (A 2)))))))) (C (A 0) (A 31))))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 6) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 11).fol) (some (Prod.mk (bellAt store table 11) (Prod.mk none Sock.dunno))))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1048575) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.nh0475cec5e96d) (Nomm.n0 1))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) (C (A 8) (C (C (A 8) (C Pill.nh00482bf2b034 (C (A 6) (C (C (A 8) (C x193 Pill.comp.hfccb6ab58cc1)) (C (C (A 0) (A 2)) (C (A 0) (A 0))))))) Pill.comp.hbc3df32630ef))) (C (A 0) (A 1)))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n0 511) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1) (A 0)) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ident_mold.battery) (Nomm.n0 1)))))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 8) (C Pill.nh00482bf2b034 (C (A 6) (C (C (A 8) (C x193 Pill.comp.hfccb6ab58cc1)) (C (C (A 0) (A 2)) (C (A 0) (A 0))))))) Pill.comp.hbc3df32630ef))) (Nomm.n0 1)))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 12).fol) (some (Prod.mk (bellAt store table 12) (Prod.mk none Sock.dunno)))))) (Nomm.n0 123)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 4194303)))) (C (A 9) (C (A 383) (C (A 10) (C (C (A 6) (C (A 0) (A 28))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) x115)))) (C (A 0) (A 2))))))))) (Nomm.n0 1))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 13).fol) (some (Prod.mk (bellAt store table 13) (Prod.mk none Sock.dunno)))))
noncomputable def n43 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1048575) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 13)) (C (C (A 0) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.roll.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1819045746) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) n42)
noncomputable def n44 : Nomm := (Nomm.n10 123 n43 (Nomm.n0 1))
noncomputable def n45 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1048575) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 251) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.got.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 124) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 14).fol) (some (Prod.mk (bellAt store table 14) (Prod.mk none Sock.dunno)))))) (Nomm.n0 123))
noncomputable def n46 : Nomm := (Nomm.n7 n44 n45)
noncomputable def n47 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.cons (Nomm.n0 60) (Nomm.n1 (A 0))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 0) (A 14)) (C (A 6) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 4194303)))) (C (A 9) (C (A 3061) (C (A 10) (C (C (A 6) (C (A 0) (A 30))) (C (A 0) (A 2)))))))) Pill.comp.h9ec1dc9ce37c)) x114)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 10).fol) (some (Prod.mk (bellAt store table 10) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 1)) n46)
noncomputable def n48 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 2)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) n47 (Nomm.cons (Nomm.n0 5) (Nomm.n0 59)))
noncomputable def x496 : Noun := link_no_info% C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 0) (A 14)) (C (A 6) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 4194303)))) (C (A 9) (C (A 3061) (C (A 10) (C (C (A 6) (C (A 0) (A 30))) (C (A 0) (A 2)))))))) Pill.comp.h9ec1dc9ce37c)) x114)))))) (C (A 9) (C (A 2) (C (A 0) (A 1))))
noncomputable def x497 : Noun := link_no_info% C (C (C (A 7) (C (C (A 8) (C (C (A 9) (C (A 6098) (C (A 0) (A 1048575)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 382) (C (A 0) (A 511))))))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) (C (A 0) (A 123))) (C (C (A 1) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 4194303)))) (C (A 9) (C (A 383) (C (A 10) (C (C (A 6) (C (A 0) (A 28))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) x115)))) (C (A 0) (A 2))))))))) (C (A 0) (A 1)))
noncomputable def x498 : Noun := link_no_info% C (C (A 123) (C (A 8) (C (C (A 9) (C (A 3128828) (C (A 0) (A 1048575)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 2815) (C (A 0) (A 255)))) Pill.comp.hfccb6ab58cc1)))) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) x497))))) (C (A 0) (A 2))))))))) (C (A 0) (A 1))
noncomputable def x499 : Noun := link_no_info% C (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (C (A 0) (A 60)) (C (A 1) (A 0))) (C (A 8) x496))))) (C (A 7) (C (C (A 10) x498) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 1048575)))) (C (A 9) (C (A 701) (C (A 10) (C (C (A 6) (C (A 0) (A 251))) (C (A 0) (A 2)))))))) Pill.comp.h2ea7983ea251)) (C (A 0) (A 123)))))
noncomputable def n53 : Nomm := (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 2097151) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 129726) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.get.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7628135) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 9).fol) (some (Prod.mk (bellAt store table 9) (Prod.mk none Sock.dunno))))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 2097151) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 1014) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.get.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7628135) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 15).fol) (some (Prod.mk (bellAt store table 15) (Prod.mk none Sock.dunno)))))
noncomputable def n54 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 2097151) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 15)) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.biff.battery) (Nomm.n0 1))))) (Nomm.n0 1)) n53)
noncomputable def n55 : Nomm := (Nomm.cons n54 (Nomm.n0 1))
noncomputable def n56 : Nomm := (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 12) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 6).fol) (some (Prod.mk (bellAt store table 6) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 2039 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 29) (Nomm.n0 3)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 6).fol) (some (Prod.mk (bellAt store table 6) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 4087 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.cons (Nomm.cons (Nomm.n0 6) (Nomm.n0 2)) (Nomm.n0 4087))))))))))
noncomputable def n57 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 8126)) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 16383) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.safe_fol_fol.battery) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 2038) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 3).fol) (some (Prod.mk (bellAt store table 3) (Prod.mk none Sock.dunno)))))) (Nomm.n6 (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n0 254) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 6) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 5).fol) (some (Prod.mk (bellAt store table 5) (Prod.mk none Sock.dunno)))))) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))
noncomputable def n58 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 2047) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (C (A 1) (A 0)) (C (A 0) (A 0))) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 262143)))) Pill.nh54e99c6896a2)) Pill.comp.h9ec1dc9ce37c)) (C (A 6) (C Pill.comp.hea6e60cb1a1d (C (C (A 8) x499) (C (C (A 0) (A 5)) (C (A 0) (A 59))))))))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 112627688891251) (C (C (A 0) (A 32767)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 6) (Nomm.cons (Nomm.n0 65515) (Nomm.n0 262078))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 4).fol) (some (Prod.mk (bellAt store table 4) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1))
noncomputable def n59 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 134217727) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 134217727) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 131051) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.gut.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 14) (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 0)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 16).fol) (some (Prod.mk (bellAt store table 16) (Prod.mk none Sock.dunno))))))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.has.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7561576) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 17).fol) (some (Prod.mk (bellAt store table 17) (Prod.mk none Sock.dunno))))))
noncomputable def n60 : Nomm := (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 55 (Nomm.n0 32759) (Nomm.n10 12 (Nomm.n0 6) (Nomm.n0 1023))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 7).fol) (some (Prod.mk (bellAt store table 7) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 65527 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 536870911) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.gth.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6845543) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 8191) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (C (A 6) x495)) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 6) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 1).fol) (some (Prod.mk (bellAt store table 1) (Prod.mk none Sock.dunno))))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n0 8191) (Nomm.n7 (Nomm.n0 1) (Nomm.n1 (A 48)))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 8).fol) (some (Prod.mk (bellAt store table 8) (Prod.mk none Sock.dunno)))))) (Nomm.cons (Nomm.n0 30) (Nomm.n0 65527)) (Nomm.cons (Nomm.cons (Nomm.n1 (A 7)) (Nomm.cons (Nomm.n0 126) (Nomm.n0 2))) (Nomm.n0 65527)))))))
noncomputable def n61 : Nomm := (Nomm.n6 n59 (Nomm.cons (Nomm.n0 14) (Nomm.n0 32759)) n60)
noncomputable def n62 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 2)) (Nomm.n6 (Nomm.n3 (Nomm.n0 5)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 10)) (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 11)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) n61 (Nomm.cons (Nomm.n0 14) (Nomm.n0 32759)))
noncomputable def n63 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n62)
noncomputable def n64 : Nomm := (Nomm.n7 (Nomm.n10 262078 (Nomm.n0 5) (Nomm.n0 1)) n63)
noncomputable def n65 : Nomm := (Nomm.n7 n58 n64)
noncomputable def n66 : Nomm := (Nomm.n7 (Nomm.n0 1) n65)
noncomputable def n67 : Nomm := (Nomm.n6 n57 n66 (Nomm.cons (Nomm.n0 6) (Nomm.n0 16375)))
noncomputable def n68 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 2014) (Nomm.n0 1)) n67)
noncomputable def n69 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 503)) (Nomm.cons (Nomm.n0 2) (Nomm.n0 8183)) n68)
noncomputable def n70 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.cons (Nomm.n1 (A 2)) (Nomm.cons (Nomm.n0 6) (Nomm.cons (Nomm.n0 2) (Nomm.n0 247)))) (Nomm.n0 1)) n69)
noncomputable def n71 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n70)
noncomputable def n72 : Nomm := (Nomm.n7 (Nomm.n10 4087 (Nomm.n0 5) (Nomm.n0 1)) n71)
noncomputable def n73 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 118) (Nomm.n0 3)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 6).fol) (some (Prod.mk (bellAt store table 6) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) n72)
noncomputable def n74 : Nomm := (Nomm.n7 (Nomm.n0 1) n73)
noncomputable def n75 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) n74)
noncomputable def n76 : Nomm := (Nomm.n7 (Nomm.n10 2039 (Nomm.n0 5) (Nomm.n0 1)) n75)
noncomputable def n77 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 26) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 6).fol) (some (Prod.mk (bellAt store table 6) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) n76)
noncomputable def n78 : Nomm := (Nomm.n7 (Nomm.n0 1) n77)
noncomputable def n79 : Nomm := (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 13) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 6).fol) (some (Prod.mk (bellAt store table 6) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 2039 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.cons (Nomm.cons (Nomm.n1 (A 3)) (Nomm.n0 2)) (Nomm.n0 2039))))))
noncomputable def n80 : Nomm := (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 13) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 6).fol) (some (Prod.mk (bellAt store table 6) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 2039 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.cons (Nomm.cons (Nomm.n1 (A 4)) (Nomm.n0 2)) (Nomm.n0 2039))))))
noncomputable def n81 : Nomm := (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 26) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 6).fol) (some (Prod.mk (bellAt store table 6) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 2039 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 59) (Nomm.n0 3)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 6).fol) (some (Prod.mk (bellAt store table 6) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 4087 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.cons (Nomm.cons (Nomm.n1 (A 5)) (Nomm.cons (Nomm.n0 6) (Nomm.n0 2))) (Nomm.n0 4087))))))))))
noncomputable def n82 : Nomm := (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 26) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 6).fol) (some (Prod.mk (bellAt store table 6) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 2039 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 118) (Nomm.n0 3)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 6).fol) (some (Prod.mk (bellAt store table 6) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 4087 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 247) (Nomm.n0 7)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 6).fol) (some (Prod.mk (bellAt store table 6) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 8183 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.cons (Nomm.cons (Nomm.n1 (A 6)) (Nomm.cons (Nomm.n0 14) (Nomm.cons (Nomm.n0 6) (Nomm.n0 2)))) (Nomm.n0 8183))))))))))))))
noncomputable def n83 : Nomm := (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 26) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 6).fol) (some (Prod.mk (bellAt store table 6) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 2039 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 59) (Nomm.n0 3)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 6).fol) (some (Prod.mk (bellAt store table 6) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 4087 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.cons (Nomm.cons (Nomm.n1 (A 7)) (Nomm.cons (Nomm.n0 6) (Nomm.n0 2))) (Nomm.n0 4087))))))))))
noncomputable def n84 : Nomm := (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 53) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 6).fol) (some (Prod.mk (bellAt store table 6) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 2039 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 59) (Nomm.n0 3)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 6).fol) (some (Prod.mk (bellAt store table 6) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 4087 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.cons (Nomm.cons (Nomm.n1 (A 10)) (Nomm.cons (Nomm.cons (Nomm.n0 244) (Nomm.n0 6)) (Nomm.n0 2))) (Nomm.n0 4087))))))))))
noncomputable def n85 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 26)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 54) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 6).fol) (some (Prod.mk (bellAt store table 6) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 2039 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.cons (Nomm.cons (Nomm.n1 (A 11)) (Nomm.cons (Nomm.n0 58) (Nomm.cons (Nomm.n0 2) (Nomm.n0 119)))) (Nomm.n0 2039)))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 53) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 6).fol) (some (Prod.mk (bellAt store table 6) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 2039 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 118) (Nomm.n0 3)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 6).fol) (some (Prod.mk (bellAt store table 6) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 4087 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.cons (Nomm.cons (Nomm.n1 (A 11)) (Nomm.cons (Nomm.cons (Nomm.n0 244) (Nomm.n0 6)) (Nomm.cons (Nomm.n0 2) (Nomm.n0 247)))) (Nomm.n0 4087)))))))))))
noncomputable def n86 : Nomm := (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 26) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 6).fol) (some (Prod.mk (bellAt store table 6) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 2039 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 59) (Nomm.n0 3)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 6).fol) (some (Prod.mk (bellAt store table 6) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 4087 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.cons (Nomm.cons (Nomm.n1 (A 12)) (Nomm.cons (Nomm.n0 6) (Nomm.n0 2))) (Nomm.n0 4087))))))))))
noncomputable def n87 : Nomm := (Nomm.n11d 1936945012 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n5 (Nomm.n1 (A 1851876717)) (Nomm.n0 12)) (Nomm.n1 (A 1))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 26) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 6).fol) (some (Prod.mk (bellAt store table 6) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 2039 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 238) (Nomm.n0 3)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 6).fol) (some (Prod.mk (bellAt store table 6) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 4087 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.cons (Nomm.cons (Nomm.n1 (A 1851876717)) (Nomm.cons (Nomm.n0 6) (Nomm.cons (Nomm.n0 246) (Nomm.cons (Nomm.n0 2) (Nomm.cons (Nomm.n0 990) (Nomm.n0 991)))))) (Nomm.n0 4087)))))))))) (store.env 1029))
noncomputable def n88 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n5 (Nomm.n1 (A 12)) (Nomm.n0 12)) (Nomm.n1 (A 1))) n86 n87)
noncomputable def n89 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n5 (Nomm.n1 (A 11)) (Nomm.n0 12)) (Nomm.n1 (A 1))) n85 n88)
noncomputable def n90 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n5 (Nomm.n1 (A 10)) (Nomm.n0 12)) (Nomm.n1 (A 1))) n84 n89)
noncomputable def n91 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n5 (Nomm.n1 (A 7)) (Nomm.n0 12)) (Nomm.n1 (A 1))) n83 n90)
noncomputable def n92 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n5 (Nomm.n1 (A 6)) (Nomm.n0 12)) (Nomm.n1 (A 1))) n82 n91)
noncomputable def n93 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n5 (Nomm.n1 (A 5)) (Nomm.n0 12)) (Nomm.n1 (A 1))) n81 n92)
noncomputable def n94 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n5 (Nomm.n1 (A 4)) (Nomm.n0 12)) (Nomm.n1 (A 1))) n80 n93)
noncomputable def n95 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n5 (Nomm.n1 (A 3)) (Nomm.n0 12)) (Nomm.n1 (A 1))) n79 n94)
noncomputable def n96 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n5 (Nomm.n1 (A 2)) (Nomm.n0 12)) (Nomm.n1 (A 1))) n78 n95)
noncomputable def n97 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 12)) (Nomm.n1 (A 1))) (Nomm.cons (Nomm.n0 6) (Nomm.n0 1015)) n96)
noncomputable def n98 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 12)) (Nomm.n1 (A 1))) (Nomm.cons (Nomm.n0 6) (Nomm.n0 1015)) n97)
noncomputable def n99 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 262143) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 1918) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.get.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7628135) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 28) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 9).fol) (some (Prod.mk (bellAt store table 9) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1))
noncomputable def n100 : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1048575) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 500) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.got.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 124) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 14).fol) (some (Prod.mk (bellAt store table 14) (Prod.mk none Sock.dunno)))))) (Nomm.n0 2)) (Nomm.n0 1)) (Nomm.n6 (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.n1 (A 1)))) (Nomm.cons (Nomm.n0 2) (Nomm.n0 503)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C Pill.nh973050ddd303 Pill.nhcb7970781e08))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 6).fol) (some (Prod.mk (bellAt store table 6) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 1))
noncomputable def n101 : Nomm := (Nomm.cons (Nomm.n0 4) (Nomm.n10 30 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 2097151) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 222) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.put.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7632240) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 3)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 252) (Nomm.n0 12)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 18).fol) (some (Prod.mk (bellAt store table 18) (Prod.mk none Sock.dunno)))))) (Nomm.n0 5)))
noncomputable def n102 : Nomm := (Nomm.n7 n100 n101)
noncomputable def n103 : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1) (A 0)) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 92) (C (A 0) (A 2097151)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) x103) (C (A 0) (A 2)))))))) (C (A 3) (C (A 0) (A 2)))))) (Nomm.n0 1))) (Nomm.n0 1)) n102)
noncomputable def n104 : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 2)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) n103 (Nomm.cons (Nomm.n0 5) (Nomm.n0 119)))
noncomputable def n105 : Nomm := (Nomm.n7 n99 n104)

attribute [link_gen] n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14 n15 n24 n25 n26 n27
attribute [link_gen] n28 n29 n30 n31 n32 n33 n34 n35 n36 n37 n38 n39 n40 n41 n42 n43 n44 n45 n46 n47
attribute [link_gen] n48 n53 n54 n55 n56 n57 n58 n59 n60 n61 n62 n63 n64 n65 n66 n67 n68 n69 n70 n71
attribute [link_gen] n72 n73 n74 n75 n76 n77 n78 n79 n80 n81 n82 n83 n84 n85 n86 n87 n88 n89 n90 n91
attribute [link_gen] n92 n93 n94 n95 n96 n97 n98 n99 n100 n101 n102 n103 n104 n105

/-- The row of `s6/nomm-size/$/^0/$`. -/
noncomputable abbrev «s6/nomm-size/$/^0/$».row : Row := row0

theorem «s6/nomm-size/$/^0/$».row_at : table.get 0 = some «s6/nomm-size/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/nomm-size/$/^0/$`, as the dump has it. -/
noncomputable def «s6/nomm-size/$/^0/$».nomm : Nomm := (Nomm.n6 n0 (Nomm.n0 6) n15)

theorem «s6/nomm-size/$/^0/$».nomm_eq : nommOf store table «s6/nomm-size/$/^0/$».row.c = «s6/nomm-size/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/nomm-size/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/nomm-size/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/nomm-size/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/nomm-size/$/^0/$».row.f) = nommG lib gul t x «s6/nomm-size/$/^0/$».nomm :=
  «s6/nomm-size/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/nomm-size/$/^0/$».row_at row0_checked gul t hx

/-- the formula of row 0: s6/nomm-size/$/^0/$ -/
noncomputable def formula0 : Noun := (C (A 6) x495)

@[link_gen] theorem bell0_formula : (bellAt store table 0).fol = formula0 := by kernel_rfl

/-- the formula of row 8: s16/gth/$ -/
noncomputable def formula8 : Noun := Pill.gth.battery

@[link_gen] theorem bell8_formula : (bellAt store table 8).fol = formula8 := by kernel_rfl

/-- The row of `s6/nomm-size/$`. -/
noncomputable abbrev «s6/nomm-size/$».row : Row := row1

theorem «s6/nomm-size/$».row_at : table.get 1 = some «s6/nomm-size/$».row := by kernel_rfl

/-- The nomm of `s6/nomm-size/$`, as the dump has it. -/
noncomputable def «s6/nomm-size/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) x495)) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno)))))))

theorem «s6/nomm-size/$».nomm_eq : nommOf store table «s6/nomm-size/$».row.c = «s6/nomm-size/$».nomm := by kernel_rfl

/-- **The first fact of `s6/nomm-size/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/nomm-size/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/nomm-size/$».row.k x) :
    minkR lib gul t x (store.env «s6/nomm-size/$».row.f) = nommG lib gul t x «s6/nomm-size/$».nomm :=
  «s6/nomm-size/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/nomm-size/$».row_at row1_checked gul t hx

/-- the formula of row 1: s6/nomm-size/$ -/
noncomputable def formula1 : Noun := (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (C (A 6) x495)) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))

@[link_gen] theorem bell1_formula : (bellAt store table 1).fol = formula1 := by kernel_rfl

/-- The row of `s8/safe-nomm/$`. -/
noncomputable abbrev «s8/safe-nomm/$».row : Row := row2

theorem «s8/safe-nomm/$».row_at : table.get 2 = some «s8/safe-nomm/$».row := by kernel_rfl

/-- The nomm of `s8/safe-nomm/$`, as the dump has it. -/
noncomputable def «s8/safe-nomm/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) n31)

theorem «s8/safe-nomm/$».nomm_eq : nommOf store table «s8/safe-nomm/$».row.c = «s8/safe-nomm/$».nomm := by kernel_rfl

/-- **The first fact of `s8/safe-nomm/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/safe-nomm/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/safe-nomm/$».row.k x) :
    minkR lib gul t x (store.env «s8/safe-nomm/$».row.f) = nommG lib gul t x «s8/safe-nomm/$».nomm :=
  «s8/safe-nomm/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/safe-nomm/$».row_at row2_checked gul t hx

/-- the formula of row 2: s8/safe-nomm/$ -/
noncomputable def formula2 : Noun := Pill.safe_nomm.battery

@[link_gen] theorem bell2_formula : (bellAt store table 2).fol = formula2 := by kernel_rfl

/-- The row of `s8/safe-fol-fol/$`. -/
noncomputable abbrev «s8/safe-fol-fol/$».row : Row := row3

theorem «s8/safe-fol-fol/$».row_at : table.get 3 = some «s8/safe-fol-fol/$».row := by kernel_rfl

/-- The nomm of `s8/safe-fol-fol/$`, as the dump has it. -/
noncomputable def «s8/safe-fol-fol/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) n40)

theorem «s8/safe-fol-fol/$».nomm_eq : nommOf store table «s8/safe-fol-fol/$».row.c = «s8/safe-fol-fol/$».nomm := by kernel_rfl

/-- **The first fact of `s8/safe-fol-fol/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/safe-fol-fol/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/safe-fol-fol/$».row.k x) :
    minkR lib gul t x (store.env «s8/safe-fol-fol/$».row.f) = nommG lib gul t x «s8/safe-fol-fol/$».nomm :=
  «s8/safe-fol-fol/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/safe-fol-fol/$».row_at row3_checked gul t hx

/-- the formula of row 3: s8/safe-fol-fol/$ -/
noncomputable def formula3 : Noun := Pill.safe_fol_fol.battery

@[link_gen] theorem bell3_formula : (bellAt store table 3).fol = formula3 := by kernel_rfl

/-- The row of `s6/scc-of/$`. -/
noncomputable abbrev «s6/scc-of/$».row : Row := row4

theorem «s6/scc-of/$».row_at : table.get 4 = some «s6/scc-of/$».row := by kernel_rfl

/-- The nomm of `s6/scc-of/$`, as the dump has it. -/
noncomputable def «s6/scc-of/$».nomm : Nomm := (Nomm.n7 n41 n48)

theorem «s6/scc-of/$».nomm_eq : nommOf store table «s6/scc-of/$».row.c = «s6/scc-of/$».nomm := by kernel_rfl

/-- **The first fact of `s6/scc-of/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/scc-of/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/scc-of/$».row.k x) :
    minkR lib gul t x (store.env «s6/scc-of/$».row.f) = nommG lib gul t x «s6/scc-of/$».nomm :=
  «s6/scc-of/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/scc-of/$».row_at row4_checked gul t hx

/-- the formula of row 4: s6/scc-of/$ -/
noncomputable def formula4 : Noun := (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 262143)))) Pill.nh54e99c6896a2)) Pill.comp.h9ec1dc9ce37c)) (C (A 6) (C Pill.comp.hea6e60cb1a1d (C (C (A 8) x499) (C (C (A 0) (A 5)) (C (A 0) (A 59))))))))

@[link_gen] theorem bell4_formula : (bellAt store table 4).fol = formula4 := by kernel_rfl

/-- the formula of row 9: None -/
noncomputable def formula9 : Noun := Pill.by.get.battery

@[link_gen] theorem bell9_formula : (bellAt store table 9).fol = formula9 := by kernel_rfl

/-- the formula of row 10: s6/scc-of/$/^0/$ -/
noncomputable def formula10 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 0) (A 14)) (C (A 6) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 4194303)))) (C (A 9) (C (A 3061) (C (A 10) (C (C (A 6) (C (A 0) (A 30))) (C (A 0) (A 2)))))))) Pill.comp.h9ec1dc9ce37c)) x114)))))

@[link_gen] theorem bell10_formula : (bellAt store table 10).fol = formula10 := by kernel_rfl

/-- the formula of row 11: s8/tarjan/$ -/
noncomputable def formula11 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 7) (C (C (A 0) (A 1)) (C (A 7) (C (C (A 8) (C Pill.nhda92f6e5656d (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) x474)))) (C (A 0) (A 2)))))))) (C (A 0) (A 31))))))))

@[link_gen] theorem bell11_formula : (bellAt store table 11).fol = formula11 := by kernel_rfl

/-- the formula of row 12: s15/set/$/^0/$ -/
noncomputable def formula12 : Noun := (C (A 8) (C (C (A 8) (C Pill.nh00482bf2b034 (C (A 6) (C (C (A 8) (C x193 Pill.comp.hfccb6ab58cc1)) (C (C (A 0) (A 2)) (C (A 0) (A 0))))))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell12_formula : (bellAt store table 12).fol = formula12 := by kernel_rfl

/-- the formula of row 13: s15/roll/$ -/
noncomputable def formula13 : Noun := Pill.roll.battery

@[link_gen] theorem bell13_formula : (bellAt store table 13).fol = formula13 := by kernel_rfl

/-- the formula of row 14: None -/
noncomputable def formula14 : Noun := Pill.by.got.battery

@[link_gen] theorem bell14_formula : (bellAt store table 14).fol = formula14 := by kernel_rfl

/-- The row of `s6/inlined/$/^0/$`. -/
noncomputable abbrev «s6/inlined/$/^0/$».row : Row := row5

theorem «s6/inlined/$/^0/$».row_at : table.get 5 = some «s6/inlined/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/inlined/$/^0/$`, as the dump has it. -/
noncomputable def «s6/inlined/$/^0/$».nomm : Nomm := (Nomm.n7 n55 (Nomm.n3 (Nomm.n0 2)))

theorem «s6/inlined/$/^0/$».nomm_eq : nommOf store table «s6/inlined/$/^0/$».row.c = «s6/inlined/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/inlined/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/inlined/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/inlined/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/inlined/$/^0/$».row.f) = nommG lib gul t x «s6/inlined/$/^0/$».nomm :=
  «s6/inlined/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/inlined/$/^0/$».row_at row5_checked gul t hx

/-- the formula of row 5: s6/inlined/$/^0/$ -/
noncomputable def formula5 : Noun := (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 92) (C (A 0) (A 2097151)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) x103) (C (A 0) (A 2)))))))) (C (A 3) (C (A 0) (A 2)))))

@[link_gen] theorem bell5_formula : (bellAt store table 5).fol = formula5 := by kernel_rfl

/-- the formula of row 15: s15/biff/$ -/
noncomputable def formula15 : Noun := Pill.biff.battery

@[link_gen] theorem bell15_formula : (bellAt store table 15).fol = formula15 := by kernel_rfl

/-- The row of `s6/inlined/$/^1/$`. -/
noncomputable abbrev «s6/inlined/$/^1/$».row : Row := row6

theorem «s6/inlined/$/^1/$».row_at : table.get 6 = some «s6/inlined/$/^1/$».row := by kernel_rfl

/-- The nomm of `s6/inlined/$/^1/$`, as the dump has it. -/
noncomputable def «s6/inlined/$/^1/$».nomm : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n3 (Nomm.n0 12)) (Nomm.n1 (A 1))) n56 n98)

theorem «s6/inlined/$/^1/$».nomm_eq : nommOf store table «s6/inlined/$/^1/$».row.c = «s6/inlined/$/^1/$».nomm := by kernel_rfl

/-- **The first fact of `s6/inlined/$/^1/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/inlined/$/^1/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/inlined/$/^1/$».row.k x) :
    minkR lib gul t x (store.env «s6/inlined/$/^1/$».row.f) = nommG lib gul t x «s6/inlined/$/^1/$».nomm :=
  «s6/inlined/$/^1/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/inlined/$/^1/$».row_at row6_checked gul t hx

/-- the formula of row 6: s6/inlined/$/^1/$ -/
noncomputable def formula6 : Noun := (C (A 6) (C Pill.nh973050ddd303 Pill.nhcb7970781e08))

@[link_gen] theorem bell6_formula : (bellAt store table 6).fol = formula6 := by kernel_rfl

/-- the formula of row 7: s6/inlined/$ -/
noncomputable def formula7 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 262143)))) (C (A 9) (C (A 764) (C (A 10) (C (C (A 6) (C (A 0) (A 1918))) (C (A 0) (A 2)))))))) Pill.comp.h9ec1dc9ce37c)) (C (A 6) (C Pill.comp.hea6e60cb1a1d x106))))))

@[link_gen] theorem bell7_formula : (bellAt store table 7).fol = formula7 := by kernel_rfl

/-- the formula of row 16: None -/
noncomputable def formula16 : Noun := Pill.by.gut.battery

@[link_gen] theorem bell16_formula : (bellAt store table 16).fol = formula16 := by kernel_rfl

/-- the formula of row 17: None -/
noncomputable def formula17 : Noun := Pill.in.has.battery

@[link_gen] theorem bell17_formula : (bellAt store table 17).fol = formula17 := by kernel_rfl

/-- The row of `s6/inlined/$`. -/
noncomputable abbrev «s6/inlined/$».row : Row := row7

theorem «s6/inlined/$».row_at : table.get 7 = some «s6/inlined/$».row := by kernel_rfl

/-- The nomm of `s6/inlined/$`, as the dump has it. -/
noncomputable def «s6/inlined/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) n105)

theorem «s6/inlined/$».nomm_eq : nommOf store table «s6/inlined/$».row.c = «s6/inlined/$».nomm := by kernel_rfl

/-- **The first fact of `s6/inlined/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/inlined/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/inlined/$».row.k x) :
    minkR lib gul t x (store.env «s6/inlined/$».row.f) = nommG lib gul t x «s6/inlined/$».nomm :=
  «s6/inlined/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/inlined/$».row_at row7_checked gul t hx

/-- the formula of row 18: None -/
noncomputable def formula18 : Noun := Pill.by.put.battery

@[link_gen] theorem bell18_formula : (bellAt store table 18).fol = formula18 := by kernel_rfl

end Gen.Inlined
end Link
end Formalization
