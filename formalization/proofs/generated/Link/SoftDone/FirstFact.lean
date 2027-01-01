import proofs.generated.Link.SoftDone.Checked
import proofs.Link.Checker.Attr

/-
The first fact of each arm of this table (`ARM.runs_nomm`): `+mink` on the arm's formula in the pill returns what the
Lean evaluator of nomm returns on the arm's nomm.  It follows from the row's check by the theorem of the checker.
Arms: s6/comp/$/soft-done/^0/$ s6/comp/$/soft-done (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.SoftDone

open Nock

open SkaModel

noncomputable def n0 : Nomm := (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 28) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 41).fol) (some (Prod.mk (bellAt store table 41) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 29) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 41).fol) (some (Prod.mk (bellAt store table 41) (Prod.mk none Sock.dunno))))))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 12)) (Nomm.cons (Nomm.n1 (A 1752461154)) (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 118) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 41).fol) (some (Prod.mk (bellAt store table 41) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 119) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 41).fol) (some (Prod.mk (bellAt store table 41) (Prod.mk none Sock.dunno)))))))) (Nomm.n11d 1936945012 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 12)) (Nomm.cons (Nomm.n1 (A 7889260)) (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 238) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 41).fol) (some (Prod.mk (bellAt store table 41) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.cons (Nomm.n0 1) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 239) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 41).fol) (some (Prod.mk (bellAt store table 41) (Prod.mk none Sock.dunno)))))))) (store.env 638))))
noncomputable def n1 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 12)) (Nomm.n1 (C (A 1936287860) (A 0))) n0)
noncomputable def n2 : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 12)) (Nomm.n1 (C (A 1701736302) (A 0))) n1)
noncomputable def x735 : Noun := link_no_info% C (C (C (A 1) (A 1752461154)) (C Pill.nh2af91fd6bf96 (C (A 8) (C (C (A 0) (A 1)) Pill.nh7eced90ac04a)))) (C (A 11) (C (C (A 1936945012) (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 12))))) (C (C (A 1) (A 7889260)) (C (C (A 8) (C (C (A 0) (A 1)) Pill.nh69fcae1317ce)) (C (A 8) (C (C (A 0) (A 1)) Pill.comp.hee3f3036228f))))))
noncomputable def x736 : Noun := link_no_info% C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 12)))) (C (C (A 1) (C (A 1701736302) (A 0))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 12)))) (C (C (A 1) (C (A 1936287860) (A 0))) (C (A 6) (C (C (A 3) (C (A 0) (A 12))) (C Pill.nhda8fbbcd91ce (C (A 6) (C (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 12)))) x735)))))))))

attribute [link_gen] n0 n1 n2

/-- The row of `s6/comp/$/soft-done/^0/$`. -/
noncomputable abbrev «s6/comp/$/soft-done/^0/$».row : Row := row0

theorem «s6/comp/$/soft-done/^0/$».row_at : table.get 0 = some «s6/comp/$/soft-done/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-done/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-done/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 6)) (Nomm.n0 30) (Nomm.n7 (Nomm.n10 30 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) Pill.comp.h176382a1f936)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 114687)))) (C (C (A 0) (A 30)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 382844) (C (A 0) (A 7)))) Pill.comp.h739c3c2c8e79)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) Pill.comp.hb95ee7f67978))))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 28) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno)))))) (Nomm.n10 6 (Nomm.n0 13) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno))))))

theorem «s6/comp/$/soft-done/^0/$».nomm_eq : nommOf store table «s6/comp/$/soft-done/^0/$».row.c = «s6/comp/$/soft-done/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-done/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-done/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-done/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-done/^0/$».row.f) = nommG lib gul t x «s6/comp/$/soft-done/^0/$».nomm :=
  «s6/comp/$/soft-done/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-done/^0/$».row_at row0_checked gul t hx

/-- the formula of row 0: s6/comp/$/soft-done/^0/$ -/
noncomputable def formula0 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 0) (A 30)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 30) (C (A 8) (C (C (A 9) (C (A 1406) (C (A 0) (A 7)))) Pill.comp.h9ec1dc9ce37c))) (C (A 10) (C (C (A 6) (C (A 0) (A 13))) (C (A 0) (A 1)))))))))))

@[link_gen] theorem bell0_formula : (bellAt store table 0).fol = formula0 := by kernel_rfl

/-- the formula of row 2: s6/comp/$/soft-emit/$ -/
noncomputable def formula2 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 114687)))) (C (C (A 0) (A 30)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 382844) (C (A 0) (A 7)))) Pill.comp.h739c3c2c8e79)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) Pill.comp.hb95ee7f67978))))))))

@[link_gen] theorem bell2_formula : (bellAt store table 2).fol = formula2 := by kernel_rfl

/-- The row of `s6/comp/$/soft-done`. -/
noncomputable abbrev «s6/comp/$/soft-done».row : Row := row1

theorem «s6/comp/$/soft-done».row_at : table.get 1 = some «s6/comp/$/soft-done».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-done`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-done».nomm : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n1 (A 1)))) (Nomm.n0 6) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1048575) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 7678) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 42).fol) (some (Prod.mk (bellAt store table 42) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 0) (A 30)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 30) (C (A 8) (C (C (A 9) (C (A 1406) (C (A 0) (A 7)))) Pill.comp.h9ec1dc9ce37c))) (C (A 10) (C (C (A 6) (C (A 0) (A 13))) (C (A 0) (A 1)))))))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno))))))))

theorem «s6/comp/$/soft-done».nomm_eq : nommOf store table «s6/comp/$/soft-done».row.c = «s6/comp/$/soft-done».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-done`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-done».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-done».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-done».row.f) = nommG lib gul t x «s6/comp/$/soft-done».nomm :=
  «s6/comp/$/soft-done».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-done».row_at row1_checked gul t hx

/-- the formula of row 1: s6/comp/$/soft-done -/
noncomputable def formula1 : Noun := (C (A 6) (C (C (A 9) (C (A 96234) (C (A 0) (A 1)))) (C (C (A 0) (A 6)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 1048575)))) (C (A 9) (C (A 174) (C (A 10) (C (C (A 6) (C (A 0) (A 7678))) (C (A 0) (A 2)))))))) (C (A 8) x71))))))

@[link_gen] theorem bell1_formula : (bellAt store table 1).fol = formula1 := by kernel_rfl

/-- the formula of row 42: s15/by/tap -/
noncomputable def formula42 : Noun := Pill.by.tap.arm

@[link_gen] theorem bell42_formula : (bellAt store table 42).fol = formula42 := by kernel_rfl

/-- The row of `row72/`. -/
noncomputable abbrev «row72/».row : Row := row72

theorem «row72/».row_at : table.get 72 = some «row72/».row := by kernel_rfl

/-- The nomm of `row72/`, as the dump has it. -/
noncomputable def «row72/».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) n2)

theorem «row72/».nomm_eq : nommOf store table «row72/».row.c = «row72/».nomm := by kernel_rfl

/-- **The first fact of `row72/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row72/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row72/».row.k x) :
    minkR lib gul t x (store.env «row72/».row.f) = nommG lib gul t x «row72/».nomm :=
  «row72/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row72/».row_at row72_checked gul t hx

/-- the formula of row 41: s6/need-to-ordered/$ -/
noncomputable def formula41 : Noun := (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) (C (A 7) (C (C (A 0) (A 1)) (C (A 6) x736)))))

@[link_gen] theorem bell41_formula : (bellAt store table 41).fol = formula41 := by kernel_rfl

/-- the formula of row 72: None -/
noncomputable def formula72 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 6) x736)))

@[link_gen] theorem bell72_formula : (bellAt store table 72).fol = formula72 := by kernel_rfl

end Gen.SoftDone
end Link
end Formalization
