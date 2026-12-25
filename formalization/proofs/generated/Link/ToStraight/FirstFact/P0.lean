import proofs.generated.Link.ToStraight.FirstFact.Defs

/-
The first fact of some arms of this table (`ARM.runs_nomm`): `+mink` on the arm's formula in the pill returns what the
Lean evaluator of nomm returns on the arm's nomm.  It follows from the row's check by the theorem of the checker.
Arms: s6/comp/$/to-straight/$/^3/rer/$ s6/comp/$/to-straight/$/^3/chase/$/^0/$ s6/comp/$/to-straight/$/^3/chase/$ s6/comp/$/to-straight/$/^3/rewrite-par/$/^0/$ s6/comp/$/to-straight/$/^3/rewrite-par/$+ s6/comp/$/to-straight/$/^3/rewrite-args/$/^gate/$ s6/comp/$/to-straight/$/^3/rewrite-args/$+ s6/comp/$/to-straight/$/^3/rewrite-op/$ s7/pole/$+ s6/comp/$/to-straight/$/^3/rewrite-body/$/^0/$ s6/comp/$/to-straight/$/^3/rewrite-body/$+ s6/comp/$/to-straight/$/^3/rewrite-hop/$ s6/comp/$/to-straight/$/^3/rewrite-jump/$ s6/comp/$/to-straight/$/^3/rewrite-fin/$ s6/comp/$/to-straight/$/^0/$ s6/comp/$/to-straight/$/^1/$ s6/comp/$/to-straight/$/^2/$ s7/map-regs/$/$/^1/$+ s7/map-regs/$/$+ s6/comp/$/to-straight/$/^3/chase-fin/$/^0/$ s6/comp/$/to-straight/$/^3/chase-fin/$+ s6/comp/$/to-straight/$/^3/rewrite-input/$/^0/$ s6/comp/$/to-straight/$/^3/rewrite-input/$+ s6/comp/$/to-straight/$/^3/$/^0/$+ s6/comp/$/to-straight/$/^3/$/^gate/$+ s6/count-args/$ s6/comp/$/flatten-need/$ s7/termin/$+ s7/blob/$+ s15/map/$/^0/$+ s6/comp/$/to-straight/$/^3/$+ s6/comp/$/to-straight/$+ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.ToStraight

open Nock

open SkaModel

/-- The row of `s6/comp/$/to-straight/$/^3/rer/$`. -/
noncomputable abbrev «s6/comp/$/to-straight/$/^3/rer/$».row : Row := row0

theorem «s6/comp/$/to-straight/$/^3/rer/$».row_at : table.get 0 = some «s6/comp/$/to-straight/$/^3/rer/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/to-straight/$/^3/rer/$`, as the dump has it. -/
noncomputable def «s6/comp/$/to-straight/$/^3/rer/$».nomm : Nomm := (Nomm.n7 (Nomm.n10 6 (Nomm.n6 (Nomm.n0 4094) (Nomm.n7 (Nomm.cons (Nomm.n0 8190) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 14).fol) (some (Prod.mk (bellAt store table 14) none))))) (Nomm.n0 6)) (Nomm.n0 1)) n3)

theorem «s6/comp/$/to-straight/$/^3/rer/$».nomm_eq : nommOf store table «s6/comp/$/to-straight/$/^3/rer/$».row.c = «s6/comp/$/to-straight/$/^3/rer/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/to-straight/$/^3/rer/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/to-straight/$/^3/rer/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/to-straight/$/^3/rer/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/to-straight/$/^3/rer/$».row.f) = nommG lib gul t x «s6/comp/$/to-straight/$/^3/rer/$».nomm :=
  «s6/comp/$/to-straight/$/^3/rer/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/to-straight/$/^3/rer/$».row_at row0_checked gul t hx

/-- the formula of row 0: s6/comp/$/to-straight/$/^3/rer/$ -/
noncomputable def formula0 : Noun := (C (A 7) (C (C (A 10) (C (C (A 6) (C (A 6) (C (C (A 0) (A 4094)) (C (C (A 8) (C (C (A 0) (A 8190)) Pill.comp.hc5808a113229)) (C (A 0) (A 6)))))) (C (A 0) (A 1)))) (C (A 6) (C (C (A 0) (A 254)) x506))))

@[link_gen] theorem bell0_formula : (bellAt store table 0).fol = formula0 := by kernel_rfl

/-- the formula of row 14: s6/comp/$/to-straight/$/^0/$ -/
noncomputable def formula14 : Noun := (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 33554431)))) (C (A 9) (C (A 764) (C (A 10) (C (C (A 6) (C (A 0) (A 65406))) (C (A 0) (A 2)))))))) Pill.comp.hc5808a113229)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C (C (A 0) (A 14)) (C (A 0) (A 10)))))))

@[link_gen] theorem bell14_formula : (bellAt store table 14).fol = formula14 := by kernel_rfl

/-- the formula of row 16: s6/comp/$/to-straight/$/^2/$ -/
noncomputable def formula16 : Noun := (C (A 6) x508)

@[link_gen] theorem bell16_formula : (bellAt store table 16).fol = formula16 := by kernel_rfl

/-- the formula of row 37: None -/
noncomputable def formula37 : Noun := Pill.by.put.battery

@[link_gen] theorem bell37_formula : (bellAt store table 37).fol = formula37 := by kernel_rfl

/-- the formula of row 55: None -/
noncomputable def formula55 : Noun := Pill.by.get.battery

@[link_gen] theorem bell55_formula : (bellAt store table 55).fol = formula55 := by kernel_rfl

/-- The row of `s6/comp/$/to-straight/$/^3/chase/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/to-straight/$/^3/chase/$/^0/$».row : Row := row1

theorem «s6/comp/$/to-straight/$/^3/chase/$/^0/$».row_at : table.get 1 = some «s6/comp/$/to-straight/$/^3/chase/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/to-straight/$/^3/chase/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/to-straight/$/^3/chase/$/^0/$».nomm : Nomm := (Nomm.n7 n10 n11)

theorem «s6/comp/$/to-straight/$/^3/chase/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/to-straight/$/^3/chase/$/^0/$».row.c = «s6/comp/$/to-straight/$/^3/chase/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/to-straight/$/^3/chase/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/to-straight/$/^3/chase/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/to-straight/$/^3/chase/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/to-straight/$/^3/chase/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/to-straight/$/^3/chase/$/^0/$».nomm :=
  «s6/comp/$/to-straight/$/^3/chase/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/to-straight/$/^3/chase/$/^0/$».row_at row1_checked gul t hx

/-- the formula of row 1: s6/comp/$/to-straight/$/^3/chase/$/^0/$ -/
noncomputable def formula1 : Noun := (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 68719476735)))) (C (A 9) (C (A 701) (C (A 10) (C (C (A 6) (C (A 0) (A 65534))) (C (A 0) (A 2)))))))) Pill.comp.hd5a26f548382)) (C (A 6) x510)))

@[link_gen] theorem bell1_formula : (bellAt store table 1).fol = formula1 := by kernel_rfl

/-- the formula of row 36: None -/
noncomputable def formula36 : Noun := Pill.by.got.battery

@[link_gen] theorem bell36_formula : (bellAt store table 36).fol = formula36 := by kernel_rfl

/-- The row of `s6/comp/$/to-straight/$/^3/chase/$`. -/
noncomputable abbrev «s6/comp/$/to-straight/$/^3/chase/$».row : Row := row2

theorem «s6/comp/$/to-straight/$/^3/chase/$».row_at : table.get 2 = some «s6/comp/$/to-straight/$/^3/chase/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/to-straight/$/^3/chase/$`, as the dump has it. -/
noncomputable def «s6/comp/$/to-straight/$/^3/chase/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 68719476735)))) (C (A 9) (C (A 701) (C (A 10) (C (C (A 6) (C (A 0) (A 65534))) (C (A 0) (A 2)))))))) Pill.comp.hd5a26f548382)) (C (A 6) x510)))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 1).fol) (some (Prod.mk (bellAt store table 1) none)))))

theorem «s6/comp/$/to-straight/$/^3/chase/$».nomm_eq : nommOf store table «s6/comp/$/to-straight/$/^3/chase/$».row.c = «s6/comp/$/to-straight/$/^3/chase/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/to-straight/$/^3/chase/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/to-straight/$/^3/chase/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/to-straight/$/^3/chase/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/to-straight/$/^3/chase/$».row.f) = nommG lib gul t x «s6/comp/$/to-straight/$/^3/chase/$».nomm :=
  «s6/comp/$/to-straight/$/^3/chase/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/to-straight/$/^3/chase/$».row_at row2_checked gul t hx

/-- the formula of row 2: s6/comp/$/to-straight/$/^3/chase/$ -/
noncomputable def formula2 : Noun := (C (A 8) (C (C (A 1) (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 68719476735)))) (C (A 9) (C (A 701) (C (A 10) (C (C (A 6) (C (A 0) (A 65534))) (C (A 0) (A 2)))))))) Pill.comp.hd5a26f548382)) (C (A 6) x510)))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))

@[link_gen] theorem bell2_formula : (bellAt store table 2).fol = formula2 := by kernel_rfl

/-- The row of `s6/comp/$/to-straight/$/^3/rewrite-par/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/to-straight/$/^3/rewrite-par/$/^0/$».row : Row := row3

theorem «s6/comp/$/to-straight/$/^3/rewrite-par/$/^0/$».row_at : table.get 3 = some «s6/comp/$/to-straight/$/^3/rewrite-par/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/to-straight/$/^3/rewrite-par/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/to-straight/$/^3/rewrite-par/$/^0/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n10 6 (Nomm.n0 13) (Nomm.n0 31)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 7) (C (C (A 10) (C (C (A 6) (C (A 6) (C (C (A 0) (A 4094)) (C (C (A 8) (C (C (A 0) (A 8190)) Pill.comp.hc5808a113229)) (C (A 0) (A 6)))))) (C (A 0) (A 1)))) (C (A 6) (C (C (A 0) (A 254)) x506))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 28) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) none)))))

theorem «s6/comp/$/to-straight/$/^3/rewrite-par/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/to-straight/$/^3/rewrite-par/$/^0/$».row.c = «s6/comp/$/to-straight/$/^3/rewrite-par/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/to-straight/$/^3/rewrite-par/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/to-straight/$/^3/rewrite-par/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/to-straight/$/^3/rewrite-par/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/to-straight/$/^3/rewrite-par/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/to-straight/$/^3/rewrite-par/$/^0/$».nomm :=
  «s6/comp/$/to-straight/$/^3/rewrite-par/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/to-straight/$/^3/rewrite-par/$/^0/$».row_at row3_checked gul t hx

/-- the formula of row 3: s6/comp/$/to-straight/$/^3/rewrite-par/$/^0/$ -/
noncomputable def formula3 : Noun := (C (A 8) (C (C (A 9) (C (A 20) (C (A 10) (C (C (A 6) (C (A 0) (A 13))) (C (A 0) (A 31)))))) Pill.comp.h9ec1dc9ce37c))

@[link_gen] theorem bell3_formula : (bellAt store table 3).fol = formula3 := by kernel_rfl

/-- The row of `s6/comp/$/to-straight/$/^3/rewrite-par/$`. -/
noncomputable abbrev «s6/comp/$/to-straight/$/^3/rewrite-par/$».row : Row := row4

theorem «s6/comp/$/to-straight/$/^3/rewrite-par/$».row_at : table.get 4 = some «s6/comp/$/to-straight/$/^3/rewrite-par/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/to-straight/$/^3/rewrite-par/$`, as the dump has it. -/
noncomputable def «s6/comp/$/to-straight/$/^3/rewrite-par/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 6)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 30)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 34359738367) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 51).fol) (some (Prod.mk (bellAt store table 51) none)))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 14) (Nomm.cons (Nomm.n0 62) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 30)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 20) (C (A 10) (C (C (A 6) (C (A 0) (A 13))) (C (A 0) (A 31)))))) Pill.comp.h9ec1dc9ce37c))) (Nomm.n0 1)))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 52).fol) (some (Prod.mk (bellAt store table 52) none))))))

theorem «s6/comp/$/to-straight/$/^3/rewrite-par/$».nomm_eq : nommOf store table «s6/comp/$/to-straight/$/^3/rewrite-par/$».row.c = «s6/comp/$/to-straight/$/^3/rewrite-par/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/to-straight/$/^3/rewrite-par/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/to-straight/$/^3/rewrite-par/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/to-straight/$/^3/rewrite-par/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/to-straight/$/^3/rewrite-par/$».row.f) = nommG lib gul t x «s6/comp/$/to-straight/$/^3/rewrite-par/$».nomm :=
  «s6/comp/$/to-straight/$/^3/rewrite-par/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/to-straight/$/^3/rewrite-par/$».row_at row4_checked gul t hx

/-- the formula of row 4: s6/comp/$/to-straight/$/^3/rewrite-par/$ -/
noncomputable def formula4 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (C (A 1) (A 0)) (C (A 0) (A 30))) (C (A 8) (C (C (A 9) (C (A 100122619) (C (A 0) (A 34359738367)))) (C (A 9) (C (A 2) x511)))))))

@[link_gen] theorem bell4_formula : (bellAt store table 4).fol = formula4 := by kernel_rfl

/-- the formula of row 51: s15/spin -/
noncomputable def formula51 : Noun := Pill.spin.arm

@[link_gen] theorem bell51_formula : (bellAt store table 51).fol = formula51 := by kernel_rfl

/-- the formula of row 52: s15/spin/$ -/
noncomputable def formula52 : Noun := Pill.spin.battery

@[link_gen] theorem bell52_formula : (bellAt store table 52).fol = formula52 := by kernel_rfl

/-- The row of `s6/comp/$/to-straight/$/^3/rewrite-args/$/^gate/$`. -/
noncomputable abbrev «s6/comp/$/to-straight/$/^3/rewrite-args/$/^gate/$».row : Row := row5

theorem «s6/comp/$/to-straight/$/^3/rewrite-args/$/^gate/$».row_at : table.get 5 = some «s6/comp/$/to-straight/$/^3/rewrite-args/$/^gate/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/to-straight/$/^3/rewrite-args/$/^gate/$`, as the dump has it. -/
noncomputable def «s6/comp/$/to-straight/$/^3/rewrite-args/$/^gate/$».nomm : Nomm := (Nomm.n7 (Nomm.n10 126 (Nomm.n0 13) (Nomm.n0 1)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 12)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 126)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 31) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 7) (C (C (A 10) (C (C (A 6) (C (A 6) (C (C (A 0) (A 4094)) (C (C (A 8) (C (C (A 0) (A 8190)) Pill.comp.hc5808a113229)) (C (A 0) (A 6)))))) (C (A 0) (A 1)))) (C (A 6) (C (C (A 0) (A 254)) x506))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 57) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) none)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 254 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.cons (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 2)) (Nomm.n0 254))))))))

theorem «s6/comp/$/to-straight/$/^3/rewrite-args/$/^gate/$».nomm_eq : nommOf store table «s6/comp/$/to-straight/$/^3/rewrite-args/$/^gate/$».row.c = «s6/comp/$/to-straight/$/^3/rewrite-args/$/^gate/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/to-straight/$/^3/rewrite-args/$/^gate/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/to-straight/$/^3/rewrite-args/$/^gate/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/to-straight/$/^3/rewrite-args/$/^gate/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/to-straight/$/^3/rewrite-args/$/^gate/$».row.f) = nommG lib gul t x «s6/comp/$/to-straight/$/^3/rewrite-args/$/^gate/$».nomm :=
  «s6/comp/$/to-straight/$/^3/rewrite-args/$/^gate/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/to-straight/$/^3/rewrite-args/$/^gate/$».row_at row5_checked gul t hx

/-- the formula of row 5: s6/comp/$/to-straight/$/^3/rewrite-args/$/^gate/$ -/
noncomputable def formula5 : Noun := (C (A 7) (C (C (A 10) (C (C (A 126) (C (A 0) (A 13))) (C (A 0) (A 1)))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) (C (C (C (A 1) (A 0)) (C (A 0) (A 126))) (C (A 7) x512))))))

@[link_gen] theorem bell5_formula : (bellAt store table 5).fol = formula5 := by kernel_rfl

/-- The row of `s6/comp/$/to-straight/$/^3/rewrite-args/$`. -/
noncomputable abbrev «s6/comp/$/to-straight/$/^3/rewrite-args/$».row : Row := row6

theorem «s6/comp/$/to-straight/$/^3/rewrite-args/$».row_at : table.get 6 = some «s6/comp/$/to-straight/$/^3/rewrite-args/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/to-straight/$/^3/rewrite-args/$`, as the dump has it. -/
noncomputable def «s6/comp/$/to-straight/$/^3/rewrite-args/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 12)) (Nomm.cons (Nomm.n0 6) (Nomm.n0 30)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 34359738367) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 51).fol) (some (Prod.mk (bellAt store table 51) none)))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 28) (Nomm.cons (Nomm.n0 62) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 68719476735) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.nh0475cec5e96d) (Nomm.n0 1))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nhf29e82310efc (C (A 8) (C (C (A 0) (A 30)) Pill.comp.h71fd9e0501bb))) Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))) (C (A 0) (A 1)))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 40415) (C (A 0) (A 34359738367)))) Pill.nhca755767c4e0)) Pill.comp.hbc3df32630ef))) (Nomm.n0 1)))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nhf29e82310efc (C (A 8) (C (C (A 0) (A 30)) Pill.comp.h71fd9e0501bb))) Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))) (Nomm.n0 1)))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 50).fol) (some (Prod.mk (bellAt store table 50) none))))) (Nomm.n0 30)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 7) (C (C (A 10) (C (C (A 126) (C (A 0) (A 13))) (C (A 0) (A 1)))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) (C (C (C (A 1) (A 0)) (C (A 0) (A 126))) (C (A 7) x512))))))) (Nomm.n0 1)))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 53).fol) (some (Prod.mk (bellAt store table 53) none)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 62 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.cons (Nomm.n10 2 (Nomm.n0 2) (Nomm.n0 14)) (Nomm.n0 62)))))))

theorem «s6/comp/$/to-straight/$/^3/rewrite-args/$».nomm_eq : nommOf store table «s6/comp/$/to-straight/$/^3/rewrite-args/$».row.c = «s6/comp/$/to-straight/$/^3/rewrite-args/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/to-straight/$/^3/rewrite-args/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/to-straight/$/^3/rewrite-args/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/to-straight/$/^3/rewrite-args/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/to-straight/$/^3/rewrite-args/$».row.f) = nommG lib gul t x «s6/comp/$/to-straight/$/^3/rewrite-args/$».nomm :=
  «s6/comp/$/to-straight/$/^3/rewrite-args/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/to-straight/$/^3/rewrite-args/$».row_at row6_checked gul t hx

/-- the formula of row 6: s6/comp/$/to-straight/$/^3/rewrite-args/$ -/
noncomputable def formula6 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) (C (C (C (A 0) (A 6)) (C (A 0) (A 30))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x515))))))

@[link_gen] theorem bell6_formula : (bellAt store table 6).fol = formula6 := by kernel_rfl

/-- the formula of row 50: None -/
noncomputable def formula50 : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nhf29e82310efc (C (A 8) (C (C (A 0) (A 30)) Pill.comp.h71fd9e0501bb))) Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell50_formula : (bellAt store table 50).fol = formula50 := by kernel_rfl

/-- the formula of row 53: s15/spin/$ -/
noncomputable def formula53 : Noun := Pill.spin.battery

@[link_gen] theorem bell53_formula : (bellAt store table 53).fol = formula53 := by kernel_rfl

/-- The row of `s6/comp/$/to-straight/$/^3/rewrite-op/$`. -/
noncomputable abbrev «s6/comp/$/to-straight/$/^3/rewrite-op/$».row : Row := row7

theorem «s6/comp/$/to-straight/$/^3/rewrite-op/$».row_at : table.get 7 = some «s6/comp/$/to-straight/$/^3/rewrite-op/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/to-straight/$/^3/rewrite-op/$`, as the dump has it. -/
noncomputable def «s6/comp/$/to-straight/$/^3/rewrite-op/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7171433)) (Nomm.n0 12)) n18 n67)

theorem «s6/comp/$/to-straight/$/^3/rewrite-op/$».nomm_eq : nommOf store table «s6/comp/$/to-straight/$/^3/rewrite-op/$».row.c = «s6/comp/$/to-straight/$/^3/rewrite-op/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/to-straight/$/^3/rewrite-op/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/to-straight/$/^3/rewrite-op/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/to-straight/$/^3/rewrite-op/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/to-straight/$/^3/rewrite-op/$».row.f) = nommG lib gul t x «s6/comp/$/to-straight/$/^3/rewrite-op/$».nomm :=
  «s6/comp/$/to-straight/$/^3/rewrite-op/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/to-straight/$/^3/rewrite-op/$».row_at row7_checked gul t hx

/-- the formula of row 7: s6/comp/$/to-straight/$/^3/rewrite-op/$ -/
noncomputable def formula7 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 7171433)) (C (A 0) (A 12)))) x523))

@[link_gen] theorem bell7_formula : (bellAt store table 7).fol = formula7 := by kernel_rfl

end Gen.ToStraight
end Link
end Formalization
