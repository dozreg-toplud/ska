import proofs.generated.Link.Optimize.Checked
import proofs.Link.Checker.Attr

/-
The first fact of each arm of this table (`ARM.runs_nomm`): `+mink` on the arm's formula in the pill returns what the
Lean evaluator of nomm returns on the arm's nomm.  It follows from the row's check by the theorem of the checker.
Arms: s5/optimize-ssa/$/^0/$ s5/optimize-ssa/$ s5/finish-ssa/$ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.Optimize

open Nock

open SkaModel




/-- The row of `s5/optimize-ssa/$/^0/$`. -/
noncomputable abbrev «s5/optimize-ssa/$/^0/$».row : Row := row0

theorem «s5/optimize-ssa/$/^0/$».row_at : table.get 0 = some «s5/optimize-ssa/$/^0/$».row := by kernel_rfl

/-- The nomm of `s5/optimize-ssa/$/^0/$`, as the dump has it. -/
noncomputable def «s5/optimize-ssa/$/^0/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1701736302) (A 0)) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) x17)) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 8032816936773264222672089542767) (C (C (A 0) (A 65535)) (A 0)))) (Nomm.n0 1) (store.env 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 30) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 3).fol) (some (Prod.mk (bellAt store table 3) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 30 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.n6 (Nomm.n0 2) (Nomm.n7 (Nomm.n0 3) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno))))) (Nomm.n0 30))))))

theorem «s5/optimize-ssa/$/^0/$».nomm_eq : nommOf store table «s5/optimize-ssa/$/^0/$».row.c = «s5/optimize-ssa/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s5/optimize-ssa/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/optimize-ssa/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/optimize-ssa/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s5/optimize-ssa/$/^0/$».row.f) = nommG lib gul t x «s5/optimize-ssa/$/^0/$».nomm :=
  «s5/optimize-ssa/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/optimize-ssa/$/^0/$».row_at row0_checked gul t hx

/-- the formula of row 0: s5/optimize-ssa/$/^0/$ -/
noncomputable def formula0 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x18)))

@[link_gen] theorem bell0_formula : (bellAt store table 0).fol = formula0 := by kernel_rfl

/-- the formula of row 3: s5/optimize-once/$ -/
noncomputable def formula3 : Noun := (C (A 8) x17)

@[link_gen] theorem bell3_formula : (bellAt store table 3).fol = formula3 := by kernel_rfl

/-- The row of `s5/optimize-ssa/$`. -/
noncomputable abbrev «s5/optimize-ssa/$».row : Row := row1

theorem «s5/optimize-ssa/$».row_at : table.get 1 = some «s5/optimize-ssa/$».row := by kernel_rfl

/-- The nomm of `s5/optimize-ssa/$`, as the dump has it. -/
noncomputable def «s5/optimize-ssa/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x18)))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) (Prod.mk none Sock.dunno))))))

theorem «s5/optimize-ssa/$».nomm_eq : nommOf store table «s5/optimize-ssa/$».row.c = «s5/optimize-ssa/$».nomm := by kernel_rfl

/-- **The first fact of `s5/optimize-ssa/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/optimize-ssa/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/optimize-ssa/$».row.k x) :
    minkR lib gul t x (store.env «s5/optimize-ssa/$».row.f) = nommG lib gul t x «s5/optimize-ssa/$».nomm :=
  «s5/optimize-ssa/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/optimize-ssa/$».row_at row1_checked gul t hx

/-- the formula of row 1: s5/optimize-ssa/$ -/
noncomputable def formula1 : Noun := (C (A 8) (C (C (A 1) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x18)))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))

@[link_gen] theorem bell1_formula : (bellAt store table 1).fol = formula1 := by kernel_rfl

/-- The row of `s5/finish-ssa/$`. -/
noncomputable abbrev «s5/finish-ssa/$».row : Row := row2

theorem «s5/finish-ssa/$».row_at : table.get 2 = some «s5/finish-ssa/$».row := by kernel_rfl

/-- The nomm of `s5/finish-ssa/$`, as the dump has it. -/
noncomputable def «s5/finish-ssa/$».nomm : Nomm := (Nomm.n10 7 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 x28) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 9145409437426963021862074414963) (C (C (A 0) (A 65535)) (A 0)))) (Nomm.n0 1) (store.env 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 59) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 4).fol) (some (Prod.mk (bellAt store table 4) (Prod.mk none Sock.dunno)))))) (Nomm.n0 6))

theorem «s5/finish-ssa/$».nomm_eq : nommOf store table «s5/finish-ssa/$».row.c = «s5/finish-ssa/$».nomm := by kernel_rfl

/-- **The first fact of `s5/finish-ssa/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s5/finish-ssa/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s5/finish-ssa/$».row.k x) :
    minkR lib gul t x (store.env «s5/finish-ssa/$».row.f) = nommG lib gul t x «s5/finish-ssa/$».nomm :=
  «s5/finish-ssa/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s5/finish-ssa/$».row_at row2_checked gul t hx

/-- the formula of row 2: s5/finish-ssa/$ -/
noncomputable def formula2 : Noun := (C (A 10) (C (C (A 7) (C (A 8) (C (C (A 9) (C (A 2910) (C (A 0) (A 7)))) Pill.comp.h33e37faac32a))) (C (A 0) (A 6))))

@[link_gen] theorem bell2_formula : (bellAt store table 2).fol = formula2 := by kernel_rfl

/-- the formula of row 4: s5/switch-chains/$ -/
noncomputable def formula4 : Noun := x28

@[link_gen] theorem bell4_formula : (bellAt store table 4).fol = formula4 := by kernel_rfl

end Gen.Optimize
end Link
end Formalization
