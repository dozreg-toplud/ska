import proofs.generated.Link.Ovum.Checked
import proofs.Link.Checker.Attr

/-
The first fact of each arm of this table (`ARM.runs_nomm`): `+mink` on the arm's formula in the pill returns what the
Lean evaluator of nomm returns on the arm's nomm.  It follows from the row's check by the theorem of the checker.
Arms: s4/validate-ovum/$+ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.Ovum

open Nock

open SkaModel

noncomputable def n0 : Nomm := (Nomm.cons (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n0 0) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1937007978)) (Nomm.n0 12)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1819047270)) (Nomm.n0 12)) (Nomm.n1 (A 0)) (Nomm.n5 (Nomm.n1 (A 1953718630)) (Nomm.n0 12)))) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1953718630) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1819047270)) (C (A 0) (A 12)))) (C (C Pill.nh75570e3b7b16 (C (C (A 0) (A 26)) (C (C (A 0) (A 54)) (C (A 0) (A 55))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1937007978)) (C (A 0) (A 12)))) x11))))) Pill.comp.hbc3df32630ef))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 1).fol) (some (Prod.mk (bellAt store table 1) (Prod.mk none Sock.dunno)))))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701996900)) (Nomm.n0 12)) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701996900)) (Nomm.n0 12)) (Nomm.n6 (Nomm.n3 (Nomm.n0 13)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 27)) (Nomm.n1 (A 0)) (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 27))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n10 6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 6) (C Pill.nh4c108981eb0c (C (C (C (C (A 8) (C (C (A 9) (C (A 84) (C (A 0) (A 7)))) Pill.comp.hdefe7ce3038e)) (C (A 0) (A 25))) (C (A 0) (A 13))) (C (A 0) (A 0))))) Pill.comp.hbc3df32630ef))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 58) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 2).fol) (some (Prod.mk (bellAt store table 2) (Prod.mk none Sock.dunno)))))) (Nomm.n0 6)) (Nomm.n0 0)) (Nomm.n11d 1936945012 (Nomm.n1 (A 0)) (Nomm.n0 0) (store.env 1))))) (Nomm.n0 1))

attribute [link_gen] n0

/-- The row of `s4/validate-ovum/$`. -/
noncomputable abbrev «s4/validate-ovum/$».row : Row := row0

theorem «s4/validate-ovum/$».row_at : table.get 0 = some «s4/validate-ovum/$».row := by kernel_rfl

/-- The nomm of `s4/validate-ovum/$`, as the dump has it. -/
noncomputable def «s4/validate-ovum/$».nomm : Nomm := (Nomm.n7 n0 (Nomm.n7 (Nomm.cons (Nomm.n5 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n0 1)) (Nomm.n0 6)))

theorem «s4/validate-ovum/$».nomm_eq : nommOf store table «s4/validate-ovum/$».row.c = «s4/validate-ovum/$».nomm := by kernel_rfl

/-- **The first fact of `s4/validate-ovum/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s4/validate-ovum/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s4/validate-ovum/$».row.k x) :
    minkR lib gul t x (store.env «s4/validate-ovum/$».row.f) = nommG lib gul t x «s4/validate-ovum/$».nomm :=
  «s4/validate-ovum/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s4/validate-ovum/$».row_at row0_checked gul t hx

/-- the formula of row 0: s4/validate-ovum/$ -/
noncomputable def formula0 : Noun := (C (A 8) (C (C (A 6) (C Pill.comp.ha5658211f050 (C (C (A 0) (A 0)) (C (A 6) x3)))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell0_formula : (bellAt store table 0).fol = formula0 := by kernel_rfl

/-- the formula of row 1: s4/ovum/$ -/
noncomputable def formula1 : Noun := (C (A 8) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1819047270)) (C (A 0) (A 12)))) (C (C Pill.nh75570e3b7b16 (C (C (A 0) (A 26)) (C (C (A 0) (A 54)) (C (A 0) (A 55))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1937007978)) (C (A 0) (A 12)))) x11))))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell1_formula : (bellAt store table 1).fol = formula1 := by kernel_rfl

/-- the formula of row 2: s4/validate-bell/$ -/
noncomputable def formula2 : Noun := (C (A 8) (C (C (A 6) (C Pill.nh4c108981eb0c (C (C (C (C (A 8) (C (C (A 9) (C (A 84) (C (A 0) (A 7)))) Pill.comp.hdefe7ce3038e)) (C (A 0) (A 25))) (C (A 0) (A 13))) (C (A 0) (A 0))))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell2_formula : (bellAt store table 2).fol = formula2 := by kernel_rfl

end Gen.Ovum
end Link
end Formalization
