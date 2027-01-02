import proofs.generated.Link.Ev.FirstFact.Defs

/-
The first fact of some arms of this table (`ARM.runs_nomm`): `+mink` on the arm's formula in the pill returns what the
Lean evaluator of nomm returns on the arm's nomm.  It follows from the row's check by the theorem of the checker.
Arms: s8/ev/last/$ s15/xeb/$ s8/ev/bat/$ s8/ev/built/$/^0/$+ s8/ev/built/$ s8/ev/get/$ s8/ev/has/$/^0/$+ s8/ev/has/$ s8/ev/slot/$/^0/$+ s8/ev/slot/$ s8/ev/shape/$ s8/ev/wide/$/^0/$+ s8/ev/wide/$ s8/ev/edit/$/^0/$+ s8/ev/edit/$ s8/chain-cape/$/^0/$/^0/$+ s8/chain-cape/$/^0/$+ s8/chain-cape/$+ s8/ev/code/$/^0/$+ s8/ev/code/$+ s8/ev/real/$ s8/ev/flag/$ s8/ev/cell/$ s8/ev/firm/$/^0/$+ s8/ev/firm/$ s8/ev/pure/$ s8/ev/jet/$/^0/$+ s8/ev/jet/$/^1/$+ s8/ev/jet/$+ s8/ev/peak/$ s8/ev/sock-of/$+ s8/ev/spring-of/$+ s8/ev-bat/$ s8/ev/go/$+ s8/ev/eval/$+ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.Ev

open Nock

open SkaModel

/-- The row of `row46/`. -/
noncomputable abbrev «row46/».row : Row := row46

theorem «row46/».row_at : table.get 46 = some «row46/».row := by kernel_rfl

/-- The nomm of `row46/`, as the dump has it. -/
noncomputable def «row46/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 99)) (Nomm.n0 60)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n10 30 (Nomm.n0 122) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 11).fol) (some (Prod.mk (bellAt store table 11) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 2097151) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.gth.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6845543) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 6) (Nomm.n1 (A 16777216))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 72).fol) (some (Prod.mk (bellAt store table 72) (Prod.mk none Sock.dunno)))))) (Nomm.n0 2) (Nomm.n4 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 2097151) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.add.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6579297) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 6) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 30 (Nomm.n0 251) (Nomm.n0 3)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 11).fol) (some (Prod.mk (bellAt store table 11) (Prod.mk none Sock.dunno))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 73).fol) (some (Prod.mk (bellAt store table 73) (Prod.mk none Sock.dunno))))))))) (Nomm.n1 (A 0)))

theorem «row46/».nomm_eq : nommOf store table «row46/».row.c = «row46/».nomm := by kernel_rfl

/-- **The first fact of `row46/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row46/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row46/».row.k x) :
    minkR lib gul t x (store.env «row46/».row.f) = nommG lib gul t x «row46/».nomm :=
  «row46/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row46/».row_at row46_checked gul t hx

/-- the formula of row 72: s16/gth/$ -/
noncomputable def formula72 : Noun := Pill.gth.battery

@[link_gen] theorem bell72_formula : (bellAt store table 72).fol = formula72 := by kernel_rfl

/-- the formula of row 73: s16/add/$ -/
noncomputable def formula73 : Noun := Pill.add.battery

@[link_gen] theorem bell73_formula : (bellAt store table 73).fol = formula73 := by kernel_rfl

/-- The row of `row47/`. -/
noncomputable abbrev «row47/».row : Row := row47

theorem «row47/».row_at : table.get 47 = some «row47/».row := by kernel_rfl

/-- The nomm of `row47/`, as the dump has it. -/
noncomputable def «row47/».nomm : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.n10 14 (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 14)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n0 14) (Nomm.n0 28)) (Nomm.n10 6 (Nomm.n0 12) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 3).fol) (some (Prod.mk (bellAt store table 3) (Prod.mk none Sock.dunno))))) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n7 (Nomm.n10 14 (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 14)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n0 14) (Nomm.n0 29)) (Nomm.n10 6 (Nomm.n0 13) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 3).fol) (some (Prod.mk (bellAt store table 3) (Prod.mk none Sock.dunno))))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))))

theorem «row47/».nomm_eq : nommOf store table «row47/».row.c = «row47/».nomm := by kernel_rfl

/-- **The first fact of `row47/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row47/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row47/».row.k x) :
    minkR lib gul t x (store.env «row47/».row.f) = nommG lib gul t x «row47/».nomm :=
  «row47/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row47/».row_at row47_checked gul t hx

end Gen.Ev
end Link
end Formalization
