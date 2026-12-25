import proofs.generated.Link.RunShape.FirstFact.Defs

/-
The first fact of some arms of this table (`ARM.runs_nomm`): `+mink` on the arm's formula in the pill returns what the
Lean evaluator of nomm returns on the arm's nomm.  It follows from the row's check by the theorem of the checker.
Arms: s7/need-ordered/$ s15/set/$/^0/$+ s6/sure-ordered/$ s6/laze-way/$+ s6/laze-ent/$ s6/look-ord/$/^0/$/^0/$+ s6/look-ord/$/^0/$+ s6/looks/$ s6/look-ord/$+ s6/uni-need-ord/$+ s6/laze-want/$/^0/$ s6/laze-want/$ s6/lax-ord/$ s6/lay-join/$ s6/lay-slot/$ s6/lay-edit/$ s6/comp/$/lay-of/$ s6/movable/$ s6/comp/$/laze-soft-ok/$/^0/$ s6/comp/$/laze-soft-ok/$ s6/comp/$/laze-lerf/$ s8/safe-nomm/$ s8/safe-fol-fol/$ s6/none-equivalent/$+ s6/comp/$/laze-none-equivalent/$+ s6/comp/$/split-sure/$/^0/$ s6/comp/$/laze-split-sure/$ s6/comp/$/ent-if/$ s6/comp/$/laze-split/$/^0/$ s6/comp/$/laze-split/$ s6/comp/$/ent-ne/$ s6/comp/$/laze-copy/$/^1/$ s6/comp/$/laze-copy/$/^3/$ s6/comp/$/laze-copy/$ s6/comp/$/laze-from-sure/$/^2/$ s6/comp/$/laze-from-sure/$+ s6/comp/$/laze-from/$/^0/$+ s6/comp/$/laze-from/$ s6/gep/$ s6/comp/$/laze-into-sure/$/^0/$ s6/comp/$/laze-into-sure/$/^1/$/^0/$ s6/comp/$/laze-into-sure/$/^1/$ s6/comp/$/laze-into-sure/$ s6/comp/$/laze-into/$/^0/$ s6/comp/$/laze-into/$ s6/hinted/$+ s6/comp/$/laze-past/$ s6/sure-at/$ s6/need-soft/$ s6/need-ord-edit/$ s6/sound-far/$+ s6/comp/$/sound/$ s6/comp/$/laze-past-if/$ s6/comp/$/side/$ s6/comp/$/laze-bound/$ s6/comp/$/laze-side/$ s6/comp/$/laze-sect/$ s8/eval-finalized/$/^0/have/$/^0/$ s8/eval-finalized/$/^0/have/$ s8/eval-finalized/$/^0/$ s8/eval-finalized/$ s6/comp/$/mean-konst/$ s6/comp/$/callee-need/$ s6/comp/$/callee-sure/$ s6/comp/$/run-shape/$ s6/comp/$/cell-sound/$ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.RunShape

open Nock

open SkaModel

/-- The row of `row82/`. -/
noncomputable abbrev «row82/».row : Row := row82

theorem «row82/».row_at : table.get 82 = some «row82/».row := by kernel_rfl

/-- The nomm of `row82/`, as the dump has it. -/
noncomputable def «row82/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 6)) (Nomm.n1 (A 0)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 133).fol) (some (Prod.mk (bellAt store table 133) (Prod.mk none Sock.dunno)))))))

theorem «row82/».nomm_eq : nommOf store table «row82/».row.c = «row82/».nomm := by kernel_rfl

/-- **The first fact of `row82/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row82/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row82/».row.k x) :
    minkR lib gul t x (store.env «row82/».row.f) = nommG lib gul t x «row82/».nomm :=
  «row82/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row82/».row_at row82_checked gul t hx

/-- the formula of row 133: s15/in/apt -/
noncomputable def formula133 : Noun := (C (A 7) (C (C (A 7) (C (C (A 8) (C (C (A 1) (C (A 0) (A 0))) (C (C (A 1) (C (A 6) x423)) (C (A 0) (A 1))))) (C (A 11) (C (C (A 1953718630) (C (A 1) (C (A 7630945) (C (C (A 0) (A 7)) (A 0))))) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))

@[link_gen] theorem bell133_formula : (bellAt store table 133).fol = formula133 := by kernel_rfl

/-- The row of `row83/`. -/
noncomputable abbrev «row83/».row : Row := row83

theorem «row83/».row_at : table.get 83 = some «row83/».row := by kernel_rfl

/-- The nomm of `row83/`, as the dump has it. -/
noncomputable def «row83/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row83/».nomm_eq : nommOf store table «row83/».row.c = «row83/».nomm := by kernel_rfl

/-- **The first fact of `row83/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row83/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row83/».row.k x) :
    minkR lib gul t x (store.env «row83/».row.f) = nommG lib gul t x «row83/».nomm :=
  «row83/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row83/».row_at row83_checked gul t hx

/-- The row of `row84/`. -/
noncomputable abbrev «row84/».row : Row := row84

theorem «row84/».row_at : table.get 84 = some «row84/».row := by kernel_rfl

/-- The nomm of `row84/`, as the dump has it. -/
noncomputable def «row84/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row84/».nomm_eq : nommOf store table «row84/».row.c = «row84/».nomm := by kernel_rfl

/-- **The first fact of `row84/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row84/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row84/».row.k x) :
    minkR lib gul t x (store.env «row84/».row.f) = nommG lib gul t x «row84/».nomm :=
  «row84/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row84/».row_at row84_checked gul t hx

/-- The row of `row85/`. -/
noncomputable abbrev «row85/».row : Row := row85

theorem «row85/».row_at : table.get 85 = some «row85/».row := by kernel_rfl

/-- The nomm of `row85/`, as the dump has it. -/
noncomputable def «row85/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row85/».nomm_eq : nommOf store table «row85/».row.c = «row85/».nomm := by kernel_rfl

/-- **The first fact of `row85/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row85/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row85/».row.k x) :
    minkR lib gul t x (store.env «row85/».row.f) = nommG lib gul t x «row85/».nomm :=
  «row85/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row85/».row_at row85_checked gul t hx

/-- The row of `row86/`. -/
noncomputable abbrev «row86/».row : Row := row86

theorem «row86/».row_at : table.get 86 = some «row86/».row := by kernel_rfl

/-- The nomm of `row86/`, as the dump has it. -/
noncomputable def «row86/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row86/».nomm_eq : nommOf store table «row86/».row.c = «row86/».nomm := by kernel_rfl

/-- **The first fact of `row86/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row86/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row86/».row.k x) :
    minkR lib gul t x (store.env «row86/».row.f) = nommG lib gul t x «row86/».nomm :=
  «row86/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row86/».row_at row86_checked gul t hx

/-- The row of `row134/`. -/
noncomputable abbrev «row134/».row : Row := row134

theorem «row134/».row_at : table.get 134 = some «row134/».row := by kernel_rfl

/-- The nomm of `row134/`, as the dump has it. -/
noncomputable def «row134/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.cons (Nomm.n0 14) (Nomm.n1 (C (A 0) (A 0)))) n626)

theorem «row134/».nomm_eq : nommOf store table «row134/».row.c = «row134/».nomm := by kernel_rfl

/-- **The first fact of `row134/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row134/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row134/».row.k x) :
    minkR lib gul t x (store.env «row134/».row.f) = nommG lib gul t x «row134/».nomm :=
  «row134/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row134/».row_at row134_checked gul t hx

/-- the formula of row 134: None -/
noncomputable def formula134 : Noun := Pill.in.put.loop

@[link_gen] theorem bell134_formula : (bellAt store table 134).fol = formula134 := by kernel_rfl

/-- the formula of row 181: s15/gor/$ -/
noncomputable def formula181 : Noun := Pill.gor.battery

@[link_gen] theorem bell181_formula : (bellAt store table 181).fol = formula181 := by kernel_rfl

/-- the formula of row 182: s15/mor/$ -/
noncomputable def formula182 : Noun := Pill.mor.battery

@[link_gen] theorem bell182_formula : (bellAt store table 182).fol = formula182 := by kernel_rfl

/-- The row of `row135/`. -/
noncomputable abbrev «row135/».row : Row := row135

theorem «row135/».row_at : table.get 135 = some «row135/».row := by kernel_rfl

/-- The nomm of `row135/`, as the dump has it. -/
noncomputable def «row135/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n0 14) (Nomm.n0 248)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 505) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 6))))) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.gor.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7499623) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 30) (Nomm.n0 504)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 181).fol) (some (Prod.mk (bellAt store table 181) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.n10 62 (Nomm.n0 250) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 135).fol) (some (Prod.mk (bellAt store table 135) (Prod.mk none Sock.dunno))))) (Nomm.n7 (Nomm.n10 62 (Nomm.n0 251) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 135).fol) (some (Prod.mk (bellAt store table 135) (Prod.mk none Sock.dunno))))))))

theorem «row135/».nomm_eq : nommOf store table «row135/».row.c = «row135/».nomm := by kernel_rfl

/-- **The first fact of `row135/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row135/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row135/».row.k x) :
    minkR lib gul t x (store.env «row135/».row.f) = nommG lib gul t x «row135/».nomm :=
  «row135/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row135/».row_at row135_checked gul t hx

/-- the formula of row 135: None -/
noncomputable def formula135 : Noun := Pill.by.get.loop

@[link_gen] theorem bell135_formula : (bellAt store table 135).fol = formula135 := by kernel_rfl

end Gen.RunShape
end Link
end Formalization
