import proofs.generated.Link.RunTrap.FirstFact.Defs

/-
The first fact of some arms of this table (`ARM.runs_nomm`): `+mink` on the arm's formula in the pill returns what the
Lean evaluator of nomm returns on the arm's nomm.  It follows from the row's check by the theorem of the checker.
Arms: s6/comp/$/add-ops/$ s6/comp/$/emir/$ s6/comp/$/emit/$ s6/comp/$/bomb/$ s6/comp/$/callee-compiled/$ s6/comp/$/callee-need/$ s6/comp/$/callee-sure/$ s6/scc-of/$ s6/compile-scc-in/$/^0/$ s6/compile-scc-in/$ s6/compile-scc/$ s3/compiled-nary/$ s6/compile-unary/$ s3/compiled-mono/$ s7/need/$ s7/lazy-way/$+ s15/set/$/^0/$+ s7/sure/$ s7/lazy-ent/$ s6/comp/$/flatten-need/$ s6/comp/$/lax-whole/$ s6/comp/$/insert-hop/$ s6/comp/$/copy-need-make-ops/$/^0/$ s6/comp/$/copy-need-make-ops/$ s6/comp/$/ent-ne/$ s6/comp/$/copy-lazy/$/^1/$ s6/comp/$/copy-lazy/$/^3/$ s6/comp/$/copy-lazy/$ s6/comp/$/copy/$ s6/comp/$/must/$ s6/comp/$/must-at/$ s6/comp/$/split-need/$ s6/comp/$/sure-require-look/$/^0/$/^0/$ s6/comp/$/sure-require-look/$/^0/$ s6/looks/$ s6/comp/$/sure-require-look/$+ s6/comp/$/split-sure/$/^0/$ s6/comp/$/split-sure/$+ s6/gep/$ s6/comp/$/set-tag/$ s6/comp/$/soft-rel/$ s6/comp/$/fork-need/$/^0/$ s6/comp/$/fork-need/$ s6/comp/$/fork-sure/$ s6/comp/$/forl/$ s6/comp/$/from-sure/$ s6/comp/$/from/$/^0/$ s6/comp/$/from/$ s6/comp/$/ent-if/$ s6/comp/$/lazy-bound/$ s6/comp/$/mono-try-call/$/^0/$ s6/comp/$/mono-try-call/$ s6/comp/$/need-ord-alloc-regs/$ s6/comp/$/run/$/^0/simple-next s6/comp/$/side/$ s6/comp/$/laze-bound/$ s6/comp/$/laze-side/$ s6/comp/$/laze-sect/$ s6/comp/$/soft-name/$ s6/comp/$/soft-new/$ s6/comp/$/soft-axes/$/^0/$ s6/comp/$/soft-axes/$ s6/hinted/$+ s6/comp/$/laze-past/$ s6/sure-at/$ s6/need-soft/$ s6/none-equivalent/$+ s6/comp/$/laze-none-equivalent/$+ s8/safe-nomm/$ s8/safe-fol-fol/$ s6/comp/$/soft-bond/$+ s6/comp/$/soft-look/$ s6/comp/$/soft-sane/$ s6/comp/$/soft-end/$ s6/comp/$/soft-from/$/^0/$ s6/comp/$/soft-from/$/^1/$ s6/comp/$/soft-from/$ s6/need-ord-edit/$ s6/sound-far/$+ s6/comp/$/sound/$ s6/need-to-ordered/$+ s6/comp/$/past-if/$ s6/comp/$/run/$/^0/$ s6/comp/$/run/$ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.RunTrap

open Nock

open SkaModel

/-- The row of `row97/`. -/
noncomputable abbrev «row97/».row : Row := row97

theorem «row97/».row_at : table.get 97 = some «row97/».row := by kernel_rfl

/-- The nomm of `row97/`, as the dump has it. -/
noncomputable def «row97/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row97/».nomm_eq : nommOf store table «row97/».row.c = «row97/».nomm := by kernel_rfl

/-- **The first fact of `row97/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row97/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row97/».row.k x) :
    minkR lib gul t x (store.env «row97/».row.f) = nommG lib gul t x «row97/».nomm :=
  «row97/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row97/».row_at row97_checked gul t hx

/-- The row of `row98/`. -/
noncomputable abbrev «row98/».row : Row := row98

theorem «row98/».row_at : table.get 98 = some «row98/».row := by kernel_rfl

/-- The nomm of `row98/`, as the dump has it. -/
noncomputable def «row98/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row98/».nomm_eq : nommOf store table «row98/».row.c = «row98/».nomm := by kernel_rfl

/-- **The first fact of `row98/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row98/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row98/».row.k x) :
    minkR lib gul t x (store.env «row98/».row.f) = nommG lib gul t x «row98/».nomm :=
  «row98/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row98/».row_at row98_checked gul t hx

/-- The row of `row99/`. -/
noncomputable abbrev «row99/».row : Row := row99

theorem «row99/».row_at : table.get 99 = some «row99/».row := by kernel_rfl

/-- The nomm of `row99/`, as the dump has it. -/
noncomputable def «row99/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row99/».nomm_eq : nommOf store table «row99/».row.c = «row99/».nomm := by kernel_rfl

/-- **The first fact of `row99/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row99/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row99/».row.k x) :
    minkR lib gul t x (store.env «row99/».row.f) = nommG lib gul t x «row99/».nomm :=
  «row99/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row99/».row_at row99_checked gul t hx

/-- The row of `row100/`. -/
noncomputable abbrev «row100/».row : Row := row100

theorem «row100/».row_at : table.get 100 = some «row100/».row := by kernel_rfl

/-- The nomm of `row100/`, as the dump has it. -/
noncomputable def «row100/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row100/».nomm_eq : nommOf store table «row100/».row.c = «row100/».nomm := by kernel_rfl

/-- **The first fact of `row100/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row100/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row100/».row.k x) :
    minkR lib gul t x (store.env «row100/».row.f) = nommG lib gul t x «row100/».nomm :=
  «row100/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row100/».row_at row100_checked gul t hx

/-- The row of `row101/`. -/
noncomputable abbrev «row101/».row : Row := row101

theorem «row101/».row_at : table.get 101 = some «row101/».row := by kernel_rfl

/-- The nomm of `row101/`, as the dump has it. -/
noncomputable def «row101/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row101/».nomm_eq : nommOf store table «row101/».row.c = «row101/».nomm := by kernel_rfl

/-- **The first fact of `row101/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row101/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row101/».row.k x) :
    minkR lib gul t x (store.env «row101/».row.f) = nommG lib gul t x «row101/».nomm :=
  «row101/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row101/».row_at row101_checked gul t hx

/-- The row of `row140/`. -/
noncomputable abbrev «row140/».row : Row := row140

theorem «row140/».row_at : table.get 140 = some «row140/».row := by kernel_rfl

/-- The nomm of `row140/`, as the dump has it. -/
noncomputable def «row140/».nomm : Nomm := (Nomm.n7 (Nomm.n0 511) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 0) (A 6))) (Nomm.n0 1)))))

theorem «row140/».nomm_eq : nommOf store table «row140/».row.c = «row140/».nomm := by kernel_rfl

/-- **The first fact of `row140/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row140/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row140/».row.k x) :
    minkR lib gul t x (store.env «row140/».row.f) = nommG lib gul t x «row140/».nomm :=
  «row140/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row140/».row_at row140_checked gul t hx

/-- the formula of row 140: None -/
noncomputable def formula140 : Noun := (C (A 9) (C (A 97710) (C (A 0) (A 511))))

@[link_gen] theorem bell140_formula : (bellAt store table 140).fol = formula140 := by kernel_rfl

/-- The row of `row158/`. -/
noncomputable abbrev «row158/».row : Row := row158

theorem «row158/».row_at : table.get 158 = some «row158/».row := by kernel_rfl

/-- The nomm of `row158/`, as the dump has it. -/
noncomputable def «row158/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row158/».nomm_eq : nommOf store table «row158/».row.c = «row158/».nomm := by kernel_rfl

/-- **The first fact of `row158/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row158/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row158/».row.k x) :
    minkR lib gul t x (store.env «row158/».row.f) = nommG lib gul t x «row158/».nomm :=
  «row158/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row158/».row_at row158_checked gul t hx

/-- The row of `row183/`. -/
noncomputable abbrev «row183/».row : Row := row183

theorem «row183/».row_at : table.get 183 = some «row183/».row := by kernel_rfl

/-- The nomm of `row183/`, as the dump has it. -/
noncomputable def «row183/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C x946 (C (C (A 7) x947) (C (C (A 7) x948) (C (A 8) (C Pill.nh1294c914da39 x951)))))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 26998) (C (C (A 0) (A 7)) (C (C (A 1701999981) (C (A 9) (C (A 4) (C (A 0) (A 1))))) (C (C (A 1702131053) (C (A 9) (C (A 23) (C (A 0) (A 1))))) (A 0)))))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 1))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 7) (C (C (A 0) (A 14)) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) (C Pill.nh44b61f41102d Pill.nh567bfa994b9b))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C Pill.nh0dd5015f7e83 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 4)))) (C Pill.nhaf95c33bf956 (C (A 11) (C (C (A 1936945012) (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 4))))) (C (C (A 1) (A 1)) (C (A 0) (A 5))))))))))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1701606765) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 282).fol) (some (Prod.mk (bellAt store table 282) none))))) (Nomm.n0 1)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 4)) (Nomm.n0 5) (Nomm.n11d 1936945012 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 4)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 0) (A 0)) (C (A 11) (C (C (A 1851876717) (C (C (A 1) (C (A 0) (A 28))) (C (A 0) (A 1)))) Pill.comp.h07541e01ff6d)))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 13) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 283).fol) (some (Prod.mk (bellAt store table 283) none))))) (store.env 29630))))

theorem «row183/».nomm_eq : nommOf store table «row183/».row.c = «row183/».nomm := by kernel_rfl

/-- **The first fact of `row183/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row183/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row183/».row.k x) :
    minkR lib gul t x (store.env «row183/».row.f) = nommG lib gul t x «row183/».nomm :=
  «row183/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row183/».row_at row183_checked gul t hx

/-- the formula of row 282: s13/mule/$ -/
noncomputable def formula282 : Noun := (C (A 8) (C Pill.nh0dd5015f7e83 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 4)))) (C Pill.nhaf95c33bf956 (C (A 11) (C (C (A 1936945012) (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 4))))) (C (C (A 1) (A 1)) (C (A 0) (A 5))))))))))

@[link_gen] theorem bell282_formula : (bellAt store table 282).fol = formula282 := by kernel_rfl

/-- the formula of row 283: s12/mean/$ -/
noncomputable def formula283 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 0) (A 0)) (C (A 11) (C (C (A 1851876717) (C (C (A 1) (C (A 0) (A 28))) (C (A 0) (A 1)))) Pill.comp.h07541e01ff6d)))))

@[link_gen] theorem bell283_formula : (bellAt store table 283).fol = formula283 := by kernel_rfl

end Gen.RunTrap
end Link
end Formalization
