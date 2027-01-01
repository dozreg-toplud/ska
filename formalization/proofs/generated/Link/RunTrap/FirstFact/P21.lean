import proofs.generated.Link.RunTrap.FirstFact.Defs

/-
The first fact of some arms of this table (`ARM.runs_nomm`): `+mink` on the arm's formula in the pill returns what the
Lean evaluator of nomm returns on the arm's nomm.  It follows from the row's check by the theorem of the checker.
Arms: s6/comp/$/add-ops/$ s6/comp/$/emir/$ s6/comp/$/emit/$ s6/comp/$/bomb/$ s6/comp/$/callee-compiled/$ s6/comp/$/callee-need/$ s6/comp/$/callee-sure/$ s6/scc-of/$ s6/compile-scc-in/$/^0/$ s6/compile-scc-in/$ s6/compile-scc/$ s3/compiled-nary/$ s6/compile-unary/$ s3/compiled-mono/$ s7/need/$ s7/lazy-way/$+ s15/set/$/^0/$+ s7/sure/$ s7/lazy-ent/$ s6/comp/$/flatten-need/$ s6/comp/$/lax-whole/$ s6/comp/$/insert-hop/$ s6/comp/$/copy-need-make-ops/$/^0/$ s6/comp/$/copy-need-make-ops/$ s6/comp/$/ent-ne/$ s6/comp/$/copy-lazy/$/^1/$ s6/comp/$/copy-lazy/$/^3/$ s6/comp/$/copy-lazy/$ s6/comp/$/copy/$ s6/comp/$/must/$ s6/comp/$/must-at/$ s6/comp/$/split-need/$ s6/comp/$/sure-require-look/$/^0/$/^0/$ s6/comp/$/sure-require-look/$/^0/$ s6/looks/$ s6/comp/$/sure-require-look/$+ s6/comp/$/split-sure/$/^0/$ s6/comp/$/split-sure/$+ s6/gep/$ s6/comp/$/set-tag/$ s6/comp/$/soft-rel/$ s6/comp/$/fork-need/$/^0/$ s6/comp/$/fork-need/$ s6/comp/$/fork-sure/$ s6/comp/$/forl/$ s6/comp/$/from-sure/$ s6/comp/$/from/$/^0/$ s6/comp/$/from/$ s6/comp/$/ent-if/$ s6/comp/$/lazy-bound/$ s6/comp/$/mono-try-call/$/^0/$ s6/comp/$/mono-try-call/$ s6/comp/$/need-ord-alloc-regs/$ s6/comp/$/rets-need/$ s6/comp/$/run/$/^0/mine s6/comp/$/run/$/^0/done-next s6/comp/$/run/$/^0/simple-next s6/comp/$/side/$ s6/comp/$/laze-bound/$ s6/comp/$/laze-side/$ s6/comp/$/laze-sect/$ s6/comp/$/soft-name/$ s6/comp/$/soft-new/$ s6/comp/$/soft-axes/$/^0/$ s6/comp/$/soft-axes/$ s6/hinted/$+ s6/comp/$/laze-past/$ s6/sure-at/$ s6/need-soft/$ s6/none-equivalent/$+ s6/comp/$/laze-none-equivalent/$+ s8/safe-nomm/$ s8/safe-fol-fol/$ s6/comp/$/soft-bond/$+ s6/comp/$/soft-look/$ s6/comp/$/soft-sane/$ s6/comp/$/soft-end/$ s6/comp/$/soft-from/$/^0/$ s6/comp/$/soft-from/$/^1/$ s6/comp/$/soft-from/$ s6/need-ord-edit/$ s6/sound-far/$+ s6/comp/$/sound/$ s6/need-to-ordered/$+ s6/comp/$/past-if/$ s6/rets-size/$ s6/comp/$/rets-regs/$/^0/$ s6/comp/$/rets-regs/$ s6/comp/$/rtls/$/^0/$ s6/comp/$/rtls/$ s6/comp/$/spread/$ s6/comp/$/whole-of/$ s6/comp/$/run/$/^0/$ s6/comp/$/run/$ s6/comp/$/cell-sound/$ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.RunTrap

open Nock

open SkaModel

/-- The row of `row100/`. -/
noncomputable abbrev «row100/».row : Row := row100

theorem «row100/».row_at : table.get 100 = some «row100/».row := by kernel_rfl

/-- The nomm of `row100/`, as the dump has it. -/
noncomputable def «row100/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 52)) (Nomm.cons (Nomm.n0 106) (Nomm.n0 107)) (Nomm.cons (Nomm.n0 52) (Nomm.n0 53))) (Nomm.n0 1)) n1992)

theorem «row100/».nomm_eq : nommOf store table «row100/».row.c = «row100/».nomm := by kernel_rfl

/-- **The first fact of `row100/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row100/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row100/».row.k x) :
    minkR lib gul t x (store.env «row100/».row.f) = nommG lib gul t x «row100/».nomm :=
  «row100/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row100/».row_at row100_checked gul t hx

/-- The row of `row104/`. -/
noncomputable abbrev «row104/».row : Row := row104

theorem «row104/».row_at : table.get 104 = some «row104/».row := by kernel_rfl

/-- The nomm of `row104/`, as the dump has it. -/
noncomputable def «row104/».nomm : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n3 (Nomm.n0 24)) (Nomm.n1 (A 1))) n1993 n2006)

theorem «row104/».nomm_eq : nommOf store table «row104/».row.c = «row104/».nomm := by kernel_rfl

/-- **The first fact of `row104/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row104/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row104/».row.k x) :
    minkR lib gul t x (store.env «row104/».row.f) = nommG lib gul t x «row104/».nomm :=
  «row104/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row104/».row_at row104_checked gul t hx

/-- The row of `row105/`. -/
noncomputable abbrev «row105/».row : Row := row105

theorem «row105/».row_at : table.get 105 = some «row105/».row := by kernel_rfl

/-- The nomm of `row105/`, as the dump has it. -/
noncomputable def «row105/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row105/».nomm_eq : nommOf store table «row105/».row.c = «row105/».nomm := by kernel_rfl

/-- **The first fact of `row105/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row105/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row105/».row.k x) :
    minkR lib gul t x (store.env «row105/».row.f) = nommG lib gul t x «row105/».nomm :=
  «row105/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row105/».row_at row105_checked gul t hx

/-- The row of `row106/`. -/
noncomputable abbrev «row106/».row : Row := row106

theorem «row106/».row_at : table.get 106 = some «row106/».row := by kernel_rfl

/-- The nomm of `row106/`, as the dump has it. -/
noncomputable def «row106/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row106/».nomm_eq : nommOf store table «row106/».row.c = «row106/».nomm := by kernel_rfl

/-- **The first fact of `row106/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row106/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row106/».row.k x) :
    minkR lib gul t x (store.env «row106/».row.f) = nommG lib gul t x «row106/».nomm :=
  «row106/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row106/».row_at row106_checked gul t hx

/-- The row of `row107/`. -/
noncomputable abbrev «row107/».row : Row := row107

theorem «row107/».row_at : table.get 107 = some «row107/».row := by kernel_rfl

/-- The nomm of `row107/`, as the dump has it. -/
noncomputable def «row107/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 6)) (Nomm.n1 (A 0)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 257).fol) (some (Prod.mk (bellAt store table 257) (Prod.mk none Sock.dunno)))))))

theorem «row107/».nomm_eq : nommOf store table «row107/».row.c = «row107/».nomm := by kernel_rfl

/-- **The first fact of `row107/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row107/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row107/».row.k x) :
    minkR lib gul t x (store.env «row107/».row.f) = nommG lib gul t x «row107/».nomm :=
  «row107/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row107/».row_at row107_checked gul t hx

/-- the formula of row 257: s15/in/apt -/
noncomputable def formula257 : Noun := (C (A 7) (C (C (A 7) (C (C (A 8) (C (C (A 1) (C (A 0) (A 0))) (C (C (A 1) (C (A 6) x1113)) (C (A 0) (A 1))))) (C (A 11) (C (C (A 1953718630) (C (A 1) (C (A 7630945) (C (C (A 0) (A 7)) (A 0))))) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))

@[link_gen] theorem bell257_formula : (bellAt store table 257).fol = formula257 := by kernel_rfl

/-- The row of `row108/`. -/
noncomputable abbrev «row108/».row : Row := row108

theorem «row108/».row_at : table.get 108 = some «row108/».row := by kernel_rfl

/-- The nomm of `row108/`, as the dump has it. -/
noncomputable def «row108/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row108/».nomm_eq : nommOf store table «row108/».row.c = «row108/».nomm := by kernel_rfl

/-- **The first fact of `row108/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row108/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row108/».row.k x) :
    minkR lib gul t x (store.env «row108/».row.f) = nommG lib gul t x «row108/».nomm :=
  «row108/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row108/».row_at row108_checked gul t hx

/-- The row of `row109/`. -/
noncomputable abbrev «row109/».row : Row := row109

theorem «row109/».row_at : table.get 109 = some «row109/».row := by kernel_rfl

/-- The nomm of `row109/`, as the dump has it. -/
noncomputable def «row109/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row109/».nomm_eq : nommOf store table «row109/».row.c = «row109/».nomm := by kernel_rfl

/-- **The first fact of `row109/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row109/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row109/».row.k x) :
    minkR lib gul t x (store.env «row109/».row.f) = nommG lib gul t x «row109/».nomm :=
  «row109/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row109/».row_at row109_checked gul t hx

/-- The row of `row110/`. -/
noncomputable abbrev «row110/».row : Row := row110

theorem «row110/».row_at : table.get 110 = some «row110/».row := by kernel_rfl

/-- The nomm of `row110/`, as the dump has it. -/
noncomputable def «row110/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row110/».nomm_eq : nommOf store table «row110/».row.c = «row110/».nomm := by kernel_rfl

/-- **The first fact of `row110/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row110/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row110/».row.k x) :
    minkR lib gul t x (store.env «row110/».row.f) = nommG lib gul t x «row110/».nomm :=
  «row110/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row110/».row_at row110_checked gul t hx

end Gen.RunTrap
end Link
end Formalization
