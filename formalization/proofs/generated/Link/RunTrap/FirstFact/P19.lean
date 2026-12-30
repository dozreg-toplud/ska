import proofs.generated.Link.RunTrap.FirstFact.Defs

/-
The first fact of some arms of this table (`ARM.runs_nomm`): `+mink` on the arm's formula in the pill returns what the
Lean evaluator of nomm returns on the arm's nomm.  It follows from the row's check by the theorem of the checker.
Arms: s6/comp/$/add-ops/$ s6/comp/$/emir/$ s6/comp/$/emit/$ s6/comp/$/bomb/$ s6/comp/$/callee-need/$ s6/comp/$/nary-shape/$ s6/comp/$/local-sure/$ s6/lay-fits/$ s6/lay-fits-local/$ s6/bake-need-ord/$ s7/need/$ s7/lazy-way/$+ s15/set/$/^0/$+ s7/sure/$ s7/lazy-ent/$ s6/comp/$/flatten-need/$ s6/comp/$/lax-whole/$ s6/comp/$/insert-hop/$ s6/comp/$/copy-need-make-ops/$/^0/$ s6/comp/$/copy-need-make-ops/$ s6/comp/$/ent-ne/$ s6/comp/$/copy-lazy/$/^1/$ s6/comp/$/copy-lazy/$/^3/$ s6/comp/$/copy-lazy/$ s6/comp/$/copy/$ s6/comp/$/must/$ s6/comp/$/must-at/$ s6/comp/$/split-need/$ s6/comp/$/sure-require-look/$/^0/$/^0/$ s6/comp/$/sure-require-look/$/^0/$ s6/looks/$ s6/comp/$/sure-require-look/$+ s6/comp/$/split-sure/$/^0/$ s6/comp/$/split-sure/$+ s6/gep/$ s6/comp/$/set-tag/$ s6/comp/$/soft-rel/$ s6/comp/$/fork-need/$/^0/$ s6/comp/$/fork-need/$ s6/comp/$/fork-sure/$ s6/comp/$/forl/$ s6/comp/$/from-sure/$ s6/comp/$/from/$/^0/$ s6/comp/$/from/$ s6/comp/$/ent-if/$ s6/comp/$/lazy-bound/$ s6/comp/$/mono-try-call/$/^0/$ s6/comp/$/mono-try-call/$ s6/comp/$/need-ord-alloc-regs/$ s6/comp/$/run/$/^0/simple-next s6/comp/$/side/$ s6/comp/$/laze-bound/$ s6/comp/$/laze-side/$ s6/comp/$/laze-sect/$ s6/comp/$/soft-name/$ s6/comp/$/soft-new/$ s6/comp/$/soft-axes/$/^0/$ s6/comp/$/soft-axes/$ s6/hinted/$+ s6/comp/$/laze-past/$ s6/sure-at/$ s6/need-soft/$ s6/none-equivalent/$+ s6/comp/$/laze-none-equivalent/$+ s8/safe-nomm/$ s8/safe-fol-fol/$ s6/comp/$/soft-bond/$+ s6/comp/$/soft-look/$ s6/comp/$/soft-sane/$ s6/comp/$/soft-end/$ s6/comp/$/soft-from/$/^0/$ s6/comp/$/soft-from/$/^1/$ s6/comp/$/soft-from/$ s6/need-ord-edit/$ s6/sound-far/$+ s6/comp/$/sound/$ s6/need-to-ordered/$+ s6/comp/$/past-if/$ s6/comp/$/run/$/^0/$ s6/comp/$/run/$ s6/comp/$/cell-sound/$ s6/comp/$/laze-past-if/$ s8/eval-finalized/$/^0/have/$/^0/$ s8/eval-finalized/$/^0/have/$ s8/eval-finalized/$/^0/$ s8/eval-finalized/$ s6/comp/$/mean-konst/$ s6/comp/$/soft-make/$ s6/comp/$/soft-split/$ s6/comp/$/split/$/^0/$ s6/comp/$/split/$ s6/comp/$/into-need/$/^0/$/^0/$+ s6/comp/$/into-need/$/^0/$+ s6/comp/$/into-need/$+ s6/comp/$/into-sure/$/^0/$+ s6/comp/$/into-sure/$+ s6/comp/$/need-from/$/^0/$ s6/comp/$/need-from/$ s6/comp/$/soft-into/$/^0/$ s6/comp/$/soft-into/$ s6/comp/$/into/$/^0/$ s6/comp/$/into/$ s6/comp/$/past/$ s6/comp/$/soft-ask/$ s7/need-lazy/$+ s6/comp/$/proxy/$+ s6/comp/$/kern-need/$/^0/$ s6/comp/$/kern-need/$ s6/comp/$/walk-lazy s6/comp/$/walk-lazy/$ s6/comp/$/kern/$/^0/$ s6/comp/$/kern/$ s6/comp/$/kerf/$ s6/comp/$/crash-need/$ s6/comp/$/mede/$/^0/$/^0/$ s6/comp/$/mede/$/^0/$ s6/comp/$/mede/$ s6/comp/$/collapse-lazy-atom/$/^0/$ s6/comp/$/collapse-lazy-atom/$ s6/look-ord/$/^0/$/^0/$+ s6/look-ord/$/^0/$+ s6/look-ord/$+ s6/movable/$ s6/comp/$/copy-tag/$ s6/comp/$/meet-moves/$ s6/comp/$/meet-lax/$ s6/comp/$/whole-into/$ s6/comp/$/meet/$ s6/comp/$/lazy-soft-ok/$/^0/$ s6/comp/$/lazy-soft-ok/$ s6/uni-need-ord/$ s6/lazy-want/$/^0/$ s6/lazy-want/$ s6/lay-edit/$ s6/lay-slot/$ s6/lay-join/$ s6/comp/$/lay-of/$ s6/lax-ord/$ s6/comp/$/lerf/$/^0/$ s6/comp/$/lerf/$ s6/comp/$/sect/$/^0/$ s6/comp/$/sect/$/^2/$ s6/comp/$/sect/$/^4/$ s6/comp/$/sect/$ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.RunTrap

open Nock

open SkaModel

/-- The row of `row155/`. -/
noncomputable abbrev «row155/».row : Row := row155

theorem «row155/».row_at : table.get 155 = some «row155/».row := by kernel_rfl

/-- The nomm of `row155/`, as the dump has it. -/
noncomputable def «row155/».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) n1967)

theorem «row155/».nomm_eq : nommOf store table «row155/».row.c = «row155/».nomm := by kernel_rfl

/-- **The first fact of `row155/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row155/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row155/».row.k x) :
    minkR lib gul t x (store.env «row155/».row.f) = nommG lib gul t x «row155/».nomm :=
  «row155/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row155/».row_at row155_checked gul t hx

/-- The row of `row156/`. -/
noncomputable abbrev «row156/».row : Row := row156

theorem «row156/».row_at : table.get 156 = some «row156/».row := by kernel_rfl

/-- The nomm of `row156/`, as the dump has it. -/
noncomputable def «row156/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 52)) (Nomm.cons (Nomm.n0 106) (Nomm.n0 107)) (Nomm.cons (Nomm.n0 52) (Nomm.n0 53))) (Nomm.n0 1)) n1978)

theorem «row156/».nomm_eq : nommOf store table «row156/».row.c = «row156/».nomm := by kernel_rfl

/-- **The first fact of `row156/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row156/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row156/».row.k x) :
    minkR lib gul t x (store.env «row156/».row.f) = nommG lib gul t x «row156/».nomm :=
  «row156/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row156/».row_at row156_checked gul t hx

/-- The row of `row158/`. -/
noncomputable abbrev «row158/».row : Row := row158

theorem «row158/».row_at : table.get 158 = some «row158/».row := by kernel_rfl

/-- The nomm of `row158/`, as the dump has it. -/
noncomputable def «row158/».nomm : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n3 (Nomm.n0 24)) (Nomm.n1 (A 1))) n1979 n1992)

theorem «row158/».nomm_eq : nommOf store table «row158/».row.c = «row158/».nomm := by kernel_rfl

/-- **The first fact of `row158/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row158/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row158/».row.k x) :
    minkR lib gul t x (store.env «row158/».row.f) = nommG lib gul t x «row158/».nomm :=
  «row158/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row158/».row_at row158_checked gul t hx

/-- The row of `row159/`. -/
noncomputable abbrev «row159/».row : Row := row159

theorem «row159/».row_at : table.get 159 = some «row159/».row := by kernel_rfl

/-- The nomm of `row159/`, as the dump has it. -/
noncomputable def «row159/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row159/».nomm_eq : nommOf store table «row159/».row.c = «row159/».nomm := by kernel_rfl

/-- **The first fact of `row159/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row159/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row159/».row.k x) :
    minkR lib gul t x (store.env «row159/».row.f) = nommG lib gul t x «row159/».nomm :=
  «row159/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row159/».row_at row159_checked gul t hx

/-- The row of `row160/`. -/
noncomputable abbrev «row160/».row : Row := row160

theorem «row160/».row_at : table.get 160 = some «row160/».row := by kernel_rfl

/-- The nomm of `row160/`, as the dump has it. -/
noncomputable def «row160/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row160/».nomm_eq : nommOf store table «row160/».row.c = «row160/».nomm := by kernel_rfl

/-- **The first fact of `row160/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row160/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row160/».row.k x) :
    minkR lib gul t x (store.env «row160/».row.f) = nommG lib gul t x «row160/».nomm :=
  «row160/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row160/».row_at row160_checked gul t hx

/-- The row of `row161/`. -/
noncomputable abbrev «row161/».row : Row := row161

theorem «row161/».row_at : table.get 161 = some «row161/».row := by kernel_rfl

/-- The nomm of `row161/`, as the dump has it. -/
noncomputable def «row161/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 6)) (Nomm.n1 (A 0)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 248).fol) (some (Prod.mk (bellAt store table 248) (Prod.mk none Sock.dunno)))))))

theorem «row161/».nomm_eq : nommOf store table «row161/».row.c = «row161/».nomm := by kernel_rfl

/-- **The first fact of `row161/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row161/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row161/».row.k x) :
    minkR lib gul t x (store.env «row161/».row.f) = nommG lib gul t x «row161/».nomm :=
  «row161/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row161/».row_at row161_checked gul t hx

/-- the formula of row 248: s15/in/apt -/
noncomputable def formula248 : Noun := (C (A 7) (C (C (A 7) (C (C (A 8) (C (C (A 1) (C (A 0) (A 0))) (C (C (A 1) (C (A 6) x943)) (C (A 0) (A 1))))) (C (A 11) (C (C (A 1953718630) (C (A 1) (C (A 7630945) (C (C (A 0) (A 7)) (A 0))))) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))

@[link_gen] theorem bell248_formula : (bellAt store table 248).fol = formula248 := by kernel_rfl

/-- The row of `row162/`. -/
noncomputable abbrev «row162/».row : Row := row162

theorem «row162/».row_at : table.get 162 = some «row162/».row := by kernel_rfl

/-- The nomm of `row162/`, as the dump has it. -/
noncomputable def «row162/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row162/».nomm_eq : nommOf store table «row162/».row.c = «row162/».nomm := by kernel_rfl

/-- **The first fact of `row162/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row162/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row162/».row.k x) :
    minkR lib gul t x (store.env «row162/».row.f) = nommG lib gul t x «row162/».nomm :=
  «row162/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row162/».row_at row162_checked gul t hx

/-- The row of `row163/`. -/
noncomputable abbrev «row163/».row : Row := row163

theorem «row163/».row_at : table.get 163 = some «row163/».row := by kernel_rfl

/-- The nomm of `row163/`, as the dump has it. -/
noncomputable def «row163/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row163/».nomm_eq : nommOf store table «row163/».row.c = «row163/».nomm := by kernel_rfl

/-- **The first fact of `row163/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row163/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row163/».row.k x) :
    minkR lib gul t x (store.env «row163/».row.f) = nommG lib gul t x «row163/».nomm :=
  «row163/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row163/».row_at row163_checked gul t hx

end Gen.RunTrap
end Link
end Formalization
