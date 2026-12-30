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

/-- The row of `row164/`. -/
noncomputable abbrev «row164/».row : Row := row164

theorem «row164/».row_at : table.get 164 = some «row164/».row := by kernel_rfl

/-- The nomm of `row164/`, as the dump has it. -/
noncomputable def «row164/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row164/».nomm_eq : nommOf store table «row164/».row.c = «row164/».nomm := by kernel_rfl

/-- **The first fact of `row164/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row164/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row164/».row.k x) :
    minkR lib gul t x (store.env «row164/».row.f) = nommG lib gul t x «row164/».nomm :=
  «row164/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row164/».row_at row164_checked gul t hx

/-- The row of `row165/`. -/
noncomputable abbrev «row165/».row : Row := row165

theorem «row165/».row_at : table.get 165 = some «row165/».row := by kernel_rfl

/-- The nomm of `row165/`, as the dump has it. -/
noncomputable def «row165/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row165/».nomm_eq : nommOf store table «row165/».row.c = «row165/».nomm := by kernel_rfl

/-- **The first fact of `row165/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row165/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row165/».row.k x) :
    minkR lib gul t x (store.env «row165/».row.f) = nommG lib gul t x «row165/».nomm :=
  «row165/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row165/».row_at row165_checked gul t hx

/-- The row of `row166/`. -/
noncomputable abbrev «row166/».row : Row := row166

theorem «row166/».row_at : table.get 166 = some «row166/».row := by kernel_rfl

/-- The nomm of `row166/`, as the dump has it. -/
noncomputable def «row166/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row166/».nomm_eq : nommOf store table «row166/».row.c = «row166/».nomm := by kernel_rfl

/-- **The first fact of `row166/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row166/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row166/».row.k x) :
    minkR lib gul t x (store.env «row166/».row.f) = nommG lib gul t x «row166/».nomm :=
  «row166/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row166/».row_at row166_checked gul t hx

/-- The row of `row194/`. -/
noncomputable abbrev «row194/».row : Row := row194

theorem «row194/».row_at : table.get 194 = some «row194/».row := by kernel_rfl

/-- The nomm of `row194/`, as the dump has it. -/
noncomputable def «row194/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row194/».nomm_eq : nommOf store table «row194/».row.c = «row194/».nomm := by kernel_rfl

/-- **The first fact of `row194/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row194/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row194/».row.k x) :
    minkR lib gul t x (store.env «row194/».row.f) = nommG lib gul t x «row194/».nomm :=
  «row194/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row194/».row_at row194_checked gul t hx

/-- The row of `row221/`. -/
noncomputable abbrev «row221/».row : Row := row221

theorem «row221/».row_at : table.get 221 = some «row221/».row := by kernel_rfl

/-- The nomm of `row221/`, as the dump has it. -/
noncomputable def «row221/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.in.run.loop) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 310).fol) (some (Prod.mk (bellAt store table 310) (Prod.mk none Sock.dunno)))))))

theorem «row221/».nomm_eq : nommOf store table «row221/».row.c = «row221/».nomm := by kernel_rfl

/-- **The first fact of `row221/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row221/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row221/».row.k x) :
    minkR lib gul t x (store.env «row221/».row.f) = nommG lib gul t x «row221/».nomm :=
  «row221/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row221/».row_at row221_checked gul t hx

/-- the formula of row 310: None -/
noncomputable def formula310 : Noun := Pill.in.run.loop

@[link_gen] theorem bell310_formula : (bellAt store table 310).fol = formula310 := by kernel_rfl

/-- The row of `row227/`. -/
noncomputable abbrev «row227/».row : Row := row227

theorem «row227/».row_at : table.get 227 = some «row227/».row := by kernel_rfl

/-- The nomm of `row227/`, as the dump has it. -/
noncomputable def «row227/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 62)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 8) (C (C (A 0) (A 14)) Pill.comp.h50171f255803)) (C (C (A 6) (C Pill.by.h0b6ed0246ccb (C (C (A 6) (C Pill.by.had8a5cd6ec48 (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 316).fol) (some (Prod.mk (bellAt store table 316) (Prod.mk none Sock.dunno))))))

theorem «row227/».nomm_eq : nommOf store table «row227/».row.c = «row227/».nomm := by kernel_rfl

/-- **The first fact of `row227/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row227/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row227/».row.k x) :
    minkR lib gul t x (store.env «row227/».row.f) = nommG lib gul t x «row227/».nomm :=
  «row227/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row227/».row_at row227_checked gul t hx

/-- the formula of row 316: None -/
noncomputable def formula316 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 62)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 8) (C (C (A 0) (A 14)) Pill.comp.h50171f255803)) (C (C (A 6) (C Pill.by.h0b6ed0246ccb (C (C (A 6) (C Pill.by.had8a5cd6ec48 (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))))))

@[link_gen] theorem bell316_formula : (bellAt store table 316).fol = formula316 := by kernel_rfl

/-- The row of `row242/`. -/
noncomputable abbrev «row242/».row : Row := row242

theorem «row242/».row_at : table.get 242 = some «row242/».row := by kernel_rfl

/-- The nomm of `row242/`, as the dump has it. -/
noncomputable def «row242/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 31) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 0)) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 24)))) (C Pill.nhc0c1273e0a1d (C (A 1) (A 1))))) (C (C (A 1) (C (A 1701736302) (A 0))) (C (C (A 0) (A 12)) (C (A 0) (A 13))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 12) (Nomm.n0 4)) (Nomm.n0 7)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 137).fol) (some (Prod.mk (bellAt store table 137) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 13) (Nomm.n0 5)) (Nomm.n0 7)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 137).fol) (some (Prod.mk (bellAt store table 137) (Prod.mk none Sock.dunno))))))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.cons (Nomm.n0 12) (Nomm.n0 13))))))

theorem «row242/».nomm_eq : nommOf store table «row242/».row.c = «row242/».nomm := by kernel_rfl

/-- **The first fact of `row242/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row242/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row242/».row.k x) :
    minkR lib gul t x (store.env «row242/».row.f) = nommG lib gul t x «row242/».nomm :=
  «row242/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row242/».row_at row242_checked gul t hx

/-- The row of `row243/`. -/
noncomputable abbrev «row243/».row : Row := row243

theorem «row243/».row_at : table.get 243 = some «row243/».row := by kernel_rfl

/-- The nomm of `row243/`, as the dump has it. -/
noncomputable def «row243/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 0)) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 24)))) (C Pill.nhc0c1273e0a1d (C (A 1) (A 1))))) (C (C (A 1) (C (A 1701736302) (A 0))) (C (C (A 0) (A 12)) (C (A 0) (A 13))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 50) (Nomm.n0 26)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 137).fol) (some (Prod.mk (bellAt store table 137) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 51) (Nomm.n0 27)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 137).fol) (some (Prod.mk (bellAt store table 137) (Prod.mk none Sock.dunno))))))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.cons (Nomm.n0 12) (Nomm.n0 13))))))

theorem «row243/».nomm_eq : nommOf store table «row243/».row.c = «row243/».nomm := by kernel_rfl

/-- **The first fact of `row243/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row243/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row243/».row.k x) :
    minkR lib gul t x (store.env «row243/».row.f) = nommG lib gul t x «row243/».nomm :=
  «row243/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row243/».row_at row243_checked gul t hx

end Gen.RunTrap
end Link
end Formalization
