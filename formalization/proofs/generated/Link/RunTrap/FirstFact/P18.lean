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

/-- The row of `s6/lay-slot/$`. -/
noncomputable abbrev «s6/lay-slot/$».row : Row := row246

theorem «s6/lay-slot/$».row_at : table.get 246 = some «s6/lay-slot/$».row := by kernel_rfl

/-- The nomm of `s6/lay-slot/$`, as the dump has it. -/
noncomputable def «s6/lay-slot/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 13)) (Nomm.n0 12) n1752)

theorem «s6/lay-slot/$».nomm_eq : nommOf store table «s6/lay-slot/$».row.c = «s6/lay-slot/$».nomm := by kernel_rfl

/-- **The first fact of `s6/lay-slot/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/lay-slot/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/lay-slot/$».row.k x) :
    minkR lib gul t x (store.env «s6/lay-slot/$».row.f) = nommG lib gul t x «s6/lay-slot/$».nomm :=
  «s6/lay-slot/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/lay-slot/$».row_at row246_checked gul t hx

/-- the formula of row 246: s6/lay-slot/$ -/
noncomputable def formula246 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 13)))) (C (C (A 0) (A 12)) (C (A 6) (C Pill.nhc636118663aa (C (C (A 0) (A 12)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 22) (C (A 0) (A 524287)))) Pill.comp.h71fd9e0501bb)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 2)) (C (A 0) (A 2)))) x921))))))))))

@[link_gen] theorem bell246_formula : (bellAt store table 246).fol = formula246 := by kernel_rfl

/-- The row of `s6/lay-join/$`. -/
noncomputable abbrev «s6/lay-join/$».row : Row := row247

theorem «s6/lay-join/$».row_at : table.get 247 = some «s6/lay-join/$».row := by kernel_rfl

/-- The nomm of `s6/lay-join/$`, as the dump has it. -/
noncomputable def «s6/lay-join/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 120)) (Nomm.n0 12)) (Nomm.n0 13) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 120)) (Nomm.n0 13)) (Nomm.n0 12) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n6 (Nomm.n3 (Nomm.n0 13)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.cons (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 24) (Nomm.n0 26)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 247).fol) (some (Prod.mk (bellAt store table 247) none)))) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 25) (Nomm.n0 27)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 247).fol) (some (Prod.mk (bellAt store table 247) none))))) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 119)) (Nomm.n0 12)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 119)) (Nomm.n0 13)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 119)) (Nomm.n1 (A 112))))))

theorem «s6/lay-join/$».nomm_eq : nommOf store table «s6/lay-join/$».row.c = «s6/lay-join/$».nomm := by kernel_rfl

/-- **The first fact of `s6/lay-join/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/lay-join/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/lay-join/$».row.k x) :
    minkR lib gul t x (store.env «s6/lay-join/$».row.f) = nommG lib gul t x «s6/lay-join/$».nomm :=
  «s6/lay-join/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/lay-join/$».row_at row247_checked gul t hx

/-- the formula of row 247: s6/lay-join/$ -/
noncomputable def formula247 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 120)) (C (A 0) (A 12)))) (C (C (A 0) (A 13)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 120)) (C (A 0) (A 13)))) (C (C (A 0) (A 12)) (C (A 6) x922)))))))

@[link_gen] theorem bell247_formula : (bellAt store table 247).fol = formula247 := by kernel_rfl

/-- The row of `s6/comp/$/lay-of/$`. -/
noncomputable abbrev «s6/comp/$/lay-of/$».row : Row := row148

theorem «s6/comp/$/lay-of/$».row_at : table.get 148 = some «s6/comp/$/lay-of/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/lay-of/$`, as the dump has it. -/
noncomputable def «s6/comp/$/lay-of/$».nomm : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n3 (Nomm.n0 24)) (Nomm.n1 (A 1))) (Nomm.cons (Nomm.n7 (Nomm.n10 12 (Nomm.n0 24) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 148).fol) (some (Prod.mk (bellAt store table 148) none)))) (Nomm.n7 (Nomm.n10 12 (Nomm.n0 25) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 148).fol) (some (Prod.mk (bellAt store table 148) none))))) n1765)

theorem «s6/comp/$/lay-of/$».nomm_eq : nommOf store table «s6/comp/$/lay-of/$».row.c = «s6/comp/$/lay-of/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/lay-of/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/lay-of/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/lay-of/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/lay-of/$».row.f) = nommG lib gul t x «s6/comp/$/lay-of/$».nomm :=
  «s6/comp/$/lay-of/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/lay-of/$».row_at row148_checked gul t hx

/-- the formula of row 148: s6/comp/$/lay-of/$ -/
noncomputable def formula148 : Noun := (C (A 6) (C Pill.nhf430edaa3c3b (C (C Pill.nh2473897a4bd6 Pill.nhed2e9afe1c92) (C (A 6) (C Pill.nh79b839f36a69 x927)))))

@[link_gen] theorem bell148_formula : (bellAt store table 148).fol = formula148 := by kernel_rfl

/-- The row of `s6/lax-ord/$`. -/
noncomputable abbrev «s6/lax-ord/$».row : Row := row149

theorem «s6/lax-ord/$».row_at : table.get 149 = some «s6/lax-ord/$».row := by kernel_rfl

/-- The nomm of `s6/lax-ord/$`, as the dump has it. -/
noncomputable def «s6/lax-ord/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n0 12) n1792)

theorem «s6/lax-ord/$».nomm_eq : nommOf store table «s6/lax-ord/$».row.c = «s6/lax-ord/$».nomm := by kernel_rfl

/-- **The first fact of `s6/lax-ord/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/lax-ord/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/lax-ord/$».row.k x) :
    minkR lib gul t x (store.env «s6/lax-ord/$».row.f) = nommG lib gul t x «s6/lax-ord/$».nomm :=
  «s6/lax-ord/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/lax-ord/$».row_at row149_checked gul t hx

/-- the formula of row 149: s6/lax-ord/$ -/
noncomputable def formula149 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 24)))) (C (C (A 0) (A 12)) (C (A 7) x934))))

@[link_gen] theorem bell149_formula : (bellAt store table 149).fol = formula149 := by kernel_rfl

/-- The row of `s6/comp/$/lerf/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/lerf/$/^0/$».row : Row := row166

theorem «s6/comp/$/lerf/$/^0/$».row_at : table.get 166 = some «s6/comp/$/lerf/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/lerf/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/lerf/$/^0/$».nomm : Nomm := (Nomm.n7 (Nomm.n10 2046 (Nomm.n0 27) (Nomm.n0 1)) n1813)

theorem «s6/comp/$/lerf/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/lerf/$/^0/$».row.c = «s6/comp/$/lerf/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/lerf/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/lerf/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/lerf/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/lerf/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/lerf/$/^0/$».nomm :=
  «s6/comp/$/lerf/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/lerf/$/^0/$».row_at row166_checked gul t hx

/-- The row of `s6/comp/$/lerf/$`. -/
noncomputable abbrev «s6/comp/$/lerf/$».row : Row := row134

theorem «s6/comp/$/lerf/$».row_at : table.get 134 = some «s6/comp/$/lerf/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/lerf/$`, as the dump has it. -/
noncomputable def «s6/comp/$/lerf/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n10 2 (Nomm.n1 (C (C (A 1701736302) (A 0)) (A 0))) (Nomm.n0 50)) (Nomm.n0 1)) n1831)

theorem «s6/comp/$/lerf/$».nomm_eq : nommOf store table «s6/comp/$/lerf/$».row.c = «s6/comp/$/lerf/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/lerf/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/lerf/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/lerf/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/lerf/$».row.f) = nommG lib gul t x «s6/comp/$/lerf/$».nomm :=
  «s6/comp/$/lerf/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/lerf/$».row_at row134_checked gul t hx

/-- The row of `s6/comp/$/sect/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/sect/$/^0/$».row : Row := row344

theorem «s6/comp/$/sect/$/^0/$».row_at : table.get 344 = some «s6/comp/$/sect/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/sect/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/sect/$/^0/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 536870911) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 15)) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.lien.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1852139884) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 14) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 5) (C (C (A 0) (A 6)) (C (A 0) (A 262076))))) (Nomm.n0 1))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 385).fol) (some (Prod.mk (bellAt store table 385) none)))))

theorem «s6/comp/$/sect/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/sect/$/^0/$».row.c = «s6/comp/$/sect/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/sect/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/sect/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/sect/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/sect/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/sect/$/^0/$».nomm :=
  «s6/comp/$/sect/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/sect/$/^0/$».row_at row344_checked gul t hx

/-- the formula of row 344: s6/comp/$/sect/$/^0/$ -/
noncomputable def formula344 : Noun := (C (A 8) (C (C (A 9) (C (A 195550) (C (A 0) (A 536870911)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 14)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) (C (A 5) (C (C (A 0) (A 6)) (C (A 0) (A 262076))))) (C (A 0) (A 1))))))))) (C (A 0) (A 2))))))))

@[link_gen] theorem bell344_formula : (bellAt store table 344).fol = formula344 := by kernel_rfl

/-- the formula of row 385: s15/lien/$ -/
noncomputable def formula385 : Noun := Pill.lien.battery

@[link_gen] theorem bell385_formula : (bellAt store table 385).fol = formula385 := by kernel_rfl

/-- The row of `s6/comp/$/sect/$/^2/$`. -/
noncomputable abbrev «s6/comp/$/sect/$/^2/$».row : Row := row271

theorem «s6/comp/$/sect/$/^2/$».row_at : table.get 271 = some «s6/comp/$/sect/$/^2/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/sect/$/^2/$`, as the dump has it. -/
noncomputable def «s6/comp/$/sect/$/^2/$».nomm : Nomm := (Nomm.n7 (Nomm.n10 7 (Nomm.n0 13) (Nomm.n0 1)) n1843)

theorem «s6/comp/$/sect/$/^2/$».nomm_eq : nommOf store table «s6/comp/$/sect/$/^2/$».row.c = «s6/comp/$/sect/$/^2/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/sect/$/^2/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/sect/$/^2/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/sect/$/^2/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/sect/$/^2/$».row.f) = nommG lib gul t x «s6/comp/$/sect/$/^2/$».nomm :=
  «s6/comp/$/sect/$/^2/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/sect/$/^2/$».row_at row271_checked gul t hx

/-- the formula of row 271: s6/comp/$/sect/$/^2/$ -/
noncomputable def formula271 : Noun := (C (A 7) (C (C (A 10) (C (C (A 7) (C (A 0) (A 13))) (C (A 0) (A 1)))) (C (A 6) (C Pill.comp.h1008a7f7d306 (C (C (A 0) (A 7)) (C (A 8) x936))))))

@[link_gen] theorem bell271_formula : (bellAt store table 271).fol = formula271 := by kernel_rfl

end Gen.RunTrap
end Link
end Formalization
