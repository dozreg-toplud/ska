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

/-- The row of `s6/comp/$/collapse-lazy-atom/$`. -/
noncomputable abbrev «s6/comp/$/collapse-lazy-atom/$».row : Row := row133

theorem «s6/comp/$/collapse-lazy-atom/$».row_at : table.get 133 = some «s6/comp/$/collapse-lazy-atom/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/collapse-lazy-atom/$`, as the dump has it. -/
noncomputable def «s6/comp/$/collapse-lazy-atom/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 54)) n1584 (Nomm.n0 0))

theorem «s6/comp/$/collapse-lazy-atom/$».nomm_eq : nommOf store table «s6/comp/$/collapse-lazy-atom/$».row.c = «s6/comp/$/collapse-lazy-atom/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/collapse-lazy-atom/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/collapse-lazy-atom/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/collapse-lazy-atom/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/collapse-lazy-atom/$».row.f) = nommG lib gul t x «s6/comp/$/collapse-lazy-atom/$».nomm :=
  «s6/comp/$/collapse-lazy-atom/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/collapse-lazy-atom/$».row_at row133_checked gul t hx

/-- The row of `s6/look-ord/$/^0/$/^0/$`. -/
noncomputable abbrev «s6/look-ord/$/^0/$/^0/$».row : Row := row498

theorem «s6/look-ord/$/^0/$/^0/$».row_at : table.get 498 = some «s6/look-ord/$/^0/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/look-ord/$/^0/$/^0/$`, as the dump has it. -/
noncomputable def «s6/look-ord/$/^0/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 28)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 58)) (Nomm.n1 (C (A 1936287860) (A 0))) (Nomm.n0 29)) n1592)

theorem «s6/look-ord/$/^0/$/^0/$».nomm_eq : nommOf store table «s6/look-ord/$/^0/$/^0/$».row.c = «s6/look-ord/$/^0/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/look-ord/$/^0/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/look-ord/$/^0/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/look-ord/$/^0/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/look-ord/$/^0/$/^0/$».row.f) = nommG lib gul t x «s6/look-ord/$/^0/$/^0/$».nomm :=
  «s6/look-ord/$/^0/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/look-ord/$/^0/$/^0/$».row_at row498_checked gul t hx

/-- the formula of row 498: s6/look-ord/$/^0/$/^0/$ -/
noncomputable def formula498 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 28)))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 58)))) (C (C (A 1) (C (A 1936287860) (A 0))) (C (A 0) (A 29))))) (C (A 8) (C (C (A 6) x872) (C (A 8) x874))))))

@[link_gen] theorem bell498_formula : (bellAt store table 498).fol = formula498 := by kernel_rfl

/-- The row of `s6/look-ord/$/^0/$`. -/
noncomputable abbrev «s6/look-ord/$/^0/$».row : Row := row430

theorem «s6/look-ord/$/^0/$».row_at : table.get 430 = some «s6/look-ord/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/look-ord/$/^0/$`, as the dump has it. -/
noncomputable def «s6/look-ord/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 12)) (Nomm.n0 13) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 28)))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 58)))) (C (C (A 1) (C (A 1936287860) (A 0))) (C (A 0) (A 29))))) (C (A 8) (C (C (A 6) x872) (C (A 8) x874))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 498).fol) (some (Prod.mk (bellAt store table 498) none))))))

theorem «s6/look-ord/$/^0/$».nomm_eq : nommOf store table «s6/look-ord/$/^0/$».row.c = «s6/look-ord/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/look-ord/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/look-ord/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/look-ord/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/look-ord/$/^0/$».row.f) = nommG lib gul t x «s6/look-ord/$/^0/$».nomm :=
  «s6/look-ord/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/look-ord/$/^0/$».row_at row430_checked gul t hx

/-- the formula of row 430: s6/look-ord/$/^0/$ -/
noncomputable def formula430 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 12)))) x875))

@[link_gen] theorem bell430_formula : (bellAt store table 430).fol = formula430 := by kernel_rfl

/-- The row of `s6/look-ord/$`. -/
noncomputable abbrev «s6/look-ord/$».row : Row := row251

theorem «s6/look-ord/$».row_at : table.get 251 = some «s6/look-ord/$».row := by kernel_rfl

/-- The nomm of `s6/look-ord/$`, as the dump has it. -/
noncomputable def «s6/look-ord/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 262143) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 13)) (C (C (A 0) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.roll.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1819045746) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 6257662) (C (A 0) (A 262143)))) x613))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 29) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 38).fol) (some (Prod.mk (bellAt store table 38) none)))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 12)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 12)))) x875))) (Nomm.n0 1))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 330).fol) (some (Prod.mk (bellAt store table 330) none)))))

theorem «s6/look-ord/$».nomm_eq : nommOf store table «s6/look-ord/$».row.c = «s6/look-ord/$».nomm := by kernel_rfl

/-- **The first fact of `s6/look-ord/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/look-ord/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/look-ord/$».row.k x) :
    minkR lib gul t x (store.env «s6/look-ord/$».row.f) = nommG lib gul t x «s6/look-ord/$».nomm :=
  «s6/look-ord/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/look-ord/$».row_at row251_checked gul t hx

/-- the formula of row 251: s6/look-ord/$ -/
noncomputable def formula251 : Noun := (C (A 8) (C (C (A 9) (C (A 3128828) (C (A 0) (A 262143)))) (C (A 9) (C (A 2) (C (A 10) x876)))))

@[link_gen] theorem bell251_formula : (bellAt store table 251).fol = formula251 := by kernel_rfl

/-- the formula of row 330: s15/roll/$ -/
noncomputable def formula330 : Noun := Pill.roll.battery

@[link_gen] theorem bell330_formula : (bellAt store table 330).fol = formula330 := by kernel_rfl

/-- The row of `s6/movable/$`. -/
noncomputable abbrev «s6/movable/$».row : Row := row175

theorem «s6/movable/$».row_at : table.get 175 = some «s6/movable/$».row := by kernel_rfl

/-- The nomm of `s6/movable/$`, as the dump has it. -/
noncomputable def «s6/movable/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 26)) (Nomm.n1 (A 0)) n1602)

theorem «s6/movable/$».nomm_eq : nommOf store table «s6/movable/$».row.c = «s6/movable/$».nomm := by kernel_rfl

/-- **The first fact of `s6/movable/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/movable/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/movable/$».row.k x) :
    minkR lib gul t x (store.env «s6/movable/$».row.f) = nommG lib gul t x «s6/movable/$».nomm :=
  «s6/movable/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/movable/$».row_at row175_checked gul t hx

/-- the formula of row 175: s6/movable/$ -/
noncomputable def formula175 : Noun := (C (A 6) x879)

@[link_gen] theorem bell175_formula : (bellAt store table 175).fol = formula175 := by kernel_rfl

/-- The row of `s6/comp/$/copy-tag/$`. -/
noncomputable abbrev «s6/comp/$/copy-tag/$».row : Row := row177

theorem «s6/comp/$/copy-tag/$».row_at : table.get 177 = some «s6/comp/$/copy-tag/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/copy-tag/$`, as the dump has it. -/
noncomputable def «s6/comp/$/copy-tag/$».nomm : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n1 (A 1)))) (Nomm.n0 30) n1608)

theorem «s6/comp/$/copy-tag/$».nomm_eq : nommOf store table «s6/comp/$/copy-tag/$».row.c = «s6/comp/$/copy-tag/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/copy-tag/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/copy-tag/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/copy-tag/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/copy-tag/$».row.f) = nommG lib gul t x «s6/comp/$/copy-tag/$».nomm :=
  «s6/comp/$/copy-tag/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/copy-tag/$».row_at row177_checked gul t hx

/-- the formula of row 177: s6/comp/$/copy-tag/$ -/
noncomputable def formula177 : Noun := Pill.comp.copy_tag.battery

@[link_gen] theorem bell177_formula : (bellAt store table 177).fol = formula177 := by kernel_rfl

/-- the formula of row 265: s15/turn/$ -/
noncomputable def formula265 : Noun := Pill.turn.battery

@[link_gen] theorem bell265_formula : (bellAt store table 265).fol = formula265 := by kernel_rfl

/-- The row of `s6/comp/$/meet-moves/$`. -/
noncomputable abbrev «s6/comp/$/meet-moves/$».row : Row := row171

theorem «s6/comp/$/meet-moves/$».row_at : table.get 171 = some «s6/comp/$/meet-moves/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/meet-moves/$`, as the dump has it. -/
noncomputable def «s6/comp/$/meet-moves/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 54)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 30)) n1635)

theorem «s6/comp/$/meet-moves/$».nomm_eq : nommOf store table «s6/comp/$/meet-moves/$».row.c = «s6/comp/$/meet-moves/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/meet-moves/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/meet-moves/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/meet-moves/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/meet-moves/$».row.f) = nommG lib gul t x «s6/comp/$/meet-moves/$».nomm :=
  «s6/comp/$/meet-moves/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/meet-moves/$».row_at row171_checked gul t hx

/-- the formula of row 171: s6/comp/$/meet-moves/$ -/
noncomputable def formula171 : Noun := (C (A 6) x880)

@[link_gen] theorem bell171_formula : (bellAt store table 171).fol = formula171 := by kernel_rfl

/-- The row of `s6/comp/$/meet-lax/$`. -/
noncomputable abbrev «s6/comp/$/meet-lax/$».row : Row := row176

theorem «s6/comp/$/meet-lax/$».row_at : table.get 176 = some «s6/comp/$/meet-lax/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/meet-lax/$`, as the dump has it. -/
noncomputable def «s6/comp/$/meet-lax/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 52)) n1673 (Nomm.n0 0))

theorem «s6/comp/$/meet-lax/$».nomm_eq : nommOf store table «s6/comp/$/meet-lax/$».row.c = «s6/comp/$/meet-lax/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/meet-lax/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/meet-lax/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/meet-lax/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/meet-lax/$».row.f) = nommG lib gul t x «s6/comp/$/meet-lax/$».nomm :=
  «s6/comp/$/meet-lax/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/meet-lax/$».row_at row176_checked gul t hx

/-- the formula of row 172: s6/comp/$/meet/$ -/
noncomputable def formula172 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 54)))) (C (C (A 0) (A 30)) (C (A 6) (C (C (A 8) x881) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x882))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 52)))) x889))))))))

@[link_gen] theorem bell172_formula : (bellAt store table 172).fol = formula172 := by kernel_rfl

/-- the formula of row 176: s6/comp/$/meet-lax/$ -/
noncomputable def formula176 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 52)))) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x897))) (C (A 0) (A 0)))))

@[link_gen] theorem bell176_formula : (bellAt store table 176).fol = formula176 := by kernel_rfl

end Gen.RunTrap
end Link
end Formalization
