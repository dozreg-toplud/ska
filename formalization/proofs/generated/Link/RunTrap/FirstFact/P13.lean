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

/-- The row of `s6/comp/$/need-from/$`. -/
noncomputable abbrev «s6/comp/$/need-from/$».row : Row := row345

theorem «s6/comp/$/need-from/$».row_at : table.get 345 = some «s6/comp/$/need-from/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/need-from/$`, as the dump has it. -/
noncomputable def «s6/comp/$/need-from/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 26)) (Nomm.n0 13) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 28)))) (C (C (A 0) (A 29)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 22) (C (A 0) (A 16777215)))) Pill.comp.hfbe169f1d98a)) (C (A 6) x807))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 386).fol) (some (Prod.mk (bellAt store table 386) none))))))

theorem «s6/comp/$/need-from/$».nomm_eq : nommOf store table «s6/comp/$/need-from/$».row.c = «s6/comp/$/need-from/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/need-from/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/need-from/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/need-from/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/need-from/$».row.f) = nommG lib gul t x «s6/comp/$/need-from/$».nomm :=
  «s6/comp/$/need-from/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/need-from/$».row_at row345_checked gul t hx

/-- the formula of row 345: s6/comp/$/need-from/$ -/
noncomputable def formula345 : Noun := (C (A 6) x808)

@[link_gen] theorem bell345_formula : (bellAt store table 345).fol = formula345 := by kernel_rfl

/-- The row of `s6/comp/$/soft-into/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/soft-into/$/^0/$».row : Row := row276

theorem «s6/comp/$/soft-into/$/^0/$».row_at : table.get 276 = some «s6/comp/$/soft-into/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-into/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-into/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 14)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 124)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))) (Nomm.cons (Nomm.cons (Nomm.n0 254) (Nomm.n0 6)) (Nomm.n0 16382)) n1354)

theorem «s6/comp/$/soft-into/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/soft-into/$/^0/$».row.c = «s6/comp/$/soft-into/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-into/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-into/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-into/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-into/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/soft-into/$/^0/$».nomm :=
  «s6/comp/$/soft-into/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-into/$/^0/$».row_at row276_checked gul t hx

/-- the formula of row 276: s6/comp/$/soft-into/$/^0/$ -/
noncomputable def formula276 : Noun := (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 14)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 124)))) (C (C (A 1) (A 0)) (C (A 1) (A 1)))))))) (C (C (C (C (A 0) (A 254)) (C (A 0) (A 6))) (C (A 0) (A 16382))) (C (A 6) x813))))

@[link_gen] theorem bell276_formula : (bellAt store table 276).fol = formula276 := by kernel_rfl

/-- The row of `s6/comp/$/soft-into/$`. -/
noncomputable abbrev «s6/comp/$/soft-into/$».row : Row := row275

theorem «s6/comp/$/soft-into/$».row_at : table.get 275 = some «s6/comp/$/soft-into/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-into/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-into/$».nomm : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 1701736302) (A 0)) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 1492) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) Pill.comp.hf19972a198b6)) (C (A 0) (A 59)))) (C (A 0) (A 2))))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 56) (Nomm.n0 115)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 76).fol) (some (Prod.mk (bellAt store table 76) none))))) n1371 (Nomm.n0 0))

theorem «s6/comp/$/soft-into/$».nomm_eq : nommOf store table «s6/comp/$/soft-into/$».row.c = «s6/comp/$/soft-into/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-into/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-into/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-into/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-into/$».row.f) = nommG lib gul t x «s6/comp/$/soft-into/$».nomm :=
  «s6/comp/$/soft-into/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-into/$».row_at row275_checked gul t hx

/-- the formula of row 275: s6/comp/$/soft-into/$ -/
noncomputable def formula275 : Noun := (C (A 6) x814)

@[link_gen] theorem bell275_formula : (bellAt store table 275).fol = formula275 := by kernel_rfl

/-- The row of `s6/comp/$/into/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/into/$/^0/$».row : Row := row269

theorem «s6/comp/$/into/$/^0/$».row_at : table.get 269 = some «s6/comp/$/into/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/into/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/into/$/^0/$».nomm : Nomm := (Nomm.n7 (Nomm.n10 1022 (Nomm.n0 13) (Nomm.n0 1)) n1375)

theorem «s6/comp/$/into/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/into/$/^0/$».row.c = «s6/comp/$/into/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/into/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/into/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/into/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/into/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/into/$/^0/$».nomm :=
  «s6/comp/$/into/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/into/$/^0/$».row_at row269_checked gul t hx

/-- the formula of row 269: s6/comp/$/into/$/^0/$ -/
noncomputable def formula269 : Noun := (C (A 7) (C (C (A 10) (C (C (A 1022) (C (A 0) (A 13))) (C (A 0) (A 1)))) (C (A 6) x763)))

@[link_gen] theorem bell269_formula : (bellAt store table 269).fol = formula269 := by kernel_rfl

/-- The row of `s6/comp/$/into/$`. -/
noncomputable abbrev «s6/comp/$/into/$».row : Row := row137

theorem «s6/comp/$/into/$».row_at : table.get 137 = some «s6/comp/$/into/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/into/$`, as the dump has it. -/
noncomputable def «s6/comp/$/into/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) n1393)

theorem «s6/comp/$/into/$».nomm_eq : nommOf store table «s6/comp/$/into/$».row.c = «s6/comp/$/into/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/into/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/into/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/into/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/into/$».row.f) = nommG lib gul t x «s6/comp/$/into/$».nomm :=
  «s6/comp/$/into/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/into/$».row_at row137_checked gul t hx

/-- the formula of row 154: s6/spin-split/$ -/
noncomputable def formula154 : Noun := (C (A 7) (C (C (A 10) (C (C (A 27) (C (A 0) (A 27))) (C (A 0) (A 1)))) (C (A 8) (C (C (A 1) (C (A 0) (A 0))) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 60)))) x800))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))))

@[link_gen] theorem bell154_formula : (bellAt store table 154).fol = formula154 := by kernel_rfl

/-- The row of `s6/comp/$/past/$`. -/
noncomputable abbrev «s6/comp/$/past/$».row : Row := row130

theorem «s6/comp/$/past/$».row_at : table.get 130 = some «s6/comp/$/past/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/past/$`, as the dump has it. -/
noncomputable def «s6/comp/$/past/$».nomm : Nomm := (Nomm.n6 n1394 (Nomm.cons (Nomm.n0 12) (Nomm.n0 30)) n1397)

theorem «s6/comp/$/past/$».nomm_eq : nommOf store table «s6/comp/$/past/$».row.c = «s6/comp/$/past/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/past/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/past/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/past/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/past/$».row.f) = nommG lib gul t x «s6/comp/$/past/$».nomm :=
  «s6/comp/$/past/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/past/$».row_at row130_checked gul t hx

/-- The row of `s6/comp/$/soft-ask/$`. -/
noncomputable abbrev «s6/comp/$/soft-ask/$».row : Row := row170

theorem «s6/comp/$/soft-ask/$».row_at : table.get 170 = some «s6/comp/$/soft-ask/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-ask/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-ask/$».nomm : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n1 (A 1)))) (Nomm.n0 30) n1402)

theorem «s6/comp/$/soft-ask/$».nomm_eq : nommOf store table «s6/comp/$/soft-ask/$».row.c = «s6/comp/$/soft-ask/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-ask/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-ask/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-ask/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-ask/$».row.f) = nommG lib gul t x «s6/comp/$/soft-ask/$».nomm :=
  «s6/comp/$/soft-ask/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-ask/$».row_at row170_checked gul t hx

/-- the formula of row 170: s6/comp/$/soft-ask/$ -/
noncomputable def formula170 : Noun := (C (A 6) (C (C (A 9) (C (A 12026) (C (A 0) (A 7)))) (C (C (A 0) (A 30)) (C (A 8) (C Pill.comp.hf19972a198b6 (C (A 8) x816))))))

@[link_gen] theorem bell170_formula : (bellAt store table 170).fol = formula170 := by kernel_rfl

/-- the formula of row 263: None -/
noncomputable def formula263 : Noun := Pill.by.jab.battery

@[link_gen] theorem bell263_formula : (bellAt store table 263).fol = formula263 := by kernel_rfl

/-- The row of `s7/need-lazy/$`. -/
noncomputable abbrev «s7/need-lazy/$».row : Row := row242

theorem «s7/need-lazy/$».row_at : table.get 242 = some «s7/need-lazy/$».row := by kernel_rfl

/-- The nomm of `s7/need-lazy/$`, as the dump has it. -/
noncomputable def «s7/need-lazy/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1701736302) (A 0)) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C Pill.nh6820e7c569be (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 8) (C (C (A 9) (C (A 6098) (C (A 0) (A 32767)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) Pill.nh4e281856c11e) (C (A 0) (A 2)))))))))) Pill.comp.h71fd9e0501bb))) Pill.comp.hbc3df32630ef))) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n1 (C (C (A 1701736302) (A 0)) (A 0))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 21).fol) (some (Prod.mk (bellAt store table 21) none))))) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 65535) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.nh0475cec5e96d) (Nomm.n0 1))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))) (C (A 0) (A 1)))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (C (A 1701736302) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C Pill.nhb92b2d961ad2 (C (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 1524) (C (A 0) (A 1)))))) Pill.comp.h718d5d81c994)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 20) (C (A 0) (A 1)))))) Pill.comp.h33e37faac32a)))) Pill.comp.hbc3df32630ef))) (Nomm.n0 1)))))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))) (Nomm.n0 1))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n1 (A 0)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 323).fol) (some (Prod.mk (bellAt store table 323) none)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n5 (Nomm.n1 (C (C (C (A 1701736302) (A 0)) (A 0)) (A 0))) (Nomm.n0 2)) (Nomm.n0 1)) (Nomm.n0 6)))

theorem «s7/need-lazy/$».nomm_eq : nommOf store table «s7/need-lazy/$».row.c = «s7/need-lazy/$».nomm := by kernel_rfl

/-- **The first fact of `s7/need-lazy/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s7/need-lazy/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s7/need-lazy/$».row.k x) :
    minkR lib gul t x (store.env «s7/need-lazy/$».row.f) = nommG lib gul t x «s7/need-lazy/$».nomm :=
  «s7/need-lazy/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s7/need-lazy/$».row_at row242_checked gul t hx

/-- the formula of row 242: s7/need-lazy/$ -/
noncomputable def formula242 : Noun := (C (A 8) (C (C (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 20) (C (A 0) (A 1)))))) Pill.comp.h9ec1dc9ce37c)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 8) (C (C (A 9) (C (A 1407) (C (A 0) (A 65535)))) Pill.nh0d2a7cd19256)))) Pill.comp.h71fd9e0501bb))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell242_formula : (bellAt store table 242).fol = formula242 := by kernel_rfl

/-- the formula of row 323: None -/
noncomputable def formula323 : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell323_formula : (bellAt store table 323).fol = formula323 := by kernel_rfl

end Gen.RunTrap
end Link
end Formalization
