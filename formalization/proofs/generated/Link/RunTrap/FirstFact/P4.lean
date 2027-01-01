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

/-- The row of `s6/comp/$/copy/$`. -/
noncomputable abbrev «s6/comp/$/copy/$».row : Row := row32

theorem «s6/comp/$/copy/$».row_at : table.get 32 = some «s6/comp/$/copy/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/copy/$`, as the dump has it. -/
noncomputable def «s6/comp/$/copy/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) n195)

theorem «s6/comp/$/copy/$».nomm_eq : nommOf store table «s6/comp/$/copy/$».row.c = «s6/comp/$/copy/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/copy/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/copy/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/copy/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/copy/$».row.f) = nommG lib gul t x «s6/comp/$/copy/$».nomm :=
  «s6/comp/$/copy/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/copy/$».row_at row32_checked gul t hx

/-- the formula of row 32: s6/comp/$/copy/$ -/
noncomputable def formula32 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C Pill.comp.h09893c2610f2 (C (A 7) (C (C (A 10) (C (C (A 62) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x789)))))))))))

@[link_gen] theorem bell32_formula : (bellAt store table 32).fol = formula32 := by kernel_rfl

/-- The row of `s6/comp/$/must/$`. -/
noncomputable abbrev «s6/comp/$/must/$».row : Row := row33

theorem «s6/comp/$/must/$».row_at : table.get 33 = some «s6/comp/$/must/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/must/$`, as the dump has it. -/
noncomputable def «s6/comp/$/must/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 12)) (Nomm.cons (Nomm.cons (Nomm.n0 26) (Nomm.n0 6)) (Nomm.n0 30)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 12)) (Nomm.cons (Nomm.cons (Nomm.n0 13) (Nomm.n0 6)) (Nomm.n0 30)) (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n0 12) (Nomm.n10 2 (Nomm.n4 (Nomm.n0 12)) (Nomm.n0 6)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 62 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.cons (Nomm.cons (Nomm.n0 2) (Nomm.cons (Nomm.n1 (A 1752461154)) (Nomm.cons (Nomm.n0 2) (Nomm.n0 14)))) (Nomm.n0 62)))))) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n0 12) (Nomm.n10 2 (Nomm.n4 (Nomm.n0 12)) (Nomm.n0 6)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 62 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.cons (Nomm.cons (Nomm.n0 2) (Nomm.cons (Nomm.n1 (A 1936287860)) (Nomm.n0 2))) (Nomm.n0 62)))))) (Nomm.n11d 1936945012 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 12)) (Nomm.n11d 1851876717 (Nomm.n1 (A 8674333299775337837)) (Nomm.n0 0) (store.env 2)) (store.env 3891))))))

theorem «s6/comp/$/must/$».nomm_eq : nommOf store table «s6/comp/$/must/$».row.c = «s6/comp/$/must/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/must/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/must/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/must/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/must/$».row.f) = nommG lib gul t x «s6/comp/$/must/$».nomm :=
  «s6/comp/$/must/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/must/$».row_at row33_checked gul t hx

/-- the formula of row 33: s6/comp/$/must/$ -/
noncomputable def formula33 : Noun := Pill.comp.must.battery

@[link_gen] theorem bell33_formula : (bellAt store table 33).fol = formula33 := by kernel_rfl

/-- The row of `s6/comp/$/must-at/$`. -/
noncomputable abbrev «s6/comp/$/must-at/$».row : Row := row34

theorem «s6/comp/$/must-at/$».row_at : table.get 34 = some «s6/comp/$/must-at/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/must-at/$`, as the dump has it. -/
noncomputable def «s6/comp/$/must-at/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 26)) n197 n198)

theorem «s6/comp/$/must-at/$».nomm_eq : nommOf store table «s6/comp/$/must-at/$».row.c = «s6/comp/$/must-at/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/must-at/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/must-at/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/must-at/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/must-at/$».row.f) = nommG lib gul t x «s6/comp/$/must-at/$».nomm :=
  «s6/comp/$/must-at/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/must-at/$».row_at row34_checked gul t hx

/-- the formula of row 34: s6/comp/$/must-at/$ -/
noncomputable def formula34 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 26)))) x791))

@[link_gen] theorem bell34_formula : (bellAt store table 34).fol = formula34 := by kernel_rfl

/-- The row of `s6/comp/$/split-need/$`. -/
noncomputable abbrev «s6/comp/$/split-need/$».row : Row := row35

theorem «s6/comp/$/split-need/$».row_at : table.get 35 = some «s6/comp/$/split-need/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/split-need/$`, as the dump has it. -/
noncomputable def «s6/comp/$/split-need/$».nomm : Nomm := (Nomm.n6 (Nomm.n3 (Nomm.n0 24)) (Nomm.cons (Nomm.cons (Nomm.n0 24) (Nomm.n0 25)) (Nomm.n0 30)) n209)

theorem «s6/comp/$/split-need/$».nomm_eq : nommOf store table «s6/comp/$/split-need/$».row.c = «s6/comp/$/split-need/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/split-need/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/split-need/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/split-need/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/split-need/$».row.f) = nommG lib gul t x «s6/comp/$/split-need/$».nomm :=
  «s6/comp/$/split-need/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/split-need/$».row_at row35_checked gul t hx

/-- the formula of row 35: s6/comp/$/split-need/$ -/
noncomputable def formula35 : Noun := Pill.comp.split_need.battery

@[link_gen] theorem bell35_formula : (bellAt store table 35).fol = formula35 := by kernel_rfl

/-- The row of `s6/comp/$/sure-require-look/$/^0/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/sure-require-look/$/^0/$/^0/$».row : Row := row36

theorem «s6/comp/$/sure-require-look/$/^0/$/^0/$».row_at : table.get 36 = some «s6/comp/$/sure-require-look/$/^0/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/sure-require-look/$/^0/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/sure-require-look/$/^0/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 28)) n210 n227)

theorem «s6/comp/$/sure-require-look/$/^0/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/sure-require-look/$/^0/$/^0/$».row.c = «s6/comp/$/sure-require-look/$/^0/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/sure-require-look/$/^0/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/sure-require-look/$/^0/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/sure-require-look/$/^0/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/sure-require-look/$/^0/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/sure-require-look/$/^0/$/^0/$».nomm :=
  «s6/comp/$/sure-require-look/$/^0/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/sure-require-look/$/^0/$/^0/$».row_at row36_checked gul t hx

/-- the formula of row 36: s6/comp/$/sure-require-look/$/^0/$/^0/$ -/
noncomputable def formula36 : Noun := (C (A 6) x801)

@[link_gen] theorem bell36_formula : (bellAt store table 36).fol = formula36 := by kernel_rfl

/-- the formula of row 230: s16/mas/$ -/
noncomputable def formula230 : Noun := Pill.mas.battery

@[link_gen] theorem bell230_formula : (bellAt store table 230).fol = formula230 := by kernel_rfl

/-- the formula of row 231: s16/cap/$ -/
noncomputable def formula231 : Noun := Pill.cap.battery

@[link_gen] theorem bell231_formula : (bellAt store table 231).fol = formula231 := by kernel_rfl

/-- The row of `s6/comp/$/sure-require-look/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/sure-require-look/$/^0/$».row : Row := row37

theorem «s6/comp/$/sure-require-look/$/^0/$».row_at : table.get 37 = some «s6/comp/$/sure-require-look/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/sure-require-look/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/sure-require-look/$/^0/$».nomm : Nomm := (Nomm.n7 (Nomm.n10 126 (Nomm.n0 27) (Nomm.n0 1)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 12)) (Nomm.cons (Nomm.cons (Nomm.n0 52) (Nomm.n0 53)) (Nomm.n0 126)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 12)) (Nomm.n0 0) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) x801)) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 36).fol) (some (Prod.mk (bellAt store table 36) (Prod.mk none Sock.dunno)))))))))

theorem «s6/comp/$/sure-require-look/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/sure-require-look/$/^0/$».row.c = «s6/comp/$/sure-require-look/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/sure-require-look/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/sure-require-look/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/sure-require-look/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/sure-require-look/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/sure-require-look/$/^0/$».nomm :=
  «s6/comp/$/sure-require-look/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/sure-require-look/$/^0/$».row_at row37_checked gul t hx

/-- the formula of row 37: s6/comp/$/sure-require-look/$/^0/$ -/
noncomputable def formula37 : Noun := (C (A 7) x802)

@[link_gen] theorem bell37_formula : (bellAt store table 37).fol = formula37 := by kernel_rfl

/-- The row of `s6/looks/$`. -/
noncomputable abbrev «s6/looks/$».row : Row := row38

theorem «s6/looks/$».row_at : table.get 38 = some «s6/looks/$».row := by kernel_rfl

/-- The nomm of `s6/looks/$`, as the dump has it. -/
noncomputable def «s6/looks/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 262143) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 15)) (C (C (A 0) (A 0)) (C (C (A 0) (A 0)) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.sort.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1953656691) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 262143) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 219).fol) (some (Prod.mk (bellAt store table 219) (Prod.mk none Sock.dunno))))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n0 524287) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.gth.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6845543) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 232).fol) (some (Prod.mk (bellAt store table 232) (Prod.mk none Sock.dunno))))))

theorem «s6/looks/$».nomm_eq : nommOf store table «s6/looks/$».row.c = «s6/looks/$».nomm := by kernel_rfl

/-- **The first fact of `s6/looks/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/looks/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/looks/$».row.k x) :
    minkR lib gul t x (store.env «s6/looks/$».row.f) = nommG lib gul t x «s6/looks/$».nomm :=
  «s6/looks/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/looks/$».row_at row38_checked gul t hx

/-- the formula of row 38: s6/looks/$ -/
noncomputable def formula38 : Noun := (C (A 8) (C (C (A 9) (C (A 6257662) (C (A 0) (A 262143)))) x803))

@[link_gen] theorem bell38_formula : (bellAt store table 38).fol = formula38 := by kernel_rfl

/-- the formula of row 232: s15/sort/$ -/
noncomputable def formula232 : Noun := Pill.sort.battery

@[link_gen] theorem bell232_formula : (bellAt store table 232).fol = formula232 := by kernel_rfl

/-- The row of `s6/comp/$/sure-require-look/$`. -/
noncomputable abbrev «s6/comp/$/sure-require-look/$».row : Row := row39

theorem «s6/comp/$/sure-require-look/$».row_at : table.get 39 = some «s6/comp/$/sure-require-look/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/sure-require-look/$`, as the dump has it. -/
noncomputable def «s6/comp/$/sure-require-look/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 13)) (C (C (A 0) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.roll.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1819045746) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) n240)

theorem «s6/comp/$/sure-require-look/$».nomm_eq : nommOf store table «s6/comp/$/sure-require-look/$».row.c = «s6/comp/$/sure-require-look/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/sure-require-look/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/sure-require-look/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/sure-require-look/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/sure-require-look/$».row.f) = nommG lib gul t x «s6/comp/$/sure-require-look/$».nomm :=
  «s6/comp/$/sure-require-look/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/sure-require-look/$».row_at row39_checked gul t hx

/-- the formula of row 39: s6/comp/$/sure-require-look/$ -/
noncomputable def formula39 : Noun := (C (A 8) (C (C (A 9) (C (A 3128828) (C (A 0) (A 4194303)))) (C (A 9) Pill.comp.hbaa7659d2865)))

@[link_gen] theorem bell39_formula : (bellAt store table 39).fol = formula39 := by kernel_rfl

/-- the formula of row 105: None -/
noncomputable def formula105 : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell105_formula : (bellAt store table 105).fol = formula105 := by kernel_rfl

/-- the formula of row 233: s15/roll/$ -/
noncomputable def formula233 : Noun := Pill.roll.battery

@[link_gen] theorem bell233_formula : (bellAt store table 233).fol = formula233 := by kernel_rfl

end Gen.RunTrap
end Link
end Formalization
