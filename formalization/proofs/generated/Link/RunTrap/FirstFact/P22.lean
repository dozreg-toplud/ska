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

/-- The row of `row111/`. -/
noncomputable abbrev «row111/».row : Row := row111

theorem «row111/».row_at : table.get 111 = some «row111/».row := by kernel_rfl

/-- The nomm of `row111/`, as the dump has it. -/
noncomputable def «row111/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row111/».nomm_eq : nommOf store table «row111/».row.c = «row111/».nomm := by kernel_rfl

/-- **The first fact of `row111/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row111/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row111/».row.k x) :
    minkR lib gul t x (store.env «row111/».row.f) = nommG lib gul t x «row111/».nomm :=
  «row111/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row111/».row_at row111_checked gul t hx

/-- The row of `row112/`. -/
noncomputable abbrev «row112/».row : Row := row112

theorem «row112/».row_at : table.get 112 = some «row112/».row := by kernel_rfl

/-- The nomm of `row112/`, as the dump has it. -/
noncomputable def «row112/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row112/».nomm_eq : nommOf store table «row112/».row.c = «row112/».nomm := by kernel_rfl

/-- **The first fact of `row112/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row112/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row112/».row.k x) :
    minkR lib gul t x (store.env «row112/».row.f) = nommG lib gul t x «row112/».nomm :=
  «row112/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row112/».row_at row112_checked gul t hx

/-- The row of `row210/`. -/
noncomputable abbrev «row210/».row : Row := row210

theorem «row210/».row_at : table.get 210 = some «row210/».row := by kernel_rfl

/-- The nomm of `row210/`, as the dump has it. -/
noncomputable def «row210/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row210/».nomm_eq : nommOf store table «row210/».row.c = «row210/».nomm := by kernel_rfl

/-- **The first fact of `row210/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row210/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row210/».row.k x) :
    minkR lib gul t x (store.env «row210/».row.f) = nommG lib gul t x «row210/».nomm :=
  «row210/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row210/».row_at row210_checked gul t hx

/-- The row of `row227/`. -/
noncomputable abbrev «row227/».row : Row := row227

theorem «row227/».row_at : table.get 227 = some «row227/».row := by kernel_rfl

/-- The nomm of `row227/`, as the dump has it. -/
noncomputable def «row227/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C x560 (C (C (A 7) x1170) (C (C (A 7) x561) (C (A 8) (C Pill.nh1294c914da39 x1171)))))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 26998) (C (C (A 0) (A 7)) (C (C (A 1701999981) (C (A 9) (C (A 4) (C (A 0) (A 1))))) (C (C (A 1702131053) (C (A 9) (C (A 23) (C (A 0) (A 1))))) (A 0)))))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 1))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 7) (C (C (A 0) (A 14)) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) (C Pill.nh44b61f41102d Pill.nh567bfa994b9b))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C Pill.nh0dd5015f7e83 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 4)))) (C Pill.nhaf95c33bf956 (C (A 11) (C (C (A 1936945012) (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 4))))) (C (C (A 1) (A 1)) (C (A 0) (A 5))))))))))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1701606765) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 328).fol) (some (Prod.mk (bellAt store table 328) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 4)) (Nomm.n0 5) (Nomm.n11d 1936945012 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 4)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 0) (A 0)) (C (A 11) (C (C (A 1851876717) (C (C (A 1) (C (A 0) (A 28))) (C (A 0) (A 1)))) Pill.comp.h07541e01ff6d)))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 13) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 329).fol) (some (Prod.mk (bellAt store table 329) (Prod.mk none Sock.dunno)))))) (store.env 20131))))

theorem «row227/».nomm_eq : nommOf store table «row227/».row.c = «row227/».nomm := by kernel_rfl

/-- **The first fact of `row227/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row227/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row227/».row.k x) :
    minkR lib gul t x (store.env «row227/».row.f) = nommG lib gul t x «row227/».nomm :=
  «row227/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row227/».row_at row227_checked gul t hx

/-- the formula of row 328: s13/mule/$ -/
noncomputable def formula328 : Noun := (C (A 8) (C Pill.nh0dd5015f7e83 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 4)))) (C Pill.nhaf95c33bf956 (C (A 11) (C (C (A 1936945012) (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 4))))) (C (C (A 1) (A 1)) (C (A 0) (A 5))))))))))

@[link_gen] theorem bell328_formula : (bellAt store table 328).fol = formula328 := by kernel_rfl

/-- the formula of row 329: s12/mean/$ -/
noncomputable def formula329 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 0) (A 0)) (C (A 11) (C (C (A 1851876717) (C (C (A 1) (C (A 0) (A 28))) (C (A 0) (A 1)))) Pill.comp.h07541e01ff6d)))))

@[link_gen] theorem bell329_formula : (bellAt store table 329).fol = formula329 := by kernel_rfl

/-- The row of `row228/`. -/
noncomputable abbrev «row228/».row : Row := row228

theorem «row228/».row_at : table.get 228 = some «row228/».row := by kernel_rfl

/-- The nomm of `row228/`, as the dump has it. -/
noncomputable def «row228/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C x560 (C (C (A 7) x1170) (C (C (A 7) x561) (C (A 8) (C Pill.nh1294c914da39 x1171)))))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 26998) (C (C (A 0) (A 7)) (C (C (A 1701999981) (C (A 9) (C (A 4) (C (A 0) (A 1))))) (C (C (A 1702131053) (C (A 9) (C (A 23) (C (A 0) (A 1))))) (A 0)))))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 1))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 7) (C (C (A 0) (A 14)) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) (C Pill.nh44b61f41102d Pill.nh567bfa994b9b))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C Pill.nh0dd5015f7e83 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 4)))) (C Pill.nhaf95c33bf956 (C (A 11) (C (C (A 1936945012) (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 4))))) (C (C (A 1) (A 1)) (C (A 0) (A 5))))))))))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1701606765) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 330).fol) (some (Prod.mk (bellAt store table 330) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 4)) (Nomm.n0 5) (Nomm.n11d 1936945012 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 4)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 0) (A 0)) (C (A 11) (C (C (A 1851876717) (C (C (A 1) (C (A 0) (A 28))) (C (A 0) (A 1)))) Pill.comp.h07541e01ff6d)))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 13) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 329).fol) (some (Prod.mk (bellAt store table 329) (Prod.mk none Sock.dunno)))))) (store.env 20131))))

theorem «row228/».nomm_eq : nommOf store table «row228/».row.c = «row228/».nomm := by kernel_rfl

/-- **The first fact of `row228/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row228/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row228/».row.k x) :
    minkR lib gul t x (store.env «row228/».row.f) = nommG lib gul t x «row228/».nomm :=
  «row228/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row228/».row_at row228_checked gul t hx

/-- the formula of row 330: s13/mule/$ -/
noncomputable def formula330 : Noun := (C (A 8) (C Pill.nh0dd5015f7e83 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 4)))) (C Pill.nhaf95c33bf956 (C (A 11) (C (C (A 1936945012) (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 4))))) (C (C (A 1) (A 1)) (C (A 0) (A 5))))))))))

@[link_gen] theorem bell330_formula : (bellAt store table 330).fol = formula330 := by kernel_rfl

/-- The row of `row247/`. -/
noncomputable abbrev «row247/».row : Row := row247

theorem «row247/».row_at : table.get 247 = some «row247/».row := by kernel_rfl

/-- The nomm of `row247/`, as the dump has it. -/
noncomputable def «row247/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.in.run.loop) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 347).fol) (some (Prod.mk (bellAt store table 347) (Prod.mk none Sock.dunno)))))))

theorem «row247/».nomm_eq : nommOf store table «row247/».row.c = «row247/».nomm := by kernel_rfl

/-- **The first fact of `row247/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row247/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row247/».row.k x) :
    minkR lib gul t x (store.env «row247/».row.f) = nommG lib gul t x «row247/».nomm :=
  «row247/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row247/».row_at row247_checked gul t hx

/-- the formula of row 347: None -/
noncomputable def formula347 : Noun := Pill.in.run.loop

@[link_gen] theorem bell347_formula : (bellAt store table 347).fol = formula347 := by kernel_rfl

/-- The row of `row252/`. -/
noncomputable abbrev «row252/».row : Row := row252

theorem «row252/».row_at : table.get 252 = some «row252/».row := by kernel_rfl

/-- The nomm of `row252/`, as the dump has it. -/
noncomputable def «row252/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 62)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 8) (C (C (A 0) (A 14)) Pill.comp.h50171f255803)) (C (C (A 6) (C Pill.by.h0b6ed0246ccb (C (C (A 6) (C Pill.by.had8a5cd6ec48 (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 353).fol) (some (Prod.mk (bellAt store table 353) (Prod.mk none Sock.dunno))))))

theorem «row252/».nomm_eq : nommOf store table «row252/».row.c = «row252/».nomm := by kernel_rfl

/-- **The first fact of `row252/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row252/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row252/».row.k x) :
    minkR lib gul t x (store.env «row252/».row.f) = nommG lib gul t x «row252/».nomm :=
  «row252/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row252/».row_at row252_checked gul t hx

/-- the formula of row 353: None -/
noncomputable def formula353 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 62)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 8) (C (C (A 0) (A 14)) Pill.comp.h50171f255803)) (C (C (A 6) (C Pill.by.h0b6ed0246ccb (C (C (A 6) (C Pill.by.had8a5cd6ec48 (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))))))

@[link_gen] theorem bell353_formula : (bellAt store table 353).fol = formula353 := by kernel_rfl

/-- The row of `row267/`. -/
noncomputable abbrev «row267/».row : Row := row267

theorem «row267/».row_at : table.get 267 = some «row267/».row := by kernel_rfl

/-- The nomm of `row267/`, as the dump has it. -/
noncomputable def «row267/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row267/».nomm_eq : nommOf store table «row267/».row.c = «row267/».nomm := by kernel_rfl

/-- **The first fact of `row267/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row267/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row267/».row.k x) :
    minkR lib gul t x (store.env «row267/».row.f) = nommG lib gul t x «row267/».nomm :=
  «row267/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row267/».row_at row267_checked gul t hx

end Gen.RunTrap
end Link
end Formalization
