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

/-- The row of `row223/`. -/
noncomputable abbrev «row223/».row : Row := row223

theorem «row223/».row_at : table.get 223 = some «row223/».row := by kernel_rfl

/-- The nomm of `row223/`, as the dump has it. -/
noncomputable def «row223/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.n0 117) (Nomm.n7 (Nomm.n10 117 (Nomm.n7 (Nomm.n10 117 (Nomm.n7 (Nomm.cons (Nomm.n0 14) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 252) (Nomm.n0 245)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 316).fol) (some (Prod.mk (bellAt store table 316) none))))) (Nomm.n10 62 (Nomm.n0 250) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 223).fol) (some (Prod.mk (bellAt store table 223) none)))) (Nomm.n10 62 (Nomm.n0 251) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 223).fol) (some (Prod.mk (bellAt store table 223) none)))))

theorem «row223/».nomm_eq : nommOf store table «row223/».row.c = «row223/».nomm := by kernel_rfl

/-- **The first fact of `row223/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row223/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row223/».row.k x) :
    minkR lib gul t x (store.env «row223/».row.f) = nommG lib gul t x «row223/».nomm :=
  «row223/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row223/».row_at row223_checked gul t hx

/-- the formula of row 223: None -/
noncomputable def formula223 : Noun := Pill.by.rep.loop

@[link_gen] theorem bell223_formula : (bellAt store table 223).fol = formula223 := by kernel_rfl

/-- the formula of row 316: s6/compile-scc-in/$/^1/$ -/
noncomputable def formula316 : Noun := (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 2097151)))) Pill.nhde31e6251077)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 8) x551) Pill.comp.h50171f255803)))))) (C (A 0) (A 2))))))))

@[link_gen] theorem bell316_formula : (bellAt store table 316).fol = formula316 := by kernel_rfl

/-- The row of `row226/`. -/
noncomputable abbrev «row226/».row : Row := row226

theorem «row226/».row_at : table.get 226 = some «row226/».row := by kernel_rfl

/-- The nomm of `row226/`, as the dump has it. -/
noncomputable def «row226/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row226/».nomm_eq : nommOf store table «row226/».row.c = «row226/».nomm := by kernel_rfl

/-- **The first fact of `row226/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row226/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row226/».row.k x) :
    minkR lib gul t x (store.env «row226/».row.f) = nommG lib gul t x «row226/».nomm :=
  «row226/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row226/».row_at row226_checked gul t hx

/-- the formula of row 226: None -/
noncomputable def formula226 : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell226_formula : (bellAt store table 226).fol = formula226 := by kernel_rfl

/-- The row of `row227/`. -/
noncomputable abbrev «row227/».row : Row := row227

theorem «row227/».row_at : table.get 227 = some «row227/».row := by kernel_rfl

/-- The nomm of `row227/`, as the dump has it. -/
noncomputable def «row227/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 14)) (Nomm.n0 62) n1942)

theorem «row227/».nomm_eq : nommOf store table «row227/».row.c = «row227/».nomm := by kernel_rfl

/-- **The first fact of `row227/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row227/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row227/».row.k x) :
    minkR lib gul t x (store.env «row227/».row.f) = nommG lib gul t x «row227/».nomm :=
  «row227/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row227/».row_at row227_checked gul t hx

/-- the formula of row 227: None -/
noncomputable def formula227 : Noun := Pill.in.uni.loop

@[link_gen] theorem bell227_formula : (bellAt store table 227).fol = formula227 := by kernel_rfl

/-- the formula of row 256: s15/gor/$ -/
noncomputable def formula256 : Noun := Pill.gor.battery

@[link_gen] theorem bell256_formula : (bellAt store table 256).fol = formula256 := by kernel_rfl

/-- the formula of row 317: s15/mor/$ -/
noncomputable def formula317 : Noun := Pill.mor.battery

@[link_gen] theorem bell317_formula : (bellAt store table 317).fol = formula317 := by kernel_rfl

/-- The row of `row240/`. -/
noncomputable abbrev «row240/».row : Row := row240

theorem «row240/».row_at : table.get 240 = some «row240/».row := by kernel_rfl

/-- The nomm of `row240/`, as the dump has it. -/
noncomputable def «row240/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n0 14) (Nomm.n0 248)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 505) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 6))))) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.gor.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7499623) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 30) (Nomm.n0 504)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 256).fol) (some (Prod.mk (bellAt store table 256) none))))) (Nomm.n7 (Nomm.n10 62 (Nomm.n0 250) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 240).fol) (some (Prod.mk (bellAt store table 240) none)))) (Nomm.n7 (Nomm.n10 62 (Nomm.n0 251) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 240).fol) (some (Prod.mk (bellAt store table 240) none)))))))

theorem «row240/».nomm_eq : nommOf store table «row240/».row.c = «row240/».nomm := by kernel_rfl

/-- **The first fact of `row240/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row240/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row240/».row.k x) :
    minkR lib gul t x (store.env «row240/».row.f) = nommG lib gul t x «row240/».nomm :=
  «row240/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row240/».row_at row240_checked gul t hx

/-- the formula of row 240: None -/
noncomputable def formula240 : Noun := Pill.by.get.loop

@[link_gen] theorem bell240_formula : (bellAt store table 240).fol = formula240 := by kernel_rfl

/-- The row of `row255/`. -/
noncomputable abbrev «row255/».row : Row := row255

theorem «row255/».row_at : table.get 255 = some «row255/».row := by kernel_rfl

/-- The nomm of `row255/`, as the dump has it. -/
noncomputable def «row255/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.n0 117) (Nomm.n7 (Nomm.n10 117 (Nomm.n7 (Nomm.n10 117 (Nomm.n7 (Nomm.cons (Nomm.n0 14) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 252) (Nomm.n0 245)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 270).fol) (some (Prod.mk (bellAt store table 270) none))))) (Nomm.n10 62 (Nomm.n0 250) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 255).fol) (some (Prod.mk (bellAt store table 255) none)))) (Nomm.n10 62 (Nomm.n0 251) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 255).fol) (some (Prod.mk (bellAt store table 255) none)))))

theorem «row255/».nomm_eq : nommOf store table «row255/».row.c = «row255/».nomm := by kernel_rfl

/-- **The first fact of `row255/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row255/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row255/».row.k x) :
    minkR lib gul t x (store.env «row255/».row.f) = nommG lib gul t x «row255/».nomm :=
  «row255/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row255/».row_at row255_checked gul t hx

/-- the formula of row 255: None -/
noncomputable def formula255 : Noun := Pill.by.rep.loop

@[link_gen] theorem bell255_formula : (bellAt store table 255).fol = formula255 := by kernel_rfl

/-- The row of `row257/`. -/
noncomputable abbrev «row257/».row : Row := row257

theorem «row257/».row_at : table.get 257 = some «row257/».row := by kernel_rfl

/-- The nomm of `row257/`, as the dump has it. -/
noncomputable def «row257/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 14)) (Nomm.n0 62) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 1) (C (A 6) x953)) (C (A 9) (C (A 2) (C (A 0) (A 1))))))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6711650) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 120) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 335).fol) (some (Prod.mk (bellAt store table 335) none))))) (Nomm.n0 1)) (Nomm.n11d 1936945012 (Nomm.n3 (Nomm.n0 2)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n10 62 (Nomm.n0 4) (Nomm.n10 14 (Nomm.n0 122) (Nomm.n0 3))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 257).fol) (some (Prod.mk (bellAt store table 257) none)))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n10 62 (Nomm.n0 13) (Nomm.n10 14 (Nomm.n0 251) (Nomm.n0 7))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 257).fol) (some (Prod.mk (bellAt store table 257) none)))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.by.dif.loop0) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 336).fol) (some (Prod.mk (bellAt store table 336) none))))))) (store.env 27993))))

theorem «row257/».nomm_eq : nommOf store table «row257/».row.c = «row257/».nomm := by kernel_rfl

/-- **The first fact of `row257/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row257/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row257/».row.k x) :
    minkR lib gul t x (store.env «row257/».row.f) = nommG lib gul t x «row257/».nomm :=
  «row257/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row257/».row_at row257_checked gul t hx

/-- the formula of row 257: None -/
noncomputable def formula257 : Noun := Pill.by.dif.loop1

@[link_gen] theorem bell257_formula : (bellAt store table 257).fol = formula257 := by kernel_rfl

/-- the formula of row 335: None -/
noncomputable def formula335 : Noun := (C (A 8) (C (C (A 1) (C (A 6) x953)) (C (A 9) (C (A 2) (C (A 0) (A 1))))))

@[link_gen] theorem bell335_formula : (bellAt store table 335).fol = formula335 := by kernel_rfl

/-- the formula of row 336: None -/
noncomputable def formula336 : Noun := Pill.by.dif.loop0

@[link_gen] theorem bell336_formula : (bellAt store table 336).fol = formula336 := by kernel_rfl

/-- The row of `row258/`. -/
noncomputable abbrev «row258/».row : Row := row258

theorem «row258/».row_at : table.get 258 = some «row258/».row := by kernel_rfl

/-- The nomm of `row258/`, as the dump has it. -/
noncomputable def «row258/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.n0 117) (Nomm.n7 (Nomm.n10 117 (Nomm.n7 (Nomm.n10 117 (Nomm.n7 (Nomm.cons (Nomm.n0 14) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 252) (Nomm.n0 245)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 271).fol) (some (Prod.mk (bellAt store table 271) none))))) (Nomm.n10 62 (Nomm.n0 250) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 258).fol) (some (Prod.mk (bellAt store table 258) none)))) (Nomm.n10 62 (Nomm.n0 251) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 258).fol) (some (Prod.mk (bellAt store table 258) none)))))

theorem «row258/».nomm_eq : nommOf store table «row258/».row.c = «row258/».nomm := by kernel_rfl

/-- **The first fact of `row258/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row258/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row258/».row.k x) :
    minkR lib gul t x (store.env «row258/».row.f) = nommG lib gul t x «row258/».nomm :=
  «row258/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row258/».row_at row258_checked gul t hx

/-- the formula of row 258: None -/
noncomputable def formula258 : Noun := Pill.by.rep.loop

@[link_gen] theorem bell258_formula : (bellAt store table 258).fol = formula258 := by kernel_rfl

/-- The row of `row267/`. -/
noncomputable abbrev «row267/».row : Row := row267

theorem «row267/».row_at : table.get 267 = some «row267/».row := by kernel_rfl

/-- The nomm of `row267/`, as the dump has it. -/
noncomputable def «row267/».nomm : Nomm := (Nomm.n7 n1953 (Nomm.n7 (Nomm.cons (Nomm.n5 (Nomm.n1 (C (A 0) (C (A 0) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 2)) (Nomm.n0 1)) (Nomm.n0 6)))

theorem «row267/».nomm_eq : nommOf store table «row267/».row.c = «row267/».nomm := by kernel_rfl

/-- **The first fact of `row267/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row267/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row267/».row.k x) :
    minkR lib gul t x (store.env «row267/».row.f) = nommG lib gul t x «row267/».nomm :=
  «row267/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row267/».row_at row267_checked gul t hx

/-- the formula of row 267: None -/
noncomputable def formula267 : Noun := (C (A 8) (C (C (C (A 8) (C (C (A 9) (C (A 40415) (C (A 0) (A 32767)))) Pill.nh65b6c05a676d)) x547) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell267_formula : (bellAt store table 267).fol = formula267 := by kernel_rfl

/-- the formula of row 340: s15/map/$/^0/$ -/
noncomputable def formula340 : Noun := (C (A 8) (C (C (A 8) x564) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell340_formula : (bellAt store table 340).fol = formula340 := by kernel_rfl

/-- the formula of row 341: None -/
noncomputable def formula341 : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell341_formula : (bellAt store table 341).fol = formula341 := by kernel_rfl

/-- the formula of row 342: None -/
noncomputable def formula342 : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell342_formula : (bellAt store table 342).fol = formula342 := by kernel_rfl

end Gen.RunTrap
end Link
end Formalization
