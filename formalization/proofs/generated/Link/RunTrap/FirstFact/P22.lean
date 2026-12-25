import proofs.generated.Link.RunTrap.FirstFact.Defs

/-
The first fact of some arms of this table (`ARM.runs_nomm`): `+mink` on the arm's formula in the pill returns what the
Lean evaluator of nomm returns on the arm's nomm.  It follows from the row's check by the theorem of the checker.
Arms: s6/comp/$/add-ops/$ s6/comp/$/emir/$ s6/comp/$/emit/$ s6/comp/$/bomb/$ s6/comp/$/callee-compiled/$ s6/comp/$/callee-need/$ s6/comp/$/callee-sure/$ s6/scc-of/$ s6/compile-scc-in/$/^0/$ s6/compile-scc-in/$ s6/compile-scc/$ s3/compiled-nary/$ s6/compile-unary/$ s3/compiled-mono/$ s7/need/$ s7/lazy-way/$+ s15/set/$/^0/$+ s7/sure/$ s7/lazy-ent/$ s6/comp/$/flatten-need/$ s6/comp/$/lax-whole/$ s6/comp/$/insert-hop/$ s6/comp/$/copy-need-make-ops/$/^0/$ s6/comp/$/copy-need-make-ops/$ s6/comp/$/ent-ne/$ s6/comp/$/copy-lazy/$/^1/$ s6/comp/$/copy-lazy/$/^3/$ s6/comp/$/copy-lazy/$ s6/comp/$/copy/$ s6/comp/$/must/$ s6/comp/$/must-at/$ s6/comp/$/split-need/$ s6/comp/$/sure-require-look/$/^0/$/^0/$ s6/comp/$/sure-require-look/$/^0/$ s6/looks/$ s6/comp/$/sure-require-look/$+ s6/comp/$/split-sure/$/^0/$ s6/comp/$/split-sure/$+ s6/gep/$ s6/comp/$/set-tag/$ s6/comp/$/soft-rel/$ s6/comp/$/fork-need/$/^0/$ s6/comp/$/fork-need/$ s6/comp/$/fork-sure/$ s6/comp/$/forl/$ s6/comp/$/from-sure/$ s6/comp/$/from/$/^0/$ s6/comp/$/from/$ s6/comp/$/ent-if/$ s6/comp/$/lazy-bound/$ s6/comp/$/mono-try-call/$/^0/$ s6/comp/$/mono-try-call/$ s6/comp/$/need-ord-alloc-regs/$ s6/comp/$/run/$/^0/simple-next s6/comp/$/side/$ s6/comp/$/laze-bound/$ s6/comp/$/laze-side/$ s6/comp/$/laze-sect/$ s6/comp/$/soft-name/$ s6/comp/$/soft-new/$ s6/comp/$/soft-axes/$/^0/$ s6/comp/$/soft-axes/$ s6/hinted/$+ s6/comp/$/laze-past/$ s6/sure-at/$ s6/need-soft/$ s6/none-equivalent/$+ s6/comp/$/laze-none-equivalent/$+ s8/safe-nomm/$ s8/safe-fol-fol/$ s6/comp/$/soft-bond/$+ s6/comp/$/soft-look/$ s6/comp/$/soft-sane/$ s6/comp/$/soft-end/$ s6/comp/$/soft-from/$/^0/$ s6/comp/$/soft-from/$/^1/$ s6/comp/$/soft-from/$ s6/need-ord-edit/$ s6/sound-far/$+ s6/comp/$/sound/$ s6/need-to-ordered/$+ s6/comp/$/past-if/$ s6/comp/$/run/$/^0/$ s6/comp/$/run/$ s6/comp/$/cell-sound/$ (firstfact.py --alone).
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
noncomputable def «row223/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 14)) (Nomm.n0 62) (Nomm.n7 (Nomm.n10 62 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.put.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7632240) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 120) (Nomm.n0 121)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 92).fol) (some (Prod.mk (bellAt store table 92) (Prod.mk none Sock.dunno)))))) (Nomm.n10 14 (Nomm.n0 29) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 223).fol) (some (Prod.mk (bellAt store table 223) (Prod.mk none Sock.dunno))))))

theorem «row223/».nomm_eq : nommOf store table «row223/».row.c = «row223/».nomm := by kernel_rfl

/-- **The first fact of `row223/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row223/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row223/».row.k x) :
    minkR lib gul t x (store.env «row223/».row.f) = nommG lib gul t x «row223/».nomm :=
  «row223/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row223/».row_at row223_checked gul t hx

/-- the formula of row 223: None -/
noncomputable def formula223 : Noun := Pill.by.gas.loop

@[link_gen] theorem bell223_formula : (bellAt store table 223).fol = formula223 := by kernel_rfl

/-- The row of `row224/`. -/
noncomputable abbrev «row224/».row : Row := row224

theorem «row224/».row_at : table.get 224 = some «row224/».row := by kernel_rfl

/-- The nomm of `row224/`, as the dump has it. -/
noncomputable def «row224/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.n0 117) (Nomm.n7 (Nomm.n10 117 (Nomm.n7 (Nomm.n10 117 (Nomm.n7 (Nomm.cons (Nomm.n0 14) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 252) (Nomm.n0 245)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 317).fol) (some (Prod.mk (bellAt store table 317) (Prod.mk none Sock.dunno)))))) (Nomm.n10 62 (Nomm.n0 250) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 224).fol) (some (Prod.mk (bellAt store table 224) (Prod.mk none Sock.dunno))))) (Nomm.n10 62 (Nomm.n0 251) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 224).fol) (some (Prod.mk (bellAt store table 224) (Prod.mk none Sock.dunno))))))

theorem «row224/».nomm_eq : nommOf store table «row224/».row.c = «row224/».nomm := by kernel_rfl

/-- **The first fact of `row224/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row224/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row224/».row.k x) :
    minkR lib gul t x (store.env «row224/».row.f) = nommG lib gul t x «row224/».nomm :=
  «row224/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row224/».row_at row224_checked gul t hx

/-- the formula of row 224: None -/
noncomputable def formula224 : Noun := Pill.by.rep.loop

@[link_gen] theorem bell224_formula : (bellAt store table 224).fol = formula224 := by kernel_rfl

/-- the formula of row 317: s6/compile-scc-in/$/^1/$ -/
noncomputable def formula317 : Noun := (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 2097151)))) Pill.nhde31e6251077)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 8) x550) Pill.comp.h50171f255803)))))) (C (A 0) (A 2))))))))

@[link_gen] theorem bell317_formula : (bellAt store table 317).fol = formula317 := by kernel_rfl

/-- The row of `row229/`. -/
noncomputable abbrev «row229/».row : Row := row229

theorem «row229/».row_at : table.get 229 = some «row229/».row := by kernel_rfl

/-- The nomm of `row229/`, as the dump has it. -/
noncomputable def «row229/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row229/».nomm_eq : nommOf store table «row229/».row.c = «row229/».nomm := by kernel_rfl

/-- **The first fact of `row229/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row229/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row229/».row.k x) :
    minkR lib gul t x (store.env «row229/».row.f) = nommG lib gul t x «row229/».nomm :=
  «row229/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row229/».row_at row229_checked gul t hx

/-- the formula of row 229: None -/
noncomputable def formula229 : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell229_formula : (bellAt store table 229).fol = formula229 := by kernel_rfl

/-- The row of `row230/`. -/
noncomputable abbrev «row230/».row : Row := row230

theorem «row230/».row_at : table.get 230 = some «row230/».row := by kernel_rfl

/-- The nomm of `row230/`, as the dump has it. -/
noncomputable def «row230/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 14)) (Nomm.n0 62) n2020)

theorem «row230/».nomm_eq : nommOf store table «row230/».row.c = «row230/».nomm := by kernel_rfl

/-- **The first fact of `row230/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row230/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row230/».row.k x) :
    minkR lib gul t x (store.env «row230/».row.f) = nommG lib gul t x «row230/».nomm :=
  «row230/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row230/».row_at row230_checked gul t hx

/-- the formula of row 230: None -/
noncomputable def formula230 : Noun := Pill.in.uni.loop

@[link_gen] theorem bell230_formula : (bellAt store table 230).fol = formula230 := by kernel_rfl

/-- the formula of row 248: s15/gor/$ -/
noncomputable def formula248 : Noun := Pill.gor.battery

@[link_gen] theorem bell248_formula : (bellAt store table 248).fol = formula248 := by kernel_rfl

/-- the formula of row 318: s15/mor/$ -/
noncomputable def formula318 : Noun := Pill.mor.battery

@[link_gen] theorem bell318_formula : (bellAt store table 318).fol = formula318 := by kernel_rfl

/-- The row of `row241/`. -/
noncomputable abbrev «row241/».row : Row := row241

theorem «row241/».row_at : table.get 241 = some «row241/».row := by kernel_rfl

/-- The nomm of `row241/`, as the dump has it. -/
noncomputable def «row241/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n0 14) (Nomm.n0 248)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 505) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 6))))) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.gor.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7499623) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 30) (Nomm.n0 504)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 248).fol) (some (Prod.mk (bellAt store table 248) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.n10 62 (Nomm.n0 250) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 241).fol) (some (Prod.mk (bellAt store table 241) (Prod.mk none Sock.dunno))))) (Nomm.n7 (Nomm.n10 62 (Nomm.n0 251) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 241).fol) (some (Prod.mk (bellAt store table 241) (Prod.mk none Sock.dunno))))))))

theorem «row241/».nomm_eq : nommOf store table «row241/».row.c = «row241/».nomm := by kernel_rfl

/-- **The first fact of `row241/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row241/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row241/».row.k x) :
    minkR lib gul t x (store.env «row241/».row.f) = nommG lib gul t x «row241/».nomm :=
  «row241/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row241/».row_at row241_checked gul t hx

/-- the formula of row 241: None -/
noncomputable def formula241 : Noun := Pill.by.get.loop

@[link_gen] theorem bell241_formula : (bellAt store table 241).fol = formula241 := by kernel_rfl

/-- The row of `row249/`. -/
noncomputable abbrev «row249/».row : Row := row249

theorem «row249/».row_at : table.get 249 = some «row249/».row := by kernel_rfl

/-- The nomm of `row249/`, as the dump has it. -/
noncomputable def «row249/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.n0 117) (Nomm.n7 (Nomm.n10 117 (Nomm.n7 (Nomm.n10 117 (Nomm.n7 (Nomm.cons (Nomm.n0 14) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 252) (Nomm.n0 245)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 271).fol) (some (Prod.mk (bellAt store table 271) (Prod.mk none Sock.dunno)))))) (Nomm.n10 62 (Nomm.n0 250) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 249).fol) (some (Prod.mk (bellAt store table 249) (Prod.mk none Sock.dunno))))) (Nomm.n10 62 (Nomm.n0 251) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 249).fol) (some (Prod.mk (bellAt store table 249) (Prod.mk none Sock.dunno))))))

theorem «row249/».nomm_eq : nommOf store table «row249/».row.c = «row249/».nomm := by kernel_rfl

/-- **The first fact of `row249/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row249/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row249/».row.k x) :
    minkR lib gul t x (store.env «row249/».row.f) = nommG lib gul t x «row249/».nomm :=
  «row249/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row249/».row_at row249_checked gul t hx

/-- the formula of row 249: None -/
noncomputable def formula249 : Noun := Pill.by.rep.loop

@[link_gen] theorem bell249_formula : (bellAt store table 249).fol = formula249 := by kernel_rfl

/-- The row of `row250/`. -/
noncomputable abbrev «row250/».row : Row := row250

theorem «row250/».row_at : table.get 250 = some «row250/».row := by kernel_rfl

/-- The nomm of `row250/`, as the dump has it. -/
noncomputable def «row250/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 14)) (Nomm.n0 62) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 1) (C (A 6) x956)) (C (A 9) (C (A 2) (C (A 0) (A 1))))))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6711650) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 120) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 328).fol) (some (Prod.mk (bellAt store table 328) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n11d 1936945012 (Nomm.n3 (Nomm.n0 2)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n10 62 (Nomm.n0 4) (Nomm.n10 14 (Nomm.n0 122) (Nomm.n0 3))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 250).fol) (some (Prod.mk (bellAt store table 250) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n10 62 (Nomm.n0 13) (Nomm.n10 14 (Nomm.n0 251) (Nomm.n0 7))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 250).fol) (some (Prod.mk (bellAt store table 250) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.by.dif.loop0) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 329).fol) (some (Prod.mk (bellAt store table 329) (Prod.mk none Sock.dunno)))))))) (store.env 27989))))

theorem «row250/».nomm_eq : nommOf store table «row250/».row.c = «row250/».nomm := by kernel_rfl

/-- **The first fact of `row250/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row250/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row250/».row.k x) :
    minkR lib gul t x (store.env «row250/».row.f) = nommG lib gul t x «row250/».nomm :=
  «row250/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row250/».row_at row250_checked gul t hx

/-- the formula of row 250: None -/
noncomputable def formula250 : Noun := Pill.by.dif.loop1

@[link_gen] theorem bell250_formula : (bellAt store table 250).fol = formula250 := by kernel_rfl

/-- the formula of row 328: None -/
noncomputable def formula328 : Noun := (C (A 8) (C (C (A 1) (C (A 6) x956)) (C (A 9) (C (A 2) (C (A 0) (A 1))))))

@[link_gen] theorem bell328_formula : (bellAt store table 328).fol = formula328 := by kernel_rfl

/-- the formula of row 329: None -/
noncomputable def formula329 : Noun := Pill.by.dif.loop0

@[link_gen] theorem bell329_formula : (bellAt store table 329).fol = formula329 := by kernel_rfl

/-- The row of `row251/`. -/
noncomputable abbrev «row251/».row : Row := row251

theorem «row251/».row_at : table.get 251 = some «row251/».row := by kernel_rfl

/-- The nomm of `row251/`, as the dump has it. -/
noncomputable def «row251/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.n0 117) (Nomm.n7 (Nomm.n10 117 (Nomm.n7 (Nomm.n10 117 (Nomm.n7 (Nomm.cons (Nomm.n0 14) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 252) (Nomm.n0 245)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 272).fol) (some (Prod.mk (bellAt store table 272) (Prod.mk none Sock.dunno)))))) (Nomm.n10 62 (Nomm.n0 250) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 251).fol) (some (Prod.mk (bellAt store table 251) (Prod.mk none Sock.dunno))))) (Nomm.n10 62 (Nomm.n0 251) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 251).fol) (some (Prod.mk (bellAt store table 251) (Prod.mk none Sock.dunno))))))

theorem «row251/».nomm_eq : nommOf store table «row251/».row.c = «row251/».nomm := by kernel_rfl

/-- **The first fact of `row251/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row251/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row251/».row.k x) :
    minkR lib gul t x (store.env «row251/».row.f) = nommG lib gul t x «row251/».nomm :=
  «row251/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row251/».row_at row251_checked gul t hx

/-- the formula of row 251: None -/
noncomputable def formula251 : Noun := Pill.by.rep.loop

@[link_gen] theorem bell251_formula : (bellAt store table 251).fol = formula251 := by kernel_rfl

end Gen.RunTrap
end Link
end Formalization
