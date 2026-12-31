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

/-- The row of `row222/`. -/
noncomputable abbrev «row222/».row : Row := row222

theorem «row222/».row_at : table.get 222 = some «row222/».row := by kernel_rfl

/-- The nomm of `row222/`, as the dump has it. -/
noncomputable def «row222/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.by.uni.loop) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 315).fol) (some (Prod.mk (bellAt store table 315) (Prod.mk none Sock.dunno))))))

theorem «row222/».nomm_eq : nommOf store table «row222/».row.c = «row222/».nomm := by kernel_rfl

/-- **The first fact of `row222/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row222/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row222/».row.k x) :
    minkR lib gul t x (store.env «row222/».row.f) = nommG lib gul t x «row222/».nomm :=
  «row222/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row222/».row_at row222_checked gul t hx

/-- the formula of row 222: None -/
noncomputable def formula222 : Noun := Pill.by.uni.battery

@[link_gen] theorem bell222_formula : (bellAt store table 222).fol = formula222 := by kernel_rfl

/-- the formula of row 315: None -/
noncomputable def formula315 : Noun := Pill.by.uni.loop

@[link_gen] theorem bell315_formula : (bellAt store table 315).fol = formula315 := by kernel_rfl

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
noncomputable def formula317 : Noun := (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 2097151)))) Pill.nhde31e6251077)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 8) x548) Pill.comp.h50171f255803)))))) (C (A 0) (A 2))))))))

@[link_gen] theorem bell317_formula : (bellAt store table 317).fol = formula317 := by kernel_rfl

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
noncomputable def «row227/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 14)) (Nomm.n0 62) n2021)

theorem «row227/».nomm_eq : nommOf store table «row227/».row.c = «row227/».nomm := by kernel_rfl

/-- **The first fact of `row227/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row227/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row227/».row.k x) :
    minkR lib gul t x (store.env «row227/».row.f) = nommG lib gul t x «row227/».nomm :=
  «row227/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row227/».row_at row227_checked gul t hx

/-- the formula of row 227: None -/
noncomputable def formula227 : Noun := Pill.in.uni.loop

@[link_gen] theorem bell227_formula : (bellAt store table 227).fol = formula227 := by kernel_rfl

/-- the formula of row 249: s15/gor/$ -/
noncomputable def formula249 : Noun := Pill.gor.battery

@[link_gen] theorem bell249_formula : (bellAt store table 249).fol = formula249 := by kernel_rfl

/-- the formula of row 318: s15/mor/$ -/
noncomputable def formula318 : Noun := Pill.mor.battery

@[link_gen] theorem bell318_formula : (bellAt store table 318).fol = formula318 := by kernel_rfl

/-- The row of `row241/`. -/
noncomputable abbrev «row241/».row : Row := row241

theorem «row241/».row_at : table.get 241 = some «row241/».row := by kernel_rfl

/-- The nomm of `row241/`, as the dump has it. -/
noncomputable def «row241/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n0 14) (Nomm.n0 248)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 505) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 6))))) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.gor.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7499623) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 30) (Nomm.n0 504)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 249).fol) (some (Prod.mk (bellAt store table 249) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.n10 62 (Nomm.n0 250) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 241).fol) (some (Prod.mk (bellAt store table 241) (Prod.mk none Sock.dunno))))) (Nomm.n7 (Nomm.n10 62 (Nomm.n0 251) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 241).fol) (some (Prod.mk (bellAt store table 241) (Prod.mk none Sock.dunno))))))))

theorem «row241/».nomm_eq : nommOf store table «row241/».row.c = «row241/».nomm := by kernel_rfl

/-- **The first fact of `row241/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row241/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row241/».row.k x) :
    minkR lib gul t x (store.env «row241/».row.f) = nommG lib gul t x «row241/».nomm :=
  «row241/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row241/».row_at row241_checked gul t hx

/-- the formula of row 241: None -/
noncomputable def formula241 : Noun := Pill.by.get.loop

@[link_gen] theorem bell241_formula : (bellAt store table 241).fol = formula241 := by kernel_rfl

/-- The row of `row247/`. -/
noncomputable abbrev «row247/».row : Row := row247

theorem «row247/».row_at : table.get 247 = some «row247/».row := by kernel_rfl

/-- The nomm of `row247/`, as the dump has it. -/
noncomputable def «row247/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.n0 117) (Nomm.n7 (Nomm.n10 117 (Nomm.n7 (Nomm.n10 117 (Nomm.n7 (Nomm.cons (Nomm.n0 14) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 252) (Nomm.n0 245)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 270).fol) (some (Prod.mk (bellAt store table 270) (Prod.mk none Sock.dunno)))))) (Nomm.n10 62 (Nomm.n0 250) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 247).fol) (some (Prod.mk (bellAt store table 247) (Prod.mk none Sock.dunno))))) (Nomm.n10 62 (Nomm.n0 251) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 247).fol) (some (Prod.mk (bellAt store table 247) (Prod.mk none Sock.dunno))))))

theorem «row247/».nomm_eq : nommOf store table «row247/».row.c = «row247/».nomm := by kernel_rfl

/-- **The first fact of `row247/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row247/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row247/».row.k x) :
    minkR lib gul t x (store.env «row247/».row.f) = nommG lib gul t x «row247/».nomm :=
  «row247/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row247/».row_at row247_checked gul t hx

/-- the formula of row 247: None -/
noncomputable def formula247 : Noun := Pill.by.rep.loop

@[link_gen] theorem bell247_formula : (bellAt store table 247).fol = formula247 := by kernel_rfl

/-- The row of `row248/`. -/
noncomputable abbrev «row248/».row : Row := row248

theorem «row248/».row_at : table.get 248 = some «row248/».row := by kernel_rfl

/-- The nomm of `row248/`, as the dump has it. -/
noncomputable def «row248/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.n0 117) (Nomm.n7 (Nomm.n10 117 (Nomm.n7 (Nomm.n10 117 (Nomm.n7 (Nomm.cons (Nomm.n0 14) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 252) (Nomm.n0 245)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 271).fol) (some (Prod.mk (bellAt store table 271) (Prod.mk none Sock.dunno)))))) (Nomm.n10 62 (Nomm.n0 250) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 248).fol) (some (Prod.mk (bellAt store table 248) (Prod.mk none Sock.dunno))))) (Nomm.n10 62 (Nomm.n0 251) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 248).fol) (some (Prod.mk (bellAt store table 248) (Prod.mk none Sock.dunno))))))

theorem «row248/».nomm_eq : nommOf store table «row248/».row.c = «row248/».nomm := by kernel_rfl

/-- **The first fact of `row248/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row248/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row248/».row.k x) :
    minkR lib gul t x (store.env «row248/».row.f) = nommG lib gul t x «row248/».nomm :=
  «row248/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row248/».row_at row248_checked gul t hx

/-- the formula of row 248: None -/
noncomputable def formula248 : Noun := Pill.by.rep.loop

@[link_gen] theorem bell248_formula : (bellAt store table 248).fol = formula248 := by kernel_rfl

/-- The row of `row250/`. -/
noncomputable abbrev «row250/».row : Row := row250

theorem «row250/».row_at : table.get 250 = some «row250/».row := by kernel_rfl

/-- The nomm of `row250/`, as the dump has it. -/
noncomputable def «row250/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 14)) (Nomm.n0 62) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 1) (C (A 6) x954)) (C (A 9) (C (A 2) (C (A 0) (A 1))))))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6711650) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 120) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 328).fol) (some (Prod.mk (bellAt store table 328) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n11d 1936945012 (Nomm.n3 (Nomm.n0 2)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n10 62 (Nomm.n0 4) (Nomm.n10 14 (Nomm.n0 122) (Nomm.n0 3))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 250).fol) (some (Prod.mk (bellAt store table 250) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n10 62 (Nomm.n0 13) (Nomm.n10 14 (Nomm.n0 251) (Nomm.n0 7))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 250).fol) (some (Prod.mk (bellAt store table 250) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.by.dif.loop0) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 329).fol) (some (Prod.mk (bellAt store table 329) (Prod.mk none Sock.dunno)))))))) (store.env 27803))))

theorem «row250/».nomm_eq : nommOf store table «row250/».row.c = «row250/».nomm := by kernel_rfl

/-- **The first fact of `row250/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row250/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row250/».row.k x) :
    minkR lib gul t x (store.env «row250/».row.f) = nommG lib gul t x «row250/».nomm :=
  «row250/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row250/».row_at row250_checked gul t hx

/-- the formula of row 250: None -/
noncomputable def formula250 : Noun := Pill.by.dif.loop1

@[link_gen] theorem bell250_formula : (bellAt store table 250).fol = formula250 := by kernel_rfl

/-- the formula of row 328: None -/
noncomputable def formula328 : Noun := (C (A 8) (C (C (A 1) (C (A 6) x954)) (C (A 9) (C (A 2) (C (A 0) (A 1))))))

@[link_gen] theorem bell328_formula : (bellAt store table 328).fol = formula328 := by kernel_rfl

/-- the formula of row 329: None -/
noncomputable def formula329 : Noun := Pill.by.dif.loop0

@[link_gen] theorem bell329_formula : (bellAt store table 329).fol = formula329 := by kernel_rfl

end Gen.RunTrap
end Link
end Formalization
