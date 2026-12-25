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

/-- The row of `row221/`. -/
noncomputable abbrev «row221/».row : Row := row221

theorem «row221/».row_at : table.get 221 = some «row221/».row := by kernel_rfl

/-- The nomm of `row221/`, as the dump has it. -/
noncomputable def «row221/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.n0 62) (Nomm.cons (Nomm.cons (Nomm.n0 248) (Nomm.n7 (Nomm.cons (Nomm.n0 14) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 505) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n0 12))))) (Nomm.cons (Nomm.n7 (Nomm.n10 62 (Nomm.n0 250) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 221).fol) (some (Prod.mk (bellAt store table 221) (Prod.mk none Sock.dunno))))) (Nomm.n7 (Nomm.n10 62 (Nomm.n0 251) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 221).fol) (some (Prod.mk (bellAt store table 221) (Prod.mk none Sock.dunno))))))))

theorem «row221/».nomm_eq : nommOf store table «row221/».row.c = «row221/».nomm := by kernel_rfl

/-- **The first fact of `row221/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row221/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row221/».row.k x) :
    minkR lib gul t x (store.env «row221/».row.f) = nommG lib gul t x «row221/».nomm :=
  «row221/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row221/».row_at row221_checked gul t hx

/-- the formula of row 221: None -/
noncomputable def formula221 : Noun := Pill.by.run.loop

@[link_gen] theorem bell221_formula : (bellAt store table 221).fol = formula221 := by kernel_rfl

/-- The row of `row224/`. -/
noncomputable abbrev «row224/».row : Row := row224

theorem «row224/».row_at : table.get 224 = some «row224/».row := by kernel_rfl

/-- The nomm of `row224/`, as the dump has it. -/
noncomputable def «row224/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 14)) (Nomm.n0 62) (Nomm.n7 (Nomm.n10 62 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.put.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7632240) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 120) (Nomm.n0 121)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 92).fol) (some (Prod.mk (bellAt store table 92) (Prod.mk none Sock.dunno)))))) (Nomm.n10 14 (Nomm.n0 29) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 224).fol) (some (Prod.mk (bellAt store table 224) (Prod.mk none Sock.dunno))))))

theorem «row224/».nomm_eq : nommOf store table «row224/».row.c = «row224/».nomm := by kernel_rfl

/-- **The first fact of `row224/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row224/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row224/».row.k x) :
    minkR lib gul t x (store.env «row224/».row.f) = nommG lib gul t x «row224/».nomm :=
  «row224/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row224/».row_at row224_checked gul t hx

/-- the formula of row 224: None -/
noncomputable def formula224 : Noun := Pill.by.gas.loop

@[link_gen] theorem bell224_formula : (bellAt store table 224).fol = formula224 := by kernel_rfl

/-- The row of `row228/`. -/
noncomputable abbrev «row228/».row : Row := row228

theorem «row228/».row_at : table.get 228 = some «row228/».row := by kernel_rfl

/-- The nomm of `row228/`, as the dump has it. -/
noncomputable def «row228/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row228/».nomm_eq : nommOf store table «row228/».row.c = «row228/».nomm := by kernel_rfl

/-- **The first fact of `row228/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row228/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row228/».row.k x) :
    minkR lib gul t x (store.env «row228/».row.f) = nommG lib gul t x «row228/».nomm :=
  «row228/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row228/».row_at row228_checked gul t hx

/-- the formula of row 228: None -/
noncomputable def formula228 : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell228_formula : (bellAt store table 228).fol = formula228 := by kernel_rfl

/-- The row of `row229/`. -/
noncomputable abbrev «row229/».row : Row := row229

theorem «row229/».row_at : table.get 229 = some «row229/».row := by kernel_rfl

/-- The nomm of `row229/`, as the dump has it. -/
noncomputable def «row229/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 14)) (Nomm.n0 62) n2020)

theorem «row229/».nomm_eq : nommOf store table «row229/».row.c = «row229/».nomm := by kernel_rfl

/-- **The first fact of `row229/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row229/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row229/».row.k x) :
    minkR lib gul t x (store.env «row229/».row.f) = nommG lib gul t x «row229/».nomm :=
  «row229/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row229/».row_at row229_checked gul t hx

/-- the formula of row 229: None -/
noncomputable def formula229 : Noun := Pill.in.uni.loop

@[link_gen] theorem bell229_formula : (bellAt store table 229).fol = formula229 := by kernel_rfl

/-- the formula of row 258: s15/gor/$ -/
noncomputable def formula258 : Noun := Pill.gor.battery

@[link_gen] theorem bell258_formula : (bellAt store table 258).fol = formula258 := by kernel_rfl

/-- the formula of row 318: s15/mor/$ -/
noncomputable def formula318 : Noun := Pill.mor.battery

@[link_gen] theorem bell318_formula : (bellAt store table 318).fol = formula318 := by kernel_rfl

/-- The row of `row241/`. -/
noncomputable abbrev «row241/».row : Row := row241

theorem «row241/».row_at : table.get 241 = some «row241/».row := by kernel_rfl

/-- The nomm of `row241/`, as the dump has it. -/
noncomputable def «row241/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n0 14) (Nomm.n0 248)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 505) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 6))))) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.gor.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7499623) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 30) (Nomm.n0 504)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 258).fol) (some (Prod.mk (bellAt store table 258) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.n10 62 (Nomm.n0 250) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 241).fol) (some (Prod.mk (bellAt store table 241) (Prod.mk none Sock.dunno))))) (Nomm.n7 (Nomm.n10 62 (Nomm.n0 251) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 241).fol) (some (Prod.mk (bellAt store table 241) (Prod.mk none Sock.dunno))))))))

theorem «row241/».nomm_eq : nommOf store table «row241/».row.c = «row241/».nomm := by kernel_rfl

/-- **The first fact of `row241/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row241/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row241/».row.k x) :
    minkR lib gul t x (store.env «row241/».row.f) = nommG lib gul t x «row241/».nomm :=
  «row241/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row241/».row_at row241_checked gul t hx

/-- the formula of row 241: None -/
noncomputable def formula241 : Noun := Pill.by.get.loop

@[link_gen] theorem bell241_formula : (bellAt store table 241).fol = formula241 := by kernel_rfl

/-- The row of `row256/`. -/
noncomputable abbrev «row256/».row : Row := row256

theorem «row256/».row_at : table.get 256 = some «row256/».row := by kernel_rfl

/-- The nomm of `row256/`, as the dump has it. -/
noncomputable def «row256/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.n0 117) (Nomm.n7 (Nomm.n10 117 (Nomm.n7 (Nomm.n10 117 (Nomm.n7 (Nomm.cons (Nomm.n0 14) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 252) (Nomm.n0 245)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 271).fol) (some (Prod.mk (bellAt store table 271) (Prod.mk none Sock.dunno)))))) (Nomm.n10 62 (Nomm.n0 250) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 256).fol) (some (Prod.mk (bellAt store table 256) (Prod.mk none Sock.dunno))))) (Nomm.n10 62 (Nomm.n0 251) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 256).fol) (some (Prod.mk (bellAt store table 256) (Prod.mk none Sock.dunno))))))

theorem «row256/».nomm_eq : nommOf store table «row256/».row.c = «row256/».nomm := by kernel_rfl

/-- **The first fact of `row256/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row256/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row256/».row.k x) :
    minkR lib gul t x (store.env «row256/».row.f) = nommG lib gul t x «row256/».nomm :=
  «row256/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row256/».row_at row256_checked gul t hx

/-- the formula of row 256: None -/
noncomputable def formula256 : Noun := Pill.by.rep.loop

@[link_gen] theorem bell256_formula : (bellAt store table 256).fol = formula256 := by kernel_rfl

/-- The row of `row257/`. -/
noncomputable abbrev «row257/».row : Row := row257

theorem «row257/».row_at : table.get 257 = some «row257/».row := by kernel_rfl

/-- The nomm of `row257/`, as the dump has it. -/
noncomputable def «row257/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.n0 117) (Nomm.n7 (Nomm.n10 117 (Nomm.n7 (Nomm.n10 117 (Nomm.n7 (Nomm.cons (Nomm.n0 14) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 252) (Nomm.n0 245)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 272).fol) (some (Prod.mk (bellAt store table 272) (Prod.mk none Sock.dunno)))))) (Nomm.n10 62 (Nomm.n0 250) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 257).fol) (some (Prod.mk (bellAt store table 257) (Prod.mk none Sock.dunno))))) (Nomm.n10 62 (Nomm.n0 251) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 257).fol) (some (Prod.mk (bellAt store table 257) (Prod.mk none Sock.dunno))))))

theorem «row257/».nomm_eq : nommOf store table «row257/».row.c = «row257/».nomm := by kernel_rfl

/-- **The first fact of `row257/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row257/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row257/».row.k x) :
    minkR lib gul t x (store.env «row257/».row.f) = nommG lib gul t x «row257/».nomm :=
  «row257/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row257/».row_at row257_checked gul t hx

/-- the formula of row 257: None -/
noncomputable def formula257 : Noun := Pill.by.rep.loop

@[link_gen] theorem bell257_formula : (bellAt store table 257).fol = formula257 := by kernel_rfl

/-- The row of `row259/`. -/
noncomputable abbrev «row259/».row : Row := row259

theorem «row259/».row_at : table.get 259 = some «row259/».row := by kernel_rfl

/-- The nomm of `row259/`, as the dump has it. -/
noncomputable def «row259/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 14)) (Nomm.n0 62) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 1) (C (A 6) x956)) (C (A 9) (C (A 2) (C (A 0) (A 1))))))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6711650) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 120) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 336).fol) (some (Prod.mk (bellAt store table 336) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n11d 1936945012 (Nomm.n3 (Nomm.n0 2)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n10 62 (Nomm.n0 4) (Nomm.n10 14 (Nomm.n0 122) (Nomm.n0 3))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 259).fol) (some (Prod.mk (bellAt store table 259) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n10 62 (Nomm.n0 13) (Nomm.n10 14 (Nomm.n0 251) (Nomm.n0 7))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 259).fol) (some (Prod.mk (bellAt store table 259) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.by.dif.loop0) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 337).fol) (some (Prod.mk (bellAt store table 337) (Prod.mk none Sock.dunno)))))))) (store.env 27989))))

theorem «row259/».nomm_eq : nommOf store table «row259/».row.c = «row259/».nomm := by kernel_rfl

/-- **The first fact of `row259/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row259/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row259/».row.k x) :
    minkR lib gul t x (store.env «row259/».row.f) = nommG lib gul t x «row259/».nomm :=
  «row259/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row259/».row_at row259_checked gul t hx

/-- the formula of row 259: None -/
noncomputable def formula259 : Noun := Pill.by.dif.loop1

@[link_gen] theorem bell259_formula : (bellAt store table 259).fol = formula259 := by kernel_rfl

/-- the formula of row 336: None -/
noncomputable def formula336 : Noun := (C (A 8) (C (C (A 1) (C (A 6) x956)) (C (A 9) (C (A 2) (C (A 0) (A 1))))))

@[link_gen] theorem bell336_formula : (bellAt store table 336).fol = formula336 := by kernel_rfl

/-- the formula of row 337: None -/
noncomputable def formula337 : Noun := Pill.by.dif.loop0

@[link_gen] theorem bell337_formula : (bellAt store table 337).fol = formula337 := by kernel_rfl

end Gen.RunTrap
end Link
end Formalization
