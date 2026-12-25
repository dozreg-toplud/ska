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

/-- The row of `row184/`. -/
noncomputable abbrev «row184/».row : Row := row184

theorem «row184/».row_at : table.get 184 = some «row184/».row := by kernel_rfl

/-- The nomm of `row184/`, as the dump has it. -/
noncomputable def «row184/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C x946 (C (C (A 7) x947) (C (C (A 7) x948) (C (A 8) (C Pill.nh1294c914da39 x951)))))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 26998) (C (C (A 0) (A 7)) (C (C (A 1701999981) (C (A 9) (C (A 4) (C (A 0) (A 1))))) (C (C (A 1702131053) (C (A 9) (C (A 23) (C (A 0) (A 1))))) (A 0)))))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 1))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 7) (C (C (A 0) (A 14)) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) (C Pill.nh44b61f41102d Pill.nh567bfa994b9b))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C Pill.nh0dd5015f7e83 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 4)))) (C Pill.nhaf95c33bf956 (C (A 11) (C (C (A 1936945012) (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 4))))) (C (C (A 1) (A 1)) (C (A 0) (A 5))))))))))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1701606765) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 284).fol) (some (Prod.mk (bellAt store table 284) none))))) (Nomm.n0 1)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 4)) (Nomm.n0 5) (Nomm.n11d 1936945012 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 4)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 0) (A 0)) (C (A 11) (C (C (A 1851876717) (C (C (A 1) (C (A 0) (A 28))) (C (A 0) (A 1)))) Pill.comp.h07541e01ff6d)))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 13) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 283).fol) (some (Prod.mk (bellAt store table 283) none))))) (store.env 29630))))

theorem «row184/».nomm_eq : nommOf store table «row184/».row.c = «row184/».nomm := by kernel_rfl

/-- **The first fact of `row184/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row184/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row184/».row.k x) :
    minkR lib gul t x (store.env «row184/».row.f) = nommG lib gul t x «row184/».nomm :=
  «row184/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row184/».row_at row184_checked gul t hx

/-- the formula of row 284: s13/mule/$ -/
noncomputable def formula284 : Noun := (C (A 8) (C Pill.nh0dd5015f7e83 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 4)))) (C Pill.nhaf95c33bf956 (C (A 11) (C (C (A 1936945012) (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 4))))) (C (C (A 1) (A 1)) (C (A 0) (A 5))))))))))

@[link_gen] theorem bell284_formula : (bellAt store table 284).fol = formula284 := by kernel_rfl

/-- The row of `row203/`. -/
noncomputable abbrev «row203/».row : Row := row203

theorem «row203/».row_at : table.get 203 = some «row203/».row := by kernel_rfl

/-- The nomm of `row203/`, as the dump has it. -/
noncomputable def «row203/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.in.run.loop) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 302).fol) (some (Prod.mk (bellAt store table 302) none))))))

theorem «row203/».nomm_eq : nommOf store table «row203/».row.c = «row203/».nomm := by kernel_rfl

/-- **The first fact of `row203/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row203/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row203/».row.k x) :
    minkR lib gul t x (store.env «row203/».row.f) = nommG lib gul t x «row203/».nomm :=
  «row203/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row203/».row_at row203_checked gul t hx

/-- the formula of row 302: None -/
noncomputable def formula302 : Noun := Pill.in.run.loop

@[link_gen] theorem bell302_formula : (bellAt store table 302).fol = formula302 := by kernel_rfl

/-- The row of `row208/`. -/
noncomputable abbrev «row208/».row : Row := row208

theorem «row208/».row_at : table.get 208 = some «row208/».row := by kernel_rfl

/-- The nomm of `row208/`, as the dump has it. -/
noncomputable def «row208/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 62)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 8) (C (C (A 0) (A 14)) Pill.comp.h50171f255803)) (C (C (A 6) (C Pill.by.h0b6ed0246ccb (C (C (A 6) (C Pill.by.had8a5cd6ec48 (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 308).fol) (some (Prod.mk (bellAt store table 308) none)))))

theorem «row208/».nomm_eq : nommOf store table «row208/».row.c = «row208/».nomm := by kernel_rfl

/-- **The first fact of `row208/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row208/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row208/».row.k x) :
    minkR lib gul t x (store.env «row208/».row.f) = nommG lib gul t x «row208/».nomm :=
  «row208/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row208/».row_at row208_checked gul t hx

/-- the formula of row 308: None -/
noncomputable def formula308 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 62)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 8) (C (C (A 0) (A 14)) Pill.comp.h50171f255803)) (C (C (A 6) (C Pill.by.h0b6ed0246ccb (C (C (A 6) (C Pill.by.had8a5cd6ec48 (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))))))

@[link_gen] theorem bell308_formula : (bellAt store table 308).fol = formula308 := by kernel_rfl

/-- The row of `row211/`. -/
noncomputable abbrev «row211/».row : Row := row211

theorem «row211/».row_at : table.get 211 = some «row211/».row := by kernel_rfl

/-- The nomm of `row211/`, as the dump has it. -/
noncomputable def «row211/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 6)) (Nomm.n1 (A 0)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 310).fol) (some (Prod.mk (bellAt store table 310) none))))))

theorem «row211/».nomm_eq : nommOf store table «row211/».row.c = «row211/».nomm := by kernel_rfl

/-- **The first fact of `row211/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row211/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row211/».row.k x) :
    minkR lib gul t x (store.env «row211/».row.f) = nommG lib gul t x «row211/».nomm :=
  «row211/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row211/».row_at row211_checked gul t hx

/-- the formula of row 211: None -/
noncomputable def formula211 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 127)))) (C (A 9) (C (A 3060) (C (A 10) (C (C (A 6) (C (A 0) (A 14))) (C (A 0) (A 2)))))))))))

@[link_gen] theorem bell211_formula : (bellAt store table 211).fol = formula211 := by kernel_rfl

/-- the formula of row 310: s15/by/apt -/
noncomputable def formula310 : Noun := Pill.by.apt.arm

@[link_gen] theorem bell310_formula : (bellAt store table 310).fol = formula310 := by kernel_rfl

/-- The row of `row212/`. -/
noncomputable abbrev «row212/».row : Row := row212

theorem «row212/».row_at : table.get 212 = some «row212/».row := by kernel_rfl

/-- The nomm of `row212/`, as the dump has it. -/
noncomputable def «row212/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row212/».nomm_eq : nommOf store table «row212/».row.c = «row212/».nomm := by kernel_rfl

/-- **The first fact of `row212/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row212/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row212/».row.k x) :
    minkR lib gul t x (store.env «row212/».row.f) = nommG lib gul t x «row212/».nomm :=
  «row212/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row212/».row_at row212_checked gul t hx

/-- the formula of row 212: None -/
noncomputable def formula212 : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nh440d90677668 (C (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h718d5d81c994)) (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h33e37faac32a)))) Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell212_formula : (bellAt store table 212).fol = formula212 := by kernel_rfl

/-- The row of `row215/`. -/
noncomputable abbrev «row215/».row : Row := row215

theorem «row215/».row_at : table.get 215 = some «row215/».row := by kernel_rfl

/-- The nomm of `row215/`, as the dump has it. -/
noncomputable def «row215/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 14)) (Nomm.n0 62) (Nomm.n7 (Nomm.n10 62 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.put.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7632240) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 120) (Nomm.n0 121)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 91).fol) (some (Prod.mk (bellAt store table 91) none))))) (Nomm.n10 14 (Nomm.n0 29) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 215).fol) (some (Prod.mk (bellAt store table 215) none)))))

theorem «row215/».nomm_eq : nommOf store table «row215/».row.c = «row215/».nomm := by kernel_rfl

/-- **The first fact of `row215/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row215/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row215/».row.k x) :
    minkR lib gul t x (store.env «row215/».row.f) = nommG lib gul t x «row215/».nomm :=
  «row215/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row215/».row_at row215_checked gul t hx

/-- the formula of row 215: None -/
noncomputable def formula215 : Noun := Pill.by.gas.loop

@[link_gen] theorem bell215_formula : (bellAt store table 215).fol = formula215 := by kernel_rfl

/-- The row of `row219/`. -/
noncomputable abbrev «row219/».row : Row := row219

theorem «row219/».row_at : table.get 219 = some «row219/».row := by kernel_rfl

/-- The nomm of `row219/`, as the dump has it. -/
noncomputable def «row219/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.by.uni.loop) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 314).fol) (some (Prod.mk (bellAt store table 314) none)))))

theorem «row219/».nomm_eq : nommOf store table «row219/».row.c = «row219/».nomm := by kernel_rfl

/-- **The first fact of `row219/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row219/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row219/».row.k x) :
    minkR lib gul t x (store.env «row219/».row.f) = nommG lib gul t x «row219/».nomm :=
  «row219/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row219/».row_at row219_checked gul t hx

/-- the formula of row 219: None -/
noncomputable def formula219 : Noun := Pill.by.uni.battery

@[link_gen] theorem bell219_formula : (bellAt store table 219).fol = formula219 := by kernel_rfl

/-- the formula of row 314: None -/
noncomputable def formula314 : Noun := Pill.by.uni.loop

@[link_gen] theorem bell314_formula : (bellAt store table 314).fol = formula314 := by kernel_rfl

/-- The row of `row220/`. -/
noncomputable abbrev «row220/».row : Row := row220

theorem «row220/».row_at : table.get 220 = some «row220/».row := by kernel_rfl

/-- The nomm of `row220/`, as the dump has it. -/
noncomputable def «row220/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.n0 62) (Nomm.cons (Nomm.cons (Nomm.n0 248) (Nomm.n7 (Nomm.cons (Nomm.n0 14) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 505) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n0 12))))) (Nomm.cons (Nomm.n7 (Nomm.n10 62 (Nomm.n0 250) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 220).fol) (some (Prod.mk (bellAt store table 220) none)))) (Nomm.n7 (Nomm.n10 62 (Nomm.n0 251) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 220).fol) (some (Prod.mk (bellAt store table 220) none)))))))

theorem «row220/».nomm_eq : nommOf store table «row220/».row.c = «row220/».nomm := by kernel_rfl

/-- **The first fact of `row220/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row220/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row220/».row.k x) :
    minkR lib gul t x (store.env «row220/».row.f) = nommG lib gul t x «row220/».nomm :=
  «row220/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row220/».row_at row220_checked gul t hx

/-- the formula of row 220: None -/
noncomputable def formula220 : Noun := Pill.by.run.loop

@[link_gen] theorem bell220_formula : (bellAt store table 220).fol = formula220 := by kernel_rfl

end Gen.RunTrap
end Link
end Formalization
