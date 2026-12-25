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

/-- The row of `row184/`. -/
noncomputable abbrev «row184/».row : Row := row184

theorem «row184/».row_at : table.get 184 = some «row184/».row := by kernel_rfl

/-- The nomm of `row184/`, as the dump has it. -/
noncomputable def «row184/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C x949 (C (C (A 7) x950) (C (C (A 7) x951) (C (A 8) (C Pill.nh1294c914da39 x954)))))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 26998) (C (C (A 0) (A 7)) (C (C (A 1701999981) (C (A 9) (C (A 4) (C (A 0) (A 1))))) (C (C (A 1702131053) (C (A 9) (C (A 23) (C (A 0) (A 1))))) (A 0)))))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 1))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 7) (C (C (A 0) (A 14)) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) (C Pill.nh44b61f41102d Pill.nh567bfa994b9b))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C Pill.nh0dd5015f7e83 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 4)))) (C Pill.nhaf95c33bf956 (C (A 11) (C (C (A 1936945012) (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 4))))) (C (C (A 1) (A 1)) (C (A 0) (A 5))))))))))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1701606765) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 283).fol) (some (Prod.mk (bellAt store table 283) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 4)) (Nomm.n0 5) (Nomm.n11d 1936945012 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 4)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 0) (A 0)) (C (A 11) (C (C (A 1851876717) (C (C (A 1) (C (A 0) (A 28))) (C (A 0) (A 1)))) Pill.comp.h07541e01ff6d)))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 13) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 284).fol) (some (Prod.mk (bellAt store table 284) (Prod.mk none Sock.dunno)))))) (store.env 29626))))

theorem «row184/».nomm_eq : nommOf store table «row184/».row.c = «row184/».nomm := by kernel_rfl

/-- **The first fact of `row184/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row184/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row184/».row.k x) :
    minkR lib gul t x (store.env «row184/».row.f) = nommG lib gul t x «row184/».nomm :=
  «row184/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row184/».row_at row184_checked gul t hx

/-- the formula of row 283: s13/mule/$ -/
noncomputable def formula283 : Noun := (C (A 8) (C Pill.nh0dd5015f7e83 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 4)))) (C Pill.nhaf95c33bf956 (C (A 11) (C (C (A 1936945012) (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 4))))) (C (C (A 1) (A 1)) (C (A 0) (A 5))))))))))

@[link_gen] theorem bell283_formula : (bellAt store table 283).fol = formula283 := by kernel_rfl

/-- the formula of row 284: s12/mean/$ -/
noncomputable def formula284 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 0) (A 0)) (C (A 11) (C (C (A 1851876717) (C (C (A 1) (C (A 0) (A 28))) (C (A 0) (A 1)))) Pill.comp.h07541e01ff6d)))))

@[link_gen] theorem bell284_formula : (bellAt store table 284).fol = formula284 := by kernel_rfl

/-- The row of `row185/`. -/
noncomputable abbrev «row185/».row : Row := row185

theorem «row185/».row_at : table.get 185 = some «row185/».row := by kernel_rfl

/-- The nomm of `row185/`, as the dump has it. -/
noncomputable def «row185/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C x949 (C (C (A 7) x950) (C (C (A 7) x951) (C (A 8) (C Pill.nh1294c914da39 x954)))))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 26998) (C (C (A 0) (A 7)) (C (C (A 1701999981) (C (A 9) (C (A 4) (C (A 0) (A 1))))) (C (C (A 1702131053) (C (A 9) (C (A 23) (C (A 0) (A 1))))) (A 0)))))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 1))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 7) (C (C (A 0) (A 14)) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) (C Pill.nh44b61f41102d Pill.nh567bfa994b9b))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C Pill.nh0dd5015f7e83 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 4)))) (C Pill.nhaf95c33bf956 (C (A 11) (C (C (A 1936945012) (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 4))))) (C (C (A 1) (A 1)) (C (A 0) (A 5))))))))))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1701606765) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 285).fol) (some (Prod.mk (bellAt store table 285) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 4)) (Nomm.n0 5) (Nomm.n11d 1936945012 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 4)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 0) (A 0)) (C (A 11) (C (C (A 1851876717) (C (C (A 1) (C (A 0) (A 28))) (C (A 0) (A 1)))) Pill.comp.h07541e01ff6d)))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 13) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 284).fol) (some (Prod.mk (bellAt store table 284) (Prod.mk none Sock.dunno)))))) (store.env 29626))))

theorem «row185/».nomm_eq : nommOf store table «row185/».row.c = «row185/».nomm := by kernel_rfl

/-- **The first fact of `row185/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row185/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row185/».row.k x) :
    minkR lib gul t x (store.env «row185/».row.f) = nommG lib gul t x «row185/».nomm :=
  «row185/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row185/».row_at row185_checked gul t hx

/-- the formula of row 285: s13/mule/$ -/
noncomputable def formula285 : Noun := (C (A 8) (C Pill.nh0dd5015f7e83 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 4)))) (C Pill.nhaf95c33bf956 (C (A 11) (C (C (A 1936945012) (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 4))))) (C (C (A 1) (A 1)) (C (A 0) (A 5))))))))))

@[link_gen] theorem bell285_formula : (bellAt store table 285).fol = formula285 := by kernel_rfl

/-- The row of `row203/`. -/
noncomputable abbrev «row203/».row : Row := row203

theorem «row203/».row_at : table.get 203 = some «row203/».row := by kernel_rfl

/-- The nomm of `row203/`, as the dump has it. -/
noncomputable def «row203/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.in.run.loop) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 303).fol) (some (Prod.mk (bellAt store table 303) (Prod.mk none Sock.dunno)))))))

theorem «row203/».nomm_eq : nommOf store table «row203/».row.c = «row203/».nomm := by kernel_rfl

/-- **The first fact of `row203/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row203/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row203/».row.k x) :
    minkR lib gul t x (store.env «row203/».row.f) = nommG lib gul t x «row203/».nomm :=
  «row203/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row203/».row_at row203_checked gul t hx

/-- the formula of row 303: None -/
noncomputable def formula303 : Noun := Pill.in.run.loop

@[link_gen] theorem bell303_formula : (bellAt store table 303).fol = formula303 := by kernel_rfl

/-- The row of `row209/`. -/
noncomputable abbrev «row209/».row : Row := row209

theorem «row209/».row_at : table.get 209 = some «row209/».row := by kernel_rfl

/-- The nomm of `row209/`, as the dump has it. -/
noncomputable def «row209/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 62)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 8) (C (C (A 0) (A 14)) Pill.comp.h50171f255803)) (C (C (A 6) (C Pill.by.h0b6ed0246ccb (C (C (A 6) (C Pill.by.had8a5cd6ec48 (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 309).fol) (some (Prod.mk (bellAt store table 309) (Prod.mk none Sock.dunno))))))

theorem «row209/».nomm_eq : nommOf store table «row209/».row.c = «row209/».nomm := by kernel_rfl

/-- **The first fact of `row209/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row209/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row209/».row.k x) :
    minkR lib gul t x (store.env «row209/».row.f) = nommG lib gul t x «row209/».nomm :=
  «row209/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row209/».row_at row209_checked gul t hx

/-- the formula of row 309: None -/
noncomputable def formula309 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 62)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 8) (C (C (A 0) (A 14)) Pill.comp.h50171f255803)) (C (C (A 6) (C Pill.by.h0b6ed0246ccb (C (C (A 6) (C Pill.by.had8a5cd6ec48 (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))))))

@[link_gen] theorem bell309_formula : (bellAt store table 309).fol = formula309 := by kernel_rfl

/-- The row of `row213/`. -/
noncomputable abbrev «row213/».row : Row := row213

theorem «row213/».row_at : table.get 213 = some «row213/».row := by kernel_rfl

/-- The nomm of `row213/`, as the dump has it. -/
noncomputable def «row213/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 6)) (Nomm.n1 (A 0)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 313).fol) (some (Prod.mk (bellAt store table 313) (Prod.mk none Sock.dunno)))))))

theorem «row213/».nomm_eq : nommOf store table «row213/».row.c = «row213/».nomm := by kernel_rfl

/-- **The first fact of `row213/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row213/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row213/».row.k x) :
    minkR lib gul t x (store.env «row213/».row.f) = nommG lib gul t x «row213/».nomm :=
  «row213/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row213/».row_at row213_checked gul t hx

/-- the formula of row 213: None -/
noncomputable def formula213 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 127)))) (C (A 9) (C (A 3060) (C (A 10) (C (C (A 6) (C (A 0) (A 14))) (C (A 0) (A 2)))))))))))

@[link_gen] theorem bell213_formula : (bellAt store table 213).fol = formula213 := by kernel_rfl

/-- the formula of row 313: s15/by/apt -/
noncomputable def formula313 : Noun := Pill.by.apt.arm

@[link_gen] theorem bell313_formula : (bellAt store table 313).fol = formula313 := by kernel_rfl

/-- The row of `row214/`. -/
noncomputable abbrev «row214/».row : Row := row214

theorem «row214/».row_at : table.get 214 = some «row214/».row := by kernel_rfl

/-- The nomm of `row214/`, as the dump has it. -/
noncomputable def «row214/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row214/».nomm_eq : nommOf store table «row214/».row.c = «row214/».nomm := by kernel_rfl

/-- **The first fact of `row214/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row214/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row214/».row.k x) :
    minkR lib gul t x (store.env «row214/».row.f) = nommG lib gul t x «row214/».nomm :=
  «row214/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row214/».row_at row214_checked gul t hx

/-- the formula of row 214: None -/
noncomputable def formula214 : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nh440d90677668 (C (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h718d5d81c994)) (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h33e37faac32a)))) Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell214_formula : (bellAt store table 214).fol = formula214 := by kernel_rfl

/-- The row of `row218/`. -/
noncomputable abbrev «row218/».row : Row := row218

theorem «row218/».row_at : table.get 218 = some «row218/».row := by kernel_rfl

/-- The nomm of `row218/`, as the dump has it. -/
noncomputable def «row218/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.n0 117) (Nomm.n7 (Nomm.n10 117 (Nomm.n7 (Nomm.n10 117 (Nomm.n7 (Nomm.cons (Nomm.n0 14) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 252) (Nomm.n0 245)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 315).fol) (some (Prod.mk (bellAt store table 315) (Prod.mk none Sock.dunno)))))) (Nomm.n10 62 (Nomm.n0 250) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 218).fol) (some (Prod.mk (bellAt store table 218) (Prod.mk none Sock.dunno))))) (Nomm.n10 62 (Nomm.n0 251) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 218).fol) (some (Prod.mk (bellAt store table 218) (Prod.mk none Sock.dunno))))))

theorem «row218/».nomm_eq : nommOf store table «row218/».row.c = «row218/».nomm := by kernel_rfl

/-- **The first fact of `row218/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row218/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row218/».row.k x) :
    minkR lib gul t x (store.env «row218/».row.f) = nommG lib gul t x «row218/».nomm :=
  «row218/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row218/».row_at row218_checked gul t hx

/-- the formula of row 218: None -/
noncomputable def formula218 : Noun := Pill.by.rep.loop

@[link_gen] theorem bell218_formula : (bellAt store table 218).fol = formula218 := by kernel_rfl

/-- the formula of row 315: s6/compile-scc-in/$/^1/$ -/
noncomputable def formula315 : Noun := (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 2097151)))) Pill.nhde31e6251077)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 8) x550) Pill.comp.h50171f255803)))))) (C (A 0) (A 2))))))))

@[link_gen] theorem bell315_formula : (bellAt store table 315).fol = formula315 := by kernel_rfl

/-- The row of `row220/`. -/
noncomputable abbrev «row220/».row : Row := row220

theorem «row220/».row_at : table.get 220 = some «row220/».row := by kernel_rfl

/-- The nomm of `row220/`, as the dump has it. -/
noncomputable def «row220/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.by.uni.loop) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 317).fol) (some (Prod.mk (bellAt store table 317) (Prod.mk none Sock.dunno))))))

theorem «row220/».nomm_eq : nommOf store table «row220/».row.c = «row220/».nomm := by kernel_rfl

/-- **The first fact of `row220/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row220/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row220/».row.k x) :
    minkR lib gul t x (store.env «row220/».row.f) = nommG lib gul t x «row220/».nomm :=
  «row220/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row220/».row_at row220_checked gul t hx

/-- the formula of row 220: None -/
noncomputable def formula220 : Noun := Pill.by.uni.battery

@[link_gen] theorem bell220_formula : (bellAt store table 220).fol = formula220 := by kernel_rfl

/-- the formula of row 317: None -/
noncomputable def formula317 : Noun := Pill.by.uni.loop

@[link_gen] theorem bell317_formula : (bellAt store table 317).fol = formula317 := by kernel_rfl

end Gen.RunTrap
end Link
end Formalization
