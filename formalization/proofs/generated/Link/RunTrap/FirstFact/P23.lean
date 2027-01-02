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

/-- The row of `row272/`. -/
noncomputable abbrev «row272/».row : Row := row272

theorem «row272/».row_at : table.get 272 = some «row272/».row := by kernel_rfl

/-- The nomm of `row272/`, as the dump has it. -/
noncomputable def «row272/».nomm : Nomm := (Nomm.cons (Nomm.n1 (A 7889260)) (Nomm.cons (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 50) (Nomm.n0 54)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 165).fol) (some (Prod.mk (bellAt store table 165) (Prod.mk none Sock.dunno))))) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 51) (Nomm.n0 55)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 165).fol) (some (Prod.mk (bellAt store table 165) (Prod.mk none Sock.dunno)))))))

theorem «row272/».nomm_eq : nommOf store table «row272/».row.c = «row272/».nomm := by kernel_rfl

/-- **The first fact of `row272/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row272/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row272/».row.k x) :
    minkR lib gul t x (store.env «row272/».row.f) = nommG lib gul t x «row272/».nomm :=
  «row272/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row272/».row_at row272_checked gul t hx

/-- The row of `row273/`. -/
noncomputable abbrev «row273/».row : Row := row273

theorem «row273/».row_at : table.get 273 = some «row273/».row := by kernel_rfl

/-- The nomm of `row273/`, as the dump has it. -/
noncomputable def «row273/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 31) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 0)) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 24)))) (C Pill.nhc0c1273e0a1d (C (A 1) (A 1))))) (C (C (A 1) (C (A 1701736302) (A 0))) (C (C (A 0) (A 12)) (C (A 0) (A 13))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 12) (Nomm.n0 4)) (Nomm.n0 7)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 165).fol) (some (Prod.mk (bellAt store table 165) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 13) (Nomm.n0 5)) (Nomm.n0 7)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 165).fol) (some (Prod.mk (bellAt store table 165) (Prod.mk none Sock.dunno))))))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.cons (Nomm.n0 12) (Nomm.n0 13))))))

theorem «row273/».nomm_eq : nommOf store table «row273/».row.c = «row273/».nomm := by kernel_rfl

/-- **The first fact of `row273/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row273/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row273/».row.k x) :
    minkR lib gul t x (store.env «row273/».row.f) = nommG lib gul t x «row273/».nomm :=
  «row273/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row273/».row_at row273_checked gul t hx

/-- The row of `row274/`. -/
noncomputable abbrev «row274/».row : Row := row274

theorem «row274/».row_at : table.get 274 = some «row274/».row := by kernel_rfl

/-- The nomm of `row274/`, as the dump has it. -/
noncomputable def «row274/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 0)) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 24)))) (C Pill.nhc0c1273e0a1d (C (A 1) (A 1))))) (C (C (A 1) (C (A 1701736302) (A 0))) (C (C (A 0) (A 12)) (C (A 0) (A 13))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 50) (Nomm.n0 26)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 165).fol) (some (Prod.mk (bellAt store table 165) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 51) (Nomm.n0 27)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 165).fol) (some (Prod.mk (bellAt store table 165) (Prod.mk none Sock.dunno))))))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.cons (Nomm.n0 12) (Nomm.n0 13))))))

theorem «row274/».nomm_eq : nommOf store table «row274/».row.c = «row274/».nomm := by kernel_rfl

/-- **The first fact of `row274/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row274/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row274/».row.k x) :
    minkR lib gul t x (store.env «row274/».row.f) = nommG lib gul t x «row274/».nomm :=
  «row274/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row274/».row_at row274_checked gul t hx

/-- The row of `row275/`. -/
noncomputable abbrev «row275/».row : Row := row275

theorem «row275/».row_at : table.get 275 = some «row275/».row := by kernel_rfl

/-- The nomm of `row275/`, as the dump has it. -/
noncomputable def «row275/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 0)) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 24)))) (C Pill.nhc0c1273e0a1d (C (A 1) (A 1))))) (C (C (A 1) (C (A 1701736302) (A 0))) (C (C (A 0) (A 12)) (C (A 0) (A 13))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 24) (Nomm.n0 26)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 165).fol) (some (Prod.mk (bellAt store table 165) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 25) (Nomm.n0 27)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 165).fol) (some (Prod.mk (bellAt store table 165) (Prod.mk none Sock.dunno))))))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.cons (Nomm.n0 12) (Nomm.n0 13))))))

theorem «row275/».nomm_eq : nommOf store table «row275/».row.c = «row275/».nomm := by kernel_rfl

/-- **The first fact of `row275/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row275/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row275/».row.k x) :
    minkR lib gul t x (store.env «row275/».row.f) = nommG lib gul t x «row275/».nomm :=
  «row275/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row275/».row_at row275_checked gul t hx

/-- The row of `row280/`. -/
noncomputable abbrev «row280/».row : Row := row280

theorem «row280/».row_at : table.get 280 = some «row280/».row := by kernel_rfl

/-- The nomm of `row280/`, as the dump has it. -/
noncomputable def «row280/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row280/».nomm_eq : nommOf store table «row280/».row.c = «row280/».nomm := by kernel_rfl

/-- **The first fact of `row280/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row280/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row280/».row.k x) :
    minkR lib gul t x (store.env «row280/».row.f) = nommG lib gul t x «row280/».nomm :=
  «row280/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row280/».row_at row280_checked gul t hx

/-- the formula of row 280: None -/
noncomputable def formula280 : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell280_formula : (bellAt store table 280).fol = formula280 := by kernel_rfl

/-- The row of `row281/`. -/
noncomputable abbrev «row281/».row : Row := row281

theorem «row281/».row_at : table.get 281 = some «row281/».row := by kernel_rfl

/-- The nomm of `row281/`, as the dump has it. -/
noncomputable def «row281/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 14)) (Nomm.n0 62) n2022)

theorem «row281/».nomm_eq : nommOf store table «row281/».row.c = «row281/».nomm := by kernel_rfl

/-- **The first fact of `row281/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row281/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row281/».row.k x) :
    minkR lib gul t x (store.env «row281/».row.f) = nommG lib gul t x «row281/».nomm :=
  «row281/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row281/».row_at row281_checked gul t hx

/-- the formula of row 281: None -/
noncomputable def formula281 : Noun := Pill.in.uni.loop

@[link_gen] theorem bell281_formula : (bellAt store table 281).fol = formula281 := by kernel_rfl

/-- the formula of row 301: s15/gor/$ -/
noncomputable def formula301 : Noun := Pill.gor.battery

@[link_gen] theorem bell301_formula : (bellAt store table 301).fol = formula301 := by kernel_rfl

/-- the formula of row 372: s15/mor/$ -/
noncomputable def formula372 : Noun := Pill.mor.battery

@[link_gen] theorem bell372_formula : (bellAt store table 372).fol = formula372 := by kernel_rfl

/-- The row of `row291/`. -/
noncomputable abbrev «row291/».row : Row := row291

theorem «row291/».row_at : table.get 291 = some «row291/».row := by kernel_rfl

/-- The nomm of `row291/`, as the dump has it. -/
noncomputable def «row291/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n0 14) (Nomm.n0 248)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 505) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 6))))) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.gor.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7499623) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 30) (Nomm.n0 504)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 301).fol) (some (Prod.mk (bellAt store table 301) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.n10 62 (Nomm.n0 250) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 291).fol) (some (Prod.mk (bellAt store table 291) (Prod.mk none Sock.dunno))))) (Nomm.n7 (Nomm.n10 62 (Nomm.n0 251) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 291).fol) (some (Prod.mk (bellAt store table 291) (Prod.mk none Sock.dunno))))))))

theorem «row291/».nomm_eq : nommOf store table «row291/».row.c = «row291/».nomm := by kernel_rfl

/-- **The first fact of `row291/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row291/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row291/».row.k x) :
    minkR lib gul t x (store.env «row291/».row.f) = nommG lib gul t x «row291/».nomm :=
  «row291/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row291/».row_at row291_checked gul t hx

/-- the formula of row 291: None -/
noncomputable def formula291 : Noun := Pill.by.get.loop

@[link_gen] theorem bell291_formula : (bellAt store table 291).fol = formula291 := by kernel_rfl

/-- The row of `row299/`. -/
noncomputable abbrev «row299/».row : Row := row299

theorem «row299/».row_at : table.get 299 = some «row299/».row := by kernel_rfl

/-- The nomm of `row299/`, as the dump has it. -/
noncomputable def «row299/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.n0 117) (Nomm.n7 (Nomm.n10 117 (Nomm.n7 (Nomm.n10 117 (Nomm.n7 (Nomm.cons (Nomm.n0 14) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 252) (Nomm.n0 245)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 179).fol) (some (Prod.mk (bellAt store table 179) (Prod.mk none Sock.dunno)))))) (Nomm.n10 62 (Nomm.n0 250) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 299).fol) (some (Prod.mk (bellAt store table 299) (Prod.mk none Sock.dunno))))) (Nomm.n10 62 (Nomm.n0 251) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 299).fol) (some (Prod.mk (bellAt store table 299) (Prod.mk none Sock.dunno))))))

theorem «row299/».nomm_eq : nommOf store table «row299/».row.c = «row299/».nomm := by kernel_rfl

/-- **The first fact of `row299/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row299/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row299/».row.k x) :
    minkR lib gul t x (store.env «row299/».row.f) = nommG lib gul t x «row299/».nomm :=
  «row299/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row299/».row_at row299_checked gul t hx

/-- the formula of row 299: None -/
noncomputable def formula299 : Noun := Pill.by.rep.loop

@[link_gen] theorem bell299_formula : (bellAt store table 299).fol = formula299 := by kernel_rfl

end Gen.RunTrap
end Link
end Formalization
