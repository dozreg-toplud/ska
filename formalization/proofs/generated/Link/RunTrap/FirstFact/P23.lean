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

/-- The row of `row268/`. -/
noncomputable abbrev «row268/».row : Row := row268

theorem «row268/».row_at : table.get 268 = some «row268/».row := by kernel_rfl

/-- The nomm of `row268/`, as the dump has it. -/
noncomputable def «row268/».nomm : Nomm := (Nomm.n7 n2031 (Nomm.n7 (Nomm.cons (Nomm.n5 (Nomm.n1 (C (A 0) (C (A 0) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 2)) (Nomm.n0 1)) (Nomm.n0 6)))

theorem «row268/».nomm_eq : nommOf store table «row268/».row.c = «row268/».nomm := by kernel_rfl

/-- **The first fact of `row268/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row268/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row268/».row.k x) :
    minkR lib gul t x (store.env «row268/».row.f) = nommG lib gul t x «row268/».nomm :=
  «row268/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row268/».row_at row268_checked gul t hx

/-- the formula of row 268: None -/
noncomputable def formula268 : Noun := (C (A 8) (C (C (C (A 8) (C (C (A 9) (C (A 40415) (C (A 0) (A 32767)))) Pill.nh65b6c05a676d)) x546) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell268_formula : (bellAt store table 268).fol = formula268 := by kernel_rfl

/-- the formula of row 341: None -/
noncomputable def formula341 : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell341_formula : (bellAt store table 341).fol = formula341 := by kernel_rfl

/-- the formula of row 342: None -/
noncomputable def formula342 : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell342_formula : (bellAt store table 342).fol = formula342 := by kernel_rfl

/-- the formula of row 343: s15/map/$/^0/$ -/
noncomputable def formula343 : Noun := (C (A 8) (C (C (A 8) x563) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell343_formula : (bellAt store table 343).fol = formula343 := by kernel_rfl

/-- The row of `row279/`. -/
noncomputable abbrev «row279/».row : Row := row279

theorem «row279/».row_at : table.get 279 = some «row279/».row := by kernel_rfl

/-- The nomm of `row279/`, as the dump has it. -/
noncomputable def «row279/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.cons (Nomm.cons (Nomm.n0 28) (Nomm.n0 29)) (Nomm.n1 (C (A 0) (A 0)))) n2036)

theorem «row279/».nomm_eq : nommOf store table «row279/».row.c = «row279/».nomm := by kernel_rfl

/-- **The first fact of `row279/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row279/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row279/».row.k x) :
    minkR lib gul t x (store.env «row279/».row.f) = nommG lib gul t x «row279/».nomm :=
  «row279/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row279/».row_at row279_checked gul t hx

/-- the formula of row 279: None -/
noncomputable def formula279 : Noun := Pill.by.put.loop

@[link_gen] theorem bell279_formula : (bellAt store table 279).fol = formula279 := by kernel_rfl

/-- The row of `row280/`. -/
noncomputable abbrev «row280/».row : Row := row280

theorem «row280/».row_at : table.get 280 = some «row280/».row := by kernel_rfl

/-- The nomm of `row280/`, as the dump has it. -/
noncomputable def «row280/».nomm : Nomm := (Nomm.n7 (Nomm.n10 6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n0 13) (Nomm.n0 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.in.has.loop) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 349).fol) (some (Prod.mk (bellAt store table 349) (Prod.mk none Sock.dunno)))))))

theorem «row280/».nomm_eq : nommOf store table «row280/».row.c = «row280/».nomm := by kernel_rfl

/-- **The first fact of `row280/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row280/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row280/».row.k x) :
    minkR lib gul t x (store.env «row280/».row.f) = nommG lib gul t x «row280/».nomm :=
  «row280/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row280/».row_at row280_checked gul t hx

/-- the formula of row 280: None -/
noncomputable def formula280 : Noun := Pill.in.has.gate

@[link_gen] theorem bell280_formula : (bellAt store table 280).fol = formula280 := by kernel_rfl

/-- the formula of row 349: None -/
noncomputable def formula349 : Noun := Pill.in.has.loop

@[link_gen] theorem bell349_formula : (bellAt store table 349).fol = formula349 := by kernel_rfl

/-- The row of `row293/`. -/
noncomputable abbrev «row293/».row : Row := row293

theorem «row293/».row_at : table.get 293 = some «row293/».row := by kernel_rfl

/-- The nomm of `row293/`, as the dump has it. -/
noncomputable def «row293/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.cons (Nomm.n0 14) (Nomm.n1 (C (A 0) (A 0)))) n2041)

theorem «row293/».nomm_eq : nommOf store table «row293/».row.c = «row293/».nomm := by kernel_rfl

/-- **The first fact of `row293/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row293/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row293/».row.k x) :
    minkR lib gul t x (store.env «row293/».row.f) = nommG lib gul t x «row293/».nomm :=
  «row293/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row293/».row_at row293_checked gul t hx

/-- the formula of row 293: None -/
noncomputable def formula293 : Noun := Pill.in.put.loop

@[link_gen] theorem bell293_formula : (bellAt store table 293).fol = formula293 := by kernel_rfl

/-- The row of `row298/`. -/
noncomputable abbrev «row298/».row : Row := row298

theorem «row298/».row_at : table.get 298 = some «row298/».row := by kernel_rfl

/-- The nomm of `row298/`, as the dump has it. -/
noncomputable def «row298/».nomm : Nomm := (Nomm.cons (Nomm.n1 (A 1717658988)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (C (A 100) (C (A 101) (C (A 99) (C (A 114) (C (A 101) (C (A 109) (C (A 101) (C (A 110) Pill.nh02e203a0db7f)))))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n1 (C (A 100) (C (A 101) (C (A 99) (C (A 114) (C (A 101) (C (A 109) (C (A 101) (C (A 110) Pill.nh02e203a0db7f))))))))))))))

theorem «row298/».nomm_eq : nommOf store table «row298/».row.c = «row298/».nomm := by kernel_rfl

/-- **The first fact of `row298/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row298/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row298/».row.k x) :
    minkR lib gul t x (store.env «row298/».row.f) = nommG lib gul t x «row298/».nomm :=
  «row298/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row298/».row_at row298_checked gul t hx

/-- the formula of row 298: None -/
noncomputable def formula298 : Noun := (C (C (A 1) (A 1717658988)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 1) (C (A 1) (C (A 100) (C (A 101) (C (A 99) (C (A 114) (C (A 101) (C (A 109) (C (A 101) (C (A 110) Pill.nh02e203a0db7f)))))))))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))

@[link_gen] theorem bell298_formula : (bellAt store table 298).fol = formula298 := by kernel_rfl

/-- The row of `row301/`. -/
noncomputable abbrev «row301/».row : Row := row301

theorem «row301/».row_at : table.get 301 = some «row301/».row := by kernel_rfl

/-- The nomm of `row301/`, as the dump has it. -/
noncomputable def «row301/».nomm : Nomm := (Nomm.cons (Nomm.n1 (A 1717658988)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (C (A 115) (C (A 117) (C (A 98) (C (A 116) (C (A 114) (C (A 97) (C (A 99) Pill.nh02e203a0db7f))))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n1 (C (A 115) (C (A 117) (C (A 98) (C (A 116) (C (A 114) (C (A 97) (C (A 99) Pill.nh02e203a0db7f)))))))))))))

theorem «row301/».nomm_eq : nommOf store table «row301/».row.c = «row301/».nomm := by kernel_rfl

/-- **The first fact of `row301/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row301/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row301/».row.k x) :
    minkR lib gul t x (store.env «row301/».row.f) = nommG lib gul t x «row301/».nomm :=
  «row301/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row301/».row_at row301_checked gul t hx

/-- the formula of row 301: None -/
noncomputable def formula301 : Noun := (C (C (A 1) (A 1717658988)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 1) (C (A 1) (C (A 115) (C (A 117) (C (A 98) (C (A 116) (C (A 114) (C (A 97) (C (A 99) Pill.nh02e203a0db7f))))))))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))

@[link_gen] theorem bell301_formula : (bellAt store table 301).fol = formula301 := by kernel_rfl

/-- The row of `row303/`. -/
noncomputable abbrev «row303/».row : Row := row303

theorem «row303/».row_at : table.get 303 = some «row303/».row := by kernel_rfl

/-- The nomm of `row303/`, as the dump has it. -/
noncomputable def «row303/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 126)) (Nomm.n0 6) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.put.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7632240) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n0 30) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 508) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 361).fol) (some (Prod.mk (bellAt store table 361) (Prod.mk none Sock.dunno))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 191).fol) (some (Prod.mk (bellAt store table 191) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n10 126 (Nomm.n0 506) (Nomm.n10 6 (Nomm.n0 6) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 303).fol) (some (Prod.mk (bellAt store table 303) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 126 (Nomm.n0 507) (Nomm.n10 6 (Nomm.n0 6) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 303).fol) (some (Prod.mk (bellAt store table 303) (Prod.mk none Sock.dunno))))))))

theorem «row303/».nomm_eq : nommOf store table «row303/».row.c = «row303/».nomm := by kernel_rfl

/-- **The first fact of `row303/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row303/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row303/».row.k x) :
    minkR lib gul t x (store.env «row303/».row.f) = nommG lib gul t x «row303/».nomm :=
  «row303/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row303/».row_at row303_checked gul t hx

/-- the formula of row 361: s6/comp/$/from-sure/$/^0/$ -/
noncomputable def formula361 : Noun := (C (A 8) (C (C (A 9) (C (A 46) (C (A 0) (A 33554431)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 124)) (C (A 0) (A 14)))) (C (A 0) (A 2))))))))

@[link_gen] theorem bell361_formula : (bellAt store table 361).fol = formula361 := by kernel_rfl

/-- The row of `row308/`. -/
noncomputable abbrev «row308/».row : Row := row308

theorem «row308/».row_at : table.get 308 = some «row308/».row := by kernel_rfl

/-- The nomm of `row308/`, as the dump has it. -/
noncomputable def «row308/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n0 14) (Nomm.n0 248)) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.by.del.loop0) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 364).fol) (some (Prod.mk (bellAt store table 364) (Prod.mk none Sock.dunno)))))) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.gor.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7499623) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 30) (Nomm.n0 504)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 258).fol) (some (Prod.mk (bellAt store table 258) (Prod.mk none Sock.dunno)))))) (Nomm.n10 6 (Nomm.n7 (Nomm.n10 62 (Nomm.n0 250) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 308).fol) (some (Prod.mk (bellAt store table 308) (Prod.mk none Sock.dunno))))) (Nomm.n0 62)) (Nomm.n10 7 (Nomm.n7 (Nomm.n10 62 (Nomm.n0 251) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 308).fol) (some (Prod.mk (bellAt store table 308) (Prod.mk none Sock.dunno))))) (Nomm.n0 62)))))

theorem «row308/».nomm_eq : nommOf store table «row308/».row.c = «row308/».nomm := by kernel_rfl

/-- **The first fact of `row308/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row308/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row308/».row.k x) :
    minkR lib gul t x (store.env «row308/».row.f) = nommG lib gul t x «row308/».nomm :=
  «row308/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row308/».row_at row308_checked gul t hx

/-- the formula of row 308: None -/
noncomputable def formula308 : Noun := Pill.by.del.loop1

@[link_gen] theorem bell308_formula : (bellAt store table 308).fol = formula308 := by kernel_rfl

/-- the formula of row 364: None -/
noncomputable def formula364 : Noun := Pill.by.del.loop0

@[link_gen] theorem bell364_formula : (bellAt store table 364).fol = formula364 := by kernel_rfl

end Gen.RunTrap
end Link
end Formalization
