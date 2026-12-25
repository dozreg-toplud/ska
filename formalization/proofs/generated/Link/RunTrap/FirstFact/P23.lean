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

/-- The row of `row278/`. -/
noncomputable abbrev «row278/».row : Row := row278

theorem «row278/».row_at : table.get 278 = some «row278/».row := by kernel_rfl

/-- The nomm of `row278/`, as the dump has it. -/
noncomputable def «row278/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.cons (Nomm.cons (Nomm.n0 28) (Nomm.n0 29)) (Nomm.n1 (C (A 0) (A 0)))) n1958)

theorem «row278/».nomm_eq : nommOf store table «row278/».row.c = «row278/».nomm := by kernel_rfl

/-- **The first fact of `row278/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row278/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row278/».row.k x) :
    minkR lib gul t x (store.env «row278/».row.f) = nommG lib gul t x «row278/».nomm :=
  «row278/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row278/».row_at row278_checked gul t hx

/-- the formula of row 278: None -/
noncomputable def formula278 : Noun := Pill.by.put.loop

@[link_gen] theorem bell278_formula : (bellAt store table 278).fol = formula278 := by kernel_rfl

/-- The row of `row279/`. -/
noncomputable abbrev «row279/».row : Row := row279

theorem «row279/».row_at : table.get 279 = some «row279/».row := by kernel_rfl

/-- The nomm of `row279/`, as the dump has it. -/
noncomputable def «row279/».nomm : Nomm := (Nomm.n7 (Nomm.n10 6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n0 13) (Nomm.n0 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.in.has.loop) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 348).fol) (some (Prod.mk (bellAt store table 348) none))))))

theorem «row279/».nomm_eq : nommOf store table «row279/».row.c = «row279/».nomm := by kernel_rfl

/-- **The first fact of `row279/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row279/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row279/».row.k x) :
    minkR lib gul t x (store.env «row279/».row.f) = nommG lib gul t x «row279/».nomm :=
  «row279/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row279/».row_at row279_checked gul t hx

/-- the formula of row 279: None -/
noncomputable def formula279 : Noun := Pill.in.has.gate

@[link_gen] theorem bell279_formula : (bellAt store table 279).fol = formula279 := by kernel_rfl

/-- the formula of row 348: None -/
noncomputable def formula348 : Noun := Pill.in.has.loop

@[link_gen] theorem bell348_formula : (bellAt store table 348).fol = formula348 := by kernel_rfl

/-- The row of `row292/`. -/
noncomputable abbrev «row292/».row : Row := row292

theorem «row292/».row_at : table.get 292 = some «row292/».row := by kernel_rfl

/-- The nomm of `row292/`, as the dump has it. -/
noncomputable def «row292/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.cons (Nomm.n0 14) (Nomm.n1 (C (A 0) (A 0)))) n1963)

theorem «row292/».nomm_eq : nommOf store table «row292/».row.c = «row292/».nomm := by kernel_rfl

/-- **The first fact of `row292/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row292/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row292/».row.k x) :
    minkR lib gul t x (store.env «row292/».row.f) = nommG lib gul t x «row292/».nomm :=
  «row292/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row292/».row_at row292_checked gul t hx

/-- the formula of row 292: None -/
noncomputable def formula292 : Noun := Pill.in.put.loop

@[link_gen] theorem bell292_formula : (bellAt store table 292).fol = formula292 := by kernel_rfl

/-- The row of `row297/`. -/
noncomputable abbrev «row297/».row : Row := row297

theorem «row297/».row_at : table.get 297 = some «row297/».row := by kernel_rfl

/-- The nomm of `row297/`, as the dump has it. -/
noncomputable def «row297/».nomm : Nomm := (Nomm.cons (Nomm.n1 (A 1717658988)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (C (A 100) (C (A 101) (C (A 99) (C (A 114) (C (A 101) (C (A 109) (C (A 101) (C (A 110) Pill.nh02e203a0db7f)))))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n1 (C (A 100) (C (A 101) (C (A 99) (C (A 114) (C (A 101) (C (A 109) (C (A 101) (C (A 110) Pill.nh02e203a0db7f))))))))))))))

theorem «row297/».nomm_eq : nommOf store table «row297/».row.c = «row297/».nomm := by kernel_rfl

/-- **The first fact of `row297/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row297/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row297/».row.k x) :
    minkR lib gul t x (store.env «row297/».row.f) = nommG lib gul t x «row297/».nomm :=
  «row297/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row297/».row_at row297_checked gul t hx

/-- the formula of row 297: None -/
noncomputable def formula297 : Noun := (C (C (A 1) (A 1717658988)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 1) (C (A 1) (C (A 100) (C (A 101) (C (A 99) (C (A 114) (C (A 101) (C (A 109) (C (A 101) (C (A 110) Pill.nh02e203a0db7f)))))))))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))

@[link_gen] theorem bell297_formula : (bellAt store table 297).fol = formula297 := by kernel_rfl

/-- The row of `row300/`. -/
noncomputable abbrev «row300/».row : Row := row300

theorem «row300/».row_at : table.get 300 = some «row300/».row := by kernel_rfl

/-- The nomm of `row300/`, as the dump has it. -/
noncomputable def «row300/».nomm : Nomm := (Nomm.cons (Nomm.n1 (A 1717658988)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (C (A 115) (C (A 117) (C (A 98) (C (A 116) (C (A 114) (C (A 97) (C (A 99) Pill.nh02e203a0db7f))))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n1 (C (A 115) (C (A 117) (C (A 98) (C (A 116) (C (A 114) (C (A 97) (C (A 99) Pill.nh02e203a0db7f)))))))))))))

theorem «row300/».nomm_eq : nommOf store table «row300/».row.c = «row300/».nomm := by kernel_rfl

/-- **The first fact of `row300/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row300/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row300/».row.k x) :
    minkR lib gul t x (store.env «row300/».row.f) = nommG lib gul t x «row300/».nomm :=
  «row300/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row300/».row_at row300_checked gul t hx

/-- the formula of row 300: None -/
noncomputable def formula300 : Noun := (C (C (A 1) (A 1717658988)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 1) (C (A 1) (C (A 115) (C (A 117) (C (A 98) (C (A 116) (C (A 114) (C (A 97) (C (A 99) Pill.nh02e203a0db7f))))))))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))

@[link_gen] theorem bell300_formula : (bellAt store table 300).fol = formula300 := by kernel_rfl

/-- The row of `row302/`. -/
noncomputable abbrev «row302/».row : Row := row302

theorem «row302/».row_at : table.get 302 = some «row302/».row := by kernel_rfl

/-- The nomm of `row302/`, as the dump has it. -/
noncomputable def «row302/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 126)) (Nomm.n0 6) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.put.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7632240) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n0 30) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 508) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 360).fol) (some (Prod.mk (bellAt store table 360) none)))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 190).fol) (some (Prod.mk (bellAt store table 190) none))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n10 126 (Nomm.n0 506) (Nomm.n10 6 (Nomm.n0 6) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 302).fol) (some (Prod.mk (bellAt store table 302) none)))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 126 (Nomm.n0 507) (Nomm.n10 6 (Nomm.n0 6) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 302).fol) (some (Prod.mk (bellAt store table 302) none)))))))

theorem «row302/».nomm_eq : nommOf store table «row302/».row.c = «row302/».nomm := by kernel_rfl

/-- **The first fact of `row302/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row302/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row302/».row.k x) :
    minkR lib gul t x (store.env «row302/».row.f) = nommG lib gul t x «row302/».nomm :=
  «row302/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row302/».row_at row302_checked gul t hx

/-- the formula of row 360: s6/comp/$/from-sure/$/^0/$ -/
noncomputable def formula360 : Noun := (C (A 8) (C (C (A 9) (C (A 46) (C (A 0) (A 33554431)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 124)) (C (A 0) (A 14)))) (C (A 0) (A 2))))))))

@[link_gen] theorem bell360_formula : (bellAt store table 360).fol = formula360 := by kernel_rfl

/-- The row of `row307/`. -/
noncomputable abbrev «row307/».row : Row := row307

theorem «row307/».row_at : table.get 307 = some «row307/».row := by kernel_rfl

/-- The nomm of `row307/`, as the dump has it. -/
noncomputable def «row307/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n0 14) (Nomm.n0 248)) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.by.del.loop0) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 363).fol) (some (Prod.mk (bellAt store table 363) none))))) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.gor.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7499623) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 30) (Nomm.n0 504)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 256).fol) (some (Prod.mk (bellAt store table 256) none))))) (Nomm.n10 6 (Nomm.n7 (Nomm.n10 62 (Nomm.n0 250) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 307).fol) (some (Prod.mk (bellAt store table 307) none)))) (Nomm.n0 62)) (Nomm.n10 7 (Nomm.n7 (Nomm.n10 62 (Nomm.n0 251) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 307).fol) (some (Prod.mk (bellAt store table 307) none)))) (Nomm.n0 62)))))

theorem «row307/».nomm_eq : nommOf store table «row307/».row.c = «row307/».nomm := by kernel_rfl

/-- **The first fact of `row307/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row307/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row307/».row.k x) :
    minkR lib gul t x (store.env «row307/».row.f) = nommG lib gul t x «row307/».nomm :=
  «row307/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row307/».row_at row307_checked gul t hx

/-- the formula of row 307: None -/
noncomputable def formula307 : Noun := Pill.by.del.loop1

@[link_gen] theorem bell307_formula : (bellAt store table 307).fol = formula307 := by kernel_rfl

/-- the formula of row 363: None -/
noncomputable def formula363 : Noun := Pill.by.del.loop0

@[link_gen] theorem bell363_formula : (bellAt store table 363).fol = formula363 := by kernel_rfl

/-- The row of `row308/`. -/
noncomputable abbrev «row308/».row : Row := row308

theorem «row308/».row_at : table.get 308 = some «row308/».row := by kernel_rfl

/-- The nomm of `row308/`, as the dump has it. -/
noncomputable def «row308/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n0 14) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 252) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 364).fol) (some (Prod.mk (bellAt store table 364) none))))) (Nomm.n6 (Nomm.n7 (Nomm.n10 62 (Nomm.n0 250) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 308).fol) (some (Prod.mk (bellAt store table 308) none)))) (Nomm.n6 (Nomm.n7 (Nomm.n10 62 (Nomm.n0 251) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 308).fol) (some (Prod.mk (bellAt store table 308) none)))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))))

theorem «row308/».nomm_eq : nommOf store table «row308/».row.c = «row308/».nomm := by kernel_rfl

/-- **The first fact of `row308/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row308/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row308/».row.k x) :
    minkR lib gul t x (store.env «row308/».row.f) = nommG lib gul t x «row308/».nomm :=
  «row308/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row308/».row_at row308_checked gul t hx

/-- the formula of row 364: s6/comp/$/soft-look/$/^0/$ -/
noncomputable def formula364 : Noun := (C (A 8) x713)

@[link_gen] theorem bell364_formula : (bellAt store table 364).fol = formula364 := by kernel_rfl

end Gen.RunTrap
end Link
end Formalization
