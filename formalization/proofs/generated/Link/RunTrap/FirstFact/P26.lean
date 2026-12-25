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

/-- The row of `row353/`. -/
noncomputable abbrev «row353/».row : Row := row353

theorem «row353/».row_at : table.get 353 = some «row353/».row := by kernel_rfl

/-- The nomm of `row353/`, as the dump has it. -/
noncomputable def «row353/».nomm : Nomm := (Nomm.n0 28)

theorem «row353/».nomm_eq : nommOf store table «row353/».row.c = «row353/».nomm := by kernel_rfl

/-- **The first fact of `row353/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row353/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row353/».row.k x) :
    minkR lib gul t x (store.env «row353/».row.f) = nommG lib gul t x «row353/».nomm :=
  «row353/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row353/».row_at row353_checked gul t hx

/-- the formula of row 353: None -/
noncomputable def formula353 : Noun := (C (A 0) (A 28))

@[link_gen] theorem bell353_formula : (bellAt store table 353).fol = formula353 := by kernel_rfl

/-- The row of `row363/`. -/
noncomputable abbrev «row363/».row : Row := row363

theorem «row363/».row_at : table.get 363 = some «row363/».row := by kernel_rfl

/-- The nomm of `row363/`, as the dump has it. -/
noncomputable def «row363/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 506)) (Nomm.n0 507) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 507)) (Nomm.n0 506) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.mor.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7499629) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 4072) (Nomm.n0 4076)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 317).fol) (some (Prod.mk (bellAt store table 317) none))))) (Nomm.n10 7 (Nomm.n7 (Nomm.n10 506 (Nomm.n0 2027) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 363).fol) (some (Prod.mk (bellAt store table 363) none)))) (Nomm.n0 506)) (Nomm.n10 6 (Nomm.n7 (Nomm.n10 507 (Nomm.n0 2030) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 363).fol) (some (Prod.mk (bellAt store table 363) none)))) (Nomm.n0 507)))))

theorem «row363/».nomm_eq : nommOf store table «row363/».row.c = «row363/».nomm := by kernel_rfl

/-- **The first fact of `row363/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row363/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row363/».row.k x) :
    minkR lib gul t x (store.env «row363/».row.f) = nommG lib gul t x «row363/».nomm :=
  «row363/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row363/».row_at row363_checked gul t hx

/-- The row of `row368/`. -/
noncomputable abbrev «row368/».row : Row := row368

theorem «row368/».row_at : table.get 368 = some «row368/».row := by kernel_rfl

/-- The nomm of `row368/`, as the dump has it. -/
noncomputable def «row368/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.in.int.loop) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 424).fol) (some (Prod.mk (bellAt store table 424) none)))))

theorem «row368/».nomm_eq : nommOf store table «row368/».row.c = «row368/».nomm := by kernel_rfl

/-- **The first fact of `row368/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row368/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row368/».row.k x) :
    minkR lib gul t x (store.env «row368/».row.f) = nommG lib gul t x «row368/».nomm :=
  «row368/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row368/».row_at row368_checked gul t hx

/-- the formula of row 368: None -/
noncomputable def formula368 : Noun := Pill.in.int.battery

@[link_gen] theorem bell368_formula : (bellAt store table 368).fol = formula368 := by kernel_rfl

/-- the formula of row 424: None -/
noncomputable def formula424 : Noun := Pill.in.int.loop

@[link_gen] theorem bell424_formula : (bellAt store table 424).fol = formula424 := by kernel_rfl

/-- The row of `row375/`. -/
noncomputable abbrev «row375/».row : Row := row375

theorem «row375/».row_at : table.get 375 = some «row375/».row := by kernel_rfl

/-- The nomm of `row375/`, as the dump has it. -/
noncomputable def «row375/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.in.any.loop) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 429).fol) (some (Prod.mk (bellAt store table 429) none)))))

theorem «row375/».nomm_eq : nommOf store table «row375/».row.c = «row375/».nomm := by kernel_rfl

/-- **The first fact of `row375/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row375/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row375/».row.k x) :
    minkR lib gul t x (store.env «row375/».row.f) = nommG lib gul t x «row375/».nomm :=
  «row375/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row375/».row_at row375_checked gul t hx

/-- the formula of row 375: None -/
noncomputable def formula375 : Noun := Pill.in.any.battery

@[link_gen] theorem bell375_formula : (bellAt store table 375).fol = formula375 := by kernel_rfl

/-- the formula of row 429: None -/
noncomputable def formula429 : Noun := Pill.in.any.loop

@[link_gen] theorem bell429_formula : (bellAt store table 429).fol = formula429 := by kernel_rfl

/-- The row of `row382/`. -/
noncomputable abbrev «row382/».row : Row := row382

theorem «row382/».row_at : table.get 382 = some «row382/».row := by kernel_rfl

/-- The nomm of `row382/`, as the dump has it. -/
noncomputable def «row382/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.n1 (C (A 0) (A 0))) (Nomm.n6 (Nomm.n5 (Nomm.n0 14) (Nomm.n0 248)) (Nomm.n0 125) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.gor.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7499623) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 30) (Nomm.n0 504)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 256).fol) (some (Prod.mk (bellAt store table 256) none))))) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n10 62 (Nomm.n0 250) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 382).fol) (some (Prod.mk (bellAt store table 382) none)))) (Nomm.n0 1)) (Nomm.n11d 1936945012 (Nomm.n3 (Nomm.n0 2)) (Nomm.cons (Nomm.n0 4) (Nomm.n10 6 (Nomm.n0 5) (Nomm.n0 126))) (store.env 27913))) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n10 62 (Nomm.n0 251) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 382).fol) (some (Prod.mk (bellAt store table 382) none)))) (Nomm.n0 1)) (Nomm.n11d 1936945012 (Nomm.n3 (Nomm.n0 2)) (Nomm.cons (Nomm.n10 7 (Nomm.n0 4) (Nomm.n0 126)) (Nomm.n0 5)) (store.env 27921))))))

theorem «row382/».nomm_eq : nommOf store table «row382/».row.c = «row382/».nomm := by kernel_rfl

/-- **The first fact of `row382/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row382/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row382/».row.k x) :
    minkR lib gul t x (store.env «row382/».row.f) = nommG lib gul t x «row382/».nomm :=
  «row382/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row382/».row_at row382_checked gul t hx

/-- The row of `row383/`. -/
noncomputable abbrev «row383/».row : Row := row383

theorem «row383/».row_at : table.get 383 = some «row383/».row := by kernel_rfl

/-- The nomm of `row383/`, as the dump has it. -/
noncomputable def «row383/».nomm : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 131071) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 118) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.has.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7561576) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 56) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 131).fol) (some (Prod.mk (bellAt store table 131) none))))) (Nomm.n0 13) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 7) (C (C (A 0) (A 1)) (C (A 8) Pill.nh490d3f5618e1)))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 434).fol) (some (Prod.mk (bellAt store table 434) none))))) (Nomm.n0 3)))

theorem «row383/».nomm_eq : nommOf store table «row383/».row.c = «row383/».nomm := by kernel_rfl

/-- **The first fact of `row383/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row383/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row383/».row.k x) :
    minkR lib gul t x (store.env «row383/».row.f) = nommG lib gul t x «row383/».nomm :=
  «row383/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row383/».row_at row383_checked gul t hx

/-- the formula of row 434: None -/
noncomputable def formula434 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 8) Pill.nh490d3f5618e1)))

@[link_gen] theorem bell434_formula : (bellAt store table 434).fol = formula434 := by kernel_rfl

/-- The row of `row384/`. -/
noncomputable abbrev «row384/».row : Row := row384

theorem «row384/».row_at : table.get 384 = some «row384/».row := by kernel_rfl

/-- The nomm of `row384/`, as the dump has it. -/
noncomputable def «row384/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row384/».nomm_eq : nommOf store table «row384/».row.c = «row384/».nomm := by kernel_rfl

/-- **The first fact of `row384/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row384/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row384/».row.k x) :
    minkR lib gul t x (store.env «row384/».row.f) = nommG lib gul t x «row384/».nomm :=
  «row384/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row384/».row_at row384_checked gul t hx

/-- the formula of row 384: None -/
noncomputable def formula384 : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nh440d90677668 (C (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h718d5d81c994)) (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h33e37faac32a)))) Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell384_formula : (bellAt store table 384).fol = formula384 := by kernel_rfl

/-- The row of `row389/`. -/
noncomputable abbrev «row389/».row : Row := row389

theorem «row389/».row_at : table.get 389 = some «row389/».row := by kernel_rfl

/-- The nomm of `row389/`, as the dump has it. -/
noncomputable def «row389/».nomm : Nomm := (Nomm.n6 (Nomm.n0 2046) n2002 (Nomm.cons (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 6)) (Nomm.n0 252) (Nomm.n0 13)) (Nomm.n1 (C (A 0) (A 0)))))

theorem «row389/».nomm_eq : nommOf store table «row389/».row.c = «row389/».nomm := by kernel_rfl

/-- **The first fact of `row389/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row389/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row389/».row.k x) :
    minkR lib gul t x (store.env «row389/».row.f) = nommG lib gul t x «row389/».nomm :=
  «row389/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row389/».row_at row389_checked gul t hx

/-- the formula of row 388: s6/comp/$/to-straight/$ -/
noncomputable def formula388 : Noun := (C (A 8) (C (C (A 0) (A 990)) (C (A 8) x963)))

@[link_gen] theorem bell388_formula : (bellAt store table 388).fol = formula388 := by kernel_rfl

/-- the formula of row 389: None -/
noncomputable def formula389 : Noun := (C (A 6) (C (C (A 0) (A 2046)) x978))

@[link_gen] theorem bell389_formula : (bellAt store table 389).fol = formula389 := by kernel_rfl

/-- the formula of row 401: s6/comp/$/coerce-soft/$ -/
noncomputable def formula401 : Noun := (C (A 8) (C (C (A 1) (A 0)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x972)))))

@[link_gen] theorem bell401_formula : (bellAt store table 401).fol = formula401 := by kernel_rfl

/-- the formula of row 402: s6/comp/$/soft-done -/
noncomputable def formula402 : Noun := (C (A 6) (C (C (A 9) (C (A 12026) (C (A 0) (A 1)))) (C (C (A 0) (A 6)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 1048575)))) (C (A 9) (C (A 174) (C (A 10) (C (C (A 6) (C (A 0) (A 7678))) (C (A 0) (A 2)))))))) (C (A 8) x979))))))

@[link_gen] theorem bell402_formula : (bellAt store table 402).fol = formula402 := by kernel_rfl

/-- the formula of row 403: s6/comp/$/coerce-lazy/$ -/
noncomputable def formula403 : Noun := (C (A 7) x956)

@[link_gen] theorem bell403_formula : (bellAt store table 403).fol = formula403 := by kernel_rfl

/-- the formula of row 404: s15/turn/$ -/
noncomputable def formula404 : Noun := Pill.turn.battery

@[link_gen] theorem bell404_formula : (bellAt store table 404).fol = formula404 := by kernel_rfl

end Gen.RunTrap
end Link
end Formalization
