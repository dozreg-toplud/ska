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

/-- The row of `row352/`. -/
noncomputable abbrev «row352/».row : Row := row352

theorem «row352/».row_at : table.get 352 = some «row352/».row := by kernel_rfl

/-- The nomm of `row352/`, as the dump has it. -/
noncomputable def «row352/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) n2053)

theorem «row352/».nomm_eq : nommOf store table «row352/».row.c = «row352/».nomm := by kernel_rfl

/-- **The first fact of `row352/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row352/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row352/».row.k x) :
    minkR lib gul t x (store.env «row352/».row.f) = nommG lib gul t x «row352/».nomm :=
  «row352/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row352/».row_at row352_checked gul t hx

/-- the formula of row 352: None -/
noncomputable def formula352 : Noun := (C (A 8) (C Pill.nh03e3f34a6b2e (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 1406) (C (A 0) (A 63)))) Pill.nh0c4d0fb955d9)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 4)))) (C (C (C (A 1) (A 0)) (C (A 0) (A 5))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 4)))) x953)))))))))

@[link_gen] theorem bell352_formula : (bellAt store table 352).fol = formula352 := by kernel_rfl

/-- the formula of row 420: None -/
noncomputable def formula420 : Noun := Pill.soft.gate.battery

@[link_gen] theorem bell420_formula : (bellAt store table 420).fol = formula420 := by kernel_rfl

/-- the formula of row 421: s13/smyt/$ -/
noncomputable def formula421 : Noun := (C (C (A 1) (A 1702063986)) (C (C (A 1) (C (C (A 47) (A 0)) (C (C (A 47) (A 0)) (A 0)))) (C (A 8) x957)))

@[link_gen] theorem bell421_formula : (bellAt store table 421).fol = formula421 := by kernel_rfl

/-- the formula of row 422: s13/mock/$ -/
noncomputable def formula422 : Noun := Pill.mock.battery

@[link_gen] theorem bell422_formula : (bellAt store table 422).fol = formula422 := by kernel_rfl

/-- The row of `row354/`. -/
noncomputable abbrev «row354/».row : Row := row354

theorem «row354/».row_at : table.get 354 = some «row354/».row := by kernel_rfl

/-- The nomm of `row354/`, as the dump has it. -/
noncomputable def «row354/».nomm : Nomm := (Nomm.n0 28)

theorem «row354/».nomm_eq : nommOf store table «row354/».row.c = «row354/».nomm := by kernel_rfl

/-- **The first fact of `row354/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row354/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row354/».row.k x) :
    minkR lib gul t x (store.env «row354/».row.f) = nommG lib gul t x «row354/».nomm :=
  «row354/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row354/».row_at row354_checked gul t hx

/-- the formula of row 354: None -/
noncomputable def formula354 : Noun := (C (A 0) (A 28))

@[link_gen] theorem bell354_formula : (bellAt store table 354).fol = formula354 := by kernel_rfl

/-- The row of `row364/`. -/
noncomputable abbrev «row364/».row : Row := row364

theorem «row364/».row_at : table.get 364 = some «row364/».row := by kernel_rfl

/-- The nomm of `row364/`, as the dump has it. -/
noncomputable def «row364/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 506)) (Nomm.n0 507) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 507)) (Nomm.n0 506) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.mor.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7499629) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 4072) (Nomm.n0 4076)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 318).fol) (some (Prod.mk (bellAt store table 318) (Prod.mk none Sock.dunno)))))) (Nomm.n10 7 (Nomm.n7 (Nomm.n10 506 (Nomm.n0 2027) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 364).fol) (some (Prod.mk (bellAt store table 364) (Prod.mk none Sock.dunno))))) (Nomm.n0 506)) (Nomm.n10 6 (Nomm.n7 (Nomm.n10 507 (Nomm.n0 2030) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 364).fol) (some (Prod.mk (bellAt store table 364) (Prod.mk none Sock.dunno))))) (Nomm.n0 507)))))

theorem «row364/».nomm_eq : nommOf store table «row364/».row.c = «row364/».nomm := by kernel_rfl

/-- **The first fact of `row364/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row364/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row364/».row.k x) :
    minkR lib gul t x (store.env «row364/».row.f) = nommG lib gul t x «row364/».nomm :=
  «row364/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row364/».row_at row364_checked gul t hx

/-- The row of `row368/`. -/
noncomputable abbrev «row368/».row : Row := row368

theorem «row368/».row_at : table.get 368 = some «row368/».row := by kernel_rfl

/-- The nomm of `row368/`, as the dump has it. -/
noncomputable def «row368/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.in.int.loop) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 426).fol) (some (Prod.mk (bellAt store table 426) (Prod.mk none Sock.dunno))))))

theorem «row368/».nomm_eq : nommOf store table «row368/».row.c = «row368/».nomm := by kernel_rfl

/-- **The first fact of `row368/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row368/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row368/».row.k x) :
    minkR lib gul t x (store.env «row368/».row.f) = nommG lib gul t x «row368/».nomm :=
  «row368/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row368/».row_at row368_checked gul t hx

/-- the formula of row 368: None -/
noncomputable def formula368 : Noun := Pill.in.int.battery

@[link_gen] theorem bell368_formula : (bellAt store table 368).fol = formula368 := by kernel_rfl

/-- the formula of row 426: None -/
noncomputable def formula426 : Noun := Pill.in.int.loop

@[link_gen] theorem bell426_formula : (bellAt store table 426).fol = formula426 := by kernel_rfl

/-- The row of `row377/`. -/
noncomputable abbrev «row377/».row : Row := row377

theorem «row377/».row_at : table.get 377 = some «row377/».row := by kernel_rfl

/-- The nomm of `row377/`, as the dump has it. -/
noncomputable def «row377/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.in.any.loop) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 432).fol) (some (Prod.mk (bellAt store table 432) (Prod.mk none Sock.dunno))))))

theorem «row377/».nomm_eq : nommOf store table «row377/».row.c = «row377/».nomm := by kernel_rfl

/-- **The first fact of `row377/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row377/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row377/».row.k x) :
    minkR lib gul t x (store.env «row377/».row.f) = nommG lib gul t x «row377/».nomm :=
  «row377/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row377/».row_at row377_checked gul t hx

/-- the formula of row 377: None -/
noncomputable def formula377 : Noun := Pill.in.any.battery

@[link_gen] theorem bell377_formula : (bellAt store table 377).fol = formula377 := by kernel_rfl

/-- the formula of row 432: None -/
noncomputable def formula432 : Noun := Pill.in.any.loop

@[link_gen] theorem bell432_formula : (bellAt store table 432).fol = formula432 := by kernel_rfl

/-- The row of `row384/`. -/
noncomputable abbrev «row384/».row : Row := row384

theorem «row384/».row_at : table.get 384 = some «row384/».row := by kernel_rfl

/-- The nomm of `row384/`, as the dump has it. -/
noncomputable def «row384/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.n1 (C (A 0) (A 0))) (Nomm.n6 (Nomm.n5 (Nomm.n0 14) (Nomm.n0 248)) (Nomm.n0 125) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.gor.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7499623) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 30) (Nomm.n0 504)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 258).fol) (some (Prod.mk (bellAt store table 258) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n10 62 (Nomm.n0 250) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 384).fol) (some (Prod.mk (bellAt store table 384) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.n11d 1936945012 (Nomm.n3 (Nomm.n0 2)) (Nomm.cons (Nomm.n0 4) (Nomm.n10 6 (Nomm.n0 5) (Nomm.n0 126))) (store.env 27909))) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n10 62 (Nomm.n0 251) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 384).fol) (some (Prod.mk (bellAt store table 384) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.n11d 1936945012 (Nomm.n3 (Nomm.n0 2)) (Nomm.cons (Nomm.n10 7 (Nomm.n0 4) (Nomm.n0 126)) (Nomm.n0 5)) (store.env 27917))))))

theorem «row384/».nomm_eq : nommOf store table «row384/».row.c = «row384/».nomm := by kernel_rfl

/-- **The first fact of `row384/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row384/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row384/».row.k x) :
    minkR lib gul t x (store.env «row384/».row.f) = nommG lib gul t x «row384/».nomm :=
  «row384/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row384/».row_at row384_checked gul t hx

/-- The row of `row385/`. -/
noncomputable abbrev «row385/».row : Row := row385

theorem «row385/».row_at : table.get 385 = some «row385/».row := by kernel_rfl

/-- The nomm of `row385/`, as the dump has it. -/
noncomputable def «row385/».nomm : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 131071) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 118) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.has.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7561576) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 56) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 137).fol) (some (Prod.mk (bellAt store table 137) (Prod.mk none Sock.dunno)))))) (Nomm.n0 13) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 7) (C (C (A 0) (A 1)) (C (A 8) Pill.nh490d3f5618e1)))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 437).fol) (some (Prod.mk (bellAt store table 437) (Prod.mk none Sock.dunno)))))) (Nomm.n0 3)))

theorem «row385/».nomm_eq : nommOf store table «row385/».row.c = «row385/».nomm := by kernel_rfl

/-- **The first fact of `row385/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row385/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row385/».row.k x) :
    minkR lib gul t x (store.env «row385/».row.f) = nommG lib gul t x «row385/».nomm :=
  «row385/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row385/».row_at row385_checked gul t hx

/-- the formula of row 437: None -/
noncomputable def formula437 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 8) Pill.nh490d3f5618e1)))

@[link_gen] theorem bell437_formula : (bellAt store table 437).fol = formula437 := by kernel_rfl

/-- The row of `row386/`. -/
noncomputable abbrev «row386/».row : Row := row386

theorem «row386/».row_at : table.get 386 = some «row386/».row := by kernel_rfl

/-- The nomm of `row386/`, as the dump has it. -/
noncomputable def «row386/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row386/».nomm_eq : nommOf store table «row386/».row.c = «row386/».nomm := by kernel_rfl

/-- **The first fact of `row386/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row386/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row386/».row.k x) :
    minkR lib gul t x (store.env «row386/».row.f) = nommG lib gul t x «row386/».nomm :=
  «row386/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row386/».row_at row386_checked gul t hx

/-- the formula of row 386: None -/
noncomputable def formula386 : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nh440d90677668 (C (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h718d5d81c994)) (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h33e37faac32a)))) Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell386_formula : (bellAt store table 386).fol = formula386 := by kernel_rfl

end Gen.RunTrap
end Link
end Formalization
