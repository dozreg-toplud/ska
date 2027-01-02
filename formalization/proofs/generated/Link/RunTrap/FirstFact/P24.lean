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

/-- The row of `row300/`. -/
noncomputable abbrev «row300/».row : Row := row300

theorem «row300/».row_at : table.get 300 = some «row300/».row := by kernel_rfl

/-- The nomm of `row300/`, as the dump has it. -/
noncomputable def «row300/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 14)) (Nomm.n0 62) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 1) (C (A 6) x432)) (C (A 9) (C (A 2) (C (A 0) (A 1))))))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6711650) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 120) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 374).fol) (some (Prod.mk (bellAt store table 374) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n11d 1936945012 (Nomm.n3 (Nomm.n0 2)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n10 62 (Nomm.n0 4) (Nomm.n10 14 (Nomm.n0 122) (Nomm.n0 3))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 300).fol) (some (Prod.mk (bellAt store table 300) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n10 62 (Nomm.n0 13) (Nomm.n10 14 (Nomm.n0 251) (Nomm.n0 7))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 300).fol) (some (Prod.mk (bellAt store table 300) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.by.dif.loop0) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 373).fol) (some (Prod.mk (bellAt store table 373) (Prod.mk none Sock.dunno)))))))) (store.env 19072))))

theorem «row300/».nomm_eq : nommOf store table «row300/».row.c = «row300/».nomm := by kernel_rfl

/-- **The first fact of `row300/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row300/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row300/».row.k x) :
    minkR lib gul t x (store.env «row300/».row.f) = nommG lib gul t x «row300/».nomm :=
  «row300/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row300/».row_at row300_checked gul t hx

/-- the formula of row 300: None -/
noncomputable def formula300 : Noun := Pill.by.dif.loop1

@[link_gen] theorem bell300_formula : (bellAt store table 300).fol = formula300 := by kernel_rfl

/-- the formula of row 373: None -/
noncomputable def formula373 : Noun := Pill.by.dif.loop0

@[link_gen] theorem bell373_formula : (bellAt store table 373).fol = formula373 := by kernel_rfl

/-- the formula of row 374: None -/
noncomputable def formula374 : Noun := (C (A 8) (C (C (A 1) (C (A 6) x432)) (C (A 9) (C (A 2) (C (A 0) (A 1))))))

@[link_gen] theorem bell374_formula : (bellAt store table 374).fol = formula374 := by kernel_rfl

/-- The row of `row302/`. -/
noncomputable abbrev «row302/».row : Row := row302

theorem «row302/».row_at : table.get 302 = some «row302/».row := by kernel_rfl

/-- The nomm of `row302/`, as the dump has it. -/
noncomputable def «row302/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.n0 117) (Nomm.n7 (Nomm.n10 117 (Nomm.n7 (Nomm.n10 117 (Nomm.n7 (Nomm.cons (Nomm.n0 14) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 252) (Nomm.n0 245)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 178).fol) (some (Prod.mk (bellAt store table 178) (Prod.mk none Sock.dunno)))))) (Nomm.n10 62 (Nomm.n0 250) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 302).fol) (some (Prod.mk (bellAt store table 302) (Prod.mk none Sock.dunno))))) (Nomm.n10 62 (Nomm.n0 251) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 302).fol) (some (Prod.mk (bellAt store table 302) (Prod.mk none Sock.dunno))))))

theorem «row302/».nomm_eq : nommOf store table «row302/».row.c = «row302/».nomm := by kernel_rfl

/-- **The first fact of `row302/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row302/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row302/».row.k x) :
    minkR lib gul t x (store.env «row302/».row.f) = nommG lib gul t x «row302/».nomm :=
  «row302/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row302/».row_at row302_checked gul t hx

/-- the formula of row 302: None -/
noncomputable def formula302 : Noun := Pill.by.rep.loop

@[link_gen] theorem bell302_formula : (bellAt store table 302).fol = formula302 := by kernel_rfl

/-- The row of `row304/`. -/
noncomputable abbrev «row304/».row : Row := row304

theorem «row304/».row_at : table.get 304 = some «row304/».row := by kernel_rfl

/-- The nomm of `row304/`, as the dump has it. -/
noncomputable def «row304/».nomm : Nomm := (Nomm.n7 n2033 (Nomm.n7 (Nomm.cons (Nomm.n5 (Nomm.n1 (C (A 0) (C (A 0) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 2)) (Nomm.n0 1)) (Nomm.n0 6)))

theorem «row304/».nomm_eq : nommOf store table «row304/».row.c = «row304/».nomm := by kernel_rfl

/-- **The first fact of `row304/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row304/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row304/».row.k x) :
    minkR lib gul t x (store.env «row304/».row.f) = nommG lib gul t x «row304/».nomm :=
  «row304/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row304/».row_at row304_checked gul t hx

/-- the formula of row 304: None -/
noncomputable def formula304 : Noun := (C (A 8) (C (C (C (A 8) (C (C (A 9) (C (A 40415) (C (A 0) (A 32767)))) Pill.nh65b6c05a676d)) x801) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell304_formula : (bellAt store table 304).fol = formula304 := by kernel_rfl

/-- the formula of row 378: None -/
noncomputable def formula378 : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell378_formula : (bellAt store table 378).fol = formula378 := by kernel_rfl

/-- the formula of row 379: s15/map/$/^0/$ -/
noncomputable def formula379 : Noun := (C (A 8) (C (C (A 8) x1173) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell379_formula : (bellAt store table 379).fol = formula379 := by kernel_rfl

/-- the formula of row 380: None -/
noncomputable def formula380 : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell380_formula : (bellAt store table 380).fol = formula380 := by kernel_rfl

/-- The row of `row311/`. -/
noncomputable abbrev «row311/».row : Row := row311

theorem «row311/».row_at : table.get 311 = some «row311/».row := by kernel_rfl

/-- The nomm of `row311/`, as the dump has it. -/
noncomputable def «row311/».nomm : Nomm := (Nomm.n7 (Nomm.n0 511) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 0) (A 6))) (Nomm.n0 1)))))

theorem «row311/».nomm_eq : nommOf store table «row311/».row.c = «row311/».nomm := by kernel_rfl

/-- **The first fact of `row311/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row311/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row311/».row.k x) :
    minkR lib gul t x (store.env «row311/».row.f) = nommG lib gul t x «row311/».nomm :=
  «row311/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row311/».row_at row311_checked gul t hx

/-- the formula of row 311: None -/
noncomputable def formula311 : Noun := (C (A 9) (C (A 97710) (C (A 0) (A 511))))

@[link_gen] theorem bell311_formula : (bellAt store table 311).fol = formula311 := by kernel_rfl

/-- The row of `row313/`. -/
noncomputable abbrev «row313/».row : Row := row313

theorem «row313/».row_at : table.get 313 = some «row313/».row := by kernel_rfl

/-- The nomm of `row313/`, as the dump has it. -/
noncomputable def «row313/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.by.uni.loop) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 389).fol) (some (Prod.mk (bellAt store table 389) (Prod.mk none Sock.dunno))))))

theorem «row313/».nomm_eq : nommOf store table «row313/».row.c = «row313/».nomm := by kernel_rfl

/-- **The first fact of `row313/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row313/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row313/».row.k x) :
    minkR lib gul t x (store.env «row313/».row.f) = nommG lib gul t x «row313/».nomm :=
  «row313/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row313/».row_at row313_checked gul t hx

/-- the formula of row 313: None -/
noncomputable def formula313 : Noun := Pill.by.uni.battery

@[link_gen] theorem bell313_formula : (bellAt store table 313).fol = formula313 := by kernel_rfl

/-- the formula of row 389: None -/
noncomputable def formula389 : Noun := Pill.by.uni.loop

@[link_gen] theorem bell389_formula : (bellAt store table 389).fol = formula389 := by kernel_rfl

/-- The row of `row318/`. -/
noncomputable abbrev «row318/».row : Row := row318

theorem «row318/».row_at : table.get 318 = some «row318/».row := by kernel_rfl

/-- The nomm of `row318/`, as the dump has it. -/
noncomputable def «row318/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.cons (Nomm.cons (Nomm.n0 28) (Nomm.n0 29)) (Nomm.n1 (C (A 0) (A 0)))) n2038)

theorem «row318/».nomm_eq : nommOf store table «row318/».row.c = «row318/».nomm := by kernel_rfl

/-- **The first fact of `row318/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row318/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row318/».row.k x) :
    minkR lib gul t x (store.env «row318/».row.f) = nommG lib gul t x «row318/».nomm :=
  «row318/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row318/».row_at row318_checked gul t hx

/-- the formula of row 318: None -/
noncomputable def formula318 : Noun := Pill.by.put.loop

@[link_gen] theorem bell318_formula : (bellAt store table 318).fol = formula318 := by kernel_rfl

/-- The row of `row319/`. -/
noncomputable abbrev «row319/».row : Row := row319

theorem «row319/».row_at : table.get 319 = some «row319/».row := by kernel_rfl

/-- The nomm of `row319/`, as the dump has it. -/
noncomputable def «row319/».nomm : Nomm := (Nomm.n7 (Nomm.n10 6 (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n0 13) (Nomm.n0 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.in.has.loop) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 390).fol) (some (Prod.mk (bellAt store table 390) (Prod.mk none Sock.dunno)))))))

theorem «row319/».nomm_eq : nommOf store table «row319/».row.c = «row319/».nomm := by kernel_rfl

/-- **The first fact of `row319/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row319/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row319/».row.k x) :
    minkR lib gul t x (store.env «row319/».row.f) = nommG lib gul t x «row319/».nomm :=
  «row319/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row319/».row_at row319_checked gul t hx

/-- the formula of row 319: None -/
noncomputable def formula319 : Noun := Pill.in.has.gate

@[link_gen] theorem bell319_formula : (bellAt store table 319).fol = formula319 := by kernel_rfl

/-- the formula of row 390: None -/
noncomputable def formula390 : Noun := Pill.in.has.loop

@[link_gen] theorem bell390_formula : (bellAt store table 390).fol = formula390 := by kernel_rfl

/-- The row of `row323/`. -/
noncomputable abbrev «row323/».row : Row := row323

theorem «row323/».row_at : table.get 323 = some «row323/».row := by kernel_rfl

/-- The nomm of `row323/`, as the dump has it. -/
noncomputable def «row323/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 14)) (Nomm.n0 62) (Nomm.n7 (Nomm.n10 62 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.put.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7632240) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 120) (Nomm.n0 121)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 102).fol) (some (Prod.mk (bellAt store table 102) (Prod.mk none Sock.dunno)))))) (Nomm.n10 14 (Nomm.n0 29) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 323).fol) (some (Prod.mk (bellAt store table 323) (Prod.mk none Sock.dunno))))))

theorem «row323/».nomm_eq : nommOf store table «row323/».row.c = «row323/».nomm := by kernel_rfl

/-- **The first fact of `row323/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row323/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row323/».row.k x) :
    minkR lib gul t x (store.env «row323/».row.f) = nommG lib gul t x «row323/».nomm :=
  «row323/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row323/».row_at row323_checked gul t hx

/-- the formula of row 323: None -/
noncomputable def formula323 : Noun := Pill.by.gas.loop

@[link_gen] theorem bell323_formula : (bellAt store table 323).fol = formula323 := by kernel_rfl

end Gen.RunTrap
end Link
end Formalization
