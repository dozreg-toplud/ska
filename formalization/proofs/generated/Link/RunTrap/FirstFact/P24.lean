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

/-- The row of `row301/`. -/
noncomputable abbrev «row301/».row : Row := row301

theorem «row301/».row_at : table.get 301 = some «row301/».row := by kernel_rfl

/-- The nomm of `row301/`, as the dump has it. -/
noncomputable def «row301/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 14)) (Nomm.n0 62) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 1) (C (A 6) x434)) (C (A 9) (C (A 2) (C (A 0) (A 1))))))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6711650) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 120) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 375).fol) (some (Prod.mk (bellAt store table 375) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n11d 1936945012 (Nomm.n3 (Nomm.n0 2)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n10 62 (Nomm.n0 4) (Nomm.n10 14 (Nomm.n0 122) (Nomm.n0 3))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 301).fol) (some (Prod.mk (bellAt store table 301) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n10 62 (Nomm.n0 13) (Nomm.n10 14 (Nomm.n0 251) (Nomm.n0 7))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 301).fol) (some (Prod.mk (bellAt store table 301) (Prod.mk none Sock.dunno))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.by.dif.loop0) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 376).fol) (some (Prod.mk (bellAt store table 376) (Prod.mk none Sock.dunno)))))))) (store.env 19029))))

theorem «row301/».nomm_eq : nommOf store table «row301/».row.c = «row301/».nomm := by kernel_rfl

/-- **The first fact of `row301/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row301/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row301/».row.k x) :
    minkR lib gul t x (store.env «row301/».row.f) = nommG lib gul t x «row301/».nomm :=
  «row301/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row301/».row_at row301_checked gul t hx

/-- the formula of row 301: None -/
noncomputable def formula301 : Noun := Pill.by.dif.loop1

@[link_gen] theorem bell301_formula : (bellAt store table 301).fol = formula301 := by kernel_rfl

/-- the formula of row 375: None -/
noncomputable def formula375 : Noun := (C (A 8) (C (C (A 1) (C (A 6) x434)) (C (A 9) (C (A 2) (C (A 0) (A 1))))))

@[link_gen] theorem bell375_formula : (bellAt store table 375).fol = formula375 := by kernel_rfl

/-- the formula of row 376: None -/
noncomputable def formula376 : Noun := Pill.by.dif.loop0

@[link_gen] theorem bell376_formula : (bellAt store table 376).fol = formula376 := by kernel_rfl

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

/-- The row of `row303/`. -/
noncomputable abbrev «row303/».row : Row := row303

theorem «row303/».row_at : table.get 303 = some «row303/».row := by kernel_rfl

/-- The nomm of `row303/`, as the dump has it. -/
noncomputable def «row303/».nomm : Nomm := (Nomm.n7 n2033 (Nomm.n7 (Nomm.cons (Nomm.n5 (Nomm.n1 (C (A 0) (C (A 0) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 2)) (Nomm.n0 1)) (Nomm.n0 6)))

theorem «row303/».nomm_eq : nommOf store table «row303/».row.c = «row303/».nomm := by kernel_rfl

/-- **The first fact of `row303/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row303/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row303/».row.k x) :
    minkR lib gul t x (store.env «row303/».row.f) = nommG lib gul t x «row303/».nomm :=
  «row303/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row303/».row_at row303_checked gul t hx

/-- the formula of row 303: None -/
noncomputable def formula303 : Noun := (C (A 8) (C (C (C (A 8) (C (C (A 9) (C (A 40415) (C (A 0) (A 32767)))) Pill.nh65b6c05a676d)) x745) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell303_formula : (bellAt store table 303).fol = formula303 := by kernel_rfl

/-- the formula of row 377: None -/
noncomputable def formula377 : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell377_formula : (bellAt store table 377).fol = formula377 := by kernel_rfl

/-- the formula of row 378: None -/
noncomputable def formula378 : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell378_formula : (bellAt store table 378).fol = formula378 := by kernel_rfl

/-- the formula of row 379: s15/map/$/^0/$ -/
noncomputable def formula379 : Noun := (C (A 8) (C (C (A 8) x1117) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell379_formula : (bellAt store table 379).fol = formula379 := by kernel_rfl

/-- The row of `row310/`. -/
noncomputable abbrev «row310/».row : Row := row310

theorem «row310/».row_at : table.get 310 = some «row310/».row := by kernel_rfl

/-- The nomm of `row310/`, as the dump has it. -/
noncomputable def «row310/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.by.uni.loop) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 387).fol) (some (Prod.mk (bellAt store table 387) (Prod.mk none Sock.dunno))))))

theorem «row310/».nomm_eq : nommOf store table «row310/».row.c = «row310/».nomm := by kernel_rfl

/-- **The first fact of `row310/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row310/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row310/».row.k x) :
    minkR lib gul t x (store.env «row310/».row.f) = nommG lib gul t x «row310/».nomm :=
  «row310/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row310/».row_at row310_checked gul t hx

/-- the formula of row 310: None -/
noncomputable def formula310 : Noun := Pill.by.uni.battery

@[link_gen] theorem bell310_formula : (bellAt store table 310).fol = formula310 := by kernel_rfl

/-- the formula of row 387: None -/
noncomputable def formula387 : Noun := Pill.by.uni.loop

@[link_gen] theorem bell387_formula : (bellAt store table 387).fol = formula387 := by kernel_rfl

/-- The row of `row313/`. -/
noncomputable abbrev «row313/».row : Row := row313

theorem «row313/».row_at : table.get 313 = some «row313/».row := by kernel_rfl

/-- The nomm of `row313/`, as the dump has it. -/
noncomputable def «row313/».nomm : Nomm := (Nomm.n7 (Nomm.n0 511) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 0) (A 6))) (Nomm.n0 1)))))

theorem «row313/».nomm_eq : nommOf store table «row313/».row.c = «row313/».nomm := by kernel_rfl

/-- **The first fact of `row313/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row313/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row313/».row.k x) :
    minkR lib gul t x (store.env «row313/».row.f) = nommG lib gul t x «row313/».nomm :=
  «row313/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row313/».row_at row313_checked gul t hx

/-- the formula of row 313: None -/
noncomputable def formula313 : Noun := (C (A 9) (C (A 97710) (C (A 0) (A 511))))

@[link_gen] theorem bell313_formula : (bellAt store table 313).fol = formula313 := by kernel_rfl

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

/-- The row of `row322/`. -/
noncomputable abbrev «row322/».row : Row := row322

theorem «row322/».row_at : table.get 322 = some «row322/».row := by kernel_rfl

/-- The nomm of `row322/`, as the dump has it. -/
noncomputable def «row322/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.n0 117) (Nomm.n7 (Nomm.n10 117 (Nomm.n7 (Nomm.n10 117 (Nomm.n7 (Nomm.cons (Nomm.n0 14) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 252) (Nomm.n0 245)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 393).fol) (some (Prod.mk (bellAt store table 393) (Prod.mk none Sock.dunno)))))) (Nomm.n10 62 (Nomm.n0 250) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 322).fol) (some (Prod.mk (bellAt store table 322) (Prod.mk none Sock.dunno))))) (Nomm.n10 62 (Nomm.n0 251) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 322).fol) (some (Prod.mk (bellAt store table 322) (Prod.mk none Sock.dunno))))))

theorem «row322/».nomm_eq : nommOf store table «row322/».row.c = «row322/».nomm := by kernel_rfl

/-- **The first fact of `row322/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row322/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row322/».row.k x) :
    minkR lib gul t x (store.env «row322/».row.f) = nommG lib gul t x «row322/».nomm :=
  «row322/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row322/».row_at row322_checked gul t hx

/-- the formula of row 322: None -/
noncomputable def formula322 : Noun := Pill.by.rep.loop

@[link_gen] theorem bell322_formula : (bellAt store table 322).fol = formula322 := by kernel_rfl

/-- the formula of row 393: s6/compile-scc-in/$/^1/$ -/
noncomputable def formula393 : Noun := (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 2097151)))) Pill.nhde31e6251077)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 8) x71) Pill.comp.h50171f255803)))))) (C (A 0) (A 2))))))))

@[link_gen] theorem bell393_formula : (bellAt store table 393).fol = formula393 := by kernel_rfl

end Gen.RunTrap
end Link
end Formalization
