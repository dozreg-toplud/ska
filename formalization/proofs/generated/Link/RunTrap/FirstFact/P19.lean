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

/-- The row of `s6/comp/$/sect/$/^4/$`. -/
noncomputable abbrev «s6/comp/$/sect/$/^4/$».row : Row := row270

theorem «s6/comp/$/sect/$/^4/$».row_at : table.get 270 = some «s6/comp/$/sect/$/^4/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/sect/$/^4/$`, as the dump has it. -/
noncomputable def «s6/comp/$/sect/$/^4/$».nomm : Nomm := (Nomm.n7 (Nomm.n10 7 (Nomm.n0 13) (Nomm.n0 1)) n1857)

theorem «s6/comp/$/sect/$/^4/$».nomm_eq : nommOf store table «s6/comp/$/sect/$/^4/$».row.c = «s6/comp/$/sect/$/^4/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/sect/$/^4/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/sect/$/^4/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/sect/$/^4/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/sect/$/^4/$».row.f) = nommG lib gul t x «s6/comp/$/sect/$/^4/$».nomm :=
  «s6/comp/$/sect/$/^4/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/sect/$/^4/$».row_at row270_checked gul t hx

/-- the formula of row 270: s6/comp/$/sect/$/^4/$ -/
noncomputable def formula270 : Noun := (C (A 7) (C (C (A 10) (C (C (A 7) (C (A 0) (A 13))) (C (A 0) (A 1)))) (C (A 6) (C Pill.comp.h1008a7f7d306 (C (C (A 0) (A 7)) (C (A 8) x938))))))

@[link_gen] theorem bell270_formula : (bellAt store table 270).fol = formula270 := by kernel_rfl

/-- The row of `s6/comp/$/sect/$`. -/
noncomputable abbrev «s6/comp/$/sect/$».row : Row := row138

theorem «s6/comp/$/sect/$».row_at : table.get 138 = some «s6/comp/$/sect/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/sect/$`, as the dump has it. -/
noncomputable def «s6/comp/$/sect/$».nomm : Nomm := (Nomm.n6 (Nomm.n3 (Nomm.n0 222)) n1900 (Nomm.n0 0))

theorem «s6/comp/$/sect/$».nomm_eq : nommOf store table «s6/comp/$/sect/$».row.c = «s6/comp/$/sect/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/sect/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/sect/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/sect/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/sect/$».row.f) = nommG lib gul t x «s6/comp/$/sect/$».nomm :=
  «s6/comp/$/sect/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/sect/$».row_at row138_checked gul t hx

/-- the formula of row 155: None -/
noncomputable def formula155 : Noun := Pill.by.rep.battery

@[link_gen] theorem bell155_formula : (bellAt store table 155).fol = formula155 := by kernel_rfl

/-- the formula of row 156: None -/
noncomputable def formula156 : Noun := Pill.by.jab.battery

@[link_gen] theorem bell156_formula : (bellAt store table 156).fol = formula156 := by kernel_rfl

/-- the formula of row 157: None -/
noncomputable def formula157 : Noun := Pill.by.jab.battery

@[link_gen] theorem bell157_formula : (bellAt store table 157).fol = formula157 := by kernel_rfl

/-- the formula of row 158: None -/
noncomputable def formula158 : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell158_formula : (bellAt store table 158).fol = formula158 := by kernel_rfl

/-- the formula of row 159: None -/
noncomputable def formula159 : Noun := Pill.by.dif.battery

@[link_gen] theorem bell159_formula : (bellAt store table 159).fol = formula159 := by kernel_rfl

/-- the formula of row 160: None -/
noncomputable def formula160 : Noun := Pill.by.rep.battery

@[link_gen] theorem bell160_formula : (bellAt store table 160).fol = formula160 := by kernel_rfl

/-- The row of `row88/`. -/
noncomputable abbrev «row88/».row : Row := row88

theorem «row88/».row_at : table.get 88 = some «row88/».row := by kernel_rfl

/-- The nomm of `row88/`, as the dump has it. -/
noncomputable def «row88/».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) n1902)

theorem «row88/».nomm_eq : nommOf store table «row88/».row.c = «row88/».nomm := by kernel_rfl

/-- **The first fact of `row88/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row88/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row88/».row.k x) :
    minkR lib gul t x (store.env «row88/».row.f) = nommG lib gul t x «row88/».nomm :=
  «row88/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row88/».row_at row88_checked gul t hx

/-- The row of `row89/`. -/
noncomputable abbrev «row89/».row : Row := row89

theorem «row89/».row_at : table.get 89 = some «row89/».row := by kernel_rfl

/-- The nomm of `row89/`, as the dump has it. -/
noncomputable def «row89/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 52)) (Nomm.cons (Nomm.n0 106) (Nomm.n0 107)) (Nomm.cons (Nomm.n0 52) (Nomm.n0 53))) (Nomm.n0 1)) n1912)

theorem «row89/».nomm_eq : nommOf store table «row89/».row.c = «row89/».nomm := by kernel_rfl

/-- **The first fact of `row89/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row89/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row89/».row.k x) :
    minkR lib gul t x (store.env «row89/».row.f) = nommG lib gul t x «row89/».nomm :=
  «row89/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row89/».row_at row89_checked gul t hx

/-- The row of `row93/`. -/
noncomputable abbrev «row93/».row : Row := row93

theorem «row93/».row_at : table.get 93 = some «row93/».row := by kernel_rfl

/-- The nomm of `row93/`, as the dump has it. -/
noncomputable def «row93/».nomm : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n3 (Nomm.n0 24)) (Nomm.n1 (A 1))) (Nomm.n6 (Nomm.n7 (Nomm.n10 12 (Nomm.n0 24) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 66).fol) (some (Prod.mk (bellAt store table 66) none)))) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n7 (Nomm.n10 12 (Nomm.n0 25) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 66).fol) (some (Prod.mk (bellAt store table 66) none)))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))) n1922)

theorem «row93/».nomm_eq : nommOf store table «row93/».row.c = «row93/».nomm := by kernel_rfl

/-- **The first fact of `row93/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row93/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row93/».row.k x) :
    minkR lib gul t x (store.env «row93/».row.f) = nommG lib gul t x «row93/».nomm :=
  «row93/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row93/».row_at row93_checked gul t hx

/-- The row of `row94/`. -/
noncomputable abbrev «row94/».row : Row := row94

theorem «row94/».row_at : table.get 94 = some «row94/».row := by kernel_rfl

/-- The nomm of `row94/`, as the dump has it. -/
noncomputable def «row94/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row94/».nomm_eq : nommOf store table «row94/».row.c = «row94/».nomm := by kernel_rfl

/-- **The first fact of `row94/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row94/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row94/».row.k x) :
    minkR lib gul t x (store.env «row94/».row.f) = nommG lib gul t x «row94/».nomm :=
  «row94/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row94/».row_at row94_checked gul t hx

/-- The row of `row95/`. -/
noncomputable abbrev «row95/».row : Row := row95

theorem «row95/».row_at : table.get 95 = some «row95/».row := by kernel_rfl

/-- The nomm of `row95/`, as the dump has it. -/
noncomputable def «row95/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row95/».nomm_eq : nommOf store table «row95/».row.c = «row95/».nomm := by kernel_rfl

/-- **The first fact of `row95/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row95/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row95/».row.k x) :
    minkR lib gul t x (store.env «row95/».row.f) = nommG lib gul t x «row95/».nomm :=
  «row95/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row95/».row_at row95_checked gul t hx

/-- The row of `row96/`. -/
noncomputable abbrev «row96/».row : Row := row96

theorem «row96/».row_at : table.get 96 = some «row96/».row := by kernel_rfl

/-- The nomm of `row96/`, as the dump has it. -/
noncomputable def «row96/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 6)) (Nomm.n1 (A 0)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 209).fol) (some (Prod.mk (bellAt store table 209) none))))))

theorem «row96/».nomm_eq : nommOf store table «row96/».row.c = «row96/».nomm := by kernel_rfl

/-- **The first fact of `row96/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row96/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row96/».row.k x) :
    minkR lib gul t x (store.env «row96/».row.f) = nommG lib gul t x «row96/».nomm :=
  «row96/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row96/».row_at row96_checked gul t hx

/-- the formula of row 209: s15/in/apt -/
noncomputable def formula209 : Noun := (C (A 7) (C (C (A 7) (C (C (A 8) (C (C (A 1) (C (A 0) (A 0))) (C (C (A 1) (C (A 6) x945)) (C (A 0) (A 1))))) (C (A 11) (C (C (A 1953718630) (C (A 1) (C (A 7630945) (C (C (A 0) (A 7)) (A 0))))) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))

@[link_gen] theorem bell209_formula : (bellAt store table 209).fol = formula209 := by kernel_rfl

end Gen.RunTrap
end Link
end Formalization
