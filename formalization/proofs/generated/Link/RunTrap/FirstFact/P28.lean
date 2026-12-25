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

/-- The row of `row502/`. -/
noncomputable abbrev «row502/».row : Row := row502

theorem «row502/».row_at : table.get 502 = some «row502/».row := by kernel_rfl

/-- The nomm of `row502/`, as the dump has it. -/
noncomputable def «row502/».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) n2079)

theorem «row502/».nomm_eq : nommOf store table «row502/».row.c = «row502/».nomm := by kernel_rfl

/-- **The first fact of `row502/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row502/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row502/».row.k x) :
    minkR lib gul t x (store.env «row502/».row.f) = nommG lib gul t x «row502/».nomm :=
  «row502/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row502/».row_at row502_checked gul t hx

/-- the formula of row 563: None -/
noncomputable def formula563 : Noun := Pill.in.del.battery

@[link_gen] theorem bell563_formula : (bellAt store table 563).fol = formula563 := by kernel_rfl

/-- The row of `row523/`. -/
noncomputable abbrev «row523/».row : Row := row523

theorem «row523/».row_at : table.get 523 = some «row523/».row := by kernel_rfl

/-- The nomm of `row523/`, as the dump has it. -/
noncomputable def «row523/».nomm : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 24)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 52)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))) n2087 n2122)

theorem «row523/».nomm_eq : nommOf store table «row523/».row.c = «row523/».nomm := by kernel_rfl

/-- **The first fact of `row523/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row523/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row523/».row.k x) :
    minkR lib gul t x (store.env «row523/».row.f) = nommG lib gul t x «row523/».nomm :=
  «row523/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row523/».row_at row523_checked gul t hx

/-- the formula of row 447: s6/msg-need-ord/$ -/
noncomputable def formula447 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 0) (A 12)) (C (A 0) (A 26)))) (C (C (A 0) (A 12)) (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) (C (A 6) (C Pill.nh83189edbb534 (C x989 (C (A 6) x995)))))))))))

@[link_gen] theorem bell447_formula : (bellAt store table 447).fol = formula447 := by kernel_rfl

/-- the formula of row 521: s16/gth/$ -/
noncomputable def formula521 : Noun := Pill.gth.battery

@[link_gen] theorem bell521_formula : (bellAt store table 521).fol = formula521 := by kernel_rfl

/-- the formula of row 523: None -/
noncomputable def formula523 : Noun := (C (A 6) (C Pill.nh83189edbb534 (C x989 (C (A 6) x995))))

@[link_gen] theorem bell523_formula : (bellAt store table 523).fol = formula523 := by kernel_rfl

/-- the formula of row 581: s6/need-ord-regs/$ -/
noncomputable def formula581 : Noun := (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 75) (C (A 0) (A 2097151)))) Pill.nhbb4dccd22cce)) x54))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))

@[link_gen] theorem bell581_formula : (bellAt store table 581).fol = formula581 := by kernel_rfl

/-- The row of `row540/`. -/
noncomputable abbrev «row540/».row : Row := row540

theorem «row540/».row_at : table.get 540 = some «row540/».row := by kernel_rfl

/-- The nomm of `row540/`, as the dump has it. -/
noncomputable def «row540/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (C (A 1) (A 0)) (C (C (A 1) (A 0)) (C (A 2) (C (C (A 0) (A 6)) (C (A 1) (C (A 12) (C (C (A 0) (A 2)) (C (A 0) (A 3))))))))) (C (C (A 0) (A 0)) (A 0)))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 0)) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.monk.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1802399597) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n0 14) (Nomm.n1 (C (A 9) (C (A 2) (C (A 0) (A 1))))))) (Nomm.n1 (C (C (C (A 1) (A 0)) (C (C (A 1) (A 0)) (C (A 2) (C (C (A 0) (A 6)) (C (A 1) (C (A 12) (C (C (A 0) (A 2)) (C (A 0) (A 3))))))))) (C (C (A 0) (A 0)) (A 0))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 592).fol) (some (Prod.mk (bellAt store table 592) none))))) (Nomm.n0 1)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 4)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 5)) (Nomm.n1 (A 0)))))

theorem «row540/».nomm_eq : nommOf store table «row540/».row.c = «row540/».nomm := by kernel_rfl

/-- **The first fact of `row540/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row540/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row540/».row.k x) :
    minkR lib gul t x (store.env «row540/».row.f) = nommG lib gul t x «row540/».nomm :=
  «row540/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row540/».row_at row540_checked gul t hx

/-- the formula of row 540: None -/
noncomputable def formula540 : Noun := (C (A 8) (C Pill.nh03e3f34a6b2e (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 22527) (C (A 0) (A 63)))) Pill.nh0c4d0fb955d9)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 4)))) (C (C (C (A 1) (A 0)) (C (A 0) (A 5))) (C (A 1) (A 0)))))))))

@[link_gen] theorem bell540_formula : (bellAt store table 540).fol = formula540 := by kernel_rfl

/-- the formula of row 592: s13/monk/$ -/
noncomputable def formula592 : Noun := Pill.monk.battery

@[link_gen] theorem bell592_formula : (bellAt store table 592).fol = formula592 := by kernel_rfl

/-- The row of `row541/`. -/
noncomputable abbrev «row541/».row : Row := row541

theorem «row541/».row_at : table.get 541 = some «row541/».row := by kernel_rfl

/-- The nomm of `row541/`, as the dump has it. -/
noncomputable def «row541/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 62) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 30) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 593).fol) (some (Prod.mk (bellAt store table 593) none)))))

theorem «row541/».nomm_eq : nommOf store table «row541/».row.c = «row541/».nomm := by kernel_rfl

/-- **The first fact of `row541/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row541/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row541/».row.k x) :
    minkR lib gul t x (store.env «row541/».row.f) = nommG lib gul t x «row541/».nomm :=
  «row541/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row541/».row_at row541_checked gul t hx

/-- the formula of row 541: None -/
noncomputable def formula541 : Noun := (C (A 8) (C (C (A 0) (A 62)) Pill.comp.h8db95583458a))

@[link_gen] theorem bell541_formula : (bellAt store table 541).fol = formula541 := by kernel_rfl

/-- the formula of row 593: s15/path/$ -/
noncomputable def formula593 : Noun := (C (A 8) (C (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 8) (C (C (A 9) (C (A 1407) (C (A 0) (A 3)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 48893) (C (A 0) (A 1))))))) (C (A 0) (A 2)))))))))) Pill.comp.hc5808a113229)) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell593_formula : (bellAt store table 593).fol = formula593 := by kernel_rfl

end Gen.RunTrap
end Link
end Formalization
