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

/-- The row of `row442/`. -/
noncomputable abbrev «row442/».row : Row := row442

theorem «row442/».row_at : table.get 442 = some «row442/».row := by kernel_rfl

/-- The nomm of `row442/`, as the dump has it. -/
noncomputable def «row442/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 24)) n2136 n2148)

theorem «row442/».nomm_eq : nommOf store table «row442/».row.c = «row442/».nomm := by kernel_rfl

/-- **The first fact of `row442/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row442/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row442/».row.k x) :
    minkR lib gul t x (store.env «row442/».row.f) = nommG lib gul t x «row442/».nomm :=
  «row442/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row442/».row_at row442_checked gul t hx

/-- the formula of row 392: s6/msg-need-ord-kept/$ -/
noncomputable def formula392 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 6) x989)))

@[link_gen] theorem bell392_formula : (bellAt store table 392).fol = formula392 := by kernel_rfl

/-- the formula of row 442: None -/
noncomputable def formula442 : Noun := Pill.nh9633b01e5f36

@[link_gen] theorem bell442_formula : (bellAt store table 442).fol = formula442 := by kernel_rfl

/-- The row of `row493/`. -/
noncomputable abbrev «row493/».row : Row := row493

theorem «row493/».row_at : table.get 493 = some «row493/».row := by kernel_rfl

/-- The nomm of `row493/`, as the dump has it. -/
noncomputable def «row493/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.n0 117) (Nomm.n7 (Nomm.n10 117 (Nomm.n7 (Nomm.n10 117 (Nomm.n7 (Nomm.cons (Nomm.n0 14) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 252) (Nomm.n0 245)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 558).fol) (some (Prod.mk (bellAt store table 558) (Prod.mk none Sock.dunno)))))) (Nomm.n10 62 (Nomm.n0 250) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 493).fol) (some (Prod.mk (bellAt store table 493) (Prod.mk none Sock.dunno))))) (Nomm.n10 62 (Nomm.n0 251) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 493).fol) (some (Prod.mk (bellAt store table 493) (Prod.mk none Sock.dunno))))))

theorem «row493/».nomm_eq : nommOf store table «row493/».row.c = «row493/».nomm := by kernel_rfl

/-- **The first fact of `row493/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row493/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row493/».row.k x) :
    minkR lib gul t x (store.env «row493/».row.f) = nommG lib gul t x «row493/».nomm :=
  «row493/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row493/».row_at row493_checked gul t hx

/-- the formula of row 493: None -/
noncomputable def formula493 : Noun := Pill.by.rep.loop

@[link_gen] theorem bell493_formula : (bellAt store table 493).fol = formula493 := by kernel_rfl

/-- the formula of row 558: s6/scc-of/$/^1/$/^0/$ -/
noncomputable def formula558 : Noun := (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 16777215)))) Pill.nhde31e6251077)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 0) (A 124)))) (C (A 0) (A 2))))))))

@[link_gen] theorem bell558_formula : (bellAt store table 558).fol = formula558 := by kernel_rfl

/-- The row of `row505/`. -/
noncomputable abbrev «row505/».row : Row := row505

theorem «row505/».row_at : table.get 505 = some «row505/».row := by kernel_rfl

/-- The nomm of `row505/`, as the dump has it. -/
noncomputable def «row505/».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) n2157)

theorem «row505/».nomm_eq : nommOf store table «row505/».row.c = «row505/».nomm := by kernel_rfl

/-- **The first fact of `row505/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row505/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row505/».row.k x) :
    minkR lib gul t x (store.env «row505/».row.f) = nommG lib gul t x «row505/».nomm :=
  «row505/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row505/».row_at row505_checked gul t hx

/-- the formula of row 566: None -/
noncomputable def formula566 : Noun := Pill.in.del.battery

@[link_gen] theorem bell566_formula : (bellAt store table 566).fol = formula566 := by kernel_rfl

/-- The row of `row512/`. -/
noncomputable abbrev «row512/».row : Row := row512

theorem «row512/».row_at : table.get 512 = some «row512/».row := by kernel_rfl

/-- The nomm of `row512/`, as the dump has it. -/
noncomputable def «row512/».nomm : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 24)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 52)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))) n2165 n2200)

theorem «row512/».nomm_eq : nommOf store table «row512/».row.c = «row512/».nomm := by kernel_rfl

/-- **The first fact of `row512/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row512/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row512/».row.k x) :
    minkR lib gul t x (store.env «row512/».row.f) = nommG lib gul t x «row512/».nomm :=
  «row512/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row512/».row_at row512_checked gul t hx

/-- the formula of row 441: s6/msg-need-ord/$ -/
noncomputable def formula441 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 0) (A 12)) (C (A 0) (A 26)))) (C (C (A 0) (A 12)) (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) (C (A 6) (C Pill.nh83189edbb534 (C x992 (C (A 6) x998)))))))))))

@[link_gen] theorem bell441_formula : (bellAt store table 441).fol = formula441 := by kernel_rfl

/-- the formula of row 512: None -/
noncomputable def formula512 : Noun := (C (A 6) (C Pill.nh83189edbb534 (C x992 (C (A 6) x998))))

@[link_gen] theorem bell512_formula : (bellAt store table 512).fol = formula512 := by kernel_rfl

/-- the formula of row 524: s16/gth/$ -/
noncomputable def formula524 : Noun := Pill.gth.battery

@[link_gen] theorem bell524_formula : (bellAt store table 524).fol = formula524 := by kernel_rfl

/-- the formula of row 573: s6/need-ord-regs/$ -/
noncomputable def formula573 : Noun := (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 75) (C (A 0) (A 2097151)))) Pill.nhbb4dccd22cce)) x54))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))

@[link_gen] theorem bell573_formula : (bellAt store table 573).fol = formula573 := by kernel_rfl

/-- The row of `row543/`. -/
noncomputable abbrev «row543/».row : Row := row543

theorem «row543/».row_at : table.get 543 = some «row543/».row := by kernel_rfl

/-- The nomm of `row543/`, as the dump has it. -/
noncomputable def «row543/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (C (A 1) (A 0)) (C (C (A 1) (A 0)) (C (A 2) (C (C (A 0) (A 6)) (C (A 1) (C (A 12) (C (C (A 0) (A 2)) (C (A 0) (A 3))))))))) (C (C (A 0) (A 0)) (A 0)))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 0)) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.monk.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1802399597) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n0 14) (Nomm.n1 (C (A 9) (C (A 2) (C (A 0) (A 1))))))) (Nomm.n1 (C (C (C (A 1) (A 0)) (C (C (A 1) (A 0)) (C (A 2) (C (C (A 0) (A 6)) (C (A 1) (C (A 12) (C (C (A 0) (A 2)) (C (A 0) (A 3))))))))) (C (C (A 0) (A 0)) (A 0))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 595).fol) (some (Prod.mk (bellAt store table 595) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 4)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 5)) (Nomm.n1 (A 0)))))

theorem «row543/».nomm_eq : nommOf store table «row543/».row.c = «row543/».nomm := by kernel_rfl

/-- **The first fact of `row543/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row543/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row543/».row.k x) :
    minkR lib gul t x (store.env «row543/».row.f) = nommG lib gul t x «row543/».nomm :=
  «row543/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row543/».row_at row543_checked gul t hx

/-- the formula of row 543: None -/
noncomputable def formula543 : Noun := (C (A 8) (C Pill.nh03e3f34a6b2e (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 22527) (C (A 0) (A 63)))) Pill.nh0c4d0fb955d9)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 4)))) (C (C (C (A 1) (A 0)) (C (A 0) (A 5))) (C (A 1) (A 0)))))))))

@[link_gen] theorem bell543_formula : (bellAt store table 543).fol = formula543 := by kernel_rfl

/-- the formula of row 595: s13/monk/$ -/
noncomputable def formula595 : Noun := Pill.monk.battery

@[link_gen] theorem bell595_formula : (bellAt store table 595).fol = formula595 := by kernel_rfl

/-- The row of `row544/`. -/
noncomputable abbrev «row544/».row : Row := row544

theorem «row544/».row_at : table.get 544 = some «row544/».row := by kernel_rfl

/-- The nomm of `row544/`, as the dump has it. -/
noncomputable def «row544/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 62) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 30) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 596).fol) (some (Prod.mk (bellAt store table 596) (Prod.mk none Sock.dunno))))))

theorem «row544/».nomm_eq : nommOf store table «row544/».row.c = «row544/».nomm := by kernel_rfl

/-- **The first fact of `row544/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row544/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row544/».row.k x) :
    minkR lib gul t x (store.env «row544/».row.f) = nommG lib gul t x «row544/».nomm :=
  «row544/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row544/».row_at row544_checked gul t hx

/-- the formula of row 544: None -/
noncomputable def formula544 : Noun := (C (A 8) (C (C (A 0) (A 62)) Pill.comp.h8db95583458a))

@[link_gen] theorem bell544_formula : (bellAt store table 544).fol = formula544 := by kernel_rfl

/-- the formula of row 596: s15/path/$ -/
noncomputable def formula596 : Noun := (C (A 8) (C (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 8) (C (C (A 9) (C (A 1407) (C (A 0) (A 3)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 48893) (C (A 0) (A 1))))))) (C (A 0) (A 2)))))))))) Pill.comp.hc5808a113229)) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell596_formula : (bellAt store table 596).fol = formula596 := by kernel_rfl

end Gen.RunTrap
end Link
end Formalization
