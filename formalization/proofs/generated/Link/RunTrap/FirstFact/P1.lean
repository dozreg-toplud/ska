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

/-- The row of `s6/compile-scc-in/$/^0/$`. -/
noncomputable abbrev «s6/compile-scc-in/$/^0/$».row : Row := row8

theorem «s6/compile-scc-in/$/^0/$».row_at : table.get 8 = some «s6/compile-scc-in/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/compile-scc-in/$/^0/$`, as the dump has it. -/
noncomputable def «s6/compile-scc-in/$/^0/$».nomm : Nomm := (Nomm.cons (Nomm.n0 6) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1048575) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 1006) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.got.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 91).fol) (some (Prod.mk (bellAt store table 91) (Prod.mk none Sock.dunno)))))))

theorem «s6/compile-scc-in/$/^0/$».nomm_eq : nommOf store table «s6/compile-scc-in/$/^0/$».row.c = «s6/compile-scc-in/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/compile-scc-in/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/compile-scc-in/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/compile-scc-in/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/compile-scc-in/$/^0/$».row.f) = nommG lib gul t x «s6/compile-scc-in/$/^0/$».nomm :=
  «s6/compile-scc-in/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/compile-scc-in/$/^0/$».row_at row8_checked gul t hx

/-- the formula of row 8: s6/compile-scc-in/$/^0/$ -/
noncomputable def formula8 : Noun := (C (C (A 0) (A 6)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 1048575)))) Pill.nh8ab6a7fef1cc)) Pill.comp.hc5808a113229)))

@[link_gen] theorem bell8_formula : (bellAt store table 8).fol = formula8 := by kernel_rfl

/-- The row of `s6/compile-scc-in/$`. -/
noncomputable abbrev «s6/compile-scc-in/$».row : Row := row9

theorem «s6/compile-scc-in/$».row_at : table.get 9 = some «s6/compile-scc-in/$».row := by kernel_rfl

/-- The nomm of `s6/compile-scc-in/$`, as the dump has it. -/
noncomputable def «s6/compile-scc-in/$».nomm : Nomm := (Nomm.n6 n68 n72 n90)

theorem «s6/compile-scc-in/$».nomm_eq : nommOf store table «s6/compile-scc-in/$».row.c = «s6/compile-scc-in/$».nomm := by kernel_rfl

/-- **The first fact of `s6/compile-scc-in/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/compile-scc-in/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/compile-scc-in/$».row.k x) :
    minkR lib gul t x (store.env «s6/compile-scc-in/$».row.f) = nommG lib gul t x «s6/compile-scc-in/$».nomm :=
  «s6/compile-scc-in/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/compile-scc-in/$».row_at row9_checked gul t hx

/-- the formula of row 103: s9/bell/$ -/
noncomputable def formula103 : Noun := Pill.ident_mold.battery

@[link_gen] theorem bell103_formula : (bellAt store table 103).fol = formula103 := by kernel_rfl

/-- the formula of row 104: None -/
noncomputable def formula104 : Noun := Pill.ju.has.battery

@[link_gen] theorem bell104_formula : (bellAt store table 104).fol = formula104 := by kernel_rfl

/-- the formula of row 105: s15/turn/$ -/
noncomputable def formula105 : Noun := Pill.turn.battery

@[link_gen] theorem bell105_formula : (bellAt store table 105).fol = formula105 := by kernel_rfl

/-- the formula of row 106: s6/compile-scc-in/$/^3/$ -/
noncomputable def formula106 : Noun := (C (A 8) (C (C (A 8) x554) (C (C (A 0) (A 4)) (C (A 10) (C (C (A 2) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 33554431)))) (C (A 9) (C (A 686) (C (A 10) (C (C (A 6) (C (A 0) (A 26))) (C (A 0) (A 2)))))))) Pill.comp.h864c8ffaa2dc))) (C (A 0) (A 5)))))))

@[link_gen] theorem bell106_formula : (bellAt store table 106).fol = formula106 := by kernel_rfl

/-- the formula of row 107: s15/by/tap -/
noncomputable def formula107 : Noun := Pill.by.tap.arm

@[link_gen] theorem bell107_formula : (bellAt store table 107).fol = formula107 := by kernel_rfl

/-- the formula of row 108: s15/map/$/^0/$ -/
noncomputable def formula108 : Noun := (C (A 8) (C (C (A 8) x563) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell108_formula : (bellAt store table 108).fol = formula108 := by kernel_rfl

/-- the formula of row 109: None -/
noncomputable def formula109 : Noun := Pill.by.run.battery

@[link_gen] theorem bell109_formula : (bellAt store table 109).fol = formula109 := by kernel_rfl

/-- the formula of row 110: s6/compile-scc-in/$/^4/$ -/
noncomputable def formula110 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 14)))) x561))

@[link_gen] theorem bell110_formula : (bellAt store table 110).fol = formula110 := by kernel_rfl

/-- the formula of row 111: s15/levy/$ -/
noncomputable def formula111 : Noun := Pill.levy.battery

@[link_gen] theorem bell111_formula : (bellAt store table 111).fol = formula111 := by kernel_rfl

/-- the formula of row 112: s15/roll/$ -/
noncomputable def formula112 : Noun := Pill.roll.battery

@[link_gen] theorem bell112_formula : (bellAt store table 112).fol = formula112 := by kernel_rfl

/-- the formula of row 113: None -/
noncomputable def formula113 : Noun := Pill.by.gas.battery

@[link_gen] theorem bell113_formula : (bellAt store table 113).fol = formula113 := by kernel_rfl

/-- the formula of row 114: s6/compile-scc-in/$/^7/$ -/
noncomputable def formula114 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 3128828) (C (A 0) (A 536870911)))) Pill.nh34a9b962c44f)) (C (A 6) (C (C (A 0) (A 8)) x566))))))

@[link_gen] theorem bell114_formula : (bellAt store table 114).fol = formula114 := by kernel_rfl

/-- the formula of row 115: None -/
noncomputable def formula115 : Noun := Pill.by.rep.battery

@[link_gen] theorem bell115_formula : (bellAt store table 115).fol = formula115 := by kernel_rfl

/-- The row of `s6/compile-scc/$`. -/
noncomputable abbrev «s6/compile-scc/$».row : Row := row10

theorem «s6/compile-scc/$».row_at : table.get 10 = some «s6/compile-scc/$».row := by kernel_rfl

/-- The nomm of `s6/compile-scc/$`, as the dump has it. -/
noncomputable def «s6/compile-scc/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n0 2046) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 1364) (C (A 0) (A 15)))) Pill.comp.h8db95583458a))) (Nomm.n0 1))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 184).fol) (some (Prod.mk (bellAt store table 184) (Prod.mk none Sock.dunno)))))))

theorem «s6/compile-scc/$».nomm_eq : nommOf store table «s6/compile-scc/$».row.c = «s6/compile-scc/$».nomm := by kernel_rfl

/-- **The first fact of `s6/compile-scc/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/compile-scc/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/compile-scc/$».row.k x) :
    minkR lib gul t x (store.env «s6/compile-scc/$».row.f) = nommG lib gul t x «s6/compile-scc/$».nomm :=
  «s6/compile-scc/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/compile-scc/$».row_at row10_checked gul t hx

/-- the formula of row 10: s6/compile-scc/$ -/
noncomputable def formula10 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 0) (A 2046)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (C (A 1) (C (A 8) (C (C (A 9) (C (A 1364) (C (A 0) (A 15)))) Pill.comp.h8db95583458a))) (C (A 0) (A 1)))))) (C (A 0) (A 2))))))))))

@[link_gen] theorem bell10_formula : (bellAt store table 10).fol = formula10 := by kernel_rfl

/-- the formula of row 184: None -/
noncomputable def formula184 : Noun := Pill.nh8ecbd769555d

@[link_gen] theorem bell184_formula : (bellAt store table 184).fol = formula184 := by kernel_rfl

/-- The row of `s3/compiled-nary/$`. -/
noncomputable abbrev «s3/compiled-nary/$».row : Row := row11

theorem «s3/compiled-nary/$».row_at : table.get 11 = some «s3/compiled-nary/$».row := by kernel_rfl

/-- The nomm of `s3/compiled-nary/$`, as the dump has it. -/
noncomputable def «s3/compiled-nary/$».nomm : Nomm := (Nomm.n7 n91 n93)

theorem «s3/compiled-nary/$».nomm_eq : nommOf store table «s3/compiled-nary/$».row.c = «s3/compiled-nary/$».nomm := by kernel_rfl

/-- **The first fact of `s3/compiled-nary/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s3/compiled-nary/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s3/compiled-nary/$».row.k x) :
    minkR lib gul t x (store.env «s3/compiled-nary/$».row.f) = nommG lib gul t x «s3/compiled-nary/$».nomm :=
  «s3/compiled-nary/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s3/compiled-nary/$».row_at row11_checked gul t hx

/-- the formula of row 11: s3/compiled-nary/$ -/
noncomputable def formula11 : Noun := (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 4194303)))) (C (A 9) (C (A 764) (C (A 10) (C (C (A 6) (C (A 0) (A 1006))) (C (A 0) (A 2)))))))) Pill.comp.h9ec1dc9ce37c)) (C (A 6) x4)))

@[link_gen] theorem bell11_formula : (bellAt store table 11).fol = formula11 := by kernel_rfl

/-- The row of `s6/compile-unary/$`. -/
noncomputable abbrev «s6/compile-unary/$».row : Row := row12

theorem «s6/compile-unary/$».row_at : table.get 12 = some «s6/compile-unary/$».row := by kernel_rfl

/-- The nomm of `s6/compile-unary/$`, as the dump has it. -/
noncomputable def «s6/compile-unary/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 6) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4094) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n1 (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 1364) (C (A 0) (A 31)))) Pill.comp.h71fd9e0501bb)))) (C (A 7) (C (C (A 10) (C (C (A 1007) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 8) x571)))))))))) (Nomm.n0 1))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 185).fol) (some (Prod.mk (bellAt store table 185) (Prod.mk none Sock.dunno)))))))

theorem «s6/compile-unary/$».nomm_eq : nommOf store table «s6/compile-unary/$».row.c = «s6/compile-unary/$».nomm := by kernel_rfl

/-- **The first fact of `s6/compile-unary/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/compile-unary/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/compile-unary/$».row.k x) :
    minkR lib gul t x (store.env «s6/compile-unary/$».row.f) = nommG lib gul t x «s6/compile-unary/$».nomm :=
  «s6/compile-unary/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/compile-unary/$».row_at row12_checked gul t hx

/-- the formula of row 12: s6/compile-unary/$ -/
noncomputable def formula12 : Noun := (C (A 8) (C (C (A 0) (A 6)) (C (A 8) (C (C (A 0) (A 4094)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) x572))) (C (A 0) (A 2))))))))))

@[link_gen] theorem bell12_formula : (bellAt store table 12).fol = formula12 := by kernel_rfl

/-- the formula of row 185: None -/
noncomputable def formula185 : Noun := Pill.nh8ecbd769555d

@[link_gen] theorem bell185_formula : (bellAt store table 185).fol = formula185 := by kernel_rfl

/-- The row of `s3/compiled-mono/$`. -/
noncomputable abbrev «s3/compiled-mono/$».row : Row := row13

theorem «s3/compiled-mono/$».row_at : table.get 13 = some «s3/compiled-mono/$».row := by kernel_rfl

/-- The nomm of `s3/compiled-mono/$`, as the dump has it. -/
noncomputable def «s3/compiled-mono/$».nomm : Nomm := (Nomm.n7 n100 n105)

theorem «s3/compiled-mono/$».nomm_eq : nommOf store table «s3/compiled-mono/$».row.c = «s3/compiled-mono/$».nomm := by kernel_rfl

/-- **The first fact of `s3/compiled-mono/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s3/compiled-mono/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s3/compiled-mono/$».row.k x) :
    minkR lib gul t x (store.env «s3/compiled-mono/$».row.f) = nommG lib gul t x «s3/compiled-mono/$».nomm :=
  «s3/compiled-mono/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s3/compiled-mono/$».row_at row13_checked gul t hx

/-- the formula of row 13: s3/compiled-mono/$ -/
noncomputable def formula13 : Noun := (C (A 8) x2)

@[link_gen] theorem bell13_formula : (bellAt store table 13).fol = formula13 := by kernel_rfl

/-- The row of `s7/need/$`. -/
noncomputable abbrev «s7/need/$».row : Row := row14

theorem «s7/need/$».row_at : table.get 14 = some «s7/need/$».row := by kernel_rfl

/-- The nomm of `s7/need/$`, as the dump has it. -/
noncomputable def «s7/need/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (C (A 1701736302) (A 0)))))

theorem «s7/need/$».nomm_eq : nommOf store table «s7/need/$».row.c = «s7/need/$».nomm := by kernel_rfl

/-- **The first fact of `s7/need/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s7/need/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s7/need/$».row.k x) :
    minkR lib gul t x (store.env «s7/need/$».row.f) = nommG lib gul t x «s7/need/$».nomm :=
  «s7/need/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s7/need/$».row_at row14_checked gul t hx

/-- the formula of row 14: s7/need/$ -/
noncomputable def formula14 : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 12))) (C (C Pill.nh6820e7c569be (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 380) (C (A 0) (A 1)))))) Pill.comp.h71fd9e0501bb))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 12)))) x574))))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell14_formula : (bellAt store table 14).fol = formula14 := by kernel_rfl

/-- The row of `s7/lazy-way/$`. -/
noncomputable abbrev «s7/lazy-way/$».row : Row := row15

theorem «s7/lazy-way/$».row_at : table.get 15 = some «s7/lazy-way/$».row := by kernel_rfl

/-- The nomm of `s7/lazy-way/$`, as the dump has it. -/
noncomputable def «s7/lazy-way/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 65535) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.nh0475cec5e96d) (Nomm.n0 1))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))) (C (A 0) (A 1)))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C Pill.nhb92b2d961ad2 Pill.nhfd6996aab79b) Pill.comp.hbc3df32630ef))) (Nomm.n0 1)))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))) (Nomm.n0 1))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n1 (A 0)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 102).fol) (some (Prod.mk (bellAt store table 102) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 2)) (Nomm.n0 1)) (Nomm.n0 6)))

theorem «s7/lazy-way/$».nomm_eq : nommOf store table «s7/lazy-way/$».row.c = «s7/lazy-way/$».nomm := by kernel_rfl

/-- **The first fact of `s7/lazy-way/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s7/lazy-way/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s7/lazy-way/$».row.k x) :
    minkR lib gul t x (store.env «s7/lazy-way/$».row.f) = nommG lib gul t x «s7/lazy-way/$».nomm :=
  «s7/lazy-way/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s7/lazy-way/$».row_at row15_checked gul t hx

/-- the formula of row 15: s7/lazy-way/$ -/
noncomputable def formula15 : Noun := (C (A 8) (C (C (A 8) (C (C (A 7) x575) Pill.comp.hc5808a113229)) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell15_formula : (bellAt store table 15).fol = formula15 := by kernel_rfl

/-- the formula of row 102: None -/
noncomputable def formula102 : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell102_formula : (bellAt store table 102).fol = formula102 := by kernel_rfl

end Gen.RunTrap
end Link
end Formalization
