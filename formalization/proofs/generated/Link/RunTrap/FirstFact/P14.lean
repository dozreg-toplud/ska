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

/-- The row of `s6/comp/$/into-sure/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/into-sure/$/^0/$».row : Row := row126

theorem «s6/comp/$/into-sure/$/^0/$».row_at : table.get 126 = some «s6/comp/$/into-sure/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/into-sure/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/into-sure/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 60)) (Nomm.n0 0) n1382)

theorem «s6/comp/$/into-sure/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/into-sure/$/^0/$».row.c = «s6/comp/$/into-sure/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/into-sure/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/into-sure/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/into-sure/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/into-sure/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/into-sure/$/^0/$».nomm :=
  «s6/comp/$/into-sure/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/into-sure/$/^0/$».row_at row126_checked gul t hx

/-- the formula of row 126: s6/comp/$/into-sure/$/^0/$ -/
noncomputable def formula126 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 60)))) (C (C (A 0) (A 0)) Pill.comp.hcc611df5b68e)))

@[link_gen] theorem bell126_formula : (bellAt store table 126).fol = formula126 := by kernel_rfl

/-- The row of `s6/comp/$/into-sure/$`. -/
noncomputable abbrev «s6/comp/$/into-sure/$».row : Row := row127

theorem «s6/comp/$/into-sure/$».row_at : table.get 127 = some «s6/comp/$/into-sure/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/into-sure/$`, as the dump has it. -/
noncomputable def «s6/comp/$/into-sure/$».nomm : Nomm := (Nomm.n7 n1386 n1387)

theorem «s6/comp/$/into-sure/$».nomm_eq : nommOf store table «s6/comp/$/into-sure/$».row.c = «s6/comp/$/into-sure/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/into-sure/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/into-sure/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/into-sure/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/into-sure/$».row.f) = nommG lib gul t x «s6/comp/$/into-sure/$».nomm :=
  «s6/comp/$/into-sure/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/into-sure/$».row_at row127_checked gul t hx

/-- the formula of row 127: s6/comp/$/into-sure/$ -/
noncomputable def formula127 : Noun := (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 3128828) (C (A 0) (A 4194303)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) x1033) (C (A 0) (A 2)))))))) Pill.comp.h07c05d379bd2)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x1034)))))

@[link_gen] theorem bell127_formula : (bellAt store table 127).fol = formula127 := by kernel_rfl

/-- the formula of row 265: s15/roll/$ -/
noncomputable def formula265 : Noun := Pill.roll.battery

@[link_gen] theorem bell265_formula : (bellAt store table 265).fol = formula265 := by kernel_rfl

/-- The row of `s6/comp/$/need-from/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/need-from/$/^0/$».row : Row := row128

theorem «s6/comp/$/need-from/$/^0/$».row_at : table.get 128 = some «s6/comp/$/need-from/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/need-from/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/need-from/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 28)) (Nomm.n0 29) n1392)

theorem «s6/comp/$/need-from/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/need-from/$/^0/$».row.c = «s6/comp/$/need-from/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/need-from/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/need-from/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/need-from/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/need-from/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/need-from/$/^0/$».nomm :=
  «s6/comp/$/need-from/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/need-from/$/^0/$».row_at row128_checked gul t hx

/-- the formula of row 128: s6/comp/$/need-from/$/^0/$ -/
noncomputable def formula128 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 28)))) (C (C (A 0) (A 29)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 22) (C (A 0) (A 16777215)))) Pill.comp.hfbe169f1d98a)) (C (A 6) x1035))))))

@[link_gen] theorem bell128_formula : (bellAt store table 128).fol = formula128 := by kernel_rfl

/-- The row of `s6/comp/$/need-from/$`. -/
noncomputable abbrev «s6/comp/$/need-from/$».row : Row := row129

theorem «s6/comp/$/need-from/$».row_at : table.get 129 = some «s6/comp/$/need-from/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/need-from/$`, as the dump has it. -/
noncomputable def «s6/comp/$/need-from/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 26)) (Nomm.n0 13) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 28)))) (C (C (A 0) (A 29)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 22) (C (A 0) (A 16777215)))) Pill.comp.hfbe169f1d98a)) (C (A 6) x1035))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 128).fol) (some (Prod.mk (bellAt store table 128) (Prod.mk none Sock.dunno)))))))

theorem «s6/comp/$/need-from/$».nomm_eq : nommOf store table «s6/comp/$/need-from/$».row.c = «s6/comp/$/need-from/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/need-from/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/need-from/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/need-from/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/need-from/$».row.f) = nommG lib gul t x «s6/comp/$/need-from/$».nomm :=
  «s6/comp/$/need-from/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/need-from/$».row_at row129_checked gul t hx

/-- the formula of row 129: s6/comp/$/need-from/$ -/
noncomputable def formula129 : Noun := (C (A 6) x1036)

@[link_gen] theorem bell129_formula : (bellAt store table 129).fol = formula129 := by kernel_rfl

/-- The row of `s6/comp/$/soft-into/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/soft-into/$/^0/$».row : Row := row130

theorem «s6/comp/$/soft-into/$/^0/$».row_at : table.get 130 = some «s6/comp/$/soft-into/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-into/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-into/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 14)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 124)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1)))) (Nomm.cons (Nomm.cons (Nomm.n0 254) (Nomm.n0 6)) (Nomm.n0 16382)) n1406)

theorem «s6/comp/$/soft-into/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/soft-into/$/^0/$».row.c = «s6/comp/$/soft-into/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-into/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-into/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-into/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-into/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/soft-into/$/^0/$».nomm :=
  «s6/comp/$/soft-into/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-into/$/^0/$».row_at row130_checked gul t hx

/-- the formula of row 130: s6/comp/$/soft-into/$/^0/$ -/
noncomputable def formula130 : Noun := (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 14)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 124)))) (C (C (A 1) (A 0)) (C (A 1) (A 1)))))))) (C (C (C (C (A 0) (A 254)) (C (A 0) (A 6))) (C (A 0) (A 16382))) (C (A 6) x1041))))

@[link_gen] theorem bell130_formula : (bellAt store table 130).fol = formula130 := by kernel_rfl

/-- The row of `s6/comp/$/soft-into/$`. -/
noncomputable abbrev «s6/comp/$/soft-into/$».row : Row := row131

theorem «s6/comp/$/soft-into/$».row_at : table.get 131 = some «s6/comp/$/soft-into/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-into/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-into/$».nomm : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 1701736302) (A 0)) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 1492) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) Pill.comp.hf19972a198b6)) (C (A 0) (A 59)))) (C (A 0) (A 2))))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 56) (Nomm.n0 115)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 79).fol) (some (Prod.mk (bellAt store table 79) (Prod.mk none Sock.dunno)))))) n1423 (Nomm.n0 0))

theorem «s6/comp/$/soft-into/$».nomm_eq : nommOf store table «s6/comp/$/soft-into/$».row.c = «s6/comp/$/soft-into/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-into/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-into/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-into/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-into/$».row.f) = nommG lib gul t x «s6/comp/$/soft-into/$».nomm :=
  «s6/comp/$/soft-into/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-into/$».row_at row131_checked gul t hx

/-- the formula of row 131: s6/comp/$/soft-into/$ -/
noncomputable def formula131 : Noun := (C (A 6) x1042)

@[link_gen] theorem bell131_formula : (bellAt store table 131).fol = formula131 := by kernel_rfl

/-- The row of `s6/comp/$/into/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/into/$/^0/$».row : Row := row132

theorem «s6/comp/$/into/$/^0/$».row_at : table.get 132 = some «s6/comp/$/into/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/into/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/into/$/^0/$».nomm : Nomm := (Nomm.n7 (Nomm.n10 1022 (Nomm.n0 13) (Nomm.n0 1)) n1427)

theorem «s6/comp/$/into/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/into/$/^0/$».row.c = «s6/comp/$/into/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/into/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/into/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/into/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/into/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/into/$/^0/$».nomm :=
  «s6/comp/$/into/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/into/$/^0/$».row_at row132_checked gul t hx

/-- the formula of row 132: s6/comp/$/into/$/^0/$ -/
noncomputable def formula132 : Noun := (C (A 7) (C (C (A 10) (C (C (A 1022) (C (A 0) (A 13))) (C (A 0) (A 1)))) (C (A 6) x1002)))

@[link_gen] theorem bell132_formula : (bellAt store table 132).fol = formula132 := by kernel_rfl

/-- The row of `s6/comp/$/into/$`. -/
noncomputable abbrev «s6/comp/$/into/$».row : Row := row133

theorem «s6/comp/$/into/$».row_at : table.get 133 = some «s6/comp/$/into/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/into/$`, as the dump has it. -/
noncomputable def «s6/comp/$/into/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) n1445)

theorem «s6/comp/$/into/$».nomm_eq : nommOf store table «s6/comp/$/into/$».row.c = «s6/comp/$/into/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/into/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/into/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/into/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/into/$».row.f) = nommG lib gul t x «s6/comp/$/into/$».nomm :=
  «s6/comp/$/into/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/into/$».row_at row133_checked gul t hx

/-- the formula of row 200: s6/spin-split/$ -/
noncomputable def formula200 : Noun := (C (A 7) (C (C (A 10) (C (C (A 27) (C (A 0) (A 27))) (C (A 0) (A 1)))) (C (A 8) (C (C (A 1) (C (A 0) (A 0))) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 60)))) x1028))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))))

@[link_gen] theorem bell200_formula : (bellAt store table 200).fol = formula200 := by kernel_rfl

end Gen.RunTrap
end Link
end Formalization
