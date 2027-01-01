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

/-- The row of `s6/comp/$/copy-tag/$`. -/
noncomputable abbrev «s6/comp/$/copy-tag/$».row : Row := row158

theorem «s6/comp/$/copy-tag/$».row_at : table.get 158 = some «s6/comp/$/copy-tag/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/copy-tag/$`, as the dump has it. -/
noncomputable def «s6/comp/$/copy-tag/$».nomm : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n1 (A 1)))) (Nomm.n0 30) n1669)

theorem «s6/comp/$/copy-tag/$».nomm_eq : nommOf store table «s6/comp/$/copy-tag/$».row.c = «s6/comp/$/copy-tag/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/copy-tag/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/copy-tag/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/copy-tag/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/copy-tag/$».row.f) = nommG lib gul t x «s6/comp/$/copy-tag/$».nomm :=
  «s6/comp/$/copy-tag/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/copy-tag/$».row_at row158_checked gul t hx

/-- the formula of row 158: s6/comp/$/copy-tag/$ -/
noncomputable def formula158 : Noun := Pill.comp.copy_tag.battery

@[link_gen] theorem bell158_formula : (bellAt store table 158).fol = formula158 := by kernel_rfl

/-- the formula of row 270: s15/turn/$ -/
noncomputable def formula270 : Noun := Pill.turn.battery

@[link_gen] theorem bell270_formula : (bellAt store table 270).fol = formula270 := by kernel_rfl

/-- The row of `s6/comp/$/meet-moves/$`. -/
noncomputable abbrev «s6/comp/$/meet-moves/$».row : Row := row159

theorem «s6/comp/$/meet-moves/$».row_at : table.get 159 = some «s6/comp/$/meet-moves/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/meet-moves/$`, as the dump has it. -/
noncomputable def «s6/comp/$/meet-moves/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 54)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 30)) n1697)

theorem «s6/comp/$/meet-moves/$».nomm_eq : nommOf store table «s6/comp/$/meet-moves/$».row.c = «s6/comp/$/meet-moves/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/meet-moves/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/meet-moves/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/meet-moves/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/meet-moves/$».row.f) = nommG lib gul t x «s6/comp/$/meet-moves/$».nomm :=
  «s6/comp/$/meet-moves/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/meet-moves/$».row_at row159_checked gul t hx

/-- the formula of row 159: s6/comp/$/meet-moves/$ -/
noncomputable def formula159 : Noun := (C (A 6) x1052)

@[link_gen] theorem bell159_formula : (bellAt store table 159).fol = formula159 := by kernel_rfl

/-- The row of `s6/comp/$/meet-lax/$`. -/
noncomputable abbrev «s6/comp/$/meet-lax/$».row : Row := row160

theorem «s6/comp/$/meet-lax/$».row_at : table.get 160 = some «s6/comp/$/meet-lax/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/meet-lax/$`, as the dump has it. -/
noncomputable def «s6/comp/$/meet-lax/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 52)) n1736 (Nomm.n0 0))

theorem «s6/comp/$/meet-lax/$».nomm_eq : nommOf store table «s6/comp/$/meet-lax/$».row.c = «s6/comp/$/meet-lax/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/meet-lax/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/meet-lax/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/meet-lax/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/meet-lax/$».row.f) = nommG lib gul t x «s6/comp/$/meet-lax/$».nomm :=
  «s6/comp/$/meet-lax/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/meet-lax/$».row_at row160_checked gul t hx

/-- the formula of row 160: s6/comp/$/meet-lax/$ -/
noncomputable def formula160 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 52)))) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 342) (C (A 0) (A 7)))))) (C (A 7) x1069))))) (C (A 0) (A 0)))))

@[link_gen] theorem bell160_formula : (bellAt store table 160).fol = formula160 := by kernel_rfl

/-- the formula of row 162: s6/comp/$/meet/$ -/
noncomputable def formula162 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 54)))) (C (C (A 0) (A 30)) (C (A 6) (C (C (A 8) x1053) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x1054))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 52)))) x1061))))))))

@[link_gen] theorem bell162_formula : (bellAt store table 162).fol = formula162 := by kernel_rfl

/-- The row of `s6/comp/$/whole-into/$`. -/
noncomputable abbrev «s6/comp/$/whole-into/$».row : Row := row161

theorem «s6/comp/$/whole-into/$».row_at : table.get 161 = some «s6/comp/$/whole-into/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/whole-into/$`, as the dump has it. -/
noncomputable def «s6/comp/$/whole-into/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 52)) (Nomm.n11d 1851876717 (Nomm.n1 (A 478996186023041499621495)) (Nomm.n0 0) (store.env 2)) n1754)

theorem «s6/comp/$/whole-into/$».nomm_eq : nommOf store table «s6/comp/$/whole-into/$».row.c = «s6/comp/$/whole-into/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/whole-into/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/whole-into/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/whole-into/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/whole-into/$».row.f) = nommG lib gul t x «s6/comp/$/whole-into/$».nomm :=
  «s6/comp/$/whole-into/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/whole-into/$».row_at row161_checked gul t hx

/-- the formula of row 161: s6/comp/$/whole-into/$ -/
noncomputable def formula161 : Noun := (C (A 6) x1076)

@[link_gen] theorem bell161_formula : (bellAt store table 161).fol = formula161 := by kernel_rfl

/-- The row of `s6/comp/$/meet/$`. -/
noncomputable abbrev «s6/comp/$/meet/$».row : Row := row162

theorem «s6/comp/$/meet/$».row_at : table.get 162 = some «s6/comp/$/meet/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/meet/$`, as the dump has it. -/
noncomputable def «s6/comp/$/meet/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 54)) (Nomm.n0 30) n1781)

theorem «s6/comp/$/meet/$».nomm_eq : nommOf store table «s6/comp/$/meet/$».row.c = «s6/comp/$/meet/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/meet/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/meet/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/meet/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/meet/$».row.f) = nommG lib gul t x «s6/comp/$/meet/$».nomm :=
  «s6/comp/$/meet/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/meet/$».row_at row162_checked gul t hx

/-- The row of `s6/comp/$/lazy-soft-ok/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/lazy-soft-ok/$/^0/$».row : Row := row163

theorem «s6/comp/$/lazy-soft-ok/$/^0/$».row_at : table.get 163 = some «s6/comp/$/lazy-soft-ok/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/lazy-soft-ok/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/lazy-soft-ok/$/^0/$».nomm : Nomm := (Nomm.n6 n1782 (Nomm.n1 (A 0)) n1785)

theorem «s6/comp/$/lazy-soft-ok/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/lazy-soft-ok/$/^0/$».row.c = «s6/comp/$/lazy-soft-ok/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/lazy-soft-ok/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/lazy-soft-ok/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/lazy-soft-ok/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/lazy-soft-ok/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/lazy-soft-ok/$/^0/$».nomm :=
  «s6/comp/$/lazy-soft-ok/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/lazy-soft-ok/$/^0/$».row_at row163_checked gul t hx

/-- the formula of row 163: s6/comp/$/lazy-soft-ok/$/^0/$ -/
noncomputable def formula163 : Noun := (C (A 6) (C (C (A 6) (C Pill.comp.h339ea2e68ca4 (C (C (A 1) (A 1)) (C (A 1) (A 0))))) x1078))

@[link_gen] theorem bell163_formula : (bellAt store table 163).fol = formula163 := by kernel_rfl

/-- The row of `s6/comp/$/lazy-soft-ok/$`. -/
noncomputable abbrev «s6/comp/$/lazy-soft-ok/$».row : Row := row164

theorem «s6/comp/$/lazy-soft-ok/$».row_at : table.get 164 = some «s6/comp/$/lazy-soft-ok/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/lazy-soft-ok/$`, as the dump has it. -/
noncomputable def «s6/comp/$/lazy-soft-ok/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 15)) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.levy.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2037802348) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 57) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (C (A 1701736302) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 6) (C Pill.comp.h339ea2e68ca4 (C (C (A 1) (A 1)) (C (A 1) (A 0))))) x1078))) (Nomm.n0 1))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 271).fol) (some (Prod.mk (bellAt store table 271) (Prod.mk none Sock.dunno))))))

theorem «s6/comp/$/lazy-soft-ok/$».nomm_eq : nommOf store table «s6/comp/$/lazy-soft-ok/$».row.c = «s6/comp/$/lazy-soft-ok/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/lazy-soft-ok/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/lazy-soft-ok/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/lazy-soft-ok/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/lazy-soft-ok/$».row.f) = nommG lib gul t x «s6/comp/$/lazy-soft-ok/$».nomm :=
  «s6/comp/$/lazy-soft-ok/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/lazy-soft-ok/$».row_at row164_checked gul t hx

/-- the formula of row 164: s6/comp/$/lazy-soft-ok/$ -/
noncomputable def formula164 : Noun := (C (A 8) (C (C (A 9) (C (A 12220) (C (A 0) (A 4194303)))) (C (A 9) x1079)))

@[link_gen] theorem bell164_formula : (bellAt store table 164).fol = formula164 := by kernel_rfl

/-- the formula of row 271: s15/levy/$ -/
noncomputable def formula271 : Noun := Pill.levy.battery

@[link_gen] theorem bell271_formula : (bellAt store table 271).fol = formula271 := by kernel_rfl

/-- The row of `s6/uni-need-ord/$`. -/
noncomputable abbrev «s6/uni-need-ord/$».row : Row := row165

theorem «s6/uni-need-ord/$».row_at : table.get 165 = some «s6/uni-need-ord/$».row := by kernel_rfl

/-- The nomm of `s6/uni-need-ord/$`, as the dump has it. -/
noncomputable def «s6/uni-need-ord/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n0 12) (Nomm.n0 13)) (Nomm.n0 12) n1796)

theorem «s6/uni-need-ord/$».nomm_eq : nommOf store table «s6/uni-need-ord/$».row.c = «s6/uni-need-ord/$».nomm := by kernel_rfl

/-- **The first fact of `s6/uni-need-ord/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/uni-need-ord/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/uni-need-ord/$».row.k x) :
    minkR lib gul t x (store.env «s6/uni-need-ord/$».row.f) = nommG lib gul t x «s6/uni-need-ord/$».nomm :=
  «s6/uni-need-ord/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/uni-need-ord/$».row_at row165_checked gul t hx

/-- the formula of row 165: s6/uni-need-ord/$ -/
noncomputable def formula165 : Noun := (C (A 6) x1088)

@[link_gen] theorem bell165_formula : (bellAt store table 165).fol = formula165 := by kernel_rfl

/-- the formula of row 272: None -/
noncomputable def formula272 : Noun := (C (A 8) (C (C (A 9) (C (A 1406) (C (A 0) (A 7)))) Pill.nh2bc75d7e5a60))

@[link_gen] theorem bell272_formula : (bellAt store table 272).fol = formula272 := by kernel_rfl

/-- the formula of row 273: None -/
noncomputable def formula273 : Noun := (C (C (A 1) (A 7889260)) (C Pill.nheacabe13a494 Pill.nha0ed403a9f57))

@[link_gen] theorem bell273_formula : (bellAt store table 273).fol = formula273 := by kernel_rfl

/-- the formula of row 274: None -/
noncomputable def formula274 : Noun := (C (A 8) (C (C (A 9) (C (A 1406) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) Pill.nh1039f6d1c8a4)) (C (A 7) (C (C (A 0) (A 3)) Pill.comp.hb7de75ab941a)))) (C (A 0) (A 2))))))))

@[link_gen] theorem bell274_formula : (bellAt store table 274).fol = formula274 := by kernel_rfl

/-- the formula of row 275: None -/
noncomputable def formula275 : Noun := (C (A 8) (C (C (A 9) (C (A 1406) (C (A 0) (A 31)))) (C (A 9) x1080)))

@[link_gen] theorem bell275_formula : (bellAt store table 275).fol = formula275 := by kernel_rfl

end Gen.RunTrap
end Link
end Formalization
