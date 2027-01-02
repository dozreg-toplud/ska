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

/-- The row of `s6/comp/$/mean-konst/$`. -/
noncomputable abbrev «s6/comp/$/mean-konst/$».row : Row := row118

theorem «s6/comp/$/mean-konst/$».row_at : table.get 118 = some «s6/comp/$/mean-konst/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/mean-konst/$`, as the dump has it. -/
noncomputable def «s6/comp/$/mean-konst/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1023) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (C (A 1) (A 0)) (C (A 0) (A 0))) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) x1016)) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2036280889399329874453754349188709) (C (C (A 0) (A 4095)) (A 0)))) (Nomm.n0 1) (store.env 5)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 14) (Nomm.n0 2036)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 117).fol) (some (Prod.mk (bellAt store table 117) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n6 (Nomm.n0 10) (Nomm.n6 (Nomm.n3 (Nomm.n0 4)) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 8191) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.ca.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 24931) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 1)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ca.all.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7105633) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 24) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 263).fol) (some (Prod.mk (bellAt store table 263) (Prod.mk none Sock.dunno)))))) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 9)) (Nomm.n1 (A 0))) (Nomm.n1 (A 0))) (Nomm.n1 (A 0))))

theorem «s6/comp/$/mean-konst/$».nomm_eq : nommOf store table «s6/comp/$/mean-konst/$».row.c = «s6/comp/$/mean-konst/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/mean-konst/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/mean-konst/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/mean-konst/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/mean-konst/$».row.f) = nommG lib gul t x «s6/comp/$/mean-konst/$».nomm :=
  «s6/comp/$/mean-konst/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/mean-konst/$».row_at row118_checked gul t hx

/-- the formula of row 263: s10/ca/all/$ -/
noncomputable def formula263 : Noun := Pill.ca.all.battery

@[link_gen] theorem bell263_formula : (bellAt store table 263).fol = formula263 := by kernel_rfl

/-- The row of `s6/comp/$/soft-make/$`. -/
noncomputable abbrev «s6/comp/$/soft-make/$».row : Row := row119

theorem «s6/comp/$/soft-make/$».row_at : table.get 119 = some «s6/comp/$/soft-make/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-make/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-make/$».nomm : Nomm := (Nomm.n6 n1315 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 30)) n1318)

theorem «s6/comp/$/soft-make/$».nomm_eq : nommOf store table «s6/comp/$/soft-make/$».row.c = «s6/comp/$/soft-make/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-make/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-make/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-make/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-make/$».row.f) = nommG lib gul t x «s6/comp/$/soft-make/$».nomm :=
  «s6/comp/$/soft-make/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-make/$».row_at row119_checked gul t hx

/-- the formula of row 119: s6/comp/$/soft-make/$ -/
noncomputable def formula119 : Noun := (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 24404) (C (A 0) (A 127)))) Pill.comp.hee3f3036228f)) x1019))

@[link_gen] theorem bell119_formula : (bellAt store table 119).fol = formula119 := by kernel_rfl

/-- The row of `s6/comp/$/soft-split/$`. -/
noncomputable abbrev «s6/comp/$/soft-split/$».row : Row := row120

theorem «s6/comp/$/soft-split/$».row_at : table.get 120 = some «s6/comp/$/soft-split/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-split/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-split/$».nomm : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 1701736302) (A 0)) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 1492) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) Pill.comp.hf19972a198b6)) (C (A 0) (A 59)))) (C (A 0) (A 2))))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 28) (Nomm.n0 59)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 79).fol) (some (Prod.mk (bellAt store table 79) (Prod.mk none Sock.dunno)))))) n1330 (Nomm.n0 0))

theorem «s6/comp/$/soft-split/$».nomm_eq : nommOf store table «s6/comp/$/soft-split/$».row.c = «s6/comp/$/soft-split/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-split/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-split/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-split/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-split/$».row.f) = nommG lib gul t x «s6/comp/$/soft-split/$».nomm :=
  «s6/comp/$/soft-split/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-split/$».row_at row120_checked gul t hx

/-- the formula of row 120: s6/comp/$/soft-split/$ -/
noncomputable def formula120 : Noun := (C (A 6) x1024)

@[link_gen] theorem bell120_formula : (bellAt store table 120).fol = formula120 := by kernel_rfl

/-- The row of `s6/comp/$/split/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/split/$/^0/$».row : Row := row121

theorem «s6/comp/$/split/$/^0/$».row_at : table.get 121 = some «s6/comp/$/split/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/split/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/split/$/^0/$».nomm : Nomm := (Nomm.n7 (Nomm.n10 1022 (Nomm.n0 13) (Nomm.n0 1)) n1338)

theorem «s6/comp/$/split/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/split/$/^0/$».row.c = «s6/comp/$/split/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/split/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/split/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/split/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/split/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/split/$/^0/$».nomm :=
  «s6/comp/$/split/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/split/$/^0/$».row_at row121_checked gul t hx

/-- the formula of row 121: s6/comp/$/split/$/^0/$ -/
noncomputable def formula121 : Noun := (C (A 7) (C (C (A 10) (C (C (A 1022) (C (A 0) (A 13))) (C (A 0) (A 1)))) (C (A 6) x1026)))

@[link_gen] theorem bell121_formula : (bellAt store table 121).fol = formula121 := by kernel_rfl

/-- The row of `s6/comp/$/split/$`. -/
noncomputable abbrev «s6/comp/$/split/$».row : Row := row122

theorem «s6/comp/$/split/$».row_at : table.get 122 = some «s6/comp/$/split/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/split/$`, as the dump has it. -/
noncomputable def «s6/comp/$/split/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) n1358)

theorem «s6/comp/$/split/$».nomm_eq : nommOf store table «s6/comp/$/split/$».row.c = «s6/comp/$/split/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/split/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/split/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/split/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/split/$».row.f) = nommG lib gul t x «s6/comp/$/split/$».nomm :=
  «s6/comp/$/split/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/split/$».row_at row122_checked gul t hx

/-- the formula of row 197: s6/spin-split -/
noncomputable def formula197 : Noun := (C (A 8) x1029)

@[link_gen] theorem bell197_formula : (bellAt store table 197).fol = formula197 := by kernel_rfl

/-- the formula of row 198: s6/spin-split/$ -/
noncomputable def formula198 : Noun := (C (A 7) (C (C (A 10) (C (C (A 27) (C (A 0) (A 27))) (C (A 0) (A 1)))) (C (A 8) (C (C (A 1) (C (A 0) (A 0))) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 60)))) x1028))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))))

@[link_gen] theorem bell198_formula : (bellAt store table 198).fol = formula198 := by kernel_rfl

/-- the formula of row 199: s15/zing/$ -/
noncomputable def formula199 : Noun := Pill.zing.battery

@[link_gen] theorem bell199_formula : (bellAt store table 199).fol = formula199 := by kernel_rfl

/-- The row of `s6/comp/$/into-need/$/^0/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/into-need/$/^0/$/^0/$».row : Row := row123

theorem «s6/comp/$/into-need/$/^0/$/^0/$».row_at : table.get 123 = some «s6/comp/$/into-need/$/^0/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/into-need/$/^0/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/into-need/$/^0/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n0 24) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4095) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 0)) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 24)))) (C Pill.nhc0c1273e0a1d (C (A 1) (A 1))))) (C (C (A 1) (C (A 1701736302) (A 0))) (C (C (A 0) (A 12)) (C (A 0) (A 13))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 29) (Nomm.n0 57)) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.cons (Nomm.n0 12) (Nomm.n0 13)))))) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4095) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 0)) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 24)))) (C Pill.nhc0c1273e0a1d (C (A 1) (A 1))))) (C (C (A 1) (C (A 1701736302) (A 0))) (C (C (A 0) (A 12)) (C (A 0) (A 13))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 57) (Nomm.n0 29)) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.cons (Nomm.n0 12) (Nomm.n0 13)))))))

theorem «s6/comp/$/into-need/$/^0/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/into-need/$/^0/$/^0/$».row.c = «s6/comp/$/into-need/$/^0/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/into-need/$/^0/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/into-need/$/^0/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/into-need/$/^0/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/into-need/$/^0/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/into-need/$/^0/$/^0/$».nomm :=
  «s6/comp/$/into-need/$/^0/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/into-need/$/^0/$/^0/$».row_at row123_checked gul t hx

/-- the formula of row 123: s6/comp/$/into-need/$/^0/$/^0/$ -/
noncomputable def formula123 : Noun := (C (A 6) (C (C (A 0) (A 24)) (C (C (A 8) (C (C (A 9) (C (A 1406) (C (A 0) (A 4095)))) Pill.comp.h9e698cb7a10b)) (C (A 8) (C (C (A 9) (C (A 1406) (C (A 0) (A 4095)))) Pill.comp.ha96cc1666cc0)))))

@[link_gen] theorem bell123_formula : (bellAt store table 123).fol = formula123 := by kernel_rfl

/-- The row of `s6/comp/$/into-need/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/into-need/$/^0/$».row : Row := row124

theorem «s6/comp/$/into-need/$/^0/$».row_at : table.get 124 = some «s6/comp/$/into-need/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/into-need/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/into-need/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 124)) n1362 n1375)

theorem «s6/comp/$/into-need/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/into-need/$/^0/$».row.c = «s6/comp/$/into-need/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/into-need/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/into-need/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/into-need/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/into-need/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/into-need/$/^0/$».nomm :=
  «s6/comp/$/into-need/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/into-need/$/^0/$».row_at row124_checked gul t hx

/-- the formula of row 124: s6/comp/$/into-need/$/^0/$ -/
noncomputable def formula124 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 124)))) (C (C (A 7) x1031) (C (A 8) Pill.comp.he7b8a6bab21b))))

@[link_gen] theorem bell124_formula : (bellAt store table 124).fol = formula124 := by kernel_rfl

/-- the formula of row 264: s15/roll/$ -/
noncomputable def formula264 : Noun := Pill.roll.battery

@[link_gen] theorem bell264_formula : (bellAt store table 264).fol = formula264 := by kernel_rfl

/-- The row of `s6/comp/$/into-need/$`. -/
noncomputable abbrev «s6/comp/$/into-need/$».row : Row := row125

theorem «s6/comp/$/into-need/$».row_at : table.get 125 = some «s6/comp/$/into-need/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/into-need/$`, as the dump has it. -/
noncomputable def «s6/comp/$/into-need/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 12)) (Nomm.n0 0) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 12)) (Nomm.cons (Nomm.cons (Nomm.n0 26) (Nomm.n1 (C (A 1701736302) (A 0)))) (Nomm.n0 30)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 124)))) (C (C (A 7) x1031) (C (A 8) Pill.comp.he7b8a6bab21b))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 124).fol) (some (Prod.mk (bellAt store table 124) (Prod.mk none Sock.dunno))))))))))

theorem «s6/comp/$/into-need/$».nomm_eq : nommOf store table «s6/comp/$/into-need/$».row.c = «s6/comp/$/into-need/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/into-need/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/into-need/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/into-need/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/into-need/$».row.f) = nommG lib gul t x «s6/comp/$/into-need/$».nomm :=
  «s6/comp/$/into-need/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/into-need/$».row_at row125_checked gul t hx

/-- the formula of row 125: s6/comp/$/into-need/$ -/
noncomputable def formula125 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) (C (C (A 0) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 12)))) x1032)))))

@[link_gen] theorem bell125_formula : (bellAt store table 125).fol = formula125 := by kernel_rfl

end Gen.RunTrap
end Link
end Formalization
