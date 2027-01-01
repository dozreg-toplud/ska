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

/-- The row of `s6/comp/$/lax-whole/$`. -/
noncomputable abbrev «s6/comp/$/lax-whole/$».row : Row := row24

theorem «s6/comp/$/lax-whole/$».row_at : table.get 24 = some «s6/comp/$/lax-whole/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/lax-whole/$`, as the dump has it. -/
noncomputable def «s6/comp/$/lax-whole/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 26)) n109 (Nomm.n0 0))

theorem «s6/comp/$/lax-whole/$».nomm_eq : nommOf store table «s6/comp/$/lax-whole/$».row.c = «s6/comp/$/lax-whole/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/lax-whole/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/lax-whole/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/lax-whole/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/lax-whole/$».row.f) = nommG lib gul t x «s6/comp/$/lax-whole/$».nomm :=
  «s6/comp/$/lax-whole/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/lax-whole/$».row_at row24_checked gul t hx

/-- the formula of row 24: s6/comp/$/lax-whole/$ -/
noncomputable def formula24 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 26)))) (C (C (C (C (A 1) (A 7761773)) (C (C (A 0) (A 12)) (C (A 0) (A 110)))) (C (C (C (A 1) (A 7171433)) (C (C (A 1) (A 0)) (C (A 0) (A 54)))) (C (A 8) x772))) (C (A 0) (A 0)))))

@[link_gen] theorem bell24_formula : (bellAt store table 24).fol = formula24 := by kernel_rfl

/-- the formula of row 229: s15/turn/$ -/
noncomputable def formula229 : Noun := Pill.turn.battery

@[link_gen] theorem bell229_formula : (bellAt store table 229).fol = formula229 := by kernel_rfl

/-- The row of `s6/comp/$/insert-hop/$`. -/
noncomputable abbrev «s6/comp/$/insert-hop/$».row : Row := row25

theorem «s6/comp/$/insert-hop/$».row_at : table.get 25 = some «s6/comp/$/insert-hop/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/insert-hop/$`, as the dump has it. -/
noncomputable def «s6/comp/$/insert-hop/$».nomm : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n1 (A 1)))) (Nomm.n0 30) n116)

theorem «s6/comp/$/insert-hop/$».nomm_eq : nommOf store table «s6/comp/$/insert-hop/$».row.c = «s6/comp/$/insert-hop/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/insert-hop/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/insert-hop/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/insert-hop/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/insert-hop/$».row.f) = nommG lib gul t x «s6/comp/$/insert-hop/$».nomm :=
  «s6/comp/$/insert-hop/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/insert-hop/$».row_at row25_checked gul t hx

/-- the formula of row 25: s6/comp/$/insert-hop/$ -/
noncomputable def formula25 : Noun := (C (A 6) (C (C (A 9) (C (A 96234) (C (A 0) (A 7)))) (C (C (A 0) (A 30)) (C (A 8) x775))))

@[link_gen] theorem bell25_formula : (bellAt store table 25).fol = formula25 := by kernel_rfl

/-- The row of `s6/comp/$/copy-need-make-ops/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/copy-need-make-ops/$/^0/$».row : Row := row26

theorem «s6/comp/$/copy-need-make-ops/$/^0/$».row_at : table.get 26 = some «s6/comp/$/copy-need-make-ops/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/copy-need-make-ops/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/copy-need-make-ops/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 60)) (Nomm.cons (Nomm.cons (Nomm.n0 14) (Nomm.n0 6)) (Nomm.n0 510)) n143)

theorem «s6/comp/$/copy-need-make-ops/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/copy-need-make-ops/$/^0/$».row.c = «s6/comp/$/copy-need-make-ops/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/copy-need-make-ops/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/copy-need-make-ops/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/copy-need-make-ops/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/copy-need-make-ops/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/copy-need-make-ops/$/^0/$».nomm :=
  «s6/comp/$/copy-need-make-ops/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/copy-need-make-ops/$/^0/$».row_at row26_checked gul t hx

/-- the formula of row 26: s6/comp/$/copy-need-make-ops/$/^0/$ -/
noncomputable def formula26 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 60)))) (C (C (C (C (A 0) (A 14)) (C (A 0) (A 6))) (C (A 0) (A 510))) (C (A 6) x779))))

@[link_gen] theorem bell26_formula : (bellAt store table 26).fol = formula26 := by kernel_rfl

/-- The row of `s6/comp/$/copy-need-make-ops/$`. -/
noncomputable abbrev «s6/comp/$/copy-need-make-ops/$».row : Row := row27

theorem «s6/comp/$/copy-need-make-ops/$».row_at : table.get 27 = some «s6/comp/$/copy-need-make-ops/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/copy-need-make-ops/$`, as the dump has it. -/
noncomputable def «s6/comp/$/copy-need-make-ops/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 12) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 29) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 60)))) (C (C (C (C (A 0) (A 14)) (C (A 0) (A 6))) (C (A 0) (A 510))) (C (A 6) x779))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 26).fol) (some (Prod.mk (bellAt store table 26) (Prod.mk none Sock.dunno)))))))))

theorem «s6/comp/$/copy-need-make-ops/$».nomm_eq : nommOf store table «s6/comp/$/copy-need-make-ops/$».row.c = «s6/comp/$/copy-need-make-ops/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/copy-need-make-ops/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/copy-need-make-ops/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/copy-need-make-ops/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/copy-need-make-ops/$».row.f) = nommG lib gul t x «s6/comp/$/copy-need-make-ops/$».nomm :=
  «s6/comp/$/copy-need-make-ops/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/copy-need-make-ops/$».row_at row27_checked gul t hx

/-- the formula of row 27: s6/comp/$/copy-need-make-ops/$ -/
noncomputable def formula27 : Noun := (C (A 8) (C (C (A 0) (A 12)) (C (A 8) (C (C (A 0) (A 29)) (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 60)))) (C (C (C (C (A 0) (A 14)) (C (A 0) (A 6))) (C (A 0) (A 510))) (C (A 6) x779))))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))))))

@[link_gen] theorem bell27_formula : (bellAt store table 27).fol = formula27 := by kernel_rfl

/-- The row of `s6/comp/$/ent-ne/$`. -/
noncomputable abbrev «s6/comp/$/ent-ne/$».row : Row := row28

theorem «s6/comp/$/ent-ne/$».row_at : table.get 28 = some «s6/comp/$/ent-ne/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/ent-ne/$`, as the dump has it. -/
noncomputable def «s6/comp/$/ent-ne/$».nomm : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) x781)) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 59) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 25)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 13)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n3 (Nomm.n0 13)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 26)) (Nomm.n6 (Nomm.n3 (Nomm.n0 27)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 54)) (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 55)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))))) (Nomm.n11d 1851876717 (Nomm.n1 (A 28550114152901734)) (Nomm.n0 0) (store.env 2)) (Nomm.n0 6))

theorem «s6/comp/$/ent-ne/$».nomm_eq : nommOf store table «s6/comp/$/ent-ne/$».row.c = «s6/comp/$/ent-ne/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/ent-ne/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/ent-ne/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/ent-ne/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/ent-ne/$».row.f) = nommG lib gul t x «s6/comp/$/ent-ne/$».nomm :=
  «s6/comp/$/ent-ne/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/ent-ne/$».row_at row28_checked gul t hx

/-- the formula of row 28: s6/comp/$/ent-ne/$ -/
noncomputable def formula28 : Noun := (C (A 6) (C Pill.comp.h31b4a495a2b1 (C (C (A 11) (C (C (A 1851876717) (C (A 1) (A 28550114152901734))) (C (A 0) (A 0)))) (C (A 0) (A 6)))))

@[link_gen] theorem bell28_formula : (bellAt store table 28).fol = formula28 := by kernel_rfl

/-- The row of `s6/comp/$/copy-lazy/$/^1/$`. -/
noncomputable abbrev «s6/comp/$/copy-lazy/$/^1/$».row : Row := row29

theorem «s6/comp/$/copy-lazy/$/^1/$».row_at : table.get 29 = some «s6/comp/$/copy-lazy/$/^1/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/copy-lazy/$/^1/$`, as the dump has it. -/
noncomputable def «s6/comp/$/copy-lazy/$/^1/$».nomm : Nomm := (Nomm.n7 (Nomm.n10 1022 (Nomm.n0 13) (Nomm.n0 1)) n163)

theorem «s6/comp/$/copy-lazy/$/^1/$».nomm_eq : nommOf store table «s6/comp/$/copy-lazy/$/^1/$».row.c = «s6/comp/$/copy-lazy/$/^1/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/copy-lazy/$/^1/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/copy-lazy/$/^1/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/copy-lazy/$/^1/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/copy-lazy/$/^1/$».row.f) = nommG lib gul t x «s6/comp/$/copy-lazy/$/^1/$».nomm :=
  «s6/comp/$/copy-lazy/$/^1/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/copy-lazy/$/^1/$».row_at row29_checked gul t hx

/-- the formula of row 29: s6/comp/$/copy-lazy/$/^1/$ -/
noncomputable def formula29 : Noun := (C (A 7) x786)

@[link_gen] theorem bell29_formula : (bellAt store table 29).fol = formula29 := by kernel_rfl

/-- the formula of row 183: None -/
noncomputable def formula183 : Noun := Pill.in.uni.battery

@[link_gen] theorem bell183_formula : (bellAt store table 183).fol = formula183 := by kernel_rfl

/-- the formula of row 195: None -/
noncomputable def formula195 : Noun := Pill.by.has.battery

@[link_gen] theorem bell195_formula : (bellAt store table 195).fol = formula195 := by kernel_rfl

/-- The row of `s6/comp/$/copy-lazy/$/^3/$`. -/
noncomputable abbrev «s6/comp/$/copy-lazy/$/^3/$».row : Row := row30

theorem «s6/comp/$/copy-lazy/$/^3/$».row_at : table.get 30 = some «s6/comp/$/copy-lazy/$/^3/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/copy-lazy/$/^3/$`, as the dump has it. -/
noncomputable def «s6/comp/$/copy-lazy/$/^3/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 536870911) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 30) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.has.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7561576) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 28) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 211).fol) (some (Prod.mk (bellAt store table 211) (Prod.mk none Sock.dunno))))))

theorem «s6/comp/$/copy-lazy/$/^3/$».nomm_eq : nommOf store table «s6/comp/$/copy-lazy/$/^3/$».row.c = «s6/comp/$/copy-lazy/$/^3/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/copy-lazy/$/^3/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/copy-lazy/$/^3/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/copy-lazy/$/^3/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/copy-lazy/$/^3/$».row.f) = nommG lib gul t x «s6/comp/$/copy-lazy/$/^3/$».nomm :=
  «s6/comp/$/copy-lazy/$/^3/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/copy-lazy/$/^3/$».row_at row30_checked gul t hx

/-- the formula of row 30: s6/comp/$/copy-lazy/$/^3/$ -/
noncomputable def formula30 : Noun := (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 536870911)))) Pill.comp.h2af26b89c90a)) Pill.comp.h9ec1dc9ce37c))

@[link_gen] theorem bell30_formula : (bellAt store table 30).fol = formula30 := by kernel_rfl

/-- The row of `s6/comp/$/copy-lazy/$`. -/
noncomputable abbrev «s6/comp/$/copy-lazy/$».row : Row := row31

theorem «s6/comp/$/copy-lazy/$».row_at : table.get 31 = some «s6/comp/$/copy-lazy/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/copy-lazy/$`, as the dump has it. -/
noncomputable def «s6/comp/$/copy-lazy/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) n190)

theorem «s6/comp/$/copy-lazy/$».nomm_eq : nommOf store table «s6/comp/$/copy-lazy/$».row.c = «s6/comp/$/copy-lazy/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/copy-lazy/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/copy-lazy/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/copy-lazy/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/copy-lazy/$».row.f) = nommG lib gul t x «s6/comp/$/copy-lazy/$».nomm :=
  «s6/comp/$/copy-lazy/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/copy-lazy/$».row_at row31_checked gul t hx

/-- the formula of row 31: s6/comp/$/copy-lazy/$ -/
noncomputable def formula31 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 23926) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 232)) (C (A 0) (A 236)))) (C (A 0) (A 2)))))))))) (C (A 7) x788)))))

@[link_gen] theorem bell31_formula : (bellAt store table 31).fol = formula31 := by kernel_rfl

/-- the formula of row 181: s15/spin -/
noncomputable def formula181 : Noun := Pill.spin.arm

@[link_gen] theorem bell181_formula : (bellAt store table 181).fol = formula181 := by kernel_rfl

/-- the formula of row 182: s15/by/wyt -/
noncomputable def formula182 : Noun := Pill.by.wyt.arm

@[link_gen] theorem bell182_formula : (bellAt store table 182).fol = formula182 := by kernel_rfl

/-- the formula of row 184: s15/silt/$ -/
noncomputable def formula184 : Noun := Pill.silt.battery

@[link_gen] theorem bell184_formula : (bellAt store table 184).fol = formula184 := by kernel_rfl

/-- the formula of row 185: s15/turn/$ -/
noncomputable def formula185 : Noun := Pill.turn.battery

@[link_gen] theorem bell185_formula : (bellAt store table 185).fol = formula185 := by kernel_rfl

/-- the formula of row 186: s15/spin/$ -/
noncomputable def formula186 : Noun := Pill.spin.battery

@[link_gen] theorem bell186_formula : (bellAt store table 186).fol = formula186 := by kernel_rfl

/-- the formula of row 187: s15/lent/$ -/
noncomputable def formula187 : Noun := Pill.lent.battery

@[link_gen] theorem bell187_formula : (bellAt store table 187).fol = formula187 := by kernel_rfl

/-- the formula of row 188: s15/skip/$ -/
noncomputable def formula188 : Noun := Pill.skip.battery

@[link_gen] theorem bell188_formula : (bellAt store table 188).fol = formula188 := by kernel_rfl

/-- the formula of row 189: s15/malt/$ -/
noncomputable def formula189 : Noun := Pill.malt.battery

@[link_gen] theorem bell189_formula : (bellAt store table 189).fol = formula189 := by kernel_rfl

/-- the formula of row 191: s15/turn/$ -/
noncomputable def formula191 : Noun := Pill.turn.battery

@[link_gen] theorem bell191_formula : (bellAt store table 191).fol = formula191 := by kernel_rfl

end Gen.RunTrap
end Link
end Formalization
