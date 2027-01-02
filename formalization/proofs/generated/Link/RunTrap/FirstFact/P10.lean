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

/-- The row of `s6/comp/$/soft-end/$`. -/
noncomputable abbrev «s6/comp/$/soft-end/$».row : Row := row80

theorem «s6/comp/$/soft-end/$».row_at : table.get 80 = some «s6/comp/$/soft-end/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-end/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-end/$».nomm : Nomm := (Nomm.n10 2046 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 64510) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.del.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7103844) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 103).fol) (some (Prod.mk (bellAt store table 103) (Prod.mk none Sock.dunno)))))) (Nomm.n0 30))

theorem «s6/comp/$/soft-end/$».nomm_eq : nommOf store table «s6/comp/$/soft-end/$».row.c = «s6/comp/$/soft-end/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-end/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-end/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-end/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-end/$».row.f) = nommG lib gul t x «s6/comp/$/soft-end/$».nomm :=
  «s6/comp/$/soft-end/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-end/$».row_at row80_checked gul t hx

/-- the formula of row 80: s6/comp/$/soft-end/$ -/
noncomputable def formula80 : Noun := (C (A 10) (C (C (A 2046) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 4194303)))) (C (A 9) (C (A 190) (C (A 10) (C (C (A 6) (C (A 0) (A 64510))) (C (A 0) (A 2)))))))) Pill.comp.hc5808a113229))) (C (A 0) (A 30))))

@[link_gen] theorem bell80_formula : (bellAt store table 80).fol = formula80 := by kernel_rfl

/-- The row of `s6/comp/$/soft-from/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/soft-from/$/^0/$».row : Row := row81

theorem «s6/comp/$/soft-from/$/^0/$».row_at : table.get 81 = some «s6/comp/$/soft-from/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-from/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-from/$/^0/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 16777215) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 261118) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.has.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7561576) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 28) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 194).fol) (some (Prod.mk (bellAt store table 194) (Prod.mk none Sock.dunno))))))

theorem «s6/comp/$/soft-from/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/soft-from/$/^0/$».row.c = «s6/comp/$/soft-from/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-from/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-from/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-from/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-from/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/soft-from/$/^0/$».nomm :=
  «s6/comp/$/soft-from/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-from/$/^0/$».row_at row81_checked gul t hx

/-- the formula of row 81: s6/comp/$/soft-from/$/^0/$ -/
noncomputable def formula81 : Noun := Pill.comp.h339ea2e68ca4

@[link_gen] theorem bell81_formula : (bellAt store table 81).fol = formula81 := by kernel_rfl

/-- The row of `s6/comp/$/soft-from/$/^1/$`. -/
noncomputable abbrev «s6/comp/$/soft-from/$/^1/$».row : Row := row82

theorem «s6/comp/$/soft-from/$/^1/$».row_at : table.get 82 = some «s6/comp/$/soft-from/$/^1/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-from/$/^1/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-from/$/^1/$».nomm : Nomm := (Nomm.n7 (Nomm.n10 126 (Nomm.n0 13) (Nomm.n0 1)) n565)

theorem «s6/comp/$/soft-from/$/^1/$».nomm_eq : nommOf store table «s6/comp/$/soft-from/$/^1/$».row.c = «s6/comp/$/soft-from/$/^1/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-from/$/^1/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-from/$/^1/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-from/$/^1/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-from/$/^1/$».row.f) = nommG lib gul t x «s6/comp/$/soft-from/$/^1/$».nomm :=
  «s6/comp/$/soft-from/$/^1/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-from/$/^1/$».row_at row82_checked gul t hx

/-- the formula of row 82: s6/comp/$/soft-from/$/^1/$ -/
noncomputable def formula82 : Noun := (C (A 7) (C (C (A 10) (C (C (A 126) (C (A 0) (A 13))) (C (A 0) (A 1)))) (C (A 8) x942)))

@[link_gen] theorem bell82_formula : (bellAt store table 82).fol = formula82 := by kernel_rfl

/-- The row of `s6/comp/$/soft-from/$`. -/
noncomputable abbrev «s6/comp/$/soft-from/$».row : Row := row83

theorem «s6/comp/$/soft-from/$».row_at : table.get 83 = some «s6/comp/$/soft-from/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-from/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-from/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 27)) (Nomm.cons (Nomm.n0 13) (Nomm.n0 30)) n573)

theorem «s6/comp/$/soft-from/$».nomm_eq : nommOf store table «s6/comp/$/soft-from/$».row.c = «s6/comp/$/soft-from/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-from/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-from/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-from/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-from/$».row.f) = nommG lib gul t x «s6/comp/$/soft-from/$».nomm :=
  «s6/comp/$/soft-from/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-from/$».row_at row83_checked gul t hx

/-- the formula of row 83: s6/comp/$/soft-from/$ -/
noncomputable def formula83 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 27)))) (C (C (C (A 0) (A 13)) (C (A 0) (A 30))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 31742)))) (C (C (C (A 0) (A 13)) (C (A 0) (A 30))) (C (A 6) (C x943 x945))))))))

@[link_gen] theorem bell83_formula : (bellAt store table 83).fol = formula83 := by kernel_rfl

/-- the formula of row 192: s15/lien/$ -/
noncomputable def formula192 : Noun := Pill.lien.battery

@[link_gen] theorem bell192_formula : (bellAt store table 192).fol = formula192 := by kernel_rfl

/-- the formula of row 193: s15/spin/$ -/
noncomputable def formula193 : Noun := Pill.spin.battery

@[link_gen] theorem bell193_formula : (bellAt store table 193).fol = formula193 := by kernel_rfl

/-- The row of `s6/need-ord-edit/$`. -/
noncomputable abbrev «s6/need-ord-edit/$».row : Row := row84

theorem «s6/need-ord-edit/$».row_at : table.get 84 = some «s6/need-ord-edit/$».row := by kernel_rfl

/-- The nomm of `s6/need-ord-edit/$`, as the dump has it. -/
noncomputable def «s6/need-ord-edit/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 12)) (Nomm.cons (Nomm.n0 13) (Nomm.n1 (C (A 1701736302) (A 0)))) n583)

theorem «s6/need-ord-edit/$».nomm_eq : nommOf store table «s6/need-ord-edit/$».row.c = «s6/need-ord-edit/$».nomm := by kernel_rfl

/-- **The first fact of `s6/need-ord-edit/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/need-ord-edit/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/need-ord-edit/$».row.k x) :
    minkR lib gul t x (store.env «s6/need-ord-edit/$».row.f) = nommG lib gul t x «s6/need-ord-edit/$».nomm :=
  «s6/need-ord-edit/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/need-ord-edit/$».row_at row84_checked gul t hx

/-- the formula of row 84: s6/need-ord-edit/$ -/
noncomputable def formula84 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 12)))) x949))

@[link_gen] theorem bell84_formula : (bellAt store table 84).fol = formula84 := by kernel_rfl

/-- The row of `s6/sound-far/$`. -/
noncomputable abbrev «s6/sound-far/$».row : Row := row85

theorem «s6/sound-far/$».row_at : table.get 85 = some «s6/sound-far/$».row := by kernel_rfl

/-- The nomm of `s6/sound-far/$`, as the dump has it. -/
noncomputable def «s6/sound-far/$».nomm : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 52)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 52)) (Nomm.n1 (A 0)) (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 52)))) (Nomm.n1 (A 0)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (C (A 8) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 52)))) (C (C (C (A 0) (A 106)) (C (A 0) (A 107))) (C (C (A 0) (A 52)) (C (A 0) (A 53)))))) (C (A 6) (C Pill.nh05999bc092a0 (C (C (A 6) x950) (C (A 6) x955))))))) (some (Prod.mk (bellAt store table 100) (Prod.mk (some (A 0)) Sock.dunno)))))

theorem «s6/sound-far/$».nomm_eq : nommOf store table «s6/sound-far/$».row.c = «s6/sound-far/$».nomm := by kernel_rfl

/-- **The first fact of `s6/sound-far/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/sound-far/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/sound-far/$».row.k x) :
    minkR lib gul t x (store.env «s6/sound-far/$».row.f) = nommG lib gul t x «s6/sound-far/$».nomm :=
  «s6/sound-far/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/sound-far/$».row_at row85_checked gul t hx

/-- the formula of row 85: s6/sound-far/$ -/
noncomputable def formula85 : Noun := (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 52)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 52)))) (C (C (A 1) (A 0)) (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 52)))))))))) x956))

@[link_gen] theorem bell85_formula : (bellAt store table 85).fol = formula85 := by kernel_rfl

/-- the formula of row 100: None -/
noncomputable def formula100 : Noun := (C (A 8) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 52)))) (C (C (C (A 0) (A 106)) (C (A 0) (A 107))) (C (C (A 0) (A 52)) (C (A 0) (A 53)))))) (C (A 6) (C Pill.nh05999bc092a0 (C (C (A 6) x950) (C (A 6) x955))))))

@[link_gen] theorem bell100_formula : (bellAt store table 100).fol = formula100 := by kernel_rfl

/-- The row of `s6/comp/$/sound/$`. -/
noncomputable abbrev «s6/comp/$/sound/$».row : Row := row86

theorem «s6/comp/$/sound/$».row_at : table.get 86 = some «s6/comp/$/sound/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/sound/$`, as the dump has it. -/
noncomputable def «s6/comp/$/sound/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 0)) (C (C (A 1701736302) (A 0)) (C (A 0) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 52)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 52)))) (C (C (A 1) (A 0)) (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 52)))))))))) x956))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2109947171381565550451) (C (C (A 0) (A 32767)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 28) (Nomm.cons (Nomm.n0 29) (Nomm.cons (Nomm.n0 2036) (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 3)))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 85).fol) (some (Prod.mk (bellAt store table 85) (Prod.mk none Sock.dunno))))))

theorem «s6/comp/$/sound/$».nomm_eq : nommOf store table «s6/comp/$/sound/$».row.c = «s6/comp/$/sound/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/sound/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/sound/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/sound/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/sound/$».row.f) = nommG lib gul t x «s6/comp/$/sound/$».nomm :=
  «s6/comp/$/sound/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/sound/$».row_at row86_checked gul t hx

/-- the formula of row 86: s6/comp/$/sound/$ -/
noncomputable def formula86 : Noun := (C (A 8) (C (C (A 9) (C (A 11182) (C (A 0) (A 127)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (C (A 0) (A 29)) (C (C (A 0) (A 2036)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 3)))))))) (C (A 0) (A 2))))))))

@[link_gen] theorem bell86_formula : (bellAt store table 86).fol = formula86 := by kernel_rfl

/-- The row of `s6/need-to-ordered/$`. -/
noncomputable abbrev «s6/need-to-ordered/$».row : Row := row87

theorem «s6/need-to-ordered/$».row_at : table.get 87 = some «s6/need-to-ordered/$».row := by kernel_rfl

/-- The nomm of `s6/need-to-ordered/$`, as the dump has it. -/
noncomputable def «s6/need-to-ordered/$».nomm : Nomm := (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (C (A 7) (C (C (A 0) (A 1)) (C (A 6) x958)))) (some (Prod.mk (bellAt store table 99) (Prod.mk (some (A 0)) Sock.dunno))))

theorem «s6/need-to-ordered/$».nomm_eq : nommOf store table «s6/need-to-ordered/$».row.c = «s6/need-to-ordered/$».nomm := by kernel_rfl

/-- **The first fact of `s6/need-to-ordered/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/need-to-ordered/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/need-to-ordered/$».row.k x) :
    minkR lib gul t x (store.env «s6/need-to-ordered/$».row.f) = nommG lib gul t x «s6/need-to-ordered/$».nomm :=
  «s6/need-to-ordered/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/need-to-ordered/$».row_at row87_checked gul t hx

/-- the formula of row 87: s6/need-to-ordered/$ -/
noncomputable def formula87 : Noun := (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) (C (A 7) (C (C (A 0) (A 1)) (C (A 6) x958)))))

@[link_gen] theorem bell87_formula : (bellAt store table 87).fol = formula87 := by kernel_rfl

/-- the formula of row 99: None -/
noncomputable def formula99 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 6) x958)))

@[link_gen] theorem bell99_formula : (bellAt store table 99).fol = formula99 := by kernel_rfl

end Gen.RunTrap
end Link
end Formalization
