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

/-- The row of `s6/comp/$/soft-from/$`. -/
noncomputable abbrev «s6/comp/$/soft-from/$».row : Row := row80

theorem «s6/comp/$/soft-from/$».row_at : table.get 80 = some «s6/comp/$/soft-from/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-from/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-from/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 27)) (Nomm.cons (Nomm.n0 13) (Nomm.n0 30)) n603)

theorem «s6/comp/$/soft-from/$».nomm_eq : nommOf store table «s6/comp/$/soft-from/$».row.c = «s6/comp/$/soft-from/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-from/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-from/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-from/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-from/$».row.f) = nommG lib gul t x «s6/comp/$/soft-from/$».nomm :=
  «s6/comp/$/soft-from/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-from/$».row_at row80_checked gul t hx

/-- the formula of row 80: s6/comp/$/soft-from/$ -/
noncomputable def formula80 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 27)))) (C (C (C (A 0) (A 13)) (C (A 0) (A 30))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 31742)))) (C (C (C (A 0) (A 13)) (C (A 0) (A 30))) (C (A 6) (C x718 x720))))))))

@[link_gen] theorem bell80_formula : (bellAt store table 80).fol = formula80 := by kernel_rfl

/-- the formula of row 127: s15/spin/$ -/
noncomputable def formula127 : Noun := Pill.spin.battery

@[link_gen] theorem bell127_formula : (bellAt store table 127).fol = formula127 := by kernel_rfl

/-- the formula of row 128: s15/lien/$ -/
noncomputable def formula128 : Noun := Pill.lien.battery

@[link_gen] theorem bell128_formula : (bellAt store table 128).fol = formula128 := by kernel_rfl

/-- The row of `s6/need-ord-edit/$`. -/
noncomputable abbrev «s6/need-ord-edit/$».row : Row := row81

theorem «s6/need-ord-edit/$».row_at : table.get 81 = some «s6/need-ord-edit/$».row := by kernel_rfl

/-- The nomm of `s6/need-ord-edit/$`, as the dump has it. -/
noncomputable def «s6/need-ord-edit/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 12)) (Nomm.cons (Nomm.n0 13) (Nomm.n1 (C (A 1701736302) (A 0)))) n613)

theorem «s6/need-ord-edit/$».nomm_eq : nommOf store table «s6/need-ord-edit/$».row.c = «s6/need-ord-edit/$».nomm := by kernel_rfl

/-- **The first fact of `s6/need-ord-edit/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/need-ord-edit/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/need-ord-edit/$».row.k x) :
    minkR lib gul t x (store.env «s6/need-ord-edit/$».row.f) = nommG lib gul t x «s6/need-ord-edit/$».nomm :=
  «s6/need-ord-edit/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/need-ord-edit/$».row_at row81_checked gul t hx

/-- the formula of row 81: s6/need-ord-edit/$ -/
noncomputable def formula81 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 12)))) x724))

@[link_gen] theorem bell81_formula : (bellAt store table 81).fol = formula81 := by kernel_rfl

/-- The row of `s6/sound-far/$`. -/
noncomputable abbrev «s6/sound-far/$».row : Row := row82

theorem «s6/sound-far/$».row_at : table.get 82 = some «s6/sound-far/$».row := by kernel_rfl

/-- The nomm of `s6/sound-far/$`, as the dump has it. -/
noncomputable def «s6/sound-far/$».nomm : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 52)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 52)) (Nomm.n1 (A 0)) (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 52)))) (Nomm.n1 (A 0)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (C (A 8) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 52)))) (C (C (C (A 0) (A 106)) (C (A 0) (A 107))) (C (C (A 0) (A 52)) (C (A 0) (A 53)))))) (C (A 6) (C Pill.nh05999bc092a0 x732))))) (some (Prod.mk (bellAt store table 90) (Prod.mk (some (A 0)) Sock.dunno)))))

theorem «s6/sound-far/$».nomm_eq : nommOf store table «s6/sound-far/$».row.c = «s6/sound-far/$».nomm := by kernel_rfl

/-- **The first fact of `s6/sound-far/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/sound-far/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/sound-far/$».row.k x) :
    minkR lib gul t x (store.env «s6/sound-far/$».row.f) = nommG lib gul t x «s6/sound-far/$».nomm :=
  «s6/sound-far/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/sound-far/$».row_at row82_checked gul t hx

/-- the formula of row 82: s6/sound-far/$ -/
noncomputable def formula82 : Noun := (C (A 6) x733)

@[link_gen] theorem bell82_formula : (bellAt store table 82).fol = formula82 := by kernel_rfl

/-- the formula of row 90: None -/
noncomputable def formula90 : Noun := (C (A 8) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 52)))) (C (C (C (A 0) (A 106)) (C (A 0) (A 107))) (C (C (A 0) (A 52)) (C (A 0) (A 53)))))) (C (A 6) (C Pill.nh05999bc092a0 x732))))

@[link_gen] theorem bell90_formula : (bellAt store table 90).fol = formula90 := by kernel_rfl

/-- The row of `s6/comp/$/sound/$`. -/
noncomputable abbrev «s6/comp/$/sound/$».row : Row := row83

theorem «s6/comp/$/sound/$».row_at : table.get 83 = some «s6/comp/$/sound/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/sound/$`, as the dump has it. -/
noncomputable def «s6/comp/$/sound/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 0)) (C (C (A 1701736302) (A 0)) (C (A 0) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) x733)) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2109947171381565550451) (C (C (A 0) (A 32767)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 28) (Nomm.cons (Nomm.n0 29) (Nomm.cons (Nomm.n0 2036) (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (A 3)))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 82).fol) (some (Prod.mk (bellAt store table 82) (Prod.mk none Sock.dunno))))))

theorem «s6/comp/$/sound/$».nomm_eq : nommOf store table «s6/comp/$/sound/$».row.c = «s6/comp/$/sound/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/sound/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/sound/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/sound/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/sound/$».row.f) = nommG lib gul t x «s6/comp/$/sound/$».nomm :=
  «s6/comp/$/sound/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/sound/$».row_at row83_checked gul t hx

/-- the formula of row 83: s6/comp/$/sound/$ -/
noncomputable def formula83 : Noun := (C (A 8) (C (C (A 9) (C (A 2731) (C (A 0) (A 127)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (C (A 0) (A 29)) (C (C (A 0) (A 2036)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 3)))))))) (C (A 0) (A 2))))))))

@[link_gen] theorem bell83_formula : (bellAt store table 83).fol = formula83 := by kernel_rfl

/-- The row of `s6/need-to-ordered/$`. -/
noncomputable abbrev «s6/need-to-ordered/$».row : Row := row84

theorem «s6/need-to-ordered/$».row_at : table.get 84 = some «s6/need-to-ordered/$».row := by kernel_rfl

/-- The nomm of `s6/need-to-ordered/$`, as the dump has it. -/
noncomputable def «s6/need-to-ordered/$».nomm : Nomm := (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (C (A 7) (C (C (A 0) (A 1)) (C (A 6) x735)))) (some (Prod.mk (bellAt store table 89) (Prod.mk (some (A 0)) Sock.dunno))))

theorem «s6/need-to-ordered/$».nomm_eq : nommOf store table «s6/need-to-ordered/$».row.c = «s6/need-to-ordered/$».nomm := by kernel_rfl

/-- **The first fact of `s6/need-to-ordered/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/need-to-ordered/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/need-to-ordered/$».row.k x) :
    minkR lib gul t x (store.env «s6/need-to-ordered/$».row.f) = nommG lib gul t x «s6/need-to-ordered/$».nomm :=
  «s6/need-to-ordered/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/need-to-ordered/$».row_at row84_checked gul t hx

/-- the formula of row 84: s6/need-to-ordered/$ -/
noncomputable def formula84 : Noun := (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) (C (A 7) (C (C (A 0) (A 1)) (C (A 6) x735)))))

@[link_gen] theorem bell84_formula : (bellAt store table 84).fol = formula84 := by kernel_rfl

/-- the formula of row 89: None -/
noncomputable def formula89 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 6) x735)))

@[link_gen] theorem bell89_formula : (bellAt store table 89).fol = formula89 := by kernel_rfl

/-- The row of `s6/comp/$/past-if/$`. -/
noncomputable abbrev «s6/comp/$/past-if/$».row : Row := row85

theorem «s6/comp/$/past-if/$».row_at : table.get 85 = some «s6/comp/$/past-if/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/past-if/$`, as the dump has it. -/
noncomputable def «s6/comp/$/past-if/$».nomm : Nomm := (Nomm.n6 n629 (Nomm.cons (Nomm.n0 12) (Nomm.n0 30)) n633)

theorem «s6/comp/$/past-if/$».nomm_eq : nommOf store table «s6/comp/$/past-if/$».row.c = «s6/comp/$/past-if/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/past-if/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/past-if/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/past-if/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/past-if/$».row.f) = nommG lib gul t x «s6/comp/$/past-if/$».nomm :=
  «s6/comp/$/past-if/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/past-if/$».row_at row85_checked gul t hx

/-- the formula of row 85: s6/comp/$/past-if/$ -/
noncomputable def formula85 : Noun := (C (A 6) x739)

@[link_gen] theorem bell85_formula : (bellAt store table 85).fol = formula85 := by kernel_rfl

/-- The row of `s6/comp/$/run/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/run/$/^0/$».row : Row := row86

theorem «s6/comp/$/run/$/^0/$».row_at : table.get 86 = some «s6/comp/$/run/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/run/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/run/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 58)) (Nomm.n3 (Nomm.n0 116)) (Nomm.n1 (A 1))) n700 n1234)

theorem «s6/comp/$/run/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/run/$/^0/$».row.c = «s6/comp/$/run/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/run/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/run/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/run/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/run/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/run/$/^0/$».nomm :=
  «s6/comp/$/run/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/run/$/^0/$».row_at row86_checked gul t hx

/-- the formula of row 86: s6/comp/$/run/$/^0/$ -/
noncomputable def formula86 : Noun := (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 58))) (C (C (A 3) (C (A 0) (A 116))) (C (A 1) (A 1))))) (C (C (A 7) Pill.comp.h2f0cb91a3be6) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 58))) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 116)))) (C (A 1) (A 1))))) x779)))))

@[link_gen] theorem bell86_formula : (bellAt store table 86).fol = formula86 := by kernel_rfl

/-- the formula of row 88: s6/comp/$/cell-sound/$ -/
noncomputable def formula88 : Noun := (C (A 6) x746)

@[link_gen] theorem bell88_formula : (bellAt store table 88).fol = formula88 := by kernel_rfl

/-- the formula of row 129: s6/comp/$/mede/$ -/
noncomputable def formula129 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 8) Pill.comp.h713f7478bae1)))

@[link_gen] theorem bell129_formula : (bellAt store table 129).fol = formula129 := by kernel_rfl

/-- the formula of row 131: s6/comp/$/kerf/$ -/
noncomputable def formula131 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) x742) (C (A 7) (C (C (A 10) (C (C (A 62) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) x743))))))))))

@[link_gen] theorem bell131_formula : (bellAt store table 131).fol = formula131 := by kernel_rfl

/-- the formula of row 132: s6/comp/$/split/$ -/
noncomputable def formula132 : Noun := Pill.comp.split.battery

@[link_gen] theorem bell132_formula : (bellAt store table 132).fol = formula132 := by kernel_rfl

/-- the formula of row 133: s6/comp/$/into/$ -/
noncomputable def formula133 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C Pill.comp.h09893c2610f2 (C (A 7) (C (C (A 10) (C (C (A 62) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 8) x768)))))))))

@[link_gen] theorem bell133_formula : (bellAt store table 133).fol = formula133 := by kernel_rfl

/-- the formula of row 134: s6/comp/$/lerf/$ -/
noncomputable def formula134 : Noun := (C (A 8) (C (C (A 10) (C (C (A 2) (C (A 1) (C (C (A 1701736302) (A 0)) (A 0)))) (C (A 0) (A 50)))) (C (A 8) x761)))

@[link_gen] theorem bell134_formula : (bellAt store table 134).fol = formula134 := by kernel_rfl

/-- the formula of row 135: s6/comp/$/collapse-lazy-atom/$ -/
noncomputable def formula135 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 54)))) (C (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 44799) (C (A 0) (A 127)))) Pill.comp.h718d5d81c994)) x759)) (C (A 0) (A 0)))))

@[link_gen] theorem bell135_formula : (bellAt store table 135).fol = formula135 := by kernel_rfl

/-- the formula of row 136: s6/comp/$/mean-konst/$ -/
noncomputable def formula136 : Noun := (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 22494) (C (A 0) (A 1023)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 14)) (C (A 0) (A 2036)))) (C (A 0) (A 2)))))))) x769))

@[link_gen] theorem bell136_formula : (bellAt store table 136).fol = formula136 := by kernel_rfl

/-- the formula of row 138: s6/comp/$/past/$ -/
noncomputable def formula138 : Noun := (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 24404) (C (A 0) (A 127)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 228))) (C (A 0) (A 2)))))))) (C (C (C (A 0) (A 12)) (C (A 0) (A 30))) (C (A 6) x741))))

@[link_gen] theorem bell138_formula : (bellAt store table 138).fol = formula138 := by kernel_rfl

/-- the formula of row 139: s6/comp/$/sect/$ -/
noncomputable def formula139 : Noun := (C (A 6) (C (C (A 3) (C (A 0) (A 222))) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C Pill.comp.h09893c2610f2 (C (A 7) Pill.comp.h01d4c29d29bf))))) (C (A 0) (A 0)))))

@[link_gen] theorem bell139_formula : (bellAt store table 139).fol = formula139 := by kernel_rfl

/-- The row of `s6/comp/$/run/$`. -/
noncomputable abbrev «s6/comp/$/run/$».row : Row := row87

theorem «s6/comp/$/run/$».row_at : table.get 87 = some «s6/comp/$/run/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/run/$`, as the dump has it. -/
noncomputable def «s6/comp/$/run/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.comp.h34837590ce10) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 86).fol) (some (Prod.mk (bellAt store table 86) (Prod.mk none Sock.dunno))))))

theorem «s6/comp/$/run/$».nomm_eq : nommOf store table «s6/comp/$/run/$».row.c = «s6/comp/$/run/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/run/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/run/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/run/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/run/$».row.f) = nommG lib gul t x «s6/comp/$/run/$».nomm :=
  «s6/comp/$/run/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/run/$».row_at row87_checked gul t hx

/-- the formula of row 87: s6/comp/$/run/$ -/
noncomputable def formula87 : Noun := (C (A 8) (C (C (A 1) Pill.comp.h34837590ce10) (C (A 9) (C (A 5) (C (A 0) (A 1))))))

@[link_gen] theorem bell87_formula : (bellAt store table 87).fol = formula87 := by kernel_rfl

end Gen.RunTrap
end Link
end Formalization
