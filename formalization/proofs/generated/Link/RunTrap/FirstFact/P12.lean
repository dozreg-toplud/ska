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

/-- The row of `s6/comp/$/run/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/run/$/^0/$».row : Row := row96

theorem «s6/comp/$/run/$/^0/$».row_at : table.get 96 = some «s6/comp/$/run/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/run/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/run/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 58)) (Nomm.n3 (Nomm.n0 116)) (Nomm.n1 (A 1))) n695 n1257)

theorem «s6/comp/$/run/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/run/$/^0/$».row.c = «s6/comp/$/run/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/run/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/run/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/run/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/run/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/run/$/^0/$».nomm :=
  «s6/comp/$/run/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/run/$/^0/$».row_at row96_checked gul t hx

/-- the formula of row 96: s6/comp/$/run/$/^0/$ -/
noncomputable def formula96 : Noun := (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 58))) (C (C (A 3) (C (A 0) (A 116))) (C (A 1) (A 1))))) Pill.comp.h9094fc0f79ab))

@[link_gen] theorem bell96_formula : (bellAt store table 96).fol = formula96 := by kernel_rfl

/-- the formula of row 98: s6/comp/$/cell-sound/$ -/
noncomputable def formula98 : Noun := (C (A 6) x926)

@[link_gen] theorem bell98_formula : (bellAt store table 98).fol = formula98 := by kernel_rfl

/-- the formula of row 118: s6/comp/$/mean-konst/$ -/
noncomputable def formula118 : Noun := (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 44987) (C (A 0) (A 1023)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 14)) (C (A 0) (A 2036)))) (C (A 0) (A 2)))))))) x951))

@[link_gen] theorem bell118_formula : (bellAt store table 118).fol = formula118 := by kernel_rfl

/-- the formula of row 133: s6/comp/$/into/$ -/
noncomputable def formula133 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C Pill.comp.h09893c2610f2 (C (A 7) (C (C (A 10) (C (C (A 62) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 8) x950)))))))))

@[link_gen] theorem bell133_formula : (bellAt store table 133).fol = formula133 := by kernel_rfl

/-- the formula of row 134: s6/comp/$/past/$ -/
noncomputable def formula134 : Noun := (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 24404) (C (A 0) (A 127)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 228))) (C (A 0) (A 2)))))))) (C (C (C (A 0) (A 12)) (C (A 0) (A 30))) (C (A 6) x923))))

@[link_gen] theorem bell134_formula : (bellAt store table 134).fol = formula134 := by kernel_rfl

/-- the formula of row 151: s6/comp/$/mede/$ -/
noncomputable def formula151 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 8) Pill.comp.hbf9ef5fdb513)))

@[link_gen] theorem bell151_formula : (bellAt store table 151).fol = formula151 := by kernel_rfl

/-- the formula of row 153: s6/comp/$/collapse-lazy-atom/$ -/
noncomputable def formula153 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 54)))) (C (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 45039) (C (A 0) (A 127)))) Pill.comp.h718d5d81c994)) x940)) (C (A 0) (A 0)))))

@[link_gen] theorem bell153_formula : (bellAt store table 153).fol = formula153 := by kernel_rfl

/-- the formula of row 171: s6/comp/$/callee-rets/$ -/
noncomputable def formula171 : Noun := (C (A 6) x927)

@[link_gen] theorem bell171_formula : (bellAt store table 171).fol = formula171 := by kernel_rfl

/-- the formula of row 176: s6/comp/$/lerf/$ -/
noncomputable def formula176 : Noun := (C (A 8) (C (C (A 10) (C (C (A 2) (C (A 1) (C (C (A 1701736302) (A 0)) (A 0)))) (C (A 0) (A 50)))) (C (A 8) x943)))

@[link_gen] theorem bell176_formula : (bellAt store table 176).fol = formula176 := by kernel_rfl

/-- the formula of row 180: s6/comp/$/sect/$ -/
noncomputable def formula180 : Noun := (C (A 6) (C (C (A 3) (C (A 0) (A 222))) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C Pill.comp.h09893c2610f2 (C (A 7) Pill.comp.hc03c49321189))))) (C (A 0) (A 0)))))

@[link_gen] theorem bell180_formula : (bellAt store table 180).fol = formula180 := by kernel_rfl

/-- The row of `s6/comp/$/run/$`. -/
noncomputable abbrev «s6/comp/$/run/$».row : Row := row97

theorem «s6/comp/$/run/$».row_at : table.get 97 = some «s6/comp/$/run/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/run/$`, as the dump has it. -/
noncomputable def «s6/comp/$/run/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1954047342)) (C (A 0) (A 236)))) (C (C (C (A 0) (A 118)) (C (A 0) (A 62))) (C (A 6) x269)))) x275)) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 96).fol) (some (Prod.mk (bellAt store table 96) (Prod.mk none Sock.dunno))))))

theorem «s6/comp/$/run/$».nomm_eq : nommOf store table «s6/comp/$/run/$».row.c = «s6/comp/$/run/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/run/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/run/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/run/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/run/$».row.f) = nommG lib gul t x «s6/comp/$/run/$».nomm :=
  «s6/comp/$/run/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/run/$».row_at row97_checked gul t hx

/-- the formula of row 97: s6/comp/$/run/$ -/
noncomputable def formula97 : Noun := (C (A 8) (C (C (A 1) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1954047342)) (C (A 0) (A 236)))) (C (C (C (A 0) (A 118)) (C (A 0) (A 62))) (C (A 6) x269)))) x275)) (C (A 9) (C (A 23) (C (A 0) (A 1))))))

@[link_gen] theorem bell97_formula : (bellAt store table 97).fol = formula97 := by kernel_rfl

/-- The row of `s6/comp/$/cell-sound/$`. -/
noncomputable abbrev «s6/comp/$/cell-sound/$».row : Row := row98

theorem «s6/comp/$/cell-sound/$».row_at : table.get 98 = some «s6/comp/$/cell-sound/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/cell-sound/$`, as the dump has it. -/
noncomputable def «s6/comp/$/cell-sound/$».nomm : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 26)))) (Nomm.n1 (A 0)) n1264)

theorem «s6/comp/$/cell-sound/$».nomm_eq : nommOf store table «s6/comp/$/cell-sound/$».row.c = «s6/comp/$/cell-sound/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/cell-sound/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/cell-sound/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/cell-sound/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/cell-sound/$».row.f) = nommG lib gul t x «s6/comp/$/cell-sound/$».nomm :=
  «s6/comp/$/cell-sound/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/cell-sound/$».row_at row98_checked gul t hx

/-- The row of `s6/comp/$/laze-past-if/$`. -/
noncomputable abbrev «s6/comp/$/laze-past-if/$».row : Row := row113

theorem «s6/comp/$/laze-past-if/$».row_at : table.get 113 = some «s6/comp/$/laze-past-if/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/laze-past-if/$`, as the dump has it. -/
noncomputable def «s6/comp/$/laze-past-if/$».nomm : Nomm := (Nomm.n6 n1265 (Nomm.cons (Nomm.n0 12) (Nomm.n0 30)) n1266)

theorem «s6/comp/$/laze-past-if/$».nomm_eq : nommOf store table «s6/comp/$/laze-past-if/$».row.c = «s6/comp/$/laze-past-if/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/laze-past-if/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/laze-past-if/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/laze-past-if/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/laze-past-if/$».row.f) = nommG lib gul t x «s6/comp/$/laze-past-if/$».nomm :=
  «s6/comp/$/laze-past-if/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/laze-past-if/$».row_at row113_checked gul t hx

/-- the formula of row 113: s6/comp/$/laze-past-if/$ -/
noncomputable def formula113 : Noun := (C (A 6) (C (C (A 6) x233) (C (C (C (A 0) (A 12)) (C (A 0) (A 30))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 1531383) (C (A 0) (A 7)))))) (C (A 7) (C (C (A 10) (C (C (A 62) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) x234))))))))))

@[link_gen] theorem bell113_formula : (bellAt store table 113).fol = formula113 := by kernel_rfl

/-- The row of `s8/eval-finalized/$/^0/have/$/^0/$`. -/
noncomputable abbrev «s8/eval-finalized/$/^0/have/$/^0/$».row : Row := row114

theorem «s8/eval-finalized/$/^0/have/$/^0/$».row_at : table.get 114 = some «s8/eval-finalized/$/^0/have/$/^0/$».row := by kernel_rfl

/-- The nomm of `s8/eval-finalized/$/^0/have/$/^0/$`, as the dump has it. -/
noncomputable def «s8/eval-finalized/$/^0/have/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 29)) (Nomm.n1 (A 0)) n1278)

theorem «s8/eval-finalized/$/^0/have/$/^0/$».nomm_eq : nommOf store table «s8/eval-finalized/$/^0/have/$/^0/$».row.c = «s8/eval-finalized/$/^0/have/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s8/eval-finalized/$/^0/have/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/eval-finalized/$/^0/have/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/eval-finalized/$/^0/have/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s8/eval-finalized/$/^0/have/$/^0/$».row.f) = nommG lib gul t x «s8/eval-finalized/$/^0/have/$/^0/$».nomm :=
  «s8/eval-finalized/$/^0/have/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/eval-finalized/$/^0/have/$/^0/$».row_at row114_checked gul t hx

/-- the formula of row 114: s8/eval-finalized/$/^0/have/$/^0/$ -/
noncomputable def formula114 : Noun := (C (A 6) x954)

@[link_gen] theorem bell114_formula : (bellAt store table 114).fol = formula114 := by kernel_rfl

/-- The row of `s8/eval-finalized/$/^0/have/$`. -/
noncomputable abbrev «s8/eval-finalized/$/^0/have/$».row : Row := row115

theorem «s8/eval-finalized/$/^0/have/$».row_at : table.get 115 = some «s8/eval-finalized/$/^0/have/$».row := by kernel_rfl

/-- The nomm of `s8/eval-finalized/$/^0/have/$`, as the dump has it. -/
noncomputable def «s8/eval-finalized/$/^0/have/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 13)) (Nomm.n0 0) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) x954)) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 114).fol) (some (Prod.mk (bellAt store table 114) (Prod.mk none Sock.dunno)))))))

theorem «s8/eval-finalized/$/^0/have/$».nomm_eq : nommOf store table «s8/eval-finalized/$/^0/have/$».row.c = «s8/eval-finalized/$/^0/have/$».nomm := by kernel_rfl

/-- **The first fact of `s8/eval-finalized/$/^0/have/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/eval-finalized/$/^0/have/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/eval-finalized/$/^0/have/$».row.k x) :
    minkR lib gul t x (store.env «s8/eval-finalized/$/^0/have/$».row.f) = nommG lib gul t x «s8/eval-finalized/$/^0/have/$».nomm :=
  «s8/eval-finalized/$/^0/have/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/eval-finalized/$/^0/have/$».row_at row115_checked gul t hx

/-- the formula of row 115: s8/eval-finalized/$/^0/have/$ -/
noncomputable def formula115 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 13)))) (C (C (A 0) (A 0)) (C (A 8) (C (C (A 1) (C (A 6) x954)) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))

@[link_gen] theorem bell115_formula : (bellAt store table 115).fol = formula115 := by kernel_rfl

/-- The row of `s8/eval-finalized/$/^0/$`. -/
noncomputable abbrev «s8/eval-finalized/$/^0/$».row : Row := row116

theorem «s8/eval-finalized/$/^0/$».row_at : table.get 116 = some «s8/eval-finalized/$/^0/$».row := by kernel_rfl

/-- The nomm of `s8/eval-finalized/$/^0/$`, as the dump has it. -/
noncomputable def «s8/eval-finalized/$/^0/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) n1310)

theorem «s8/eval-finalized/$/^0/$».nomm_eq : nommOf store table «s8/eval-finalized/$/^0/$».row.c = «s8/eval-finalized/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s8/eval-finalized/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/eval-finalized/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/eval-finalized/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s8/eval-finalized/$/^0/$».row.f) = nommG lib gul t x «s8/eval-finalized/$/^0/$».nomm :=
  «s8/eval-finalized/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/eval-finalized/$/^0/$».row_at row116_checked gul t hx

/-- the formula of row 116: s8/eval-finalized/$/^0/$ -/
noncomputable def formula116 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C Pill.nh973050ddd303 (C (C (A 8) x957) (C (A 6) (C Pill.nhefb8398fa752 (C (C (A 6) x958) (C (A 6) (C Pill.nh81492a56dd8f (C (C (C (C (A 1) (A 0)) (C (A 0) (A 13))) (C (A 1) (C (A 0) (A 0)))) (C (A 6) (C Pill.nhc6585c11e5a4 Pill.nh58352b1598d8)))))))))))))

@[link_gen] theorem bell116_formula : (bellAt store table 116).fol = formula116 := by kernel_rfl

/-- the formula of row 258: s10/so/darn/$ -/
noncomputable def formula258 : Noun := Pill.so.darn.battery

@[link_gen] theorem bell258_formula : (bellAt store table 258).fol = formula258 := by kernel_rfl

/-- the formula of row 259: s10/so/knit-fold/$ -/
noncomputable def formula259 : Noun := Pill.so.knit_fold.battery

@[link_gen] theorem bell259_formula : (bellAt store table 259).fol = formula259 := by kernel_rfl

/-- the formula of row 260: s10/so/pull/$ -/
noncomputable def formula260 : Noun := Pill.so.pull.battery

@[link_gen] theorem bell260_formula : (bellAt store table 260).fol = formula260 := by kernel_rfl

/-- the formula of row 261: s8/fold-dark/$ -/
noncomputable def formula261 : Noun := (C (A 6) x956)

@[link_gen] theorem bell261_formula : (bellAt store table 261).fol = formula261 := by kernel_rfl

/-- the formula of row 262: s10/so/purr/$ -/
noncomputable def formula262 : Noun := Pill.so.purr.battery

@[link_gen] theorem bell262_formula : (bellAt store table 262).fol = formula262 := by kernel_rfl

/-- The row of `s8/eval-finalized/$`. -/
noncomputable abbrev «s8/eval-finalized/$».row : Row := row117

theorem «s8/eval-finalized/$».row_at : table.get 117 = some «s8/eval-finalized/$».row := by kernel_rfl

/-- The nomm of `s8/eval-finalized/$`, as the dump has it. -/
noncomputable def «s8/eval-finalized/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 24) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 65535) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 61) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.got.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 60) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 101).fol) (some (Prod.mk (bellAt store table 101) (Prod.mk none Sock.dunno)))))) (Nomm.n0 2)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 x959) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 116).fol) (some (Prod.mk (bellAt store table 116) (Prod.mk none Sock.dunno))))))))

theorem «s8/eval-finalized/$».nomm_eq : nommOf store table «s8/eval-finalized/$».row.c = «s8/eval-finalized/$».nomm := by kernel_rfl

/-- **The first fact of `s8/eval-finalized/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/eval-finalized/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/eval-finalized/$».row.k x) :
    minkR lib gul t x (store.env «s8/eval-finalized/$».row.f) = nommG lib gul t x «s8/eval-finalized/$».nomm :=
  «s8/eval-finalized/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/eval-finalized/$».row_at row117_checked gul t hx

/-- the formula of row 117: s8/eval-finalized/$ -/
noncomputable def formula117 : Noun := (C (A 8) x960)

@[link_gen] theorem bell117_formula : (bellAt store table 117).fol = formula117 := by kernel_rfl

end Gen.RunTrap
end Link
end Formalization
