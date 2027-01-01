import proofs.generated.Link.RunShape.FirstFact.Defs

/-
The first fact of some arms of this table (`ARM.runs_nomm`): `+mink` on the arm's formula in the pill returns what the
Lean evaluator of nomm returns on the arm's nomm.  It follows from the row's check by the theorem of the checker.
Arms: s7/need-ordered/$ s15/set/$/^0/$+ s6/sure-ordered/$ s6/laze-way/$+ s6/laze-ent/$ s6/look-ord/$/^0/$/^0/$+ s6/look-ord/$/^0/$+ s6/looks/$ s6/look-ord/$+ s6/uni-need-ord/$+ s6/laze-want/$/^0/$ s6/laze-want/$ s6/lax-ord/$ s6/lay-join/$ s6/lay-slot/$ s6/lay-edit/$ s6/comp/$/callee-rets/$ s6/comp/$/lay-of/$/^0/$ s6/comp/$/lay-of/$ s6/movable/$ s6/comp/$/laze-soft-ok/$/^0/$ s6/comp/$/laze-soft-ok/$ s6/comp/$/laze-lerf/$ s8/safe-nomm/$ s8/safe-fol-fol/$ s6/none-equivalent/$+ s6/comp/$/laze-none-equivalent/$+ s6/comp/$/split-sure/$/^0/$ s6/comp/$/laze-split-sure/$ s6/comp/$/ent-if/$ s6/comp/$/laze-split/$/^0/$ s6/comp/$/laze-split/$ s6/comp/$/ent-ne/$ s6/comp/$/laze-copy/$/^1/$ s6/comp/$/laze-copy/$/^3/$ s6/comp/$/laze-copy/$ s6/comp/$/laze-from-sure/$/^2/$ s6/comp/$/laze-from-sure/$+ s6/comp/$/laze-from/$/^0/$+ s6/comp/$/laze-from/$ s6/gep/$ s6/comp/$/laze-into-sure/$/^0/$ s6/comp/$/laze-into-sure/$/^1/$/^0/$ s6/comp/$/laze-into-sure/$/^1/$ s6/comp/$/laze-into-sure/$ s6/comp/$/laze-into/$/^0/$ s6/comp/$/laze-into/$ s6/hinted/$+ s6/comp/$/laze-past/$ s6/sure-at/$ s6/need-soft/$ s6/need-ord-edit/$ s6/sound-far/$+ s6/comp/$/sound/$ s6/comp/$/laze-past-if/$ s6/comp/$/side/$ s6/comp/$/laze-bound/$ s6/comp/$/laze-side/$ s6/comp/$/laze-sect/$ s8/eval-finalized/$/^0/have/$/^0/$ s8/eval-finalized/$/^0/have/$ s8/eval-finalized/$/^0/$ s8/eval-finalized/$ s6/comp/$/mean-konst/$ s6/comp/$/callee-need/$ s6/comp/$/callee-sure/$ s6/comp/$/run-shape/$ s6/comp/$/cell-sound/$ s6/comp/$/rets-ord/$ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.RunShape

open Nock

open SkaModel

/-- The row of `s8/eval-finalized/$/^0/have/$`. -/
noncomputable abbrev «s8/eval-finalized/$/^0/have/$».row : Row := row64

theorem «s8/eval-finalized/$/^0/have/$».row_at : table.get 64 = some «s8/eval-finalized/$/^0/have/$».row := by kernel_rfl

/-- The nomm of `s8/eval-finalized/$/^0/have/$`, as the dump has it. -/
noncomputable def «s8/eval-finalized/$/^0/have/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 13)) (Nomm.n0 0) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) x901)) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 63).fol) (some (Prod.mk (bellAt store table 63) (Prod.mk none Sock.dunno)))))))

theorem «s8/eval-finalized/$/^0/have/$».nomm_eq : nommOf store table «s8/eval-finalized/$/^0/have/$».row.c = «s8/eval-finalized/$/^0/have/$».nomm := by kernel_rfl

/-- **The first fact of `s8/eval-finalized/$/^0/have/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/eval-finalized/$/^0/have/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/eval-finalized/$/^0/have/$».row.k x) :
    minkR lib gul t x (store.env «s8/eval-finalized/$/^0/have/$».row.f) = nommG lib gul t x «s8/eval-finalized/$/^0/have/$».nomm :=
  «s8/eval-finalized/$/^0/have/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/eval-finalized/$/^0/have/$».row_at row64_checked gul t hx

/-- the formula of row 64: s8/eval-finalized/$/^0/have/$ -/
noncomputable def formula64 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 13)))) (C (C (A 0) (A 0)) (C (A 8) (C (C (A 1) (C (A 6) x901)) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))

@[link_gen] theorem bell64_formula : (bellAt store table 64).fol = formula64 := by kernel_rfl

/-- The row of `s8/eval-finalized/$/^0/$`. -/
noncomputable abbrev «s8/eval-finalized/$/^0/$».row : Row := row65

theorem «s8/eval-finalized/$/^0/$».row_at : table.get 65 = some «s8/eval-finalized/$/^0/$».row := by kernel_rfl

/-- The nomm of `s8/eval-finalized/$/^0/$`, as the dump has it. -/
noncomputable def «s8/eval-finalized/$/^0/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) n390)

theorem «s8/eval-finalized/$/^0/$».nomm_eq : nommOf store table «s8/eval-finalized/$/^0/$».row.c = «s8/eval-finalized/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s8/eval-finalized/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/eval-finalized/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/eval-finalized/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s8/eval-finalized/$/^0/$».row.f) = nommG lib gul t x «s8/eval-finalized/$/^0/$».nomm :=
  «s8/eval-finalized/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/eval-finalized/$/^0/$».row_at row65_checked gul t hx

/-- the formula of row 65: s8/eval-finalized/$/^0/$ -/
noncomputable def formula65 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C Pill.nh973050ddd303 (C (C (A 8) x903) (C (A 6) (C Pill.nhefb8398fa752 (C (C (A 6) x904) (C (A 6) (C Pill.nh81492a56dd8f (C (C (C (C (A 1) (A 0)) (C (A 0) (A 13))) (C (A 1) (C (A 0) (A 0)))) (C (A 6) (C Pill.nhc6585c11e5a4 Pill.nh58352b1598d8)))))))))))))

@[link_gen] theorem bell65_formula : (bellAt store table 65).fol = formula65 := by kernel_rfl

/-- the formula of row 127: s10/so/darn/$ -/
noncomputable def formula127 : Noun := Pill.so.darn.battery

@[link_gen] theorem bell127_formula : (bellAt store table 127).fol = formula127 := by kernel_rfl

/-- the formula of row 128: s10/so/knit-fold/$ -/
noncomputable def formula128 : Noun := Pill.so.knit_fold.battery

@[link_gen] theorem bell128_formula : (bellAt store table 128).fol = formula128 := by kernel_rfl

/-- the formula of row 129: s10/so/pull/$ -/
noncomputable def formula129 : Noun := Pill.so.pull.battery

@[link_gen] theorem bell129_formula : (bellAt store table 129).fol = formula129 := by kernel_rfl

/-- the formula of row 130: s8/fold-dark/$ -/
noncomputable def formula130 : Noun := (C (A 6) x902)

@[link_gen] theorem bell130_formula : (bellAt store table 130).fol = formula130 := by kernel_rfl

/-- the formula of row 131: s10/so/purr/$ -/
noncomputable def formula131 : Noun := Pill.so.purr.battery

@[link_gen] theorem bell131_formula : (bellAt store table 131).fol = formula131 := by kernel_rfl

/-- The row of `s8/eval-finalized/$`. -/
noncomputable abbrev «s8/eval-finalized/$».row : Row := row66

theorem «s8/eval-finalized/$».row_at : table.get 66 = some «s8/eval-finalized/$».row := by kernel_rfl

/-- The nomm of `s8/eval-finalized/$`, as the dump has it. -/
noncomputable def «s8/eval-finalized/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 24) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 65535) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 61) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.got.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 60) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 74).fol) (some (Prod.mk (bellAt store table 74) (Prod.mk none Sock.dunno)))))) (Nomm.n0 2)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 x905) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 65).fol) (some (Prod.mk (bellAt store table 65) (Prod.mk none Sock.dunno))))))))

theorem «s8/eval-finalized/$».nomm_eq : nommOf store table «s8/eval-finalized/$».row.c = «s8/eval-finalized/$».nomm := by kernel_rfl

/-- **The first fact of `s8/eval-finalized/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/eval-finalized/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/eval-finalized/$».row.k x) :
    minkR lib gul t x (store.env «s8/eval-finalized/$».row.f) = nommG lib gul t x «s8/eval-finalized/$».nomm :=
  «s8/eval-finalized/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/eval-finalized/$».row_at row66_checked gul t hx

/-- the formula of row 66: s8/eval-finalized/$ -/
noncomputable def formula66 : Noun := (C (A 8) x906)

@[link_gen] theorem bell66_formula : (bellAt store table 66).fol = formula66 := by kernel_rfl

/-- The row of `s6/comp/$/mean-konst/$`. -/
noncomputable abbrev «s6/comp/$/mean-konst/$».row : Row := row67

theorem «s6/comp/$/mean-konst/$».row_at : table.get 67 = some «s6/comp/$/mean-konst/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/mean-konst/$`, as the dump has it. -/
noncomputable def «s6/comp/$/mean-konst/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1023) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (C (A 1) (A 0)) (C (A 0) (A 0))) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) x906)) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2036280889399329874453754349188709) (C (C (A 0) (A 4095)) (A 0)))) (Nomm.n0 1) (store.env 5)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 14) (Nomm.n0 2036)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 66).fol) (some (Prod.mk (bellAt store table 66) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n6 (Nomm.n0 10) (Nomm.n6 (Nomm.n3 (Nomm.n0 4)) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 8191) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.ca.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 24931) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 1)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ca.all.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7105633) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 24) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 132).fol) (some (Prod.mk (bellAt store table 132) (Prod.mk none Sock.dunno)))))) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 9)) (Nomm.n1 (A 0))) (Nomm.n1 (A 0))) (Nomm.n1 (A 0))))

theorem «s6/comp/$/mean-konst/$».nomm_eq : nommOf store table «s6/comp/$/mean-konst/$».row.c = «s6/comp/$/mean-konst/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/mean-konst/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/mean-konst/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/mean-konst/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/mean-konst/$».row.f) = nommG lib gul t x «s6/comp/$/mean-konst/$».nomm :=
  «s6/comp/$/mean-konst/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/mean-konst/$».row_at row67_checked gul t hx

/-- the formula of row 67: s6/comp/$/mean-konst/$ -/
noncomputable def formula67 : Noun := (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 44987) (C (A 0) (A 1023)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 14)) (C (A 0) (A 2036)))) (C (A 0) (A 2)))))))) x907))

@[link_gen] theorem bell67_formula : (bellAt store table 67).fol = formula67 := by kernel_rfl

/-- the formula of row 132: s10/ca/all/$ -/
noncomputable def formula132 : Noun := Pill.ca.all.battery

@[link_gen] theorem bell132_formula : (bellAt store table 132).fol = formula132 := by kernel_rfl

/-- The row of `s6/comp/$/callee-need/$`. -/
noncomputable abbrev «s6/comp/$/callee-need/$».row : Row := row68

theorem «s6/comp/$/callee-need/$».row_at : table.get 68 = some «s6/comp/$/callee-need/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/callee-need/$`, as the dump has it. -/
noncomputable def «s6/comp/$/callee-need/$».nomm : Nomm := (Nomm.n7 n400 n407)

theorem «s6/comp/$/callee-need/$».nomm_eq : nommOf store table «s6/comp/$/callee-need/$».row.c = «s6/comp/$/callee-need/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/callee-need/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/callee-need/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/callee-need/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/callee-need/$».row.f) = nommG lib gul t x «s6/comp/$/callee-need/$».nomm :=
  «s6/comp/$/callee-need/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/callee-need/$».row_at row68_checked gul t hx

/-- the formula of row 68: s6/comp/$/callee-need/$ -/
noncomputable def formula68 : Noun := (C (A 8) x915)

@[link_gen] theorem bell68_formula : (bellAt store table 68).fol = formula68 := by kernel_rfl

/-- the formula of row 90: s15/biff/$ -/
noncomputable def formula90 : Noun := Pill.biff.battery

@[link_gen] theorem bell90_formula : (bellAt store table 90).fol = formula90 := by kernel_rfl

/-- the formula of row 133: s6/comp/$/callee-compiled/$ -/
noncomputable def formula133 : Noun := (C (A 8) x911)

@[link_gen] theorem bell133_formula : (bellAt store table 133).fol = formula133 := by kernel_rfl

/-- the formula of row 134: None -/
noncomputable def formula134 : Noun := Pill.by.gut.battery

@[link_gen] theorem bell134_formula : (bellAt store table 134).fol = formula134 := by kernel_rfl

/-- The row of `s6/comp/$/callee-sure/$`. -/
noncomputable abbrev «s6/comp/$/callee-sure/$».row : Row := row69

theorem «s6/comp/$/callee-sure/$».row_at : table.get 69 = some «s6/comp/$/callee-sure/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/callee-sure/$`, as the dump has it. -/
noncomputable def «s6/comp/$/callee-sure/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 516063) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.gut.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 14) (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (C (A 1701736302) (A 0))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 134).fol) (some (Prod.mk (bellAt store table 134) (Prod.mk none Sock.dunno))))))

theorem «s6/comp/$/callee-sure/$».nomm_eq : nommOf store table «s6/comp/$/callee-sure/$».row.c = «s6/comp/$/callee-sure/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/callee-sure/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/callee-sure/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/callee-sure/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/callee-sure/$».row.f) = nommG lib gul t x «s6/comp/$/callee-sure/$».nomm :=
  «s6/comp/$/callee-sure/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/callee-sure/$».row_at row69_checked gul t hx

/-- the formula of row 69: s6/comp/$/callee-sure/$ -/
noncomputable def formula69 : Noun := x916

@[link_gen] theorem bell69_formula : (bellAt store table 69).fol = formula69 := by kernel_rfl

/-- The row of `s6/comp/$/run-shape/$`. -/
noncomputable abbrev «s6/comp/$/run-shape/$».row : Row := row70

theorem «s6/comp/$/run-shape/$».row_at : table.get 70 = some «s6/comp/$/run-shape/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/run-shape/$`, as the dump has it. -/
noncomputable def «s6/comp/$/run-shape/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (C (A 1701736302) (A 0)) (A 0)) (A 0))) (Nomm.n0 1)) n585)

theorem «s6/comp/$/run-shape/$».nomm_eq : nommOf store table «s6/comp/$/run-shape/$».row.c = «s6/comp/$/run-shape/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/run-shape/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/run-shape/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/run-shape/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/run-shape/$».row.f) = nommG lib gul t x «s6/comp/$/run-shape/$».nomm :=
  «s6/comp/$/run-shape/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/run-shape/$».row_at row70_checked gul t hx

/-- the formula of row 70: s6/comp/$/run-shape/$ -/
noncomputable def formula70 : Noun := (C (A 8) (C (C (A 1) (C (C (C (A 1701736302) (A 0)) (A 0)) (A 0))) (C (A 8) x929)))

@[link_gen] theorem bell70_formula : (bellAt store table 70).fol = formula70 := by kernel_rfl

/-- the formula of row 71: s6/comp/$/cell-sound/$ -/
noncomputable def formula71 : Noun := (C (A 6) x919)

@[link_gen] theorem bell71_formula : (bellAt store table 71).fol = formula71 := by kernel_rfl

/-- the formula of row 72: s6/comp/$/rets-ord/$ -/
noncomputable def formula72 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 1) (C (A 1936287860) (A 0))) Pill.comp.h6888b5ca7474)))

@[link_gen] theorem bell72_formula : (bellAt store table 72).fol = formula72 := by kernel_rfl

/-- The row of `s6/comp/$/cell-sound/$`. -/
noncomputable abbrev «s6/comp/$/cell-sound/$».row : Row := row71

theorem «s6/comp/$/cell-sound/$».row_at : table.get 71 = some «s6/comp/$/cell-sound/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/cell-sound/$`, as the dump has it. -/
noncomputable def «s6/comp/$/cell-sound/$».nomm : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 26)))) (Nomm.n1 (A 0)) n602)

theorem «s6/comp/$/cell-sound/$».nomm_eq : nommOf store table «s6/comp/$/cell-sound/$».row.c = «s6/comp/$/cell-sound/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/cell-sound/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/cell-sound/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/cell-sound/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/cell-sound/$».row.f) = nommG lib gul t x «s6/comp/$/cell-sound/$».nomm :=
  «s6/comp/$/cell-sound/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/cell-sound/$».row_at row71_checked gul t hx

end Gen.RunShape
end Link
end Formalization
