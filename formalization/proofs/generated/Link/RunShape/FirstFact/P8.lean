import proofs.generated.Link.RunShape.FirstFact.Defs

/-
The first fact of some arms of this table (`ARM.runs_nomm`): `+mink` on the arm's formula in the pill returns what the
Lean evaluator of nomm returns on the arm's nomm.  It follows from the row's check by the theorem of the checker.
Arms: s7/need-ordered/$ s15/set/$/^0/$+ s6/sure-ordered/$ s6/laze-way/$+ s6/laze-ent/$ s6/look-ord/$/^0/$/^0/$+ s6/look-ord/$/^0/$+ s6/looks/$ s6/look-ord/$+ s6/uni-need-ord/$+ s6/laze-want/$/^0/$ s6/laze-want/$ s6/lax-ord/$ s6/lay-join/$ s6/lay-slot/$ s6/lay-edit/$ s6/comp/$/lay-of/$ s6/movable/$ s6/comp/$/laze-soft-ok/$/^0/$ s6/comp/$/laze-soft-ok/$ s6/comp/$/laze-lerf/$ s8/safe-nomm/$ s8/safe-fol-fol/$ s6/none-equivalent/$+ s6/comp/$/laze-none-equivalent/$+ s6/comp/$/split-sure/$/^0/$ s6/comp/$/laze-split-sure/$ s6/comp/$/ent-if/$ s6/comp/$/laze-split/$/^0/$ s6/comp/$/laze-split/$ s6/comp/$/ent-ne/$ s6/comp/$/laze-copy/$/^1/$ s6/comp/$/laze-copy/$/^3/$ s6/comp/$/laze-copy/$ s6/comp/$/laze-from-sure/$/^2/$ s6/comp/$/laze-from-sure/$+ s6/comp/$/laze-from/$/^0/$+ s6/comp/$/laze-from/$ s6/gep/$ s6/comp/$/laze-into-sure/$/^0/$ s6/comp/$/laze-into-sure/$/^1/$/^0/$ s6/comp/$/laze-into-sure/$/^1/$ s6/comp/$/laze-into-sure/$ s6/comp/$/laze-into/$/^0/$ s6/comp/$/laze-into/$ s6/hinted/$+ s6/comp/$/laze-past/$ s6/sure-at/$ s6/need-soft/$ s6/need-ord-edit/$ s6/sound-far/$+ s6/comp/$/sound/$ s6/comp/$/laze-past-if/$ s6/comp/$/side/$ s6/comp/$/laze-bound/$ s6/comp/$/laze-side/$ s6/comp/$/laze-sect/$ s8/eval-finalized/$/^0/have/$/^0/$ s8/eval-finalized/$/^0/have/$ s8/eval-finalized/$/^0/$ s8/eval-finalized/$ s6/comp/$/mean-konst/$ s6/comp/$/callee-need/$ s6/comp/$/callee-sure/$ s6/comp/$/run-shape/$ s6/comp/$/cell-sound/$ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.RunShape

open Nock

open SkaModel

/-- The row of `s8/eval-finalized/$`. -/
noncomputable abbrev «s8/eval-finalized/$».row : Row := row64

theorem «s8/eval-finalized/$».row_at : table.get 64 = some «s8/eval-finalized/$».row := by kernel_rfl

/-- The nomm of `s8/eval-finalized/$`, as the dump has it. -/
noncomputable def «s8/eval-finalized/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 24) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 65535) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 61) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.got.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 60) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 71).fol) (some (Prod.mk (bellAt store table 71) (Prod.mk none Sock.dunno)))))) (Nomm.n0 2)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 x829) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 63).fol) (some (Prod.mk (bellAt store table 63) (Prod.mk none Sock.dunno))))))))

theorem «s8/eval-finalized/$».nomm_eq : nommOf store table «s8/eval-finalized/$».row.c = «s8/eval-finalized/$».nomm := by kernel_rfl

/-- **The first fact of `s8/eval-finalized/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/eval-finalized/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/eval-finalized/$».row.k x) :
    minkR lib gul t x (store.env «s8/eval-finalized/$».row.f) = nommG lib gul t x «s8/eval-finalized/$».nomm :=
  «s8/eval-finalized/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/eval-finalized/$».row_at row64_checked gul t hx

/-- the formula of row 64: s8/eval-finalized/$ -/
noncomputable def formula64 : Noun := (C (A 8) x830)

@[link_gen] theorem bell64_formula : (bellAt store table 64).fol = formula64 := by kernel_rfl

/-- The row of `s6/comp/$/mean-konst/$`. -/
noncomputable abbrev «s6/comp/$/mean-konst/$».row : Row := row65

theorem «s6/comp/$/mean-konst/$».row_at : table.get 65 = some «s6/comp/$/mean-konst/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/mean-konst/$`, as the dump has it. -/
noncomputable def «s6/comp/$/mean-konst/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1023) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (C (A 1) (A 0)) (C (A 0) (A 0))) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) x830)) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2036280889399329874453754349188709) (C (C (A 0) (A 4095)) (A 0)))) (Nomm.n0 1) (store.env 5)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 14) (Nomm.n0 2036)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 64).fol) (some (Prod.mk (bellAt store table 64) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n6 (Nomm.n0 10) (Nomm.n6 (Nomm.n3 (Nomm.n0 4)) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 8191) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.ca.battery) (Nomm.n0 1)) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 24931) (C (C (A 0) (A 511)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 1)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.ca.all.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7105633) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 24) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 129).fol) (some (Prod.mk (bellAt store table 129) (Prod.mk none Sock.dunno)))))) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 9)) (Nomm.n1 (A 0))) (Nomm.n1 (A 0))) (Nomm.n1 (A 0))))

theorem «s6/comp/$/mean-konst/$».nomm_eq : nommOf store table «s6/comp/$/mean-konst/$».row.c = «s6/comp/$/mean-konst/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/mean-konst/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/mean-konst/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/mean-konst/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/mean-konst/$».row.f) = nommG lib gul t x «s6/comp/$/mean-konst/$».nomm :=
  «s6/comp/$/mean-konst/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/mean-konst/$».row_at row65_checked gul t hx

/-- the formula of row 65: s6/comp/$/mean-konst/$ -/
noncomputable def formula65 : Noun := (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 22494) (C (A 0) (A 1023)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 14)) (C (A 0) (A 2036)))) (C (A 0) (A 2)))))))) x831))

@[link_gen] theorem bell65_formula : (bellAt store table 65).fol = formula65 := by kernel_rfl

/-- the formula of row 129: s10/ca/all/$ -/
noncomputable def formula129 : Noun := Pill.ca.all.battery

@[link_gen] theorem bell129_formula : (bellAt store table 129).fol = formula129 := by kernel_rfl

/-- The row of `s6/comp/$/callee-need/$`. -/
noncomputable abbrev «s6/comp/$/callee-need/$».row : Row := row66

theorem «s6/comp/$/callee-need/$».row_at : table.get 66 = some «s6/comp/$/callee-need/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/callee-need/$`, as the dump has it. -/
noncomputable def «s6/comp/$/callee-need/$».nomm : Nomm := (Nomm.n7 n406 n413)

theorem «s6/comp/$/callee-need/$».nomm_eq : nommOf store table «s6/comp/$/callee-need/$».row.c = «s6/comp/$/callee-need/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/callee-need/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/callee-need/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/callee-need/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/callee-need/$».row.f) = nommG lib gul t x «s6/comp/$/callee-need/$».nomm :=
  «s6/comp/$/callee-need/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/callee-need/$».row_at row66_checked gul t hx

/-- the formula of row 66: s6/comp/$/callee-need/$ -/
noncomputable def formula66 : Noun := (C (A 8) x839)

@[link_gen] theorem bell66_formula : (bellAt store table 66).fol = formula66 := by kernel_rfl

/-- the formula of row 87: s15/biff/$ -/
noncomputable def formula87 : Noun := Pill.biff.battery

@[link_gen] theorem bell87_formula : (bellAt store table 87).fol = formula87 := by kernel_rfl

/-- the formula of row 130: s6/comp/$/callee-compiled/$ -/
noncomputable def formula130 : Noun := (C (A 8) x835)

@[link_gen] theorem bell130_formula : (bellAt store table 130).fol = formula130 := by kernel_rfl

/-- the formula of row 131: None -/
noncomputable def formula131 : Noun := Pill.by.gut.battery

@[link_gen] theorem bell131_formula : (bellAt store table 131).fol = formula131 := by kernel_rfl

/-- The row of `s6/comp/$/callee-sure/$`. -/
noncomputable abbrev «s6/comp/$/callee-sure/$».row : Row := row67

theorem «s6/comp/$/callee-sure/$».row_at : table.get 67 = some «s6/comp/$/callee-sure/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/callee-sure/$`, as the dump has it. -/
noncomputable def «s6/comp/$/callee-sure/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 258031) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.gut.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 14) (Nomm.n7 (Nomm.n0 3) (Nomm.n1 (C (A 1701736302) (A 0))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 131).fol) (some (Prod.mk (bellAt store table 131) (Prod.mk none Sock.dunno))))))

theorem «s6/comp/$/callee-sure/$».nomm_eq : nommOf store table «s6/comp/$/callee-sure/$».row.c = «s6/comp/$/callee-sure/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/callee-sure/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/callee-sure/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/callee-sure/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/callee-sure/$».row.f) = nommG lib gul t x «s6/comp/$/callee-sure/$».nomm :=
  «s6/comp/$/callee-sure/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/callee-sure/$».row_at row67_checked gul t hx

/-- the formula of row 67: s6/comp/$/callee-sure/$ -/
noncomputable def formula67 : Noun := x840

@[link_gen] theorem bell67_formula : (bellAt store table 67).fol = formula67 := by kernel_rfl

/-- The row of `s6/comp/$/run-shape/$`. -/
noncomputable abbrev «s6/comp/$/run-shape/$».row : Row := row68

theorem «s6/comp/$/run-shape/$».row_at : table.get 68 = some «s6/comp/$/run-shape/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/run-shape/$`, as the dump has it. -/
noncomputable def «s6/comp/$/run-shape/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (C (A 1701736302) (A 0)) (A 0)) (A 0))) (Nomm.n0 1)) n589)

theorem «s6/comp/$/run-shape/$».nomm_eq : nommOf store table «s6/comp/$/run-shape/$».row.c = «s6/comp/$/run-shape/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/run-shape/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/run-shape/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/run-shape/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/run-shape/$».row.f) = nommG lib gul t x «s6/comp/$/run-shape/$».nomm :=
  «s6/comp/$/run-shape/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/run-shape/$».row_at row68_checked gul t hx

/-- the formula of row 68: s6/comp/$/run-shape/$ -/
noncomputable def formula68 : Noun := (C (A 8) (C (C (A 1) (C (C (C (A 1701736302) (A 0)) (A 0)) (A 0))) (C (A 8) x110)))

@[link_gen] theorem bell68_formula : (bellAt store table 68).fol = formula68 := by kernel_rfl

/-- the formula of row 69: s6/comp/$/cell-sound/$ -/
noncomputable def formula69 : Noun := (C (A 6) x843)

@[link_gen] theorem bell69_formula : (bellAt store table 69).fol = formula69 := by kernel_rfl

/-- The row of `s6/comp/$/cell-sound/$`. -/
noncomputable abbrev «s6/comp/$/cell-sound/$».row : Row := row69

theorem «s6/comp/$/cell-sound/$».row_at : table.get 69 = some «s6/comp/$/cell-sound/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/cell-sound/$`, as the dump has it. -/
noncomputable def «s6/comp/$/cell-sound/$».nomm : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 26)))) (Nomm.n1 (A 0)) n596)

theorem «s6/comp/$/cell-sound/$».nomm_eq : nommOf store table «s6/comp/$/cell-sound/$».row.c = «s6/comp/$/cell-sound/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/cell-sound/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/cell-sound/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/cell-sound/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/cell-sound/$».row.f) = nommG lib gul t x «s6/comp/$/cell-sound/$».nomm :=
  «s6/comp/$/cell-sound/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/cell-sound/$».row_at row69_checked gul t hx

/-- The row of `row70/`. -/
noncomputable abbrev «row70/».row : Row := row70

theorem «row70/».row_at : table.get 70 = some «row70/».row := by kernel_rfl

/-- The nomm of `row70/`, as the dump has it. -/
noncomputable def «row70/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 52)) (Nomm.cons (Nomm.n0 106) (Nomm.n0 107)) (Nomm.cons (Nomm.n0 52) (Nomm.n0 53))) (Nomm.n0 1)) n607)

theorem «row70/».nomm_eq : nommOf store table «row70/».row.c = «row70/».nomm := by kernel_rfl

/-- **The first fact of `row70/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row70/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row70/».row.k x) :
    minkR lib gul t x (store.env «row70/».row.f) = nommG lib gul t x «row70/».nomm :=
  «row70/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row70/».row_at row70_checked gul t hx

/-- The row of `row72/`. -/
noncomputable abbrev «row72/».row : Row := row72

theorem «row72/».row_at : table.get 72 = some «row72/».row := by kernel_rfl

/-- The nomm of `row72/`, as the dump has it. -/
noncomputable def «row72/».nomm : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n3 (Nomm.n0 24)) (Nomm.n1 (A 1))) n608 n621)

theorem «row72/».nomm_eq : nommOf store table «row72/».row.c = «row72/».nomm := by kernel_rfl

/-- **The first fact of `row72/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row72/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row72/».row.k x) :
    minkR lib gul t x (store.env «row72/».row.f) = nommG lib gul t x «row72/».nomm :=
  «row72/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row72/».row_at row72_checked gul t hx

end Gen.RunShape
end Link
end Formalization
