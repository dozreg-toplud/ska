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

/-- The row of `row137/`. -/
noncomputable abbrev «row137/».row : Row := row137

theorem «row137/».row_at : table.get 137 = some «row137/».row := by kernel_rfl

/-- The nomm of `row137/`, as the dump has it. -/
noncomputable def «row137/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.cons (Nomm.n0 14) (Nomm.n1 (C (A 0) (A 0)))) n632)

theorem «row137/».nomm_eq : nommOf store table «row137/».row.c = «row137/».nomm := by kernel_rfl

/-- **The first fact of `row137/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row137/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row137/».row.k x) :
    minkR lib gul t x (store.env «row137/».row.f) = nommG lib gul t x «row137/».nomm :=
  «row137/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row137/».row_at row137_checked gul t hx

/-- the formula of row 137: None -/
noncomputable def formula137 : Noun := Pill.in.put.loop

@[link_gen] theorem bell137_formula : (bellAt store table 137).fol = formula137 := by kernel_rfl

/-- the formula of row 184: s15/gor/$ -/
noncomputable def formula184 : Noun := Pill.gor.battery

@[link_gen] theorem bell184_formula : (bellAt store table 184).fol = formula184 := by kernel_rfl

/-- the formula of row 185: s15/mor/$ -/
noncomputable def formula185 : Noun := Pill.mor.battery

@[link_gen] theorem bell185_formula : (bellAt store table 185).fol = formula185 := by kernel_rfl

/-- The row of `row138/`. -/
noncomputable abbrev «row138/».row : Row := row138

theorem «row138/».row_at : table.get 138 = some «row138/».row := by kernel_rfl

/-- The nomm of `row138/`, as the dump has it. -/
noncomputable def «row138/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n0 14) (Nomm.n0 248)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 505) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 6))))) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.gor.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7499623) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 30) (Nomm.n0 504)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 184).fol) (some (Prod.mk (bellAt store table 184) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.n10 62 (Nomm.n0 250) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 138).fol) (some (Prod.mk (bellAt store table 138) (Prod.mk none Sock.dunno))))) (Nomm.n7 (Nomm.n10 62 (Nomm.n0 251) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 138).fol) (some (Prod.mk (bellAt store table 138) (Prod.mk none Sock.dunno))))))))

theorem «row138/».nomm_eq : nommOf store table «row138/».row.c = «row138/».nomm := by kernel_rfl

/-- **The first fact of `row138/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row138/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row138/».row.k x) :
    minkR lib gul t x (store.env «row138/».row.f) = nommG lib gul t x «row138/».nomm :=
  «row138/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row138/».row_at row138_checked gul t hx

/-- the formula of row 138: None -/
noncomputable def formula138 : Noun := Pill.by.get.loop

@[link_gen] theorem bell138_formula : (bellAt store table 138).fol = formula138 := by kernel_rfl

end Gen.RunShape
end Link
end Formalization
