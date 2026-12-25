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

/-- The row of `s6/comp/$/laze-from/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/laze-from/$/^0/$».row : Row := row40

theorem «s6/comp/$/laze-from/$/^0/$».row_at : table.get 40 = some «s6/comp/$/laze-from/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/laze-from/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/laze-from/$/^0/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 31) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (C (A 1701736302) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C Pill.comp.h31b4a495a2b1 (C (C (A 11) (C (C (A 1851876717) (C (A 1) (A 28550114152901734))) (C (A 0) (A 0)))) (C (A 0) (A 6)))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n10 7 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 31) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 1701736302) (A 0)) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) (C (C (A 0) (A 0)) (C (A 6) x769))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 124) (Nomm.n0 59)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 39).fol) (some (Prod.mk (bellAt store table 39) (Prod.mk none Sock.dunno)))))) (Nomm.n0 6))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 34).fol) (some (Prod.mk (bellAt store table 34) (Prod.mk none Sock.dunno))))))

theorem «s6/comp/$/laze-from/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/laze-from/$/^0/$».row.c = «s6/comp/$/laze-from/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/laze-from/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/laze-from/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/laze-from/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/laze-from/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/laze-from/$/^0/$».nomm :=
  «s6/comp/$/laze-from/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/laze-from/$/^0/$».row_at row40_checked gul t hx

/-- the formula of row 40: s6/comp/$/laze-from/$/^0/$ -/
noncomputable def formula40 : Noun := (C (A 8) x770)

@[link_gen] theorem bell40_formula : (bellAt store table 40).fol = formula40 := by kernel_rfl

/-- The row of `s6/comp/$/laze-from/$`. -/
noncomputable abbrev «s6/comp/$/laze-from/$».row : Row := row41

theorem «s6/comp/$/laze-from/$».row_at : table.get 41 = some «s6/comp/$/laze-from/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/laze-from/$`, as the dump has it. -/
noncomputable def «s6/comp/$/laze-from/$».nomm : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 1701736302) (A 0)) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) (C (C (A 0) (A 0)) (C (A 6) x769))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 28) (Nomm.n0 58)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 39).fol) (some (Prod.mk (bellAt store table 39) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 15)) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.turn.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1852994932) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 59) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (C (A 1701736302) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) x770)) (Nomm.n0 1))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 111).fol) (some (Prod.mk (bellAt store table 111) (Prod.mk none Sock.dunno)))))))

theorem «s6/comp/$/laze-from/$».nomm_eq : nommOf store table «s6/comp/$/laze-from/$».row.c = «s6/comp/$/laze-from/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/laze-from/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/laze-from/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/laze-from/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/laze-from/$».row.f) = nommG lib gul t x «s6/comp/$/laze-from/$».nomm :=
  «s6/comp/$/laze-from/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/laze-from/$».row_at row41_checked gul t hx

/-- the formula of row 41: s6/comp/$/laze-from/$ -/
noncomputable def formula41 : Noun := x771

@[link_gen] theorem bell41_formula : (bellAt store table 41).fol = formula41 := by kernel_rfl

/-- the formula of row 111: s15/turn/$ -/
noncomputable def formula111 : Noun := Pill.turn.battery

@[link_gen] theorem bell111_formula : (bellAt store table 111).fol = formula111 := by kernel_rfl

/-- The row of `s6/gep/$`. -/
noncomputable abbrev «s6/gep/$».row : Row := row42

theorem «s6/gep/$».row_at : table.get 42 = some «s6/gep/$».row := by kernel_rfl

/-- The nomm of `s6/gep/$`, as the dump has it. -/
noncomputable def «s6/gep/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 12)) (Nomm.n0 0) n216)

theorem «s6/gep/$».nomm_eq : nommOf store table «s6/gep/$».row.c = «s6/gep/$».nomm := by kernel_rfl

/-- **The first fact of `s6/gep/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/gep/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/gep/$».row.k x) :
    minkR lib gul t x (store.env «s6/gep/$».row.f) = nommG lib gul t x «s6/gep/$».nomm :=
  «s6/gep/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/gep/$».row_at row42_checked gul t hx

/-- the formula of row 42: s6/gep/$ -/
noncomputable def formula42 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) x775))

@[link_gen] theorem bell42_formula : (bellAt store table 42).fol = formula42 := by kernel_rfl

/-- the formula of row 112: s15/rsh/$ -/
noncomputable def formula112 : Noun := Pill.rsh.battery

@[link_gen] theorem bell112_formula : (bellAt store table 112).fol = formula112 := by kernel_rfl

/-- the formula of row 113: s15/dis/$ -/
noncomputable def formula113 : Noun := Pill.dis.battery

@[link_gen] theorem bell113_formula : (bellAt store table 113).fol = formula113 := by kernel_rfl

/-- the formula of row 114: s15/con/$ -/
noncomputable def formula114 : Noun := Pill.con.battery

@[link_gen] theorem bell114_formula : (bellAt store table 114).fol = formula114 := by kernel_rfl

/-- the formula of row 115: s16/dec/$ -/
noncomputable def formula115 : Noun := Pill.dec.battery

@[link_gen] theorem bell115_formula : (bellAt store table 115).fol = formula115 := by kernel_rfl

/-- the formula of row 116: s16/lth/$ -/
noncomputable def formula116 : Noun := Pill.lth.battery

@[link_gen] theorem bell116_formula : (bellAt store table 116).fol = formula116 := by kernel_rfl

/-- the formula of row 117: s15/met/$ -/
noncomputable def formula117 : Noun := Pill.met.battery

@[link_gen] theorem bell117_formula : (bellAt store table 117).fol = formula117 := by kernel_rfl

/-- the formula of row 118: s15/bex/$ -/
noncomputable def formula118 : Noun := Pill.bex.battery

@[link_gen] theorem bell118_formula : (bellAt store table 118).fol = formula118 := by kernel_rfl

/-- the formula of row 119: s16/sub/$ -/
noncomputable def formula119 : Noun := Pill.sub.battery

@[link_gen] theorem bell119_formula : (bellAt store table 119).fol = formula119 := by kernel_rfl

/-- The row of `s6/comp/$/laze-into-sure/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/laze-into-sure/$/^0/$».row : Row := row43

theorem «s6/comp/$/laze-into-sure/$/^0/$».row_at : table.get 43 = some «s6/comp/$/laze-into-sure/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/laze-into-sure/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/laze-into-sure/$/^0/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 511) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) x775))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 124) (Nomm.n0 28)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 42).fol) (some (Prod.mk (bellAt store table 42) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) n223)

theorem «s6/comp/$/laze-into-sure/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/laze-into-sure/$/^0/$».row.c = «s6/comp/$/laze-into-sure/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/laze-into-sure/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/laze-into-sure/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/laze-into-sure/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/laze-into-sure/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/laze-into-sure/$/^0/$».nomm :=
  «s6/comp/$/laze-into-sure/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/laze-into-sure/$/^0/$».row_at row43_checked gul t hx

/-- the formula of row 43: s6/comp/$/laze-into-sure/$/^0/$ -/
noncomputable def formula43 : Noun := Pill.comp.h91fd02383e0a

@[link_gen] theorem bell43_formula : (bellAt store table 43).fol = formula43 := by kernel_rfl

/-- The row of `s6/comp/$/laze-into-sure/$/^1/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/laze-into-sure/$/^1/$/^0/$».row : Row := row44

theorem «s6/comp/$/laze-into-sure/$/^1/$/^0/$».row_at : table.get 44 = some «s6/comp/$/laze-into-sure/$/^1/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/laze-into-sure/$/^1/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/laze-into-sure/$/^1/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n0 24) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 8191) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 0)) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 24)))) (C Pill.nhc0c1273e0a1d (C (A 1) (A 1))))) (C (C (A 1) (C (A 1701736302) (A 0))) (C (C (A 0) (A 12)) (C (A 0) (A 13))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 29) (Nomm.n0 57)) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.cons (Nomm.n0 12) (Nomm.n0 13)))))) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 8191) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 0)) (C (A 0) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 24)))) (C Pill.nhc0c1273e0a1d (C (A 1) (A 1))))) (C (C (A 1) (C (A 1701736302) (A 0))) (C (C (A 0) (A 12)) (C (A 0) (A 13))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 57) (Nomm.n0 29)) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 26)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.cons (Nomm.n0 12) (Nomm.n0 13)))))))

theorem «s6/comp/$/laze-into-sure/$/^1/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/laze-into-sure/$/^1/$/^0/$».row.c = «s6/comp/$/laze-into-sure/$/^1/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/laze-into-sure/$/^1/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/laze-into-sure/$/^1/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/laze-into-sure/$/^1/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/laze-into-sure/$/^1/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/laze-into-sure/$/^1/$/^0/$».nomm :=
  «s6/comp/$/laze-into-sure/$/^1/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/laze-into-sure/$/^1/$/^0/$».row_at row44_checked gul t hx

/-- the formula of row 44: s6/comp/$/laze-into-sure/$/^1/$/^0/$ -/
noncomputable def formula44 : Noun := (C (A 6) (C (C (A 0) (A 24)) (C (C (A 8) (C (C (A 9) (C (A 86) (C (A 0) (A 8191)))) Pill.comp.h9e698cb7a10b)) (C (A 8) (C (C (A 9) (C (A 86) (C (A 0) (A 8191)))) Pill.comp.ha96cc1666cc0)))))

@[link_gen] theorem bell44_formula : (bellAt store table 44).fol = formula44 := by kernel_rfl

/-- The row of `s6/comp/$/laze-into-sure/$/^1/$`. -/
noncomputable abbrev «s6/comp/$/laze-into-sure/$/^1/$».row : Row := row45

theorem «s6/comp/$/laze-into-sure/$/^1/$».row_at : table.get 45 = some «s6/comp/$/laze-into-sure/$/^1/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/laze-into-sure/$/^1/$`, as the dump has it. -/
noncomputable def «s6/comp/$/laze-into-sure/$/^1/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 252)) n224 n234)

theorem «s6/comp/$/laze-into-sure/$/^1/$».nomm_eq : nommOf store table «s6/comp/$/laze-into-sure/$/^1/$».row.c = «s6/comp/$/laze-into-sure/$/^1/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/laze-into-sure/$/^1/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/laze-into-sure/$/^1/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/laze-into-sure/$/^1/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/laze-into-sure/$/^1/$».row.f) = nommG lib gul t x «s6/comp/$/laze-into-sure/$/^1/$».nomm :=
  «s6/comp/$/laze-into-sure/$/^1/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/laze-into-sure/$/^1/$».row_at row45_checked gul t hx

/-- the formula of row 45: s6/comp/$/laze-into-sure/$/^1/$ -/
noncomputable def formula45 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 252)))) x781))

@[link_gen] theorem bell45_formula : (bellAt store table 45).fol = formula45 := by kernel_rfl

/-- the formula of row 120: s15/roll/$ -/
noncomputable def formula120 : Noun := Pill.roll.battery

@[link_gen] theorem bell120_formula : (bellAt store table 120).fol = formula120 := by kernel_rfl

/-- The row of `s6/comp/$/laze-into-sure/$`. -/
noncomputable abbrev «s6/comp/$/laze-into-sure/$».row : Row := row46

theorem «s6/comp/$/laze-into-sure/$».row_at : table.get 46 = some «s6/comp/$/laze-into-sure/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/laze-into-sure/$`, as the dump has it. -/
noncomputable def «s6/comp/$/laze-into-sure/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 12)) (Nomm.n0 0) n246)

theorem «s6/comp/$/laze-into-sure/$».nomm_eq : nommOf store table «s6/comp/$/laze-into-sure/$».row.c = «s6/comp/$/laze-into-sure/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/laze-into-sure/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/laze-into-sure/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/laze-into-sure/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/laze-into-sure/$».row.f) = nommG lib gul t x «s6/comp/$/laze-into-sure/$».nomm :=
  «s6/comp/$/laze-into-sure/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/laze-into-sure/$».row_at row46_checked gul t hx

/-- the formula of row 46: s6/comp/$/laze-into-sure/$ -/
noncomputable def formula46 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) (C (C (A 0) (A 0)) (C (A 8) (C (C (A 8) x782) (C (A 8) (C x783 Pill.comp.h7fe5d2252a44)))))))

@[link_gen] theorem bell46_formula : (bellAt store table 46).fol = formula46 := by kernel_rfl

/-- the formula of row 121: s15/roll/$ -/
noncomputable def formula121 : Noun := Pill.roll.battery

@[link_gen] theorem bell121_formula : (bellAt store table 121).fol = formula121 := by kernel_rfl

/-- The row of `s6/comp/$/laze-into/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/laze-into/$/^0/$».row : Row := row47

theorem «s6/comp/$/laze-into/$/^0/$».row_at : table.get 47 = some «s6/comp/$/laze-into/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/laze-into/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/laze-into/$/^0/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 1701736302) (A 0)) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) (C (C (A 0) (A 0)) (C (A 8) (C (C (A 8) x782) (C (A 8) (C x783 Pill.comp.h7fe5d2252a44)))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 252) (Nomm.n0 59)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 46).fol) (some (Prod.mk (bellAt store table 46) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (C (A 1701736302) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C Pill.comp.h31b4a495a2b1 (C (C (A 1) (A 0)) (C (C (C (A 0) (A 12)) (C (C (A 0) (A 26)) (C (A 0) (A 27)))) (C (A 1) (A 0))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 60) (Nomm.cons (Nomm.n0 122) (Nomm.n0 12))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 31).fol) (some (Prod.mk (bellAt store table 31) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (C (A 1701736302) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C Pill.comp.h31b4a495a2b1 (C (C (A 1) (A 0)) (C (C (C (A 0) (A 12)) (C (C (A 0) (A 26)) (C (A 0) (A 27)))) (C (A 1) (A 0))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 60) (Nomm.cons (Nomm.n0 122) (Nomm.n0 13))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 31).fol) (some (Prod.mk (bellAt store table 31) (Prod.mk none Sock.dunno))))))))

theorem «s6/comp/$/laze-into/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/laze-into/$/^0/$».row.c = «s6/comp/$/laze-into/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/laze-into/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/laze-into/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/laze-into/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/laze-into/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/laze-into/$/^0/$».nomm :=
  «s6/comp/$/laze-into/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/laze-into/$/^0/$».row_at row47_checked gul t hx

/-- the formula of row 47: s6/comp/$/laze-into/$/^0/$ -/
noncomputable def formula47 : Noun := (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 1494) (C (A 0) (A 63)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 252)) (C (A 0) (A 59)))) (C (A 0) (A 2)))))))) Pill.comp.h0a0706207be3))

@[link_gen] theorem bell47_formula : (bellAt store table 47).fol = formula47 := by kernel_rfl

end Gen.RunShape
end Link
end Formalization
