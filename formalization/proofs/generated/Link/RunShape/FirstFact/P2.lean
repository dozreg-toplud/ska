import proofs.generated.Link.RunShape.FirstFact.Defs

/-
The first fact of some arms of this table (`ARM.runs_nomm`): `+mink` on the arm's formula in the pill returns what the
Lean evaluator of nomm returns on the arm's nomm.  It follows from the row's check by the theorem of the checker.
Arms: s7/need-ordered/$ s15/set/$/^0/$+ s6/sure-ordered/$ s6/laze-way/$+ s6/laze-ent/$ s6/look-ord/$/^0/$/^0/$+ s6/look-ord/$/^0/$+ s6/looks/$ s6/look-ord/$+ s6/uni-need-ord/$+ s6/laze-want/$/^0/$ s6/laze-want/$ s6/lax-ord/$ s6/lay-join/$ s6/lay-slot/$ s6/lay-edit/$ s6/comp/$/lay-of/$ s6/movable/$ s6/comp/$/laze-soft-ok/$/^0/$ s6/comp/$/laze-soft-ok/$ s6/comp/$/laze-lerf/$ s8/safe-nomm/$ s8/safe-fol-fol/$ s6/none-equivalent/$+ s6/comp/$/laze-none-equivalent/$+ s6/comp/$/split-sure/$/^0/$ s6/comp/$/laze-split-sure/$ s6/comp/$/ent-if/$ s6/comp/$/laze-split/$/^0/$ s6/comp/$/laze-split/$ s6/comp/$/ent-ne/$ s6/comp/$/laze-copy/$/^1/$ s6/comp/$/laze-copy/$/^3/$ s6/comp/$/laze-copy/$ s6/comp/$/laze-from-sure/$/^2/$ s6/comp/$/laze-from-sure/$+ s6/comp/$/laze-from/$/^0/$+ s6/comp/$/laze-from/$ s6/gep/$ s6/comp/$/laze-into-sure/$/^0/$ s6/comp/$/laze-into-sure/$/^1/$/^0/$ s6/comp/$/laze-into-sure/$/^1/$ s6/comp/$/laze-into-sure/$ s6/comp/$/laze-into/$/^0/$ s6/comp/$/laze-into/$ s6/hinted/$+ s6/comp/$/laze-past/$ s6/sure-at/$ s6/need-soft/$ s6/need-ord-edit/$ s6/sound-far/$+ s6/comp/$/sound/$ s6/comp/$/laze-past-if/$ s6/comp/$/side/$ s6/comp/$/laze-bound/$ s6/comp/$/laze-side/$ s6/comp/$/laze-sect/$ s8/eval-finalized/$/^0/have/$/^0/$ s8/eval-finalized/$/^0/have/$ s8/eval-finalized/$/^0/$ s8/eval-finalized/$ s6/comp/$/mean-konst/$ s6/comp/$/callee-need/$ s6/comp/$/run-shape/$ s6/comp/$/cell-sound/$ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.RunShape

open Nock

open SkaModel

/-- The row of `s6/lax-ord/$`. -/
noncomputable abbrev «s6/lax-ord/$».row : Row := row16

theorem «s6/lax-ord/$».row_at : table.get 16 = some «s6/lax-ord/$».row := by kernel_rfl

/-- The nomm of `s6/lax-ord/$`, as the dump has it. -/
noncomputable def «s6/lax-ord/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n0 12) n65)

theorem «s6/lax-ord/$».nomm_eq : nommOf store table «s6/lax-ord/$».row.c = «s6/lax-ord/$».nomm := by kernel_rfl

/-- **The first fact of `s6/lax-ord/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/lax-ord/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/lax-ord/$».row.k x) :
    minkR lib gul t x (store.env «s6/lax-ord/$».row.f) = nommG lib gul t x «s6/lax-ord/$».nomm :=
  «s6/lax-ord/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/lax-ord/$».row_at row16_checked gul t hx

/-- the formula of row 16: s6/lax-ord/$ -/
noncomputable def formula16 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 24)))) (C (C (A 0) (A 12)) (C (A 7) x714))))

@[link_gen] theorem bell16_formula : (bellAt store table 16).fol = formula16 := by kernel_rfl

/-- The row of `s6/lay-join/$`. -/
noncomputable abbrev «s6/lay-join/$».row : Row := row17

theorem «s6/lay-join/$».row_at : table.get 17 = some «s6/lay-join/$».row := by kernel_rfl

/-- The nomm of `s6/lay-join/$`, as the dump has it. -/
noncomputable def «s6/lay-join/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 120)) (Nomm.n0 12)) (Nomm.n0 13) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 120)) (Nomm.n0 13)) (Nomm.n0 12) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n6 (Nomm.n3 (Nomm.n0 13)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.cons (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 24) (Nomm.n0 26)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 17).fol) (some (Prod.mk (bellAt store table 17) (Prod.mk none Sock.dunno))))) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 25) (Nomm.n0 27)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 17).fol) (some (Prod.mk (bellAt store table 17) (Prod.mk none Sock.dunno)))))) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 119)) (Nomm.n0 12)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 119)) (Nomm.n0 13)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 119)) (Nomm.n1 (A 112))))))

theorem «s6/lay-join/$».nomm_eq : nommOf store table «s6/lay-join/$».row.c = «s6/lay-join/$».nomm := by kernel_rfl

/-- **The first fact of `s6/lay-join/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/lay-join/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/lay-join/$».row.k x) :
    minkR lib gul t x (store.env «s6/lay-join/$».row.f) = nommG lib gul t x «s6/lay-join/$».nomm :=
  «s6/lay-join/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/lay-join/$».row_at row17_checked gul t hx

/-- the formula of row 17: s6/lay-join/$ -/
noncomputable def formula17 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 120)) (C (A 0) (A 12)))) (C (C (A 0) (A 13)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 120)) (C (A 0) (A 13)))) (C (C (A 0) (A 12)) (C (A 6) x715)))))))

@[link_gen] theorem bell17_formula : (bellAt store table 17).fol = formula17 := by kernel_rfl

/-- The row of `s6/lay-slot/$`. -/
noncomputable abbrev «s6/lay-slot/$».row : Row := row18

theorem «s6/lay-slot/$».row_at : table.get 18 = some «s6/lay-slot/$».row := by kernel_rfl

/-- The nomm of `s6/lay-slot/$`, as the dump has it. -/
noncomputable def «s6/lay-slot/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 13)) (Nomm.n0 12) n77)

theorem «s6/lay-slot/$».nomm_eq : nommOf store table «s6/lay-slot/$».row.c = «s6/lay-slot/$».nomm := by kernel_rfl

/-- **The first fact of `s6/lay-slot/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/lay-slot/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/lay-slot/$».row.k x) :
    minkR lib gul t x (store.env «s6/lay-slot/$».row.f) = nommG lib gul t x «s6/lay-slot/$».nomm :=
  «s6/lay-slot/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/lay-slot/$».row_at row18_checked gul t hx

/-- the formula of row 18: s6/lay-slot/$ -/
noncomputable def formula18 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 13)))) (C (C (A 0) (A 12)) (C (A 6) (C Pill.nhc636118663aa (C (C (A 0) (A 12)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 22) (C (A 0) (A 524287)))) Pill.comp.h71fd9e0501bb)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 2)) (C (A 0) (A 2)))) x716))))))))))

@[link_gen] theorem bell18_formula : (bellAt store table 18).fol = formula18 := by kernel_rfl

/-- The row of `s6/lay-edit/$`. -/
noncomputable abbrev «s6/lay-edit/$».row : Row := row19

theorem «s6/lay-edit/$».row_at : table.get 19 = some «s6/lay-edit/$».row := by kernel_rfl

/-- The nomm of `s6/lay-edit/$`, as the dump has it. -/
noncomputable def «s6/lay-edit/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 26)) (Nomm.n0 27) n84)

theorem «s6/lay-edit/$».nomm_eq : nommOf store table «s6/lay-edit/$».row.c = «s6/lay-edit/$».nomm := by kernel_rfl

/-- **The first fact of `s6/lay-edit/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/lay-edit/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/lay-edit/$».row.k x) :
    minkR lib gul t x (store.env «s6/lay-edit/$».row.f) = nommG lib gul t x «s6/lay-edit/$».nomm :=
  «s6/lay-edit/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/lay-edit/$».row_at row19_checked gul t hx

/-- the formula of row 19: s6/lay-edit/$ -/
noncomputable def formula19 : Noun := (C (A 6) x718)

@[link_gen] theorem bell19_formula : (bellAt store table 19).fol = formula19 := by kernel_rfl

/-- The row of `s6/comp/$/lay-of/$`. -/
noncomputable abbrev «s6/comp/$/lay-of/$».row : Row := row20

theorem «s6/comp/$/lay-of/$».row_at : table.get 20 = some «s6/comp/$/lay-of/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/lay-of/$`, as the dump has it. -/
noncomputable def «s6/comp/$/lay-of/$».nomm : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n3 (Nomm.n0 24)) (Nomm.n1 (A 1))) (Nomm.cons (Nomm.n7 (Nomm.n10 12 (Nomm.n0 24) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 20).fol) (some (Prod.mk (bellAt store table 20) (Prod.mk none Sock.dunno))))) (Nomm.n7 (Nomm.n10 12 (Nomm.n0 25) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 20).fol) (some (Prod.mk (bellAt store table 20) (Prod.mk none Sock.dunno)))))) n99)

theorem «s6/comp/$/lay-of/$».nomm_eq : nommOf store table «s6/comp/$/lay-of/$».row.c = «s6/comp/$/lay-of/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/lay-of/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/lay-of/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/lay-of/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/lay-of/$».row.f) = nommG lib gul t x «s6/comp/$/lay-of/$».nomm :=
  «s6/comp/$/lay-of/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/lay-of/$».row_at row20_checked gul t hx

/-- the formula of row 20: s6/comp/$/lay-of/$ -/
noncomputable def formula20 : Noun := (C (A 6) (C Pill.nhf430edaa3c3b (C (C Pill.nh2473897a4bd6 Pill.nhed2e9afe1c92) (C (A 6) (C Pill.nh79b839f36a69 (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 25)))) (C (C (A 1) (A 120)) (C (A 8) (C (C (A 9) (C (A 22388) (C (A 0) (A 127)))) Pill.comp.h9e698cb7a10b))))) (C (A 6) x721)))))))

@[link_gen] theorem bell20_formula : (bellAt store table 20).fol = formula20 := by kernel_rfl

/-- The row of `s6/movable/$`. -/
noncomputable abbrev «s6/movable/$».row : Row := row21

theorem «s6/movable/$».row_at : table.get 21 = some «s6/movable/$».row := by kernel_rfl

/-- The nomm of `s6/movable/$`, as the dump has it. -/
noncomputable def «s6/movable/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 26)) (Nomm.n1 (A 0)) n107)

theorem «s6/movable/$».nomm_eq : nommOf store table «s6/movable/$».row.c = «s6/movable/$».nomm := by kernel_rfl

/-- **The first fact of `s6/movable/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/movable/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/movable/$».row.k x) :
    minkR lib gul t x (store.env «s6/movable/$».row.f) = nommG lib gul t x «s6/movable/$».nomm :=
  «s6/movable/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/movable/$».row_at row21_checked gul t hx

/-- the formula of row 21: s6/movable/$ -/
noncomputable def formula21 : Noun := (C (A 6) x724)

@[link_gen] theorem bell21_formula : (bellAt store table 21).fol = formula21 := by kernel_rfl

/-- The row of `s6/comp/$/laze-soft-ok/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/laze-soft-ok/$/^0/$».row : Row := row22

theorem «s6/comp/$/laze-soft-ok/$/^0/$».row_at : table.get 22 = some «s6/comp/$/laze-soft-ok/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/laze-soft-ok/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/laze-soft-ok/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 16777215) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 6))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 261119) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.has.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7561576) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 6)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 28) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 94).fol) (some (Prod.mk (bellAt store table 94) (Prod.mk none Sock.dunno)))))) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 511) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1701736302) (A 0)) (C (A 1701736302) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) x724)) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 125) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 511) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1701736302) (A 0)) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 3128828) (C (A 0) (A 262143)))) (C (A 9) (C (A 2) (C (A 10) x695)))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 59) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 12).fol) (some (Prod.mk (bellAt store table 12) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 21).fol) (some (Prod.mk (bellAt store table 21) (Prod.mk none Sock.dunno)))))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))))

theorem «s6/comp/$/laze-soft-ok/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/laze-soft-ok/$/^0/$».row.c = «s6/comp/$/laze-soft-ok/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/laze-soft-ok/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/laze-soft-ok/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/laze-soft-ok/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/laze-soft-ok/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/laze-soft-ok/$/^0/$».nomm :=
  «s6/comp/$/laze-soft-ok/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/laze-soft-ok/$/^0/$».row_at row22_checked gul t hx

/-- the formula of row 22: s6/comp/$/laze-soft-ok/$/^0/$ -/
noncomputable def formula22 : Noun := (C (A 6) (C (C (A 6) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 16777215)))) (C (A 9) (C (A 381) (C (A 10) (C (C (A 6) (C (A 0) (A 261119))) (C (A 0) (A 2)))))))) Pill.comp.h9ec1dc9ce37c)) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) x725))

@[link_gen] theorem bell22_formula : (bellAt store table 22).fol = formula22 := by kernel_rfl

/-- the formula of row 94: None -/
noncomputable def formula94 : Noun := Pill.in.has.battery

@[link_gen] theorem bell94_formula : (bellAt store table 94).fol = formula94 := by kernel_rfl

/-- The row of `s6/comp/$/laze-soft-ok/$`. -/
noncomputable abbrev «s6/comp/$/laze-soft-ok/$».row : Row := row23

theorem «s6/comp/$/laze-soft-ok/$».row_at : table.get 23 = some «s6/comp/$/laze-soft-ok/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/laze-soft-ok/$`, as the dump has it. -/
noncomputable def «s6/comp/$/laze-soft-ok/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 15)) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.levy.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2037802348) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 6))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 57) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (C (A 1701736302) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 6) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 16777215)))) (C (A 9) (C (A 381) (C (A 10) (C (C (A 6) (C (A 0) (A 261119))) (C (A 0) (A 2)))))))) Pill.comp.h9ec1dc9ce37c)) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) x725))) (Nomm.n0 1))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 95).fol) (some (Prod.mk (bellAt store table 95) (Prod.mk none Sock.dunno))))))

theorem «s6/comp/$/laze-soft-ok/$».nomm_eq : nommOf store table «s6/comp/$/laze-soft-ok/$».row.c = «s6/comp/$/laze-soft-ok/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/laze-soft-ok/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/laze-soft-ok/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/laze-soft-ok/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/laze-soft-ok/$».row.f) = nommG lib gul t x «s6/comp/$/laze-soft-ok/$».nomm :=
  «s6/comp/$/laze-soft-ok/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/laze-soft-ok/$».row_at row23_checked gul t hx

/-- the formula of row 23: s6/comp/$/laze-soft-ok/$ -/
noncomputable def formula23 : Noun := (C (A 8) (C (C (A 9) (C (A 12220) (C (A 0) (A 4194303)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 57)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) x726))))) (C (A 0) (A 2))))))))

@[link_gen] theorem bell23_formula : (bellAt store table 23).fol = formula23 := by kernel_rfl

/-- the formula of row 95: s15/levy/$ -/
noncomputable def formula95 : Noun := Pill.levy.battery

@[link_gen] theorem bell95_formula : (bellAt store table 95).fol = formula95 := by kernel_rfl

end Gen.RunShape
end Link
end Formalization
