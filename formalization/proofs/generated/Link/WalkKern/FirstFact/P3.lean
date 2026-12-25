import proofs.generated.Link.WalkKern.FirstFact.Defs

/-
The first fact of some arms of this table (`ARM.runs_nomm`): `+mink` on the arm's formula in the pill returns what the
Lean evaluator of nomm returns on the arm's nomm.  It follows from the row's check by the theorem of the checker.
Arms: s6/gep/$ s6/comp/$/soft-look/$ s6/comp/$/soft-rel/$ s6/comp/$/soft-ask/$ s6/comp/$/soft-end/$ s7/need/$ s7/lazy-way/$+ s15/set/$/^0/$+ s7/sure/$ s7/lazy-ent/$+ s7/need-lazy/$+ s6/comp/$/add-ops/$ s6/comp/$/must/$ s6/comp/$/flatten-need/$ s6/comp/$/lax-whole/$ s6/comp/$/must-at/$ s6/comp/$/split-need/$ s6/comp/$/sure-require-look/$/^0/$/^0/$ s6/comp/$/sure-require-look/$/^0/$ s6/looks/$ s6/comp/$/sure-require-look/$+ s6/comp/$/proxy/$+ s6/comp/$/kern-need/$/^0/$ s6/comp/$/kern-need/$ s6/comp/$/walk-lazy s6/comp/$/walk-lazy/$ s6/comp/$/kern/$/^0/$ s6/comp/$/kern/$ s6/comp/$/emir/$ s6/comp/$/emit/$ s6/comp/$/kerf/$ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.WalkKern

open Nock

open SkaModel

/-- The row of `s6/comp/$/sure-require-look/$`. -/
noncomputable abbrev «s6/comp/$/sure-require-look/$».row : Row := row24

theorem «s6/comp/$/sure-require-look/$».row_at : table.get 24 = some «s6/comp/$/sure-require-look/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/sure-require-look/$`, as the dump has it. -/
noncomputable def «s6/comp/$/sure-require-look/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 13)) (C (C (A 0) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.roll.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1819045746) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) n95)

theorem «s6/comp/$/sure-require-look/$».nomm_eq : nommOf store table «s6/comp/$/sure-require-look/$».row.c = «s6/comp/$/sure-require-look/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/sure-require-look/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/sure-require-look/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/sure-require-look/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/sure-require-look/$».row.f) = nommG lib gul t x «s6/comp/$/sure-require-look/$».nomm :=
  «s6/comp/$/sure-require-look/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/sure-require-look/$».row_at row24_checked gul t hx

/-- the formula of row 24: s6/comp/$/sure-require-look/$ -/
noncomputable def formula24 : Noun := (C (A 8) (C (C (A 9) (C (A 3128828) (C (A 0) (A 4194303)))) (C (A 9) Pill.comp.hd9ff9956bb1b)))

@[link_gen] theorem bell24_formula : (bellAt store table 24).fol = formula24 := by kernel_rfl

/-- the formula of row 40: None -/
noncomputable def formula40 : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell40_formula : (bellAt store table 40).fol = formula40 := by kernel_rfl

/-- the formula of row 88: s15/roll/$ -/
noncomputable def formula88 : Noun := Pill.roll.battery

@[link_gen] theorem bell88_formula : (bellAt store table 88).fol = formula88 := by kernel_rfl

/-- The row of `s6/comp/$/proxy/$`. -/
noncomputable abbrev «s6/comp/$/proxy/$».row : Row := row25

theorem «s6/comp/$/proxy/$».row_at : table.get 25 = some «s6/comp/$/proxy/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/proxy/$`, as the dump has it. -/
noncomputable def «s6/comp/$/proxy/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) n100)

theorem «s6/comp/$/proxy/$».nomm_eq : nommOf store table «s6/comp/$/proxy/$».row.c = «s6/comp/$/proxy/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/proxy/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/proxy/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/proxy/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/proxy/$».row.f) = nommG lib gul t x «s6/comp/$/proxy/$».nomm :=
  «s6/comp/$/proxy/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/proxy/$».row_at row25_checked gul t hx

/-- the formula of row 25: s6/comp/$/proxy/$ -/
noncomputable def formula25 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 47871) (C (A 0) (A 7)))))) (C (A 7) (C (C (A 10) (C (C (A 62) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 6) x650)))))))))

@[link_gen] theorem bell25_formula : (bellAt store table 25).fol = formula25 := by kernel_rfl

/-- The row of `s6/comp/$/kern-need/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/kern-need/$/^0/$».row : Row := row26

theorem «s6/comp/$/kern-need/$/^0/$».row_at : table.get 26 = some «s6/comp/$/kern-need/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/kern-need/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/kern-need/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 122)) (Nomm.cons (Nomm.n0 6) (Nomm.n0 126)) n118)

theorem «s6/comp/$/kern-need/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/kern-need/$/^0/$».row.c = «s6/comp/$/kern-need/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/kern-need/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/kern-need/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/kern-need/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/kern-need/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/kern-need/$/^0/$».nomm :=
  «s6/comp/$/kern-need/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/kern-need/$/^0/$».row_at row26_checked gul t hx

/-- the formula of row 26: s6/comp/$/kern-need/$/^0/$ -/
noncomputable def formula26 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 122)))) (C (C (C (A 0) (A 6)) (C (A 0) (A 126))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 122)))) x660)))))

@[link_gen] theorem bell26_formula : (bellAt store table 26).fol = formula26 := by kernel_rfl

/-- The row of `s6/comp/$/kern-need/$`. -/
noncomputable abbrev «s6/comp/$/kern-need/$».row : Row := row27

theorem «s6/comp/$/kern-need/$».row_at : table.get 27 = some «s6/comp/$/kern-need/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/kern-need/$`, as the dump has it. -/
noncomputable def «s6/comp/$/kern-need/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 122)))) (C (C (C (A 0) (A 6)) (C (A 0) (A 126))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 122)))) x660)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 26).fol) (some (Prod.mk (bellAt store table 26) (Prod.mk none Sock.dunno)))))))

theorem «s6/comp/$/kern-need/$».nomm_eq : nommOf store table «s6/comp/$/kern-need/$».row.c = «s6/comp/$/kern-need/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/kern-need/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/kern-need/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/kern-need/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/kern-need/$».row.f) = nommG lib gul t x «s6/comp/$/kern-need/$».nomm :=
  «s6/comp/$/kern-need/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/kern-need/$».row_at row27_checked gul t hx

/-- the formula of row 27: s6/comp/$/kern-need/$ -/
noncomputable def formula27 : Noun := (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 122)))) (C (C (C (A 0) (A 6)) (C (A 0) (A 126))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 122)))) x660)))))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))

@[link_gen] theorem bell27_formula : (bellAt store table 27).fol = formula27 := by kernel_rfl

/-- The row of `s6/comp/$/walk-lazy`. -/
noncomputable abbrev «s6/comp/$/walk-lazy».row : Row := row28

theorem «s6/comp/$/walk-lazy».row_at : table.get 28 = some «s6/comp/$/walk-lazy».row := by kernel_rfl

/-- The nomm of `s6/comp/$/walk-lazy`, as the dump has it. -/
noncomputable def «s6/comp/$/walk-lazy».nomm : Nomm := (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (C (A 1701736302) (A 0)) (A 0)) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 20) (C (A 0) (A 1)))))) Pill.comp.h9ec1dc9ce37c)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 8) (C (C (A 9) (C (A 1407) (C (A 0) (A 65535)))) Pill.nh0d2a7cd19256)))) Pill.comp.h71fd9e0501bb))) Pill.comp.hbc3df32630ef))) (Nomm.n0 1))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 14).fol) (some (Prod.mk (bellAt store table 14) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.cons (Nomm.cons (Nomm.n1 (A 0)) (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1701736302) (A 0)) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C Pill.nh6820e7c569be (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 8) (C (C (A 9) (C (A 6098) (C (A 0) (A 32767)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) Pill.nh4e281856c11e) (C (A 0) (A 2)))))))))) Pill.comp.h71fd9e0501bb))) Pill.comp.hbc3df32630ef))) (Nomm.n0 1))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 12).fol) (some (Prod.mk (bellAt store table 12) (Prod.mk none Sock.dunno)))))) (Nomm.n0 6))) (Nomm.n0 6)) (Nomm.n7 (Nomm.cons (Nomm.n0 2) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 0) (A 15))) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 x662) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2463867548693021662334933776822115) (C (C (A 0) (A 524287)) (A 0)))) (Nomm.n0 1) (store.env 4)))

theorem «s6/comp/$/walk-lazy».nomm_eq : nommOf store table «s6/comp/$/walk-lazy».row.c = «s6/comp/$/walk-lazy».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/walk-lazy`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/walk-lazy».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/walk-lazy».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/walk-lazy».row.f) = nommG lib gul t x «s6/comp/$/walk-lazy».nomm :=
  «s6/comp/$/walk-lazy».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/walk-lazy».row_at row28_checked gul t hx

/-- the formula of row 28: s6/comp/$/walk-lazy -/
noncomputable def formula28 : Noun := (C (A 7) (C (C (A 8) x663) (C (A 11) (C (C (A 1953718630) (C (A 1) (C (A 2463867548693021662334933776822115) (C (C (A 0) (A 524287)) (A 0))))) (C (A 0) (A 1))))))

@[link_gen] theorem bell28_formula : (bellAt store table 28).fol = formula28 := by kernel_rfl

/-- The row of `s6/comp/$/walk-lazy/$#1`. -/
noncomputable abbrev «s6/comp/$/walk-lazy/$#1».row : Row := row29

theorem «s6/comp/$/walk-lazy/$#1».row_at : table.get 29 = some «s6/comp/$/walk-lazy/$#1».row := by kernel_rfl

/-- The nomm of `s6/comp/$/walk-lazy/$#1`, as the dump has it. -/
noncomputable def «s6/comp/$/walk-lazy/$#1».nomm : Nomm := (Nomm.n7 (Nomm.n10 30 (Nomm.n7 (Nomm.cons (Nomm.n0 27) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 28) (Nomm.cons (Nomm.n1 (C (C (A 1701736302) (A 0)) (A 0))) (Nomm.n0 62))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 49).fol) (some (Prod.mk (bellAt store table 49) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 13)) (C (C (A 0) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.roll.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1819045746) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 117) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (C (A 1701736302) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C Pill.nhb92b2d961ad2 (C (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 1524) (C (A 0) (A 1)))))) Pill.comp.h718d5d81c994)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 20) (C (A 0) (A 1)))))) Pill.comp.h33e37faac32a)))) Pill.comp.hbc3df32630ef))) (Nomm.n0 1))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 13).fol) (some (Prod.mk (bellAt store table 13) (Prod.mk none Sock.dunno)))))) (Nomm.n0 30)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 0) (A 123)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 56)) (C (C (A 0) (A 115)) (C (A 0) (A 29))))) (C (A 0) (A 2))))))))) (Nomm.n0 1))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 50).fol) (some (Prod.mk (bellAt store table 50) (Prod.mk none Sock.dunno)))))))

theorem «s6/comp/$/walk-lazy/$#1».nomm_eq : nommOf store table «s6/comp/$/walk-lazy/$#1».row.c = «s6/comp/$/walk-lazy/$#1».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/walk-lazy/$#1`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/walk-lazy/$#1».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/walk-lazy/$#1».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/walk-lazy/$#1».row.f) = nommG lib gul t x «s6/comp/$/walk-lazy/$#1».nomm :=
  «s6/comp/$/walk-lazy/$#1».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/walk-lazy/$#1».row_at row29_checked gul t hx

/-- the formula of row 29: s6/comp/$/walk-lazy/$#1 -/
noncomputable def formula29 : Noun := x662

@[link_gen] theorem bell29_formula : (bellAt store table 29).fol = formula29 := by kernel_rfl

/-- the formula of row 49: s6/comp/$/lerf/$/^0/$ -/
noncomputable def formula49 : Noun := (C (A 7) (C (C (A 10) (C (C (A 2046) (C (A 0) (A 27))) (C (A 0) (A 1)))) (C (A 8) x669)))

@[link_gen] theorem bell49_formula : (bellAt store table 49).fol = formula49 := by kernel_rfl

/-- the formula of row 50: s15/roll/$ -/
noncomputable def formula50 : Noun := Pill.roll.battery

@[link_gen] theorem bell50_formula : (bellAt store table 50).fol = formula50 := by kernel_rfl

/-- The row of `s6/comp/$/walk-lazy/$#2`. -/
noncomputable abbrev «s6/comp/$/walk-lazy/$#2».row : Row := row30

theorem «s6/comp/$/walk-lazy/$#2».row_at : table.get 30 = some «s6/comp/$/walk-lazy/$#2».row := by kernel_rfl

/-- The nomm of `s6/comp/$/walk-lazy/$#2`, as the dump has it. -/
noncomputable def «s6/comp/$/walk-lazy/$#2».nomm : Nomm := (Nomm.n7 (Nomm.n10 30 (Nomm.n7 (Nomm.cons (Nomm.n0 27) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 28) (Nomm.cons (Nomm.n0 116) (Nomm.n0 62))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 52).fol) (some (Prod.mk (bellAt store table 52) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 13)) (C (C (A 0) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.roll.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1819045746) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 117) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (C (A 1701736302) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C Pill.nhb92b2d961ad2 (C (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 1524) (C (A 0) (A 1)))))) Pill.comp.h718d5d81c994)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 20) (C (A 0) (A 1)))))) Pill.comp.h33e37faac32a)))) Pill.comp.hbc3df32630ef))) (Nomm.n0 1))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 13).fol) (some (Prod.mk (bellAt store table 13) (Prod.mk none Sock.dunno)))))) (Nomm.n0 30)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 0) (A 123)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 56)) (C (C (A 0) (A 115)) (C (A 0) (A 29))))) (C (A 0) (A 2))))))))) (Nomm.n0 1))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 51).fol) (some (Prod.mk (bellAt store table 51) (Prod.mk none Sock.dunno)))))))

theorem «s6/comp/$/walk-lazy/$#2».nomm_eq : nommOf store table «s6/comp/$/walk-lazy/$#2».row.c = «s6/comp/$/walk-lazy/$#2».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/walk-lazy/$#2`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/walk-lazy/$#2».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/walk-lazy/$#2».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/walk-lazy/$#2».row.f) = nommG lib gul t x «s6/comp/$/walk-lazy/$#2».nomm :=
  «s6/comp/$/walk-lazy/$#2».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/walk-lazy/$#2».row_at row30_checked gul t hx

/-- the formula of row 30: s6/comp/$/walk-lazy/$#2 -/
noncomputable def formula30 : Noun := x662

@[link_gen] theorem bell30_formula : (bellAt store table 30).fol = formula30 := by kernel_rfl

/-- the formula of row 51: s15/roll/$ -/
noncomputable def formula51 : Noun := Pill.roll.battery

@[link_gen] theorem bell51_formula : (bellAt store table 51).fol = formula51 := by kernel_rfl

/-- the formula of row 52: s6/comp/$/mede/$/^0/$ -/
noncomputable def formula52 : Noun := (C (A 7) (C (C (A 10) (C (C (A 254) (C (A 0) (A 27))) (C (A 0) (A 1)))) (C (A 8) (C Pill.comp.h44648de28f79 (C (A 6) (C Pill.comp.h3c8ea544e6f3 (C (C (A 8) x678) (C (A 0) (A 0)))))))))

@[link_gen] theorem bell52_formula : (bellAt store table 52).fol = formula52 := by kernel_rfl

/-- The row of `s6/comp/$/walk-lazy/$#3`. -/
noncomputable abbrev «s6/comp/$/walk-lazy/$#3».row : Row := row31

theorem «s6/comp/$/walk-lazy/$#3».row_at : table.get 31 = some «s6/comp/$/walk-lazy/$#3».row := by kernel_rfl

/-- The nomm of `s6/comp/$/walk-lazy/$#3`, as the dump has it. -/
noncomputable def «s6/comp/$/walk-lazy/$#3».nomm : Nomm := (Nomm.n7 (Nomm.n10 30 (Nomm.n7 (Nomm.cons (Nomm.n0 27) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 28) (Nomm.cons (Nomm.n0 116) (Nomm.n0 62))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 33).fol) (some (Prod.mk (bellAt store table 33) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 13)) (C (C (A 0) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.roll.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1819045746) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 117) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.cons (Nomm.n7 (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (C (A 1701736302) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C Pill.nhb92b2d961ad2 (C (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 1524) (C (A 0) (A 1)))))) Pill.comp.h718d5d81c994)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 20) (C (A 0) (A 1)))))) Pill.comp.h33e37faac32a)))) Pill.comp.hbc3df32630ef))) (Nomm.n0 1))))) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 13).fol) (some (Prod.mk (bellAt store table 13) (Prod.mk none Sock.dunno)))))) (Nomm.n0 30)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 0) (A 123)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 56)) (C (C (A 0) (A 115)) (C (A 0) (A 29))))) (C (A 0) (A 2))))))))) (Nomm.n0 1))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 53).fol) (some (Prod.mk (bellAt store table 53) (Prod.mk none Sock.dunno)))))))

theorem «s6/comp/$/walk-lazy/$#3».nomm_eq : nommOf store table «s6/comp/$/walk-lazy/$#3».row.c = «s6/comp/$/walk-lazy/$#3».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/walk-lazy/$#3`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/walk-lazy/$#3».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/walk-lazy/$#3».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/walk-lazy/$#3».row.f) = nommG lib gul t x «s6/comp/$/walk-lazy/$#3».nomm :=
  «s6/comp/$/walk-lazy/$#3».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/walk-lazy/$#3».row_at row31_checked gul t hx

/-- the formula of row 31: s6/comp/$/walk-lazy/$#3 -/
noncomputable def formula31 : Noun := x662

@[link_gen] theorem bell31_formula : (bellAt store table 31).fol = formula31 := by kernel_rfl

/-- the formula of row 33: s6/comp/$/kern/$/^0/$ -/
noncomputable def formula33 : Noun := (C (A 7) (C (C (A 10) (C (C (A 254) (C (A 0) (A 27))) (C (A 0) (A 1)))) (C (A 8) (C Pill.comp.h44648de28f79 (C (A 6) (C Pill.comp.h3c8ea544e6f3 (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x684))) (C (A 0) (A 0)))))))))

@[link_gen] theorem bell33_formula : (bellAt store table 33).fol = formula33 := by kernel_rfl

/-- the formula of row 53: s15/roll/$ -/
noncomputable def formula53 : Noun := Pill.roll.battery

@[link_gen] theorem bell53_formula : (bellAt store table 53).fol = formula53 := by kernel_rfl

end Gen.WalkKern
end Link
end Formalization
