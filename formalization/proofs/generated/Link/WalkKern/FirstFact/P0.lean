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

/-- The row of `s6/gep/$`. -/
noncomputable abbrev «s6/gep/$».row : Row := row0

theorem «s6/gep/$».row_at : table.get 0 = some «s6/gep/$».row := by kernel_rfl

/-- The nomm of `s6/gep/$`, as the dump has it. -/
noncomputable def «s6/gep/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 12)) (Nomm.n0 0) n11)

theorem «s6/gep/$».nomm_eq : nommOf store table «s6/gep/$».row.c = «s6/gep/$».nomm := by kernel_rfl

/-- **The first fact of `s6/gep/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/gep/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/gep/$».row.k x) :
    minkR lib gul t x (store.env «s6/gep/$».row.f) = nommG lib gul t x «s6/gep/$».nomm :=
  «s6/gep/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/gep/$».row_at row0_checked gul t hx

/-- the formula of row 0: s6/gep/$ -/
noncomputable def formula0 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) x629))

@[link_gen] theorem bell0_formula : (bellAt store table 0).fol = formula0 := by kernel_rfl

/-- the formula of row 70: s15/rsh/$ -/
noncomputable def formula70 : Noun := Pill.rsh.battery

@[link_gen] theorem bell70_formula : (bellAt store table 70).fol = formula70 := by kernel_rfl

/-- the formula of row 71: s15/dis/$ -/
noncomputable def formula71 : Noun := Pill.dis.battery

@[link_gen] theorem bell71_formula : (bellAt store table 71).fol = formula71 := by kernel_rfl

/-- the formula of row 72: s15/con/$ -/
noncomputable def formula72 : Noun := Pill.con.battery

@[link_gen] theorem bell72_formula : (bellAt store table 72).fol = formula72 := by kernel_rfl

/-- the formula of row 73: s16/dec/$ -/
noncomputable def formula73 : Noun := Pill.dec.battery

@[link_gen] theorem bell73_formula : (bellAt store table 73).fol = formula73 := by kernel_rfl

/-- the formula of row 74: s16/lth/$ -/
noncomputable def formula74 : Noun := Pill.lth.battery

@[link_gen] theorem bell74_formula : (bellAt store table 74).fol = formula74 := by kernel_rfl

/-- the formula of row 75: s15/met/$ -/
noncomputable def formula75 : Noun := Pill.met.battery

@[link_gen] theorem bell75_formula : (bellAt store table 75).fol = formula75 := by kernel_rfl

/-- the formula of row 76: s15/bex/$ -/
noncomputable def formula76 : Noun := Pill.bex.battery

@[link_gen] theorem bell76_formula : (bellAt store table 76).fol = formula76 := by kernel_rfl

/-- the formula of row 77: s16/sub/$ -/
noncomputable def formula77 : Noun := Pill.sub.battery

@[link_gen] theorem bell77_formula : (bellAt store table 77).fol = formula77 := by kernel_rfl

/-- The row of `s6/comp/$/soft-look/$`. -/
noncomputable abbrev «s6/comp/$/soft-look/$».row : Row := row1

theorem «s6/comp/$/soft-look/$».row_at : table.get 1 = some «s6/comp/$/soft-look/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-look/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-look/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 50)) (Nomm.n1 (A 0)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 29) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (A 15)) (C (A 0) (C (A 0) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C x630 (C (A 9) (C (A 2) (C (A 0) (A 1))))))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7105633) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) x61)) (Nomm.n0 1)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 78).fol) (some (Prod.mk (bellAt store table 78) none))))))

theorem «s6/comp/$/soft-look/$».nomm_eq : nommOf store table «s6/comp/$/soft-look/$».row.c = «s6/comp/$/soft-look/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-look/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-look/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-look/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-look/$».row.f) = nommG lib gul t x «s6/comp/$/soft-look/$».nomm :=
  «s6/comp/$/soft-look/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-look/$».row_at row1_checked gul t hx

/-- the formula of row 1: s6/comp/$/soft-look/$ -/
noncomputable def formula1 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 50)))) (C (C (A 1) (A 0)) (C (A 8) x631))))

@[link_gen] theorem bell1_formula : (bellAt store table 1).fol = formula1 := by kernel_rfl

/-- the formula of row 78: None -/
noncomputable def formula78 : Noun := (C (A 8) (C x630 (C (A 9) (C (A 2) (C (A 0) (A 1))))))

@[link_gen] theorem bell78_formula : (bellAt store table 78).fol = formula78 := by kernel_rfl

/-- The row of `s6/comp/$/soft-rel/$`. -/
noncomputable abbrev «s6/comp/$/soft-rel/$».row : Row := row2

theorem «s6/comp/$/soft-rel/$».row_at : table.get 2 = some «s6/comp/$/soft-rel/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-rel/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-rel/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 24)) (Nomm.n1 (C (A 0) (A 1))) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) x629))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 29) (Nomm.n0 57)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) none))))) (Nomm.n0 1)) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 2)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) x629))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 121) (Nomm.n0 61)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 0).fol) (some (Prod.mk (bellAt store table 0) none))))) (Nomm.n0 1)) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 2)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (C (A 0) (A 1))) (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 33554431) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.peg.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6776176) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 248) (Nomm.n0 13)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 79).fol) (some (Prod.mk (bellAt store table 79) none))))) (Nomm.n1 (A 1))))) (Nomm.cons (Nomm.n0 56) (Nomm.n0 5)))))

theorem «s6/comp/$/soft-rel/$».nomm_eq : nommOf store table «s6/comp/$/soft-rel/$».row.c = «s6/comp/$/soft-rel/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-rel/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-rel/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-rel/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-rel/$».row.f) = nommG lib gul t x «s6/comp/$/soft-rel/$».nomm :=
  «s6/comp/$/soft-rel/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-rel/$».row_at row2_checked gul t hx

/-- the formula of row 2: s6/comp/$/soft-rel/$ -/
noncomputable def formula2 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 24)))) (C (C (A 1) (C (A 0) (A 1))) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 358358) (C (A 0) (A 127)))) Pill.comp.h9e698cb7a10b)) (C (A 6) (C Pill.comp.hea6e60cb1a1d (C (C (A 8) x632) (C (C (A 0) (A 56)) (C (A 0) (A 5)))))))))))

@[link_gen] theorem bell2_formula : (bellAt store table 2).fol = formula2 := by kernel_rfl

/-- the formula of row 79: s16/peg/$ -/
noncomputable def formula79 : Noun := Pill.peg.battery

@[link_gen] theorem bell79_formula : (bellAt store table 79).fol = formula79 := by kernel_rfl

/-- The row of `s6/comp/$/soft-ask/$`. -/
noncomputable abbrev «s6/comp/$/soft-ask/$».row : Row := row3

theorem «s6/comp/$/soft-ask/$».row_at : table.get 3 = some «s6/comp/$/soft-ask/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-ask/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-ask/$».nomm : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n1 (A 1)))) (Nomm.n0 30) n23)

theorem «s6/comp/$/soft-ask/$».nomm_eq : nommOf store table «s6/comp/$/soft-ask/$».row.c = «s6/comp/$/soft-ask/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-ask/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-ask/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-ask/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-ask/$».row.f) = nommG lib gul t x «s6/comp/$/soft-ask/$».nomm :=
  «s6/comp/$/soft-ask/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-ask/$».row_at row3_checked gul t hx

/-- the formula of row 3: s6/comp/$/soft-ask/$ -/
noncomputable def formula3 : Noun := (C (A 6) (C (C (A 9) (C (A 12026) (C (A 0) (A 7)))) (C (C (A 0) (A 30)) (C (A 8) (C Pill.comp.hf19972a198b6 (C (A 8) x634))))))

@[link_gen] theorem bell3_formula : (bellAt store table 3).fol = formula3 := by kernel_rfl

/-- the formula of row 38: None -/
noncomputable def formula38 : Noun := Pill.by.got.battery

@[link_gen] theorem bell38_formula : (bellAt store table 38).fol = formula38 := by kernel_rfl

/-- the formula of row 80: None -/
noncomputable def formula80 : Noun := Pill.by.jab.battery

@[link_gen] theorem bell80_formula : (bellAt store table 80).fol = formula80 := by kernel_rfl

/-- The row of `s6/comp/$/soft-end/$`. -/
noncomputable abbrev «s6/comp/$/soft-end/$».row : Row := row4

theorem «s6/comp/$/soft-end/$».row_at : table.get 4 = some «s6/comp/$/soft-end/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-end/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-end/$».nomm : Nomm := (Nomm.n10 2046 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 64510) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.del.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7103844) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 81).fol) (some (Prod.mk (bellAt store table 81) none))))) (Nomm.n0 30))

theorem «s6/comp/$/soft-end/$».nomm_eq : nommOf store table «s6/comp/$/soft-end/$».row.c = «s6/comp/$/soft-end/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-end/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-end/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-end/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-end/$».row.f) = nommG lib gul t x «s6/comp/$/soft-end/$».nomm :=
  «s6/comp/$/soft-end/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-end/$».row_at row4_checked gul t hx

/-- the formula of row 4: s6/comp/$/soft-end/$ -/
noncomputable def formula4 : Noun := (C (A 10) (C (C (A 2046) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 4194303)))) (C (A 9) (C (A 190) (C (A 10) (C (C (A 6) (C (A 0) (A 64510))) (C (A 0) (A 2)))))))) Pill.comp.hc5808a113229))) (C (A 0) (A 30))))

@[link_gen] theorem bell4_formula : (bellAt store table 4).fol = formula4 := by kernel_rfl

/-- the formula of row 81: None -/
noncomputable def formula81 : Noun := Pill.by.del.battery

@[link_gen] theorem bell81_formula : (bellAt store table 81).fol = formula81 := by kernel_rfl

/-- The row of `s7/need/$`. -/
noncomputable abbrev «s7/need/$».row : Row := row5

theorem «s7/need/$».row_at : table.get 5 = some «s7/need/$».row := by kernel_rfl

/-- The nomm of `s7/need/$`, as the dump has it. -/
noncomputable def «s7/need/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (C (A 1701736302) (A 0)))))

theorem «s7/need/$».nomm_eq : nommOf store table «s7/need/$».row.c = «s7/need/$».nomm := by kernel_rfl

/-- **The first fact of `s7/need/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s7/need/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s7/need/$».row.k x) :
    minkR lib gul t x (store.env «s7/need/$».row.f) = nommG lib gul t x «s7/need/$».nomm :=
  «s7/need/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s7/need/$».row_at row5_checked gul t hx

/-- the formula of row 5: s7/need/$ -/
noncomputable def formula5 : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 12))) (C (C Pill.nh6820e7c569be (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 380) (C (A 0) (A 1)))))) Pill.comp.h71fd9e0501bb))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1752461154)) (C (A 0) (A 12)))) x636))))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell5_formula : (bellAt store table 5).fol = formula5 := by kernel_rfl

/-- The row of `s7/lazy-way/$`. -/
noncomputable abbrev «s7/lazy-way/$».row : Row := row6

theorem «s7/lazy-way/$».row_at : table.get 6 = some «s7/lazy-way/$».row := by kernel_rfl

/-- The nomm of `s7/lazy-way/$`, as the dump has it. -/
noncomputable def «s7/lazy-way/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 65535) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.nh0475cec5e96d) (Nomm.n0 1))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))) (C (A 0) (A 1)))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C Pill.nhb92b2d961ad2 Pill.nhfd6996aab79b) Pill.comp.hbc3df32630ef))) (Nomm.n0 1)))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))) (Nomm.n0 1))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n1 (A 0)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 48).fol) (some (Prod.mk (bellAt store table 48) none))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 2)) (Nomm.n0 1)) (Nomm.n0 6)))

theorem «s7/lazy-way/$».nomm_eq : nommOf store table «s7/lazy-way/$».row.c = «s7/lazy-way/$».nomm := by kernel_rfl

/-- **The first fact of `s7/lazy-way/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s7/lazy-way/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s7/lazy-way/$».row.k x) :
    minkR lib gul t x (store.env «s7/lazy-way/$».row.f) = nommG lib gul t x «s7/lazy-way/$».nomm :=
  «s7/lazy-way/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s7/lazy-way/$».row_at row6_checked gul t hx

/-- the formula of row 6: s7/lazy-way/$ -/
noncomputable def formula6 : Noun := (C (A 8) (C (C (A 8) (C (C (A 7) x637) Pill.comp.hc5808a113229)) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell6_formula : (bellAt store table 6).fol = formula6 := by kernel_rfl

/-- the formula of row 48: None -/
noncomputable def formula48 : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell48_formula : (bellAt store table 48).fol = formula48 := by kernel_rfl

/-- The row of `s15/set/$/^0/$#1`. -/
noncomputable abbrev «s15/set/$/^0/$#1».row : Row := row7

theorem «s15/set/$/^0/$#1».row_at : table.get 7 = some «s15/set/$/^0/$#1».row := by kernel_rfl

/-- The nomm of `s15/set/$/^0/$#1`, as the dump has it. -/
noncomputable def «s15/set/$/^0/$#1».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.nh0475cec5e96d) (Nomm.n0 1))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 x638) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nh440d90677668 (C (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h718d5d81c994)) (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h33e37faac32a)))) Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))) (Nomm.n0 1))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n1 (A 0)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 47).fol) (some (Prod.mk (bellAt store table 47) none))))) (Nomm.n0 1)) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 127)))) (C (A 9) (C (A 380) (C (A 10) (C (C (A 6) (C (A 0) (A 14))) (C (A 0) (A 2)))))))))))) (Nomm.n0 1)))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 6) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 43).fol) (some (Prod.mk (bellAt store table 43) none))))) (Nomm.n0 2) (Nomm.n0 0))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 2)) (Nomm.n0 1)) (Nomm.n0 6)))

theorem «s15/set/$/^0/$#1».nomm_eq : nommOf store table «s15/set/$/^0/$#1».row.c = «s15/set/$/^0/$#1».nomm := by kernel_rfl

/-- **The first fact of `s15/set/$/^0/$#1`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s15/set/$/^0/$#1».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s15/set/$/^0/$#1».row.k x) :
    minkR lib gul t x (store.env «s15/set/$/^0/$#1».row.f) = nommG lib gul t x «s15/set/$/^0/$#1».nomm :=
  «s15/set/$/^0/$#1».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s15/set/$/^0/$#1».row_at row7_checked gul t hx

/-- the formula of row 7: s15/set/$/^0/$#1 -/
noncomputable def formula7 : Noun := (C (A 8) (C (C (A 8) (C Pill.nh00482bf2b034 (C (A 6) (C (C (A 8) (C x639 Pill.comp.hfccb6ab58cc1)) (C (C (A 0) (A 2)) (C (A 0) (A 0))))))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell7_formula : (bellAt store table 7).fol = formula7 := by kernel_rfl

/-- the formula of row 43: None -/
noncomputable def formula43 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 127)))) (C (A 9) (C (A 380) (C (A 10) (C (C (A 6) (C (A 0) (A 14))) (C (A 0) (A 2)))))))))))

@[link_gen] theorem bell43_formula : (bellAt store table 43).fol = formula43 := by kernel_rfl

/-- the formula of row 47: None -/
noncomputable def formula47 : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nh440d90677668 (C (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h718d5d81c994)) (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h33e37faac32a)))) Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell47_formula : (bellAt store table 47).fol = formula47 := by kernel_rfl

end Gen.WalkKern
end Link
end Formalization
