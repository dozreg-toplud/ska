import proofs.generated.Link.Ev.FirstFact.Defs

/-
The first fact of some arms of this table (`ARM.runs_nomm`): `+mink` on the arm's formula in the pill returns what the
Lean evaluator of nomm returns on the arm's nomm.  It follows from the row's check by the theorem of the checker.
Arms: s8/ev/last/$ s15/xeb/$ s8/ev/bat/$ s8/ev/built/$/^0/$+ s8/ev/built/$ s8/ev/get/$ s8/ev/has/$/^0/$+ s8/ev/has/$ s8/ev/slot/$/^0/$+ s8/ev/slot/$ s8/ev/shape/$ s8/ev/wide/$/^0/$+ s8/ev/wide/$ s8/ev/edit/$/^0/$+ s8/ev/edit/$ s8/chain-cape/$/^0/$/^0/$+ s8/chain-cape/$/^0/$+ s8/chain-cape/$+ s8/ev/code/$/^0/$+ s8/ev/code/$+ s8/ev/real/$ s8/ev/flag/$ s8/ev/cell/$ s8/ev/firm/$/^0/$+ s8/ev/firm/$ s8/ev/pure/$ s8/ev/jet/$/^0/$+ s8/ev/jet/$/^1/$+ s8/ev/jet/$+ s8/ev/peak/$ s8/ev/sock-of/$+ s8/ev/spring-of/$+ s8/ev-bat/$ s8/ev/go/$+ s8/ev/eval/$+ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.Ev

open Nock

open SkaModel

/-- The row of `s8/ev/firm/$`. -/
noncomputable abbrev «s8/ev/firm/$».row : Row := row24

theorem «s8/ev/firm/$».row_at : table.get 24 = some «s8/ev/firm/$».row := by kernel_rfl

/-- The nomm of `s8/ev/firm/$`, as the dump has it. -/
noncomputable def «s8/ev/firm/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 131071) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 959) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 61).fol) (some (Prod.mk (bellAt store table 61) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 58) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) x449)) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 23).fol) (some (Prod.mk (bellAt store table 23) (Prod.mk none Sock.dunno))))))))

theorem «s8/ev/firm/$».nomm_eq : nommOf store table «s8/ev/firm/$».row.c = «s8/ev/firm/$».nomm := by kernel_rfl

/-- **The first fact of `s8/ev/firm/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/ev/firm/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/ev/firm/$».row.k x) :
    minkR lib gul t x (store.env «s8/ev/firm/$».row.f) = nommG lib gul t x «s8/ev/firm/$».nomm :=
  «s8/ev/firm/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/ev/firm/$».row_at row24_checked gul t hx

/-- the formula of row 24: s8/ev/firm/$ -/
noncomputable def formula24 : Noun := (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 131071)))) (C (A 9) (C (A 186) (C (A 10) (C (C (A 6) (C (A 0) (A 959))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 0) (A 58)) (C (A 8) (C (C (A 1) (C (A 6) x449)) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))))

@[link_gen] theorem bell24_formula : (bellAt store table 24).fol = formula24 := by kernel_rfl

/-- The row of `s8/ev/pure/$`. -/
noncomputable abbrev «s8/ev/pure/$».row : Row := row25

theorem «s8/ev/pure/$».row_at : table.get 25 = some «s8/ev/pure/$».row := by kernel_rfl

/-- The nomm of `s8/ev/pure/$`, as the dump has it. -/
noncomputable def «s8/ev/pure/$».nomm : Nomm := (Nomm.n6 n145 n146 (Nomm.n1 (A 1)))

theorem «s8/ev/pure/$».nomm_eq : nommOf store table «s8/ev/pure/$».row.c = «s8/ev/pure/$».nomm := by kernel_rfl

/-- **The first fact of `s8/ev/pure/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/ev/pure/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/ev/pure/$».row.k x) :
    minkR lib gul t x (store.env «s8/ev/pure/$».row.f) = nommG lib gul t x «s8/ev/pure/$».nomm :=
  «s8/ev/pure/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/ev/pure/$».row_at row25_checked gul t hx

/-- the formula of row 25: s8/ev/pure/$ -/
noncomputable def formula25 : Noun := (C (A 6) x451)

@[link_gen] theorem bell25_formula : (bellAt store table 25).fol = formula25 := by kernel_rfl

/-- the formula of row 39: None -/
noncomputable def formula39 : Noun := Pill.by.get.battery

@[link_gen] theorem bell39_formula : (bellAt store table 39).fol = formula39 := by kernel_rfl

/-- The row of `s8/ev/jet/$/^0/$`. -/
noncomputable abbrev «s8/ev/jet/$/^0/$».row : Row := row26

theorem «s8/ev/jet/$/^0/$».row_at : table.get 26 = some «s8/ev/jet/$/^0/$».row := by kernel_rfl

/-- The nomm of `s8/ev/jet/$/^0/$`, as the dump has it. -/
noncomputable def «s8/ev/jet/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1801678701)) (Nomm.n0 12)) (Nomm.n1 (A 0)) (Nomm.n5 (Nomm.n1 (A 1802398061)) (Nomm.n0 12))) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 16777215) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 65526) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.has.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7561576) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n0 6) (Nomm.n0 4090))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 36).fol) (some (Prod.mk (bellAt store table 36) (Prod.mk none Sock.dunno)))))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))

theorem «s8/ev/jet/$/^0/$».nomm_eq : nommOf store table «s8/ev/jet/$/^0/$».row.c = «s8/ev/jet/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s8/ev/jet/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/ev/jet/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/ev/jet/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s8/ev/jet/$/^0/$».row.f) = nommG lib gul t x «s8/ev/jet/$/^0/$».nomm :=
  «s8/ev/jet/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/ev/jet/$/^0/$».row_at row26_checked gul t hx

/-- the formula of row 26: s8/ev/jet/$/^0/$ -/
noncomputable def formula26 : Noun := (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1801678701)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 5) (C (C (A 1) (A 1802398061)) (C (A 0) (A 12))))))) (C (C (A 6) x452) (C (A 1) (A 1))))) (C (A 1) (A 1)))))

@[link_gen] theorem bell26_formula : (bellAt store table 26).fol = formula26 := by kernel_rfl

/-- The row of `s8/ev/jet/$/^1/$`. -/
noncomputable abbrev «s8/ev/jet/$/^1/$».row : Row := row27

theorem «s8/ev/jet/$/^1/$».row_at : table.get 27 = some «s8/ev/jet/$/^1/$».row := by kernel_rfl

/-- The nomm of `s8/ev/jet/$/^1/$`, as the dump has it. -/
noncomputable def «s8/ev/jet/$/^1/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1023) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) x451)) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 14) (Nomm.n0 8186)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 25).fol) (some (Prod.mk (bellAt store table 25) (Prod.mk none Sock.dunno))))))

theorem «s8/ev/jet/$/^1/$».nomm_eq : nommOf store table «s8/ev/jet/$/^1/$».row.c = «s8/ev/jet/$/^1/$».nomm := by kernel_rfl

/-- **The first fact of `s8/ev/jet/$/^1/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/ev/jet/$/^1/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/ev/jet/$/^1/$».row.k x) :
    minkR lib gul t x (store.env «s8/ev/jet/$/^1/$».row.f) = nommG lib gul t x «s8/ev/jet/$/^1/$».nomm :=
  «s8/ev/jet/$/^1/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/ev/jet/$/^1/$».row_at row27_checked gul t hx

/-- the formula of row 27: s8/ev/jet/$/^1/$ -/
noncomputable def formula27 : Noun := (C (A 8) (C (C (A 9) (C (A 1370) (C (A 0) (A 1023)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 14)) (C (A 0) (A 8186)))) (C (A 0) (A 2))))))))

@[link_gen] theorem bell27_formula : (bellAt store table 27).fol = formula27 := by kernel_rfl

/-- The row of `s8/ev/jet/$`. -/
noncomputable abbrev «s8/ev/jet/$».row : Row := row28

theorem «s8/ev/jet/$».row_at : table.get 28 = some «s8/ev/jet/$».row := by kernel_rfl

/-- The nomm of `s8/ev/jet/$`, as the dump has it. -/
noncomputable def «s8/ev/jet/$».nomm : Nomm := (Nomm.n7 n150 n179)

theorem «s8/ev/jet/$».nomm_eq : nommOf store table «s8/ev/jet/$».row.c = «s8/ev/jet/$».nomm := by kernel_rfl

/-- **The first fact of `s8/ev/jet/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/ev/jet/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/ev/jet/$».row.k x) :
    minkR lib gul t x (store.env «s8/ev/jet/$».row.f) = nommG lib gul t x «s8/ev/jet/$».nomm :=
  «s8/ev/jet/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/ev/jet/$».row_at row28_checked gul t hx

/-- the formula of row 28: s8/ev/jet/$ -/
noncomputable def formula28 : Noun := (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 5598) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 2)))) (C (A 0) (A 59))))) (C (A 0) (A 2)))))))) (C (A 6) (C Pill.comp.hea6e60cb1a1d (C (C (C (A 1) (A 1)) (C (A 0) (A 118))) x454)))))

@[link_gen] theorem bell28_formula : (bellAt store table 28).fol = formula28 := by kernel_rfl

/-- the formula of row 67: s15/lien/$ -/
noncomputable def formula67 : Noun := Pill.lien.battery

@[link_gen] theorem bell67_formula : (bellAt store table 67).fol = formula67 := by kernel_rfl

/-- the formula of row 68: s15/skim/$ -/
noncomputable def formula68 : Noun := Pill.skim.battery

@[link_gen] theorem bell68_formula : (bellAt store table 68).fol = formula68 := by kernel_rfl

/-- the formula of row 69: s15/skim/$ -/
noncomputable def formula69 : Noun := Pill.skim.battery

@[link_gen] theorem bell69_formula : (bellAt store table 69).fol = formula69 := by kernel_rfl

/-- the formula of row 70: s8/ev-safe/$ -/
noncomputable def formula70 : Noun := (C (A 8) (C (C (A 9) (C (A 24575) (C (A 0) (A 7)))) (C (A 8) x347)))

@[link_gen] theorem bell70_formula : (bellAt store table 70).fol = formula70 := by kernel_rfl

/-- the formula of row 71: s8/ev/call/$ -/
noncomputable def formula71 : Noun := (C (A 2) (C (C (A 0) (A 12)) (C (C (A 1) (A 9)) (C (C (A 0) (A 27)) (C (A 1) (C (A 0) (A 1)))))))

@[link_gen] theorem bell71_formula : (bellAt store table 71).fol = formula71 := by kernel_rfl

/-- The row of `s8/ev/peak/$`. -/
noncomputable abbrev «s8/ev/peak/$».row : Row := row29

theorem «s8/ev/peak/$».row_at : table.get 29 = some «s8/ev/peak/$».row := by kernel_rfl

/-- The nomm of `s8/ev/peak/$`, as the dump has it. -/
noncomputable def «s8/ev/peak/$».nomm : Nomm := (Nomm.n7 n182 n190)

theorem «s8/ev/peak/$».nomm_eq : nommOf store table «s8/ev/peak/$».row.c = «s8/ev/peak/$».nomm := by kernel_rfl

/-- **The first fact of `s8/ev/peak/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/ev/peak/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/ev/peak/$».row.k x) :
    minkR lib gul t x (store.env «s8/ev/peak/$».row.f) = nommG lib gul t x «s8/ev/peak/$».nomm :=
  «s8/ev/peak/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/ev/peak/$».row_at row29_checked gul t hx

/-- the formula of row 29: s8/ev/peak/$ -/
noncomputable def formula29 : Noun := (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 5598) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (C (A 114) (A 1))))) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 2)))) (C (A 0) (A 29))))) (C (A 0) (A 2)))))))) x458))

@[link_gen] theorem bell29_formula : (bellAt store table 29).fol = formula29 := by kernel_rfl

/-- The row of `s8/ev/sock-of/$`. -/
noncomputable abbrev «s8/ev/sock-of/$».row : Row := row30

theorem «s8/ev/sock-of/$».row_at : table.get 30 = some «s8/ev/sock-of/$».row := by kernel_rfl

/-- The nomm of `s8/ev/sock-of/$`, as the dump has it. -/
noncomputable def «s8/ev/sock-of/$».nomm : Nomm := (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 107)) (C (A 0) (A 12)))) (C (C (C (A 1) (A 0)) (C (A 0) (A 13))) (C (A 6) x459))))) (some (Prod.mk (bellAt store table 41) (Prod.mk (some (A 0)) Sock.dunno))))

theorem «s8/ev/sock-of/$».nomm_eq : nommOf store table «s8/ev/sock-of/$».row.c = «s8/ev/sock-of/$».nomm := by kernel_rfl

/-- **The first fact of `s8/ev/sock-of/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/ev/sock-of/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/ev/sock-of/$».row.k x) :
    minkR lib gul t x (store.env «s8/ev/sock-of/$».row.f) = nommG lib gul t x «s8/ev/sock-of/$».nomm :=
  «s8/ev/sock-of/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/ev/sock-of/$».row_at row30_checked gul t hx

/-- the formula of row 30: s8/ev/sock-of/$ -/
noncomputable def formula30 : Noun := (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 107)) (C (A 0) (A 12)))) (C (C (C (A 1) (A 0)) (C (A 0) (A 13))) (C (A 6) x459))))))

@[link_gen] theorem bell30_formula : (bellAt store table 30).fol = formula30 := by kernel_rfl

/-- the formula of row 41: None -/
noncomputable def formula41 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 107)) (C (A 0) (A 12)))) (C (C (C (A 1) (A 0)) (C (A 0) (A 13))) (C (A 6) x459))))

@[link_gen] theorem bell41_formula : (bellAt store table 41).fol = formula41 := by kernel_rfl

/-- The row of `s8/ev/spring-of/$`. -/
noncomputable abbrev «s8/ev/spring-of/$».row : Row := row31

theorem «s8/ev/spring-of/$».row_at : table.get 31 = some «s8/ev/spring-of/$».row := by kernel_rfl

/-- The nomm of `s8/ev/spring-of/$`, as the dump has it. -/
noncomputable def «s8/ev/spring-of/$».nomm : Nomm := (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 107)) (C (A 0) (A 12)))) x460))) (some (Prod.mk (bellAt store table 40) (Prod.mk (some (A 0)) Sock.dunno))))

theorem «s8/ev/spring-of/$».nomm_eq : nommOf store table «s8/ev/spring-of/$».row.c = «s8/ev/spring-of/$».nomm := by kernel_rfl

/-- **The first fact of `s8/ev/spring-of/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s8/ev/spring-of/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/ev/spring-of/$».row.k x) :
    minkR lib gul t x (store.env «s8/ev/spring-of/$».row.f) = nommG lib gul t x «s8/ev/spring-of/$».nomm :=
  «s8/ev/spring-of/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s8/ev/spring-of/$».row_at row31_checked gul t hx

/-- the formula of row 31: s8/ev/spring-of/$ -/
noncomputable def formula31 : Noun := (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 107)) (C (A 0) (A 12)))) x460))))

@[link_gen] theorem bell31_formula : (bellAt store table 31).fol = formula31 := by kernel_rfl

/-- the formula of row 40: None -/
noncomputable def formula40 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 107)) (C (A 0) (A 12)))) x460))

@[link_gen] theorem bell40_formula : (bellAt store table 40).fol = formula40 := by kernel_rfl

end Gen.Ev
end Link
end Formalization
