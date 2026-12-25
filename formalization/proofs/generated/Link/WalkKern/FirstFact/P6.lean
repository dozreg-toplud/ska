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

/-- The row of `row94/`. -/
noncomputable abbrev «row94/».row : Row := row94

theorem «row94/».row_at : table.get 94 = some «row94/».row := by kernel_rfl

/-- The nomm of `row94/`, as the dump has it. -/
noncomputable def «row94/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n0 14) (Nomm.n0 248)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 505) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 6))))) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.gor.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7499623) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 30) (Nomm.n0 504)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 116).fol) (some (Prod.mk (bellAt store table 116) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.n10 62 (Nomm.n0 250) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 94).fol) (some (Prod.mk (bellAt store table 94) (Prod.mk none Sock.dunno))))) (Nomm.n7 (Nomm.n10 62 (Nomm.n0 251) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 94).fol) (some (Prod.mk (bellAt store table 94) (Prod.mk none Sock.dunno))))))))

theorem «row94/».nomm_eq : nommOf store table «row94/».row.c = «row94/».nomm := by kernel_rfl

/-- **The first fact of `row94/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row94/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row94/».row.k x) :
    minkR lib gul t x (store.env «row94/».row.f) = nommG lib gul t x «row94/».nomm :=
  «row94/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row94/».row_at row94_checked gul t hx

/-- the formula of row 94: None -/
noncomputable def formula94 : Noun := Pill.by.get.loop

@[link_gen] theorem bell94_formula : (bellAt store table 94).fol = formula94 := by kernel_rfl

/-- the formula of row 116: s15/gor/$ -/
noncomputable def formula116 : Noun := Pill.gor.battery

@[link_gen] theorem bell116_formula : (bellAt store table 116).fol = formula116 := by kernel_rfl

/-- The row of `row96/`. -/
noncomputable abbrev «row96/».row : Row := row96

theorem «row96/».row_at : table.get 96 = some «row96/».row := by kernel_rfl

/-- The nomm of `row96/`, as the dump has it. -/
noncomputable def «row96/».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) n194)

theorem «row96/».nomm_eq : nommOf store table «row96/».row.c = «row96/».nomm := by kernel_rfl

/-- **The first fact of `row96/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row96/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row96/».row.k x) :
    minkR lib gul t x (store.env «row96/».row.f) = nommG lib gul t x «row96/».nomm :=
  «row96/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row96/».row_at row96_checked gul t hx

/-- the formula of row 63: s6/need-to-ordered/$ -/
noncomputable def formula63 : Noun := (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) (C (A 7) (C (C (A 0) (A 1)) (C (A 6) x705)))))

@[link_gen] theorem bell63_formula : (bellAt store table 63).fol = formula63 := by kernel_rfl

/-- the formula of row 96: None -/
noncomputable def formula96 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 6) x705)))

@[link_gen] theorem bell96_formula : (bellAt store table 96).fol = formula96 := by kernel_rfl

/-- The row of `row109/`. -/
noncomputable abbrev «row109/».row : Row := row109

theorem «row109/».row_at : table.get 109 = some «row109/».row := by kernel_rfl

/-- The nomm of `row109/`, as the dump has it. -/
noncomputable def «row109/».nomm : Nomm := (Nomm.cons (Nomm.n1 (A 1717658988)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (C (A 100) (C (A 101) (C (A 99) (C (A 114) (C (A 101) (C (A 109) (C (A 101) (C (A 110) Pill.nh02e203a0db7f)))))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n1 (C (A 100) (C (A 101) (C (A 99) (C (A 114) (C (A 101) (C (A 109) (C (A 101) (C (A 110) Pill.nh02e203a0db7f))))))))))))))

theorem «row109/».nomm_eq : nommOf store table «row109/».row.c = «row109/».nomm := by kernel_rfl

/-- **The first fact of `row109/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row109/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row109/».row.k x) :
    minkR lib gul t x (store.env «row109/».row.f) = nommG lib gul t x «row109/».nomm :=
  «row109/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row109/».row_at row109_checked gul t hx

/-- the formula of row 109: None -/
noncomputable def formula109 : Noun := (C (C (A 1) (A 1717658988)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 1) (C (A 1) (C (A 100) (C (A 101) (C (A 99) (C (A 114) (C (A 101) (C (A 109) (C (A 101) (C (A 110) Pill.nh02e203a0db7f)))))))))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))

@[link_gen] theorem bell109_formula : (bellAt store table 109).fol = formula109 := by kernel_rfl

/-- The row of `row112/`. -/
noncomputable abbrev «row112/».row : Row := row112

theorem «row112/».row_at : table.get 112 = some «row112/».row := by kernel_rfl

/-- The nomm of `row112/`, as the dump has it. -/
noncomputable def «row112/».nomm : Nomm := (Nomm.cons (Nomm.n1 (A 1717658988)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1) (C (A 115) (C (A 117) (C (A 98) (C (A 116) (C (A 114) (C (A 97) (C (A 99) Pill.nh02e203a0db7f))))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 1) (Nomm.n1 (C (A 115) (C (A 117) (C (A 98) (C (A 116) (C (A 114) (C (A 97) (C (A 99) Pill.nh02e203a0db7f)))))))))))))

theorem «row112/».nomm_eq : nommOf store table «row112/».row.c = «row112/».nomm := by kernel_rfl

/-- **The first fact of `row112/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row112/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row112/».row.k x) :
    minkR lib gul t x (store.env «row112/».row.f) = nommG lib gul t x «row112/».nomm :=
  «row112/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row112/».row_at row112_checked gul t hx

/-- the formula of row 112: None -/
noncomputable def formula112 : Noun := (C (C (A 1) (A 1717658988)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 1) (C (A 1) (C (A 115) (C (A 117) (C (A 98) (C (A 116) (C (A 114) (C (A 97) (C (A 99) Pill.nh02e203a0db7f))))))))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))

@[link_gen] theorem bell112_formula : (bellAt store table 112).fol = formula112 := by kernel_rfl

/-- The row of `row113/`. -/
noncomputable abbrev «row113/».row : Row := row113

theorem «row113/».row_at : table.get 113 = some «row113/».row := by kernel_rfl

/-- The nomm of `row113/`, as the dump has it. -/
noncomputable def «row113/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n0 14) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 252) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 132).fol) (some (Prod.mk (bellAt store table 132) (Prod.mk none Sock.dunno)))))) (Nomm.n6 (Nomm.n7 (Nomm.n10 62 (Nomm.n0 250) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 113).fol) (some (Prod.mk (bellAt store table 113) (Prod.mk none Sock.dunno))))) (Nomm.n6 (Nomm.n7 (Nomm.n10 62 (Nomm.n0 251) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 113).fol) (some (Prod.mk (bellAt store table 113) (Prod.mk none Sock.dunno))))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))))

theorem «row113/».nomm_eq : nommOf store table «row113/».row.c = «row113/».nomm := by kernel_rfl

/-- **The first fact of `row113/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row113/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row113/».row.k x) :
    minkR lib gul t x (store.env «row113/».row.f) = nommG lib gul t x «row113/».nomm :=
  «row113/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row113/».row_at row113_checked gul t hx

/-- the formula of row 132: s6/comp/$/soft-look/$/^0/$ -/
noncomputable def formula132 : Noun := (C (A 8) x61)

@[link_gen] theorem bell132_formula : (bellAt store table 132).fol = formula132 := by kernel_rfl

/-- The row of `row117/`. -/
noncomputable abbrev «row117/».row : Row := row117

theorem «row117/».row_at : table.get 117 = some «row117/».row := by kernel_rfl

/-- The nomm of `row117/`, as the dump has it. -/
noncomputable def «row117/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n0 14) (Nomm.n0 248)) (Nomm.n7 (Nomm.cons (Nomm.n1 Pill.by.del.loop0) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 135).fol) (some (Prod.mk (bellAt store table 135) (Prod.mk none Sock.dunno)))))) (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.gor.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7499623) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 30) (Nomm.n0 504)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 116).fol) (some (Prod.mk (bellAt store table 116) (Prod.mk none Sock.dunno)))))) (Nomm.n10 6 (Nomm.n7 (Nomm.n10 62 (Nomm.n0 250) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 117).fol) (some (Prod.mk (bellAt store table 117) (Prod.mk none Sock.dunno))))) (Nomm.n0 62)) (Nomm.n10 7 (Nomm.n7 (Nomm.n10 62 (Nomm.n0 251) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 117).fol) (some (Prod.mk (bellAt store table 117) (Prod.mk none Sock.dunno))))) (Nomm.n0 62)))))

theorem «row117/».nomm_eq : nommOf store table «row117/».row.c = «row117/».nomm := by kernel_rfl

/-- **The first fact of `row117/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row117/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row117/».row.k x) :
    minkR lib gul t x (store.env «row117/».row.f) = nommG lib gul t x «row117/».nomm :=
  «row117/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row117/».row_at row117_checked gul t hx

/-- the formula of row 117: None -/
noncomputable def formula117 : Noun := Pill.by.del.loop1

@[link_gen] theorem bell117_formula : (bellAt store table 117).fol = formula117 := by kernel_rfl

/-- the formula of row 135: None -/
noncomputable def formula135 : Noun := Pill.by.del.loop0

@[link_gen] theorem bell135_formula : (bellAt store table 135).fol = formula135 := by kernel_rfl

/-- The row of `row119/`. -/
noncomputable abbrev «row119/».row : Row := row119

theorem «row119/».row_at : table.get 119 = some «row119/».row := by kernel_rfl

/-- The nomm of `row119/`, as the dump has it. -/
noncomputable def «row119/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 62)) (Nomm.cons (Nomm.cons (Nomm.n0 28) (Nomm.n0 29)) (Nomm.n1 (C (A 0) (A 0)))) n201)

theorem «row119/».nomm_eq : nommOf store table «row119/».row.c = «row119/».nomm := by kernel_rfl

/-- **The first fact of `row119/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row119/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row119/».row.k x) :
    minkR lib gul t x (store.env «row119/».row.f) = nommG lib gul t x «row119/».nomm :=
  «row119/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row119/».row_at row119_checked gul t hx

/-- the formula of row 119: None -/
noncomputable def formula119 : Noun := Pill.by.put.loop

@[link_gen] theorem bell119_formula : (bellAt store table 119).fol = formula119 := by kernel_rfl

/-- the formula of row 136: s15/mor/$ -/
noncomputable def formula136 : Noun := Pill.mor.battery

@[link_gen] theorem bell136_formula : (bellAt store table 136).fol = formula136 := by kernel_rfl

/-- The row of `row126/`. -/
noncomputable abbrev «row126/».row : Row := row126

theorem «row126/».row_at : table.get 126 = some «row126/».row := by kernel_rfl

/-- The nomm of `row126/`, as the dump has it. -/
noncomputable def «row126/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 14)) (Nomm.n0 62) (Nomm.n7 (Nomm.n10 62 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.put.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7632240) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 120) (Nomm.n0 121)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 39).fol) (some (Prod.mk (bellAt store table 39) (Prod.mk none Sock.dunno)))))) (Nomm.n10 14 (Nomm.n0 29) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 126).fol) (some (Prod.mk (bellAt store table 126) (Prod.mk none Sock.dunno))))))

theorem «row126/».nomm_eq : nommOf store table «row126/».row.c = «row126/».nomm := by kernel_rfl

/-- **The first fact of `row126/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row126/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row126/».row.k x) :
    minkR lib gul t x (store.env «row126/».row.f) = nommG lib gul t x «row126/».nomm :=
  «row126/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row126/».row_at row126_checked gul t hx

/-- the formula of row 126: None -/
noncomputable def formula126 : Noun := Pill.by.gas.loop

@[link_gen] theorem bell126_formula : (bellAt store table 126).fol = formula126 := by kernel_rfl

end Gen.WalkKern
end Link
end Formalization
