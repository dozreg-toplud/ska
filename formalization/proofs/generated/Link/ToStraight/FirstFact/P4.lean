import proofs.generated.Link.ToStraight.FirstFact.Defs

/-
The first fact of some arms of this table (`ARM.runs_nomm`): `+mink` on the arm's formula in the pill returns what the
Lean evaluator of nomm returns on the arm's nomm.  It follows from the row's check by the theorem of the checker.
Arms: s6/comp/$/to-straight/$/^3/rer/$ s6/comp/$/to-straight/$/^3/chase/$/^0/$ s6/comp/$/to-straight/$/^3/chase/$ s6/comp/$/to-straight/$/^3/rewrite-par/$/^0/$ s6/comp/$/to-straight/$/^3/rewrite-par/$+ s6/comp/$/to-straight/$/^3/rewrite-args/$/^gate/$ s6/comp/$/to-straight/$/^3/rewrite-args/$+ s6/comp/$/to-straight/$/^3/rewrite-op/$ s7/pole/$+ s6/comp/$/to-straight/$/^3/rewrite-body/$/^0/$ s6/comp/$/to-straight/$/^3/rewrite-body/$+ s6/comp/$/to-straight/$/^3/rewrite-hop/$ s6/comp/$/to-straight/$/^3/rewrite-jump/$ s6/comp/$/to-straight/$/^3/rewrite-fin/$ s6/comp/$/to-straight/$/^0/$ s6/comp/$/to-straight/$/^1/$ s6/comp/$/to-straight/$/^2/$ s7/map-regs/$/$/^1/$+ s7/map-regs/$/$+ s6/comp/$/to-straight/$/^3/chase-fin/$/^0/$ s6/comp/$/to-straight/$/^3/chase-fin/$+ s6/comp/$/to-straight/$/^3/rewrite-input/$/^0/$ s6/comp/$/to-straight/$/^3/rewrite-input/$+ s6/comp/$/to-straight/$/^3/$/^0/$+ s6/comp/$/to-straight/$/^3/$/^gate/$+ s6/count-args/$ s6/comp/$/flatten-need/$ s7/termin/$+ s7/blob/$+ s15/map/$/^0/$+ s6/comp/$/to-straight/$/^3/$+ s6/comp/$/to-straight/$+ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.ToStraight

open Nock

open SkaModel

/-- The row of `s15/map/$/^0/$#2`. -/
noncomputable abbrev «s15/map/$/^0/$#2».row : Row := row32

theorem «s15/map/$/^0/$#2».row_at : table.get 32 = some «s15/map/$/^0/$#2».row := by kernel_rfl

/-- The nomm of `s15/map/$/^0/$#2`, as the dump has it. -/
noncomputable def «s15/map/$/^0/$#2».nomm : Nomm := (Nomm.n7 n306 (Nomm.n7 (Nomm.cons (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 2)) (Nomm.n0 1)) (Nomm.n0 6)))

theorem «s15/map/$/^0/$#2».nomm_eq : nommOf store table «s15/map/$/^0/$#2».row.c = «s15/map/$/^0/$#2».nomm := by kernel_rfl

/-- **The first fact of `s15/map/$/^0/$#2`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s15/map/$/^0/$#2».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s15/map/$/^0/$#2».row.k x) :
    minkR lib gul t x (store.env «s15/map/$/^0/$#2».row.f) = nommG lib gul t x «s15/map/$/^0/$#2».nomm :=
  «s15/map/$/^0/$#2».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s15/map/$/^0/$#2».row_at row32_checked gul t hx

/-- the formula of row 32: s15/map/$/^0/$#2 -/
noncomputable def formula32 : Noun := (C (A 8) (C (C (A 8) x632) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell32_formula : (bellAt store table 32).fol = formula32 := by kernel_rfl

/-- the formula of row 45: None -/
noncomputable def formula45 : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nh440d90677668 (C (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h718d5d81c994)) (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h33e37faac32a)))) Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell45_formula : (bellAt store table 45).fol = formula45 := by kernel_rfl

/-- The row of `s15/map/$/^0/$#3`. -/
noncomputable abbrev «s15/map/$/^0/$#3».row : Row := row33

theorem «s15/map/$/^0/$#3».row_at : table.get 33 = some «s15/map/$/^0/$#3».row := by kernel_rfl

/-- The nomm of `s15/map/$/^0/$#3`, as the dump has it. -/
noncomputable def «s15/map/$/^0/$#3».nomm : Nomm := (Nomm.n7 n309 (Nomm.n7 (Nomm.cons (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 2)) (Nomm.n0 1)) (Nomm.n0 6)))

theorem «s15/map/$/^0/$#3».nomm_eq : nommOf store table «s15/map/$/^0/$#3».row.c = «s15/map/$/^0/$#3».nomm := by kernel_rfl

/-- **The first fact of `s15/map/$/^0/$#3`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s15/map/$/^0/$#3».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s15/map/$/^0/$#3».row.k x) :
    minkR lib gul t x (store.env «s15/map/$/^0/$#3».row.f) = nommG lib gul t x «s15/map/$/^0/$#3».nomm :=
  «s15/map/$/^0/$#3».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s15/map/$/^0/$#3».row_at row33_checked gul t hx

/-- the formula of row 33: s15/map/$/^0/$#3 -/
noncomputable def formula33 : Noun := (C (A 8) (C (C (A 8) x632) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell33_formula : (bellAt store table 33).fol = formula33 := by kernel_rfl

/-- the formula of row 44: None -/
noncomputable def formula44 : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nh440d90677668 (C (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h718d5d81c994)) (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h33e37faac32a)))) Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell44_formula : (bellAt store table 44).fol = formula44 := by kernel_rfl

/-- The row of `s15/map/$/^0/$#4`. -/
noncomputable abbrev «s15/map/$/^0/$#4».row : Row := row34

theorem «s15/map/$/^0/$#4».row_at : table.get 34 = some «s15/map/$/^0/$#4».row := by kernel_rfl

/-- The nomm of `s15/map/$/^0/$#4`, as the dump has it. -/
noncomputable def «s15/map/$/^0/$#4».nomm : Nomm := (Nomm.n7 n312 (Nomm.n7 (Nomm.cons (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 2)) (Nomm.n0 1)) (Nomm.n0 6)))

theorem «s15/map/$/^0/$#4».nomm_eq : nommOf store table «s15/map/$/^0/$#4».row.c = «s15/map/$/^0/$#4».nomm := by kernel_rfl

/-- **The first fact of `s15/map/$/^0/$#4`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s15/map/$/^0/$#4».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s15/map/$/^0/$#4».row.k x) :
    minkR lib gul t x (store.env «s15/map/$/^0/$#4».row.f) = nommG lib gul t x «s15/map/$/^0/$#4».nomm :=
  «s15/map/$/^0/$#4».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s15/map/$/^0/$#4».row_at row34_checked gul t hx

/-- the formula of row 34: s15/map/$/^0/$#4 -/
noncomputable def formula34 : Noun := (C (A 8) (C (C (A 8) x632) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell34_formula : (bellAt store table 34).fol = formula34 := by kernel_rfl

/-- the formula of row 43: None -/
noncomputable def formula43 : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nh440d90677668 (C (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h718d5d81c994)) (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h33e37faac32a)))) Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell43_formula : (bellAt store table 43).fol = formula43 := by kernel_rfl

/-- The row of `s6/comp/$/to-straight/$/^3/$`. -/
noncomputable abbrev «s6/comp/$/to-straight/$/^3/$».row : Row := row35

theorem «s6/comp/$/to-straight/$/^3/$».row_at : table.get 35 = some «s6/comp/$/to-straight/$/^3/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/to-straight/$/^3/$`, as the dump has it. -/
noncomputable def «s6/comp/$/to-straight/$/^3/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) n326)

theorem «s6/comp/$/to-straight/$/^3/$».nomm_eq : nommOf store table «s6/comp/$/to-straight/$/^3/$».row.c = «s6/comp/$/to-straight/$/^3/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/to-straight/$/^3/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/to-straight/$/^3/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/to-straight/$/^3/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/to-straight/$/^3/$».row.f) = nommG lib gul t x «s6/comp/$/to-straight/$/^3/$».nomm :=
  «s6/comp/$/to-straight/$/^3/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/to-straight/$/^3/$».row_at row35_checked gul t hx

/-- the formula of row 35: s6/comp/$/to-straight/$/^3/$ -/
noncomputable def formula35 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 22) (C (A 0) (A 1)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 524264))) (C (A 0) (A 2)))))))))) (C (A 7) x633)))))

@[link_gen] theorem bell35_formula : (bellAt store table 35).fol = formula35 := by kernel_rfl

/-- the formula of row 40: None -/
noncomputable def formula40 : Noun := Pill.by.rep.battery

@[link_gen] theorem bell40_formula : (bellAt store table 40).fol = formula40 := by kernel_rfl

/-- the formula of row 41: None -/
noncomputable def formula41 : Noun := Pill.by.rep.battery

@[link_gen] theorem bell41_formula : (bellAt store table 41).fol = formula41 := by kernel_rfl

/-- The row of `s6/comp/$/to-straight/$`. -/
noncomputable abbrev «s6/comp/$/to-straight/$».row : Row := row36

theorem «s6/comp/$/to-straight/$».row_at : table.get 36 = some «s6/comp/$/to-straight/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/to-straight/$`, as the dump has it. -/
noncomputable def «s6/comp/$/to-straight/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 990) (Nomm.n0 1)) n341)

theorem «s6/comp/$/to-straight/$».nomm_eq : nommOf store table «s6/comp/$/to-straight/$».row.c = «s6/comp/$/to-straight/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/to-straight/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/to-straight/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/to-straight/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/to-straight/$».row.f) = nommG lib gul t x «s6/comp/$/to-straight/$».nomm :=
  «s6/comp/$/to-straight/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/to-straight/$».row_at row36_checked gul t hx

/-- the formula of row 36: s6/comp/$/to-straight/$ -/
noncomputable def formula36 : Noun := (C (A 8) (C (C (A 0) (A 990)) (C (A 8) x639)))

@[link_gen] theorem bell36_formula : (bellAt store table 36).fol = formula36 := by kernel_rfl

/-- the formula of row 39: None -/
noncomputable def formula39 : Noun := Pill.by.del.battery

@[link_gen] theorem bell39_formula : (bellAt store table 39).fol = formula39 := by kernel_rfl

/-- the formula of row 68: s15/lent/$ -/
noncomputable def formula68 : Noun := Pill.lent.battery

@[link_gen] theorem bell68_formula : (bellAt store table 68).fol = formula68 := by kernel_rfl

/-- The row of `row42/`. -/
noncomputable abbrev «row42/».row : Row := row42

theorem «row42/».row_at : table.get 42 = some «row42/».row := by kernel_rfl

/-- The nomm of `row42/`, as the dump has it. -/
noncomputable def «row42/».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 6)) (Nomm.n1 (A 0)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 2))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 69).fol) (some (Prod.mk (bellAt store table 69) (Prod.mk none Sock.dunno)))))))

theorem «row42/».nomm_eq : nommOf store table «row42/».row.c = «row42/».nomm := by kernel_rfl

/-- **The first fact of `row42/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row42/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row42/».row.k x) :
    minkR lib gul t x (store.env «row42/».row.f) = nommG lib gul t x «row42/».nomm :=
  «row42/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row42/».row_at row42_checked gul t hx

/-- the formula of row 69: s15/by/apt -/
noncomputable def formula69 : Noun := Pill.by.apt.arm

@[link_gen] theorem bell69_formula : (bellAt store table 69).fol = formula69 := by kernel_rfl

/-- The row of `row43/`. -/
noncomputable abbrev «row43/».row : Row := row43

theorem «row43/».row_at : table.get 43 = some «row43/».row := by kernel_rfl

/-- The nomm of `row43/`, as the dump has it. -/
noncomputable def «row43/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row43/».nomm_eq : nommOf store table «row43/».row.c = «row43/».nomm := by kernel_rfl

/-- **The first fact of `row43/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row43/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row43/».row.k x) :
    minkR lib gul t x (store.env «row43/».row.f) = nommG lib gul t x «row43/».nomm :=
  «row43/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row43/».row_at row43_checked gul t hx

/-- The row of `row44/`. -/
noncomputable abbrev «row44/».row : Row := row44

theorem «row44/».row_at : table.get 44 = some «row44/».row := by kernel_rfl

/-- The nomm of `row44/`, as the dump has it. -/
noncomputable def «row44/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row44/».nomm_eq : nommOf store table «row44/».row.c = «row44/».nomm := by kernel_rfl

/-- **The first fact of `row44/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row44/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row44/».row.k x) :
    minkR lib gul t x (store.env «row44/».row.f) = nommG lib gul t x «row44/».nomm :=
  «row44/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row44/».row_at row44_checked gul t hx

end Gen.ToStraight
end Link
end Formalization
