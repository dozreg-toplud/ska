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

/-- The row of `s6/comp/$/to-straight/$/^3/$/^gate/$`. -/
noncomputable abbrev «s6/comp/$/to-straight/$/^3/$/^gate/$».row : Row := row24

theorem «s6/comp/$/to-straight/$/^3/$/^gate/$».row_at : table.get 24 = some «s6/comp/$/to-straight/$/^3/$/^gate/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/to-straight/$/^3/$/^gate/$`, as the dump has it. -/
noncomputable def «s6/comp/$/to-straight/$/^3/$/^gate/$».nomm : Nomm := (Nomm.n7 (Nomm.n10 62 (Nomm.n0 27) (Nomm.n0 1)) n218)

theorem «s6/comp/$/to-straight/$/^3/$/^gate/$».nomm_eq : nommOf store table «s6/comp/$/to-straight/$/^3/$/^gate/$».row.c = «s6/comp/$/to-straight/$/^3/$/^gate/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/to-straight/$/^3/$/^gate/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/to-straight/$/^3/$/^gate/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/to-straight/$/^3/$/^gate/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/to-straight/$/^3/$/^gate/$».row.f) = nommG lib gul t x «s6/comp/$/to-straight/$/^3/$/^gate/$».nomm :=
  «s6/comp/$/to-straight/$/^3/$/^gate/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/to-straight/$/^3/$/^gate/$».row_at row24_checked gul t hx

/-- the formula of row 24: s6/comp/$/to-straight/$/^3/$/^gate/$ -/
noncomputable def formula24 : Noun := (C (A 7) x599)

@[link_gen] theorem bell24_formula : (bellAt store table 24).fol = formula24 := by kernel_rfl

/-- The row of `s6/count-args/$`. -/
noncomputable abbrev «s6/count-args/$».row : Row := row25

theorem «s6/count-args/$».row_at : table.get 25 = some «s6/count-args/$».row := by kernel_rfl

/-- The nomm of `s6/count-args/$`, as the dump has it. -/
noncomputable def «s6/count-args/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 12)) (Nomm.n1 (A 0)) n226)

theorem «s6/count-args/$».nomm_eq : nommOf store table «s6/count-args/$».row.c = «s6/count-args/$».nomm := by kernel_rfl

/-- **The first fact of `s6/count-args/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/count-args/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/count-args/$».row.k x) :
    minkR lib gul t x (store.env «s6/count-args/$».row.f) = nommG lib gul t x «s6/count-args/$».nomm :=
  «s6/count-args/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/count-args/$».row_at row25_checked gul t hx

/-- the formula of row 25: s6/count-args/$ -/
noncomputable def formula25 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 12)))) (C (C (A 1) (A 1)) (C (A 6) (C (C (A 3) (C (A 0) (A 12))) x600))))))))

@[link_gen] theorem bell25_formula : (bellAt store table 25).fol = formula25 := by kernel_rfl

/-- The row of `s6/comp/$/flatten-need/$`. -/
noncomputable abbrev «s6/comp/$/flatten-need/$».row : Row := row26

theorem «s6/comp/$/flatten-need/$».row_at : table.get 26 = some «s6/comp/$/flatten-need/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/flatten-need/$`, as the dump has it. -/
noncomputable def «s6/comp/$/flatten-need/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) n234)

theorem «s6/comp/$/flatten-need/$».nomm_eq : nommOf store table «s6/comp/$/flatten-need/$».row.c = «s6/comp/$/flatten-need/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/flatten-need/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/flatten-need/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/flatten-need/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/flatten-need/$».row.f) = nommG lib gul t x «s6/comp/$/flatten-need/$».nomm :=
  «s6/comp/$/flatten-need/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/flatten-need/$».row_at row26_checked gul t hx

/-- the formula of row 26: s6/comp/$/flatten-need/$ -/
noncomputable def formula26 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 12)))) (C (C (C (A 0) (A 13)) (C (A 1) (A 0))) (C (A 6) (C (C (A 3) (C (A 0) (A 12))) x603))))))))))

@[link_gen] theorem bell26_formula : (bellAt store table 26).fol = formula26 := by kernel_rfl

/-- the formula of row 60: s15/weld/$ -/
noncomputable def formula60 : Noun := Pill.weld.battery

@[link_gen] theorem bell60_formula : (bellAt store table 60).fol = formula60 := by kernel_rfl

/-- The row of `s7/termin/$`. -/
noncomputable abbrev «s7/termin/$».row : Row := row27

theorem «s7/termin/$».row_at : table.get 27 = some «s7/termin/$».row := by kernel_rfl

/-- The nomm of `s7/termin/$`, as the dump has it. -/
noncomputable def «s7/termin/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.cons (Nomm.n1 (A 7171938)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 65535) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.nh0475cec5e96d) (Nomm.n0 1))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nhf29e82310efc (C (A 8) (C (C (A 0) (A 30)) Pill.comp.h71fd9e0501bb))) Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))) (C (A 0) (A 1)))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 40415) (C (A 0) (A 32767)))) Pill.nhbfc913380b94)) Pill.comp.hbc3df32630ef))) (Nomm.n0 1)))) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nhf29e82310efc (C (A 8) (C (C (A 0) (A 30)) Pill.comp.h71fd9e0501bb))) Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))) (Nomm.n0 1))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n1 (A 0)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 47).fol) (some (Prod.mk (bellAt store table 47) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n5 (Nomm.n1 (C (A 7171938) (A 0))) (Nomm.n0 2)) (Nomm.n0 1)) (Nomm.n0 6)))

theorem «s7/termin/$».nomm_eq : nommOf store table «s7/termin/$».row.c = «s7/termin/$».nomm := by kernel_rfl

/-- **The first fact of `s7/termin/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s7/termin/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s7/termin/$».row.k x) :
    minkR lib gul t x (store.env «s7/termin/$».row.f) = nommG lib gul t x «s7/termin/$».nomm :=
  «s7/termin/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s7/termin/$».row_at row27_checked gul t hx

/-- the formula of row 27: s7/termin/$ -/
noncomputable def formula27 : Noun := (C (A 8) x611)

@[link_gen] theorem bell27_formula : (bellAt store table 27).fol = formula27 := by kernel_rfl

/-- the formula of row 47: None -/
noncomputable def formula47 : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nhf29e82310efc (C (A 8) (C (C (A 0) (A 30)) Pill.comp.h71fd9e0501bb))) Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell47_formula : (bellAt store table 47).fol = formula47 := by kernel_rfl

/-- The row of `s7/blob/$`. -/
noncomputable abbrev «s7/blob/$».row : Row := row28

theorem «s7/blob/$».row_at : table.get 28 = some «s7/blob/$».row := by kernel_rfl

/-- The nomm of `s7/blob/$`, as the dump has it. -/
noncomputable def «s7/blob/$».nomm : Nomm := (Nomm.n7 n249 (Nomm.n7 (Nomm.cons (Nomm.n5 (Nomm.n1 (C (A 0) (C (A 0) (C (A 7171938) (A 0))))) (Nomm.n0 2)) (Nomm.n0 1)) (Nomm.n0 6)))

theorem «s7/blob/$».nomm_eq : nommOf store table «s7/blob/$».row.c = «s7/blob/$».nomm := by kernel_rfl

/-- **The first fact of `s7/blob/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s7/blob/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s7/blob/$».row.k x) :
    minkR lib gul t x (store.env «s7/blob/$».row.f) = nommG lib gul t x «s7/blob/$».nomm :=
  «s7/blob/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s7/blob/$».row_at row28_checked gul t hx

/-- the formula of row 28: s7/blob/$ -/
noncomputable def formula28 : Noun := (C (A 8) (C (C (C (A 8) (C Pill.nh50e34b732bd4 Pill.comp.h9ec1dc9ce37c)) x612) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell28_formula : (bellAt store table 28).fol = formula28 := by kernel_rfl

/-- the formula of row 45: None -/
noncomputable def formula45 : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell45_formula : (bellAt store table 45).fol = formula45 := by kernel_rfl

/-- the formula of row 46: None -/
noncomputable def formula46 : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell46_formula : (bellAt store table 46).fol = formula46 := by kernel_rfl

/-- The row of `s15/map/$/^0/$#1`. -/
noncomputable abbrev «s15/map/$/^0/$#1».row : Row := row29

theorem «s15/map/$/^0/$#1».row_at : table.get 29 = some «s15/map/$/^0/$#1».row := by kernel_rfl

/-- The nomm of `s15/map/$/^0/$#1`, as the dump has it. -/
noncomputable def «s15/map/$/^0/$#1».nomm : Nomm := (Nomm.n7 n254 (Nomm.n7 (Nomm.cons (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 2)) (Nomm.n0 1)) (Nomm.n0 6)))

theorem «s15/map/$/^0/$#1».nomm_eq : nommOf store table «s15/map/$/^0/$#1».row.c = «s15/map/$/^0/$#1».nomm := by kernel_rfl

/-- **The first fact of `s15/map/$/^0/$#1`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s15/map/$/^0/$#1».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s15/map/$/^0/$#1».row.k x) :
    minkR lib gul t x (store.env «s15/map/$/^0/$#1».row.f) = nommG lib gul t x «s15/map/$/^0/$#1».nomm :=
  «s15/map/$/^0/$#1».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s15/map/$/^0/$#1».row_at row29_checked gul t hx

/-- the formula of row 29: s15/map/$/^0/$#1 -/
noncomputable def formula29 : Noun := (C (A 8) (C (C (A 8) x615) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell29_formula : (bellAt store table 29).fol = formula29 := by kernel_rfl

/-- the formula of row 40: None -/
noncomputable def formula40 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 127)))) (C (A 9) (C (A 3060) (C (A 10) (C (C (A 6) (C (A 0) (A 14))) (C (A 0) (A 2)))))))))))

@[link_gen] theorem bell40_formula : (bellAt store table 40).fol = formula40 := by kernel_rfl

/-- the formula of row 44: None -/
noncomputable def formula44 : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nh440d90677668 (C (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h718d5d81c994)) (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h33e37faac32a)))) Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell44_formula : (bellAt store table 44).fol = formula44 := by kernel_rfl

/-- The row of `s15/map/$/^0/$#2`. -/
noncomputable abbrev «s15/map/$/^0/$#2».row : Row := row30

theorem «s15/map/$/^0/$#2».row_at : table.get 30 = some «s15/map/$/^0/$#2».row := by kernel_rfl

/-- The nomm of `s15/map/$/^0/$#2`, as the dump has it. -/
noncomputable def «s15/map/$/^0/$#2».nomm : Nomm := (Nomm.n7 n259 (Nomm.n7 (Nomm.cons (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 2)) (Nomm.n0 1)) (Nomm.n0 6)))

theorem «s15/map/$/^0/$#2».nomm_eq : nommOf store table «s15/map/$/^0/$#2».row.c = «s15/map/$/^0/$#2».nomm := by kernel_rfl

/-- **The first fact of `s15/map/$/^0/$#2`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s15/map/$/^0/$#2».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s15/map/$/^0/$#2».row.k x) :
    minkR lib gul t x (store.env «s15/map/$/^0/$#2».row.f) = nommG lib gul t x «s15/map/$/^0/$#2».nomm :=
  «s15/map/$/^0/$#2».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s15/map/$/^0/$#2».row_at row30_checked gul t hx

/-- the formula of row 30: s15/map/$/^0/$#2 -/
noncomputable def formula30 : Noun := (C (A 8) (C (C (A 8) x615) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell30_formula : (bellAt store table 30).fol = formula30 := by kernel_rfl

/-- the formula of row 43: None -/
noncomputable def formula43 : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nh440d90677668 (C (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h718d5d81c994)) (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h33e37faac32a)))) Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell43_formula : (bellAt store table 43).fol = formula43 := by kernel_rfl

/-- The row of `s15/map/$/^0/$#3`. -/
noncomputable abbrev «s15/map/$/^0/$#3».row : Row := row31

theorem «s15/map/$/^0/$#3».row_at : table.get 31 = some «s15/map/$/^0/$#3».row := by kernel_rfl

/-- The nomm of `s15/map/$/^0/$#3`, as the dump has it. -/
noncomputable def «s15/map/$/^0/$#3».nomm : Nomm := (Nomm.n7 n262 (Nomm.n7 (Nomm.cons (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 2)) (Nomm.n0 1)) (Nomm.n0 6)))

theorem «s15/map/$/^0/$#3».nomm_eq : nommOf store table «s15/map/$/^0/$#3».row.c = «s15/map/$/^0/$#3».nomm := by kernel_rfl

/-- **The first fact of `s15/map/$/^0/$#3`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s15/map/$/^0/$#3».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s15/map/$/^0/$#3».row.k x) :
    minkR lib gul t x (store.env «s15/map/$/^0/$#3».row.f) = nommG lib gul t x «s15/map/$/^0/$#3».nomm :=
  «s15/map/$/^0/$#3».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s15/map/$/^0/$#3».row_at row31_checked gul t hx

/-- the formula of row 31: s15/map/$/^0/$#3 -/
noncomputable def formula31 : Noun := (C (A 8) (C (C (A 8) x615) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell31_formula : (bellAt store table 31).fol = formula31 := by kernel_rfl

/-- the formula of row 42: None -/
noncomputable def formula42 : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C Pill.nh440d90677668 (C (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h718d5d81c994)) (C (A 8) (C Pill.nh2341aa69350a Pill.comp.h33e37faac32a)))) Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell42_formula : (bellAt store table 42).fol = formula42 := by kernel_rfl

end Gen.ToStraight
end Link
end Formalization
