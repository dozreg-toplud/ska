import proofs.generated.Link.SoftEmit.FirstFact.Defs

/-
The first fact of some arms of this table (`ARM.runs_nomm`): `+mink` on the arm's formula in the pill returns what the
Lean evaluator of nomm returns on the arm's nomm.  It follows from the row's check by the theorem of the checker.
Arms: s6/sure-at/$ s6/comp/$/soft-cut/$/^0/$ s6/comp/$/soft-cut/$ s6/gep/$ s6/need-to-ordered/$+ s6/comp/$/need-has-none/$ s6/comp/$/flatten-need/$ s6/comp/$/emir/$ s6/comp/$/emit/$ s6/comp/$/need-ord-alloc-regs/$ s6/comp/$/mono-try-call/$/^0/$ s6/comp/$/mono-try-call/$ s6/comp/$/soft-try/$ s6/comp/$/soft-cons/$/^0/$ s6/comp/$/soft-cons/$ s6/comp/$/soft-walk-emit/$ s6/comp/$/soft-walks/$/^0/$ s6/comp/$/soft-walks/$ s6/comp/$/soft-axes/$/^0/$ s6/comp/$/soft-axes/$ s6/comp/$/soft-fits/$/^0/$/^0/$ s6/comp/$/soft-fits/$/^0/$ s6/comp/$/soft-fits/$ s7/jmp-regs/$+ s7/get-regs/$ s6/comp/$/soft-free/$/^0/$/^0/$ s6/comp/$/soft-free/$/^0/$ s6/comp/$/soft-free/$ s6/rets-size/$ s6/comp/$/rets-regs/$/^0/$ s6/comp/$/rets-regs/$ s6/comp/$/rtls/$/^0/$ s6/comp/$/rtls/$ s6/comp/$/conv/$ s6/comp/$/soft-back/$ s6/comp/$/soft-emit/$/^0/$ s6/comp/$/soft-emit/$/^4/$/^0/$ s6/comp/$/soft-emit/$/^4/$/^1/$ s6/comp/$/soft-emit/$/^4/$ s6/comp/$/soft-emit/$/^6/$ s6/comp/$/soft-emit/$/^7/$ s6/comp/$/soft-emit/$/^8/$ s6/comp/$/soft-emit/$ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.SoftEmit

open Nock

open SkaModel

/-- The row of `s6/sure-at/$`. -/
noncomputable abbrev «s6/sure-at/$».row : Row := row0

theorem «s6/sure-at/$».row_at : table.get 0 = some «s6/sure-at/$».row := by kernel_rfl

/-- The nomm of `s6/sure-at/$`, as the dump has it. -/
noncomputable def «s6/sure-at/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 12)) n3 n23)

theorem «s6/sure-at/$».nomm_eq : nommOf store table «s6/sure-at/$».row.c = «s6/sure-at/$».nomm := by kernel_rfl

/-- **The first fact of `s6/sure-at/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/sure-at/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/sure-at/$».row.k x) :
    minkR lib gul t x (store.env «s6/sure-at/$».row.f) = nommG lib gul t x «s6/sure-at/$».nomm :=
  «s6/sure-at/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/sure-at/$».row_at row0_checked gul t hx

/-- the formula of row 0: s6/sure-at/$ -/
noncomputable def formula0 : Noun := (C (A 6) x740)

@[link_gen] theorem bell0_formula : (bellAt store table 0).fol = formula0 := by kernel_rfl

/-- the formula of row 44: s16/cap/$ -/
noncomputable def formula44 : Noun := Pill.cap.battery

@[link_gen] theorem bell44_formula : (bellAt store table 44).fol = formula44 := by kernel_rfl

/-- the formula of row 45: s16/mas/$ -/
noncomputable def formula45 : Noun := Pill.mas.battery

@[link_gen] theorem bell45_formula : (bellAt store table 45).fol = formula45 := by kernel_rfl

/-- The row of `s6/comp/$/soft-cut/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/soft-cut/$/^0/$».row : Row := row1

theorem «s6/comp/$/soft-cut/$/^0/$».row_at : table.get 1 = some «s6/comp/$/soft-cut/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-cut/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-cut/$/^0/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) n85)

theorem «s6/comp/$/soft-cut/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/soft-cut/$/^0/$».row.c = «s6/comp/$/soft-cut/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-cut/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-cut/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-cut/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-cut/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/soft-cut/$/^0/$».nomm :=
  «s6/comp/$/soft-cut/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-cut/$/^0/$».row_at row1_checked gul t hx

/-- the formula of row 1: s6/comp/$/soft-cut/$/^0/$ -/
noncomputable def formula1 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 996)))) (C (C (C (C (A 1) (A 0)) (C (C (A 1) (A 0)) (C (C (A 0) (A 1006)) (C (A 0) (A 1007))))) (C (A 0) (A 254))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 996)))) x744)))))))

@[link_gen] theorem bell1_formula : (bellAt store table 1).fol = formula1 := by kernel_rfl

/-- the formula of row 46: s16/peg/$ -/
noncomputable def formula46 : Noun := Pill.peg.battery

@[link_gen] theorem bell46_formula : (bellAt store table 46).fol = formula46 := by kernel_rfl

/-- the formula of row 47: None -/
noncomputable def formula47 : Noun := Pill.in.has.battery

@[link_gen] theorem bell47_formula : (bellAt store table 47).fol = formula47 := by kernel_rfl

/-- the formula of row 48: None -/
noncomputable def formula48 : Noun := Pill.in.put.battery

@[link_gen] theorem bell48_formula : (bellAt store table 48).fol = formula48 := by kernel_rfl

/-- the formula of row 49: None -/
noncomputable def formula49 : Noun := Pill.by.get.battery

@[link_gen] theorem bell49_formula : (bellAt store table 49).fol = formula49 := by kernel_rfl

/-- the formula of row 50: None -/
noncomputable def formula50 : Noun := Pill.by.put.battery

@[link_gen] theorem bell50_formula : (bellAt store table 50).fol = formula50 := by kernel_rfl

/-- the formula of row 51: s15/weld/$ -/
noncomputable def formula51 : Noun := Pill.weld.battery

@[link_gen] theorem bell51_formula : (bellAt store table 51).fol = formula51 := by kernel_rfl

/-- The row of `s6/comp/$/soft-cut/$`. -/
noncomputable abbrev «s6/comp/$/soft-cut/$».row : Row := row2

theorem «s6/comp/$/soft-cut/$».row_at : table.get 2 = some «s6/comp/$/soft-cut/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-cut/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-cut/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 8062) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.get.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7628135) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 56) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 49).fol) (some (Prod.mk (bellAt store table 49) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 2)) (Nomm.n0 56) (Nomm.n0 10))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 1)) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 996)))) (C (C (C (C (A 1) (A 0)) (C (C (A 1) (A 0)) (C (C (A 0) (A 1006)) (C (A 0) (A 1007))))) (C (A 0) (A 254))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 996)))) x744)))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 1).fol) (some (Prod.mk (bellAt store table 1) (Prod.mk none Sock.dunno)))))))))

theorem «s6/comp/$/soft-cut/$».nomm_eq : nommOf store table «s6/comp/$/soft-cut/$».row.c = «s6/comp/$/soft-cut/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-cut/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-cut/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-cut/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-cut/$».row.f) = nommG lib gul t x «s6/comp/$/soft-cut/$».nomm :=
  «s6/comp/$/soft-cut/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-cut/$».row_at row2_checked gul t hx

/-- the formula of row 2: s6/comp/$/soft-cut/$ -/
noncomputable def formula2 : Noun := (C (A 8) x746)

@[link_gen] theorem bell2_formula : (bellAt store table 2).fol = formula2 := by kernel_rfl

/-- The row of `s6/gep/$`. -/
noncomputable abbrev «s6/gep/$».row : Row := row3

theorem «s6/gep/$».row_at : table.get 3 = some «s6/gep/$».row := by kernel_rfl

/-- The nomm of `s6/gep/$`, as the dump has it. -/
noncomputable def «s6/gep/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 12)) (Nomm.n0 0) n103)

theorem «s6/gep/$».nomm_eq : nommOf store table «s6/gep/$».row.c = «s6/gep/$».nomm := by kernel_rfl

/-- **The first fact of `s6/gep/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/gep/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/gep/$».row.k x) :
    minkR lib gul t x (store.env «s6/gep/$».row.f) = nommG lib gul t x «s6/gep/$».nomm :=
  «s6/gep/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/gep/$».row_at row3_checked gul t hx

/-- the formula of row 3: s6/gep/$ -/
noncomputable def formula3 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) x750))

@[link_gen] theorem bell3_formula : (bellAt store table 3).fol = formula3 := by kernel_rfl

/-- the formula of row 52: s16/lth/$ -/
noncomputable def formula52 : Noun := Pill.lth.battery

@[link_gen] theorem bell52_formula : (bellAt store table 52).fol = formula52 := by kernel_rfl

/-- the formula of row 53: s15/met/$ -/
noncomputable def formula53 : Noun := Pill.met.battery

@[link_gen] theorem bell53_formula : (bellAt store table 53).fol = formula53 := by kernel_rfl

/-- the formula of row 54: s16/sub/$ -/
noncomputable def formula54 : Noun := Pill.sub.battery

@[link_gen] theorem bell54_formula : (bellAt store table 54).fol = formula54 := by kernel_rfl

/-- the formula of row 55: s15/rsh/$ -/
noncomputable def formula55 : Noun := Pill.rsh.battery

@[link_gen] theorem bell55_formula : (bellAt store table 55).fol = formula55 := by kernel_rfl

/-- the formula of row 56: s15/bex/$ -/
noncomputable def formula56 : Noun := Pill.bex.battery

@[link_gen] theorem bell56_formula : (bellAt store table 56).fol = formula56 := by kernel_rfl

/-- the formula of row 57: s16/dec/$ -/
noncomputable def formula57 : Noun := Pill.dec.battery

@[link_gen] theorem bell57_formula : (bellAt store table 57).fol = formula57 := by kernel_rfl

/-- the formula of row 58: s15/dis/$ -/
noncomputable def formula58 : Noun := Pill.dis.battery

@[link_gen] theorem bell58_formula : (bellAt store table 58).fol = formula58 := by kernel_rfl

/-- the formula of row 59: s15/con/$ -/
noncomputable def formula59 : Noun := Pill.con.battery

@[link_gen] theorem bell59_formula : (bellAt store table 59).fol = formula59 := by kernel_rfl

/-- The row of `s6/need-to-ordered/$`. -/
noncomputable abbrev «s6/need-to-ordered/$».row : Row := row4

theorem «s6/need-to-ordered/$».row_at : table.get 4 = some «s6/need-to-ordered/$».row := by kernel_rfl

/-- The nomm of `s6/need-to-ordered/$`, as the dump has it. -/
noncomputable def «s6/need-to-ordered/$».nomm : Nomm := (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (C (A 7) (C (C (A 0) (A 1)) (C (A 6) x752)))) (some (Prod.mk (bellAt store table 43) (Prod.mk (some (A 0)) Sock.dunno))))

theorem «s6/need-to-ordered/$».nomm_eq : nommOf store table «s6/need-to-ordered/$».row.c = «s6/need-to-ordered/$».nomm := by kernel_rfl

/-- **The first fact of `s6/need-to-ordered/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/need-to-ordered/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/need-to-ordered/$».row.k x) :
    minkR lib gul t x (store.env «s6/need-to-ordered/$».row.f) = nommG lib gul t x «s6/need-to-ordered/$».nomm :=
  «s6/need-to-ordered/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/need-to-ordered/$».row_at row4_checked gul t hx

/-- the formula of row 4: s6/need-to-ordered/$ -/
noncomputable def formula4 : Noun := (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) (C (A 7) (C (C (A 0) (A 1)) (C (A 6) x752)))))

@[link_gen] theorem bell4_formula : (bellAt store table 4).fol = formula4 := by kernel_rfl

/-- the formula of row 43: None -/
noncomputable def formula43 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 6) x752)))

@[link_gen] theorem bell43_formula : (bellAt store table 43).fol = formula43 := by kernel_rfl

/-- The row of `s6/comp/$/need-has-none/$`. -/
noncomputable abbrev «s6/comp/$/need-has-none/$».row : Row := row5

theorem «s6/comp/$/need-has-none/$».row_at : table.get 5 = some «s6/comp/$/need-has-none/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/need-has-none/$`, as the dump has it. -/
noncomputable def «s6/comp/$/need-has-none/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 12)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1752461154)) (Nomm.n0 12)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1936287860)) (Nomm.n0 12)) (Nomm.n1 (A 0)) (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 12)))) (Nomm.n1 (A 1)) (Nomm.n6 (Nomm.n7 (Nomm.n10 6 (Nomm.n0 12) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 5).fol) (some (Prod.mk (bellAt store table 5) (Prod.mk none Sock.dunno))))) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n7 (Nomm.n10 6 (Nomm.n0 13) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 5).fol) (some (Prod.mk (bellAt store table 5) (Prod.mk none Sock.dunno))))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))))))

theorem «s6/comp/$/need-has-none/$».nomm_eq : nommOf store table «s6/comp/$/need-has-none/$».row.c = «s6/comp/$/need-has-none/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/need-has-none/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/need-has-none/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/need-has-none/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/need-has-none/$».row.f) = nommG lib gul t x «s6/comp/$/need-has-none/$».nomm :=
  «s6/comp/$/need-has-none/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/need-has-none/$».row_at row5_checked gul t hx

/-- the formula of row 5: s6/comp/$/need-has-none/$ -/
noncomputable def formula5 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 6) x753))))

@[link_gen] theorem bell5_formula : (bellAt store table 5).fol = formula5 := by kernel_rfl

/-- The row of `s6/comp/$/flatten-need/$`. -/
noncomputable abbrev «s6/comp/$/flatten-need/$».row : Row := row6

theorem «s6/comp/$/flatten-need/$».row_at : table.get 6 = some «s6/comp/$/flatten-need/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/flatten-need/$`, as the dump has it. -/
noncomputable def «s6/comp/$/flatten-need/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) n117)

theorem «s6/comp/$/flatten-need/$».nomm_eq : nommOf store table «s6/comp/$/flatten-need/$».row.c = «s6/comp/$/flatten-need/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/flatten-need/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/flatten-need/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/flatten-need/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/flatten-need/$».row.f) = nommG lib gul t x «s6/comp/$/flatten-need/$».nomm :=
  «s6/comp/$/flatten-need/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/flatten-need/$».row_at row6_checked gul t hx

/-- the formula of row 6: s6/comp/$/flatten-need/$ -/
noncomputable def formula6 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 12)))) (C (C (C (A 0) (A 13)) (C (A 1) (A 0))) (C (A 6) (C (C (A 3) (C (A 0) (A 12))) x756))))))))))

@[link_gen] theorem bell6_formula : (bellAt store table 6).fol = formula6 := by kernel_rfl

/-- The row of `s6/comp/$/emir/$`. -/
noncomputable abbrev «s6/comp/$/emir/$».row : Row := row7

theorem «s6/comp/$/emir/$».row_at : table.get 7 = some «s6/comp/$/emir/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/emir/$`, as the dump has it. -/
noncomputable def «s6/comp/$/emir/$».nomm : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n1 (A 1)))) (Nomm.n0 30) (Nomm.n10 62 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 2014) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.put.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7632240) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 28) (Nomm.n0 29)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 50).fol) (some (Prod.mk (bellAt store table 50) (Prod.mk none Sock.dunno)))))) (Nomm.n0 30)))

theorem «s6/comp/$/emir/$».nomm_eq : nommOf store table «s6/comp/$/emir/$».row.c = «s6/comp/$/emir/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/emir/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/emir/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/emir/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/emir/$».row.f) = nommG lib gul t x «s6/comp/$/emir/$».nomm :=
  «s6/comp/$/emir/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/emir/$».row_at row7_checked gul t hx

/-- the formula of row 7: s6/comp/$/emir/$ -/
noncomputable def formula7 : Noun := Pill.comp.emir.battery

@[link_gen] theorem bell7_formula : (bellAt store table 7).fol = formula7 := by kernel_rfl

end Gen.SoftEmit
end Link
end Formalization
