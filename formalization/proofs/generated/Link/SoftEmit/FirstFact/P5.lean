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

/-- The row of `s6/comp/$/soft-emit/$/^7/$`. -/
noncomputable abbrev «s6/comp/$/soft-emit/$/^7/$».row : Row := row40

theorem «s6/comp/$/soft-emit/$/^7/$».row_at : table.get 40 = some «s6/comp/$/soft-emit/$/^7/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-emit/$/^7/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-emit/$/^7/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 262143) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 12)))) (C (C (C (A 0) (A 13)) (C (A 1) (A 0))) (C (A 6) (C (C (A 3) (C (A 0) (A 12))) x761))))))))))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 34163015376315324584446352121101539962723) (C (C (A 0) (A 524287)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 59) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 6).fol) (some (Prod.mk (bellAt store table 6) (Prod.mk none Sock.dunno))))))

theorem «s6/comp/$/soft-emit/$/^7/$».nomm_eq : nommOf store table «s6/comp/$/soft-emit/$/^7/$».row.c = «s6/comp/$/soft-emit/$/^7/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-emit/$/^7/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-emit/$/^7/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-emit/$/^7/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-emit/$/^7/$».row.f) = nommG lib gul t x «s6/comp/$/soft-emit/$/^7/$».nomm :=
  «s6/comp/$/soft-emit/$/^7/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-emit/$/^7/$».row_at row40_checked gul t hx

/-- the formula of row 40: s6/comp/$/soft-emit/$/^7/$ -/
noncomputable def formula40 : Noun := (C (A 8) (C (C (A 9) (C (A 1500) (C (A 0) (A 262143)))) Pill.comp.h33e37faac32a))

@[link_gen] theorem bell40_formula : (bellAt store table 40).fol = formula40 := by kernel_rfl

/-- The row of `s6/comp/$/soft-emit/$/^8/$`. -/
noncomputable abbrev «s6/comp/$/soft-emit/$/^8/$».row : Row := row41

theorem «s6/comp/$/soft-emit/$/^8/$».row_at : table.get 41 = some «s6/comp/$/soft-emit/$/^8/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-emit/$/^8/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-emit/$/^8/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 14)) (Nomm.cons (Nomm.n0 6) (Nomm.n0 4194302)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1048575) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1701736302) (A 0)) (C (A 0) (C (A 0) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 0) (A 54)) (C (A 8) (C (C (A 0) (A 119)) (C (A 8) (C (C (A 0) (A 122)) (C (A 8) (C x782 (C (A 9) (C (A 2) (C (A 0) (A 1))))))))))))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 9445006826332878585246660398261830589181795) (C (C (A 0) (A 524287)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 243) (Nomm.cons (Nomm.n0 14) (Nomm.n7 (Nomm.n0 3) (Nomm.cons (Nomm.n0 114) (Nomm.n0 62))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 11).fol) (some (Prod.mk (bellAt store table 11) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 8388606 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.n7 (Nomm.n10 14 (Nomm.n0 61) (Nomm.n10 6 (Nomm.n0 2) (Nomm.n0 3))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 41).fol) (some (Prod.mk (bellAt store table 41) (Prod.mk none Sock.dunno))))))))))

theorem «s6/comp/$/soft-emit/$/^8/$».nomm_eq : nommOf store table «s6/comp/$/soft-emit/$/^8/$».row.c = «s6/comp/$/soft-emit/$/^8/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-emit/$/^8/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-emit/$/^8/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-emit/$/^8/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-emit/$/^8/$».row.f) = nommG lib gul t x «s6/comp/$/soft-emit/$/^8/$».nomm :=
  «s6/comp/$/soft-emit/$/^8/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-emit/$/^8/$».row_at row41_checked gul t hx

/-- the formula of row 41: s6/comp/$/soft-emit/$/^8/$ -/
noncomputable def formula41 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 14)))) (C (C (C (A 0) (A 6)) (C (A 0) (A 4194302))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x858))))))

@[link_gen] theorem bell41_formula : (bellAt store table 41).fol = formula41 := by kernel_rfl

/-- The row of `s6/comp/$/soft-emit/$`. -/
noncomputable abbrev «s6/comp/$/soft-emit/$».row : Row := row42

theorem «s6/comp/$/soft-emit/$».row_at : table.get 42 = some «s6/comp/$/soft-emit/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-emit/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-emit/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 114687)) (Nomm.n0 30) n630)

theorem «s6/comp/$/soft-emit/$».nomm_eq : nommOf store table «s6/comp/$/soft-emit/$».row.c = «s6/comp/$/soft-emit/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-emit/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-emit/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-emit/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-emit/$».row.f) = nommG lib gul t x «s6/comp/$/soft-emit/$».nomm :=
  «s6/comp/$/soft-emit/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-emit/$».row_at row42_checked gul t hx

/-- the formula of row 42: s6/comp/$/soft-emit/$ -/
noncomputable def formula42 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 114687)))) (C (C (A 0) (A 30)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 382844) (C (A 0) (A 7)))) Pill.comp.h739c3c2c8e79)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) Pill.comp.hb95ee7f67978))))))))

@[link_gen] theorem bell42_formula : (bellAt store table 42).fol = formula42 := by kernel_rfl

/-- the formula of row 72: s15/turn/$ -/
noncomputable def formula72 : Noun := Pill.turn.battery

@[link_gen] theorem bell72_formula : (bellAt store table 72).fol = formula72 := by kernel_rfl

/-- the formula of row 73: s15/silt/$ -/
noncomputable def formula73 : Noun := Pill.silt.battery

@[link_gen] theorem bell73_formula : (bellAt store table 73).fol = formula73 := by kernel_rfl

/-- the formula of row 74: s15/by/wyt -/
noncomputable def formula74 : Noun := Pill.by.wyt.arm

@[link_gen] theorem bell74_formula : (bellAt store table 74).fol = formula74 := by kernel_rfl

/-- the formula of row 75: s15/murn/$ -/
noncomputable def formula75 : Noun := Pill.murn.battery

@[link_gen] theorem bell75_formula : (bellAt store table 75).fol = formula75 := by kernel_rfl

/-- the formula of row 76: s15/murn/$ -/
noncomputable def formula76 : Noun := Pill.murn.battery

@[link_gen] theorem bell76_formula : (bellAt store table 76).fol = formula76 := by kernel_rfl

/-- the formula of row 77: s15/turn/$ -/
noncomputable def formula77 : Noun := Pill.turn.battery

@[link_gen] theorem bell77_formula : (bellAt store table 77).fol = formula77 := by kernel_rfl

/-- the formula of row 78: s15/malt/$ -/
noncomputable def formula78 : Noun := Pill.malt.battery

@[link_gen] theorem bell78_formula : (bellAt store table 78).fol = formula78 := by kernel_rfl

/-- the formula of row 79: s15/turn/$ -/
noncomputable def formula79 : Noun := Pill.turn.battery

@[link_gen] theorem bell79_formula : (bellAt store table 79).fol = formula79 := by kernel_rfl

/-- the formula of row 80: s15/zing/$ -/
noncomputable def formula80 : Noun := Pill.zing.battery

@[link_gen] theorem bell80_formula : (bellAt store table 80).fol = formula80 := by kernel_rfl

/-- The row of `row43/`. -/
noncomputable abbrev «row43/».row : Row := row43

theorem «row43/».row_at : table.get 43 = some «row43/».row := by kernel_rfl

/-- The nomm of `row43/`, as the dump has it. -/
noncomputable def «row43/».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) n633)

theorem «row43/».nomm_eq : nommOf store table «row43/».row.c = «row43/».nomm := by kernel_rfl

/-- **The first fact of `row43/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row43/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row43/».row.k x) :
    minkR lib gul t x (store.env «row43/».row.f) = nommG lib gul t x «row43/».nomm :=
  «row43/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row43/».row_at row43_checked gul t hx

end Gen.SoftEmit
end Link
end Formalization
