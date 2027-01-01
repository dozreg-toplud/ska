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

/-- The row of `s6/comp/$/emit/$`. -/
noncomputable abbrev «s6/comp/$/emit/$».row : Row := row8

theorem «s6/comp/$/emit/$».row_at : table.get 8 = some «s6/comp/$/emit/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/emit/$`, as the dump has it. -/
noncomputable def «s6/comp/$/emit/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n0 26) (Nomm.n10 6 (Nomm.n4 (Nomm.n0 26)) (Nomm.n0 6)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 62 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.cons (Nomm.n0 2) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (A 0) (C (A 7171938) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.comp.emir.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2110525663795166932835) (C (C (A 0) (A 524287)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 6) (Nomm.n0 30)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 7).fol) (some (Prod.mk (bellAt store table 7) (Prod.mk none Sock.dunno)))))))))))

theorem «s6/comp/$/emit/$».nomm_eq : nommOf store table «s6/comp/$/emit/$».row.c = «s6/comp/$/emit/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/emit/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/emit/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/emit/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/emit/$».row.f) = nommG lib gul t x «s6/comp/$/emit/$».nomm :=
  «s6/comp/$/emit/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/emit/$».row_at row8_checked gul t hx

/-- the formula of row 8: s6/comp/$/emit/$ -/
noncomputable def formula8 : Noun := Pill.comp.emit.battery

@[link_gen] theorem bell8_formula : (bellAt store table 8).fol = formula8 := by kernel_rfl

/-- The row of `s6/comp/$/need-ord-alloc-regs/$`. -/
noncomputable abbrev «s6/comp/$/need-ord-alloc-regs/$».row : Row := row9

theorem «s6/comp/$/need-ord-alloc-regs/$».row_at : table.get 9 = some «s6/comp/$/need-ord-alloc-regs/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/need-ord-alloc-regs/$`, as the dump has it. -/
noncomputable def «s6/comp/$/need-ord-alloc-regs/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 12)) (Nomm.cons (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n0 30)) n130)

theorem «s6/comp/$/need-ord-alloc-regs/$».nomm_eq : nommOf store table «s6/comp/$/need-ord-alloc-regs/$».row.c = «s6/comp/$/need-ord-alloc-regs/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/need-ord-alloc-regs/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/need-ord-alloc-regs/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/need-ord-alloc-regs/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/need-ord-alloc-regs/$».row.f) = nommG lib gul t x «s6/comp/$/need-ord-alloc-regs/$».nomm :=
  «s6/comp/$/need-ord-alloc-regs/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/need-ord-alloc-regs/$».row_at row9_checked gul t hx

/-- the formula of row 9: s6/comp/$/need-ord-alloc-regs/$ -/
noncomputable def formula9 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 12)))) (C (C (C (A 1) (C (A 1701736302) (A 0))) (C (A 0) (A 30))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 12)))) (C Pill.comp.h519e5586835b (C (A 6) x729)))))))

@[link_gen] theorem bell9_formula : (bellAt store table 9).fol = formula9 := by kernel_rfl

/-- The row of `s6/comp/$/mono-try-call/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/mono-try-call/$/^0/$».row : Row := row10

theorem «s6/comp/$/mono-try-call/$/^0/$».row_at : table.get 10 = some «s6/comp/$/mono-try-call/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/mono-try-call/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/mono-try-call/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 504)) (Nomm.cons (Nomm.n0 6) (Nomm.n0 510)) n183)

theorem «s6/comp/$/mono-try-call/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/mono-try-call/$/^0/$».row.c = «s6/comp/$/mono-try-call/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/mono-try-call/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/mono-try-call/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/mono-try-call/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/mono-try-call/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/mono-try-call/$/^0/$».nomm :=
  «s6/comp/$/mono-try-call/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/mono-try-call/$/^0/$».row_at row10_checked gul t hx

/-- the formula of row 10: s6/comp/$/mono-try-call/$/^0/$ -/
noncomputable def formula10 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 504)))) (C (C (C (A 0) (A 6)) (C (A 0) (A 510))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 504)))) (C (C (A 11) (C (C (A 1851876717) (C (A 1) (A 2057427070488563480409969549402476))) (C (A 0) (A 0)))) (C (A 6) x741)))))))

@[link_gen] theorem bell10_formula : (bellAt store table 10).fol = formula10 := by kernel_rfl

/-- The row of `s6/comp/$/mono-try-call/$`. -/
noncomputable abbrev «s6/comp/$/mono-try-call/$».row : Row := row11

theorem «s6/comp/$/mono-try-call/$».row_at : table.get 11 = some «s6/comp/$/mono-try-call/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/mono-try-call/$`, as the dump has it. -/
noncomputable def «s6/comp/$/mono-try-call/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 54) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 119) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 122) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 504)))) (C (C (C (A 0) (A 6)) (C (A 0) (A 510))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 504)))) (C (C (A 11) (C (C (A 1851876717) (C (A 1) (A 2057427070488563480409969549402476))) (C (A 0) (A 0)))) (C (A 6) x741)))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 10).fol) (some (Prod.mk (bellAt store table 10) (Prod.mk none Sock.dunno)))))))))

theorem «s6/comp/$/mono-try-call/$».nomm_eq : nommOf store table «s6/comp/$/mono-try-call/$».row.c = «s6/comp/$/mono-try-call/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/mono-try-call/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/mono-try-call/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/mono-try-call/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/mono-try-call/$».row.f) = nommG lib gul t x «s6/comp/$/mono-try-call/$».nomm :=
  «s6/comp/$/mono-try-call/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/mono-try-call/$».row_at row11_checked gul t hx

/-- the formula of row 11: s6/comp/$/mono-try-call/$ -/
noncomputable def formula11 : Noun := (C (A 8) (C (C (A 0) (A 54)) (C (A 8) (C (C (A 0) (A 119)) (C (A 8) (C (C (A 0) (A 122)) (C (A 8) (C x742 (C (A 9) (C (A 2) (C (A 0) (A 1))))))))))))

@[link_gen] theorem bell11_formula : (bellAt store table 11).fol = formula11 := by kernel_rfl

/-- The row of `s6/comp/$/soft-try/$`. -/
noncomputable abbrev «s6/comp/$/soft-try/$».row : Row := row12

theorem «s6/comp/$/soft-try/$».row_at : table.get 12 = some «s6/comp/$/soft-try/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-try/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-try/$».nomm : Nomm := (Nomm.n7 n197 n234)

theorem «s6/comp/$/soft-try/$».nomm_eq : nommOf store table «s6/comp/$/soft-try/$».row.c = «s6/comp/$/soft-try/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-try/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-try/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-try/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-try/$».row.f) = nommG lib gul t x «s6/comp/$/soft-try/$».nomm :=
  «s6/comp/$/soft-try/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-try/$».row_at row12_checked gul t hx

/-- the formula of row 12: s6/comp/$/soft-try/$ -/
noncomputable def formula12 : Noun := (C (A 8) Pill.comp.hd82a2c215bb8)

@[link_gen] theorem bell12_formula : (bellAt store table 12).fol = formula12 := by kernel_rfl

/-- the formula of row 60: s15/snoc/$ -/
noncomputable def formula60 : Noun := Pill.snoc.battery

@[link_gen] theorem bell60_formula : (bellAt store table 60).fol = formula60 := by kernel_rfl

/-- the formula of row 61: s15/turn/$ -/
noncomputable def formula61 : Noun := Pill.turn.battery

@[link_gen] theorem bell61_formula : (bellAt store table 61).fol = formula61 := by kernel_rfl

/-- the formula of row 62: s15/turn/$ -/
noncomputable def formula62 : Noun := Pill.turn.battery

@[link_gen] theorem bell62_formula : (bellAt store table 62).fol = formula62 := by kernel_rfl

/-- The row of `s6/comp/$/soft-cons/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/soft-cons/$/^0/$».row : Row := row13

theorem «s6/comp/$/soft-cons/$/^0/$».row_at : table.get 13 = some «s6/comp/$/soft-cons/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-cons/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-cons/$/^0/$».nomm : Nomm := (Nomm.n7 n235 n267)

theorem «s6/comp/$/soft-cons/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/soft-cons/$/^0/$».row.c = «s6/comp/$/soft-cons/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-cons/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-cons/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-cons/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-cons/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/soft-cons/$/^0/$».nomm :=
  «s6/comp/$/soft-cons/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-cons/$/^0/$».row_at row13_checked gul t hx

/-- the formula of row 13: s6/comp/$/soft-cons/$/^0/$ -/
noncomputable def formula13 : Noun := (C (A 8) x753)

@[link_gen] theorem bell13_formula : (bellAt store table 13).fol = formula13 := by kernel_rfl

/-- The row of `s6/comp/$/soft-cons/$`. -/
noncomputable abbrev «s6/comp/$/soft-cons/$».row : Row := row14

theorem «s6/comp/$/soft-cons/$».row_at : table.get 14 = some «s6/comp/$/soft-cons/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-cons/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-cons/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 1)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 8) x753)) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 13).fol) (some (Prod.mk (bellAt store table 13) (Prod.mk none Sock.dunno)))))))

theorem «s6/comp/$/soft-cons/$».nomm_eq : nommOf store table «s6/comp/$/soft-cons/$».row.c = «s6/comp/$/soft-cons/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-cons/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-cons/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-cons/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-cons/$».row.f) = nommG lib gul t x «s6/comp/$/soft-cons/$».nomm :=
  «s6/comp/$/soft-cons/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-cons/$».row_at row14_checked gul t hx

/-- the formula of row 14: s6/comp/$/soft-cons/$ -/
noncomputable def formula14 : Noun := (C (A 8) (C (C (A 1) (A 1)) (C (A 8) (C (C (A 1) (C (A 8) x753)) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))

@[link_gen] theorem bell14_formula : (bellAt store table 14).fol = formula14 := by kernel_rfl

/-- The row of `s6/comp/$/soft-walk-emit/$`. -/
noncomputable abbrev «s6/comp/$/soft-walk-emit/$».row : Row := row15

theorem «s6/comp/$/soft-walk-emit/$».row_at : table.get 15 = some «s6/comp/$/soft-walk-emit/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-walk-emit/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-walk-emit/$».nomm : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 6) x718))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 114) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 5).fol) (some (Prod.mk (bellAt store table 5) (Prod.mk none Sock.dunno)))))) n333 (Nomm.cons (Nomm.n0 13) (Nomm.n0 30)))

theorem «s6/comp/$/soft-walk-emit/$».nomm_eq : nommOf store table «s6/comp/$/soft-walk-emit/$».row.c = «s6/comp/$/soft-walk-emit/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-walk-emit/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-walk-emit/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-walk-emit/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-walk-emit/$».row.f) = nommG lib gul t x «s6/comp/$/soft-walk-emit/$».nomm :=
  «s6/comp/$/soft-walk-emit/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-walk-emit/$».row_at row15_checked gul t hx

/-- the formula of row 15: s6/comp/$/soft-walk-emit/$ -/
noncomputable def formula15 : Noun := (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 24540) (C (A 0) (A 7)))) Pill.comp.he9351d9f7bcd)) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 100)))) (C x754 (C (A 6) x761)))) (C (C (A 0) (A 13)) (C (A 0) (A 30))))))

@[link_gen] theorem bell15_formula : (bellAt store table 15).fol = formula15 := by kernel_rfl

end Gen.SoftEmit
end Link
end Formalization
