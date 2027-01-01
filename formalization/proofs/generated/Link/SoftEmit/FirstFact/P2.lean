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

/-- The row of `s6/comp/$/soft-walks/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/soft-walks/$/^0/$».row : Row := row16

theorem «s6/comp/$/soft-walks/$/^0/$».row_at : table.get 16 = some «s6/comp/$/soft-walks/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-walks/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-walks/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 28)) (Nomm.cons (Nomm.n0 29) (Nomm.n0 62)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 15) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 0) (C (C (A 1701736302) (A 0)) (C (C (A 1) (A 0)) (A 0)))) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 24540) (C (A 0) (A 7)))) Pill.comp.he9351d9f7bcd)) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 100)))) (C x794 (C (A 6) x801)))) (C (C (A 0) (A 13)) (C (A 0) (A 30))))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 120) (Nomm.n0 61)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 15).fol) (some (Prod.mk (bellAt store table 15) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 126 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.n7 (Nomm.n10 14 (Nomm.cons (Nomm.n0 121) (Nomm.n0 2)) (Nomm.n0 3)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 16).fol) (some (Prod.mk (bellAt store table 16) (Prod.mk none Sock.dunno))))))))))

theorem «s6/comp/$/soft-walks/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/soft-walks/$/^0/$».row.c = «s6/comp/$/soft-walks/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-walks/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-walks/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-walks/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-walks/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/soft-walks/$/^0/$».nomm :=
  «s6/comp/$/soft-walks/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-walks/$/^0/$».row_at row16_checked gul t hx

/-- the formula of row 16: s6/comp/$/soft-walks/$/^0/$ -/
noncomputable def formula16 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 28)))) (C (C (C (A 0) (A 29)) (C (A 0) (A 62))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x802))))))

@[link_gen] theorem bell16_formula : (bellAt store table 16).fol = formula16 := by kernel_rfl

/-- The row of `s6/comp/$/soft-walks/$`. -/
noncomputable abbrev «s6/comp/$/soft-walks/$».row : Row := row17

theorem «s6/comp/$/soft-walks/$».row_at : table.get 17 = some «s6/comp/$/soft-walks/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-walks/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-walks/$».nomm : Nomm := (Nomm.n7 (Nomm.n10 12 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.flop.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1886350438) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 28) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 63).fol) (some (Prod.mk (bellAt store table 63) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 28)))) (C (C (C (A 0) (A 29)) (C (A 0) (A 62))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x802))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 16).fol) (some (Prod.mk (bellAt store table 16) (Prod.mk none Sock.dunno)))))))

theorem «s6/comp/$/soft-walks/$».nomm_eq : nommOf store table «s6/comp/$/soft-walks/$».row.c = «s6/comp/$/soft-walks/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-walks/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-walks/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-walks/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-walks/$».row.f) = nommG lib gul t x «s6/comp/$/soft-walks/$».nomm :=
  «s6/comp/$/soft-walks/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-walks/$».row_at row17_checked gul t hx

/-- the formula of row 17: s6/comp/$/soft-walks/$ -/
noncomputable def formula17 : Noun := (C (A 7) x803)

@[link_gen] theorem bell17_formula : (bellAt store table 17).fol = formula17 := by kernel_rfl

/-- the formula of row 63: s15/flop/$ -/
noncomputable def formula63 : Noun := Pill.flop.battery

@[link_gen] theorem bell63_formula : (bellAt store table 63).fol = formula63 := by kernel_rfl

/-- The row of `s6/comp/$/soft-axes/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/soft-axes/$/^0/$».row : Row := row18

theorem «s6/comp/$/soft-axes/$/^0/$».row_at : table.get 18 = some «s6/comp/$/soft-axes/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-axes/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-axes/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7889260)) (Nomm.n0 124)) (Nomm.n11d 1851876717 (Nomm.n1 (A 2057427070488563480409969549402476)) (Nomm.n0 0) (store.env 2)) n352)

theorem «s6/comp/$/soft-axes/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/soft-axes/$/^0/$».row.c = «s6/comp/$/soft-axes/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-axes/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-axes/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-axes/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-axes/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/soft-axes/$/^0/$».nomm :=
  «s6/comp/$/soft-axes/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-axes/$/^0/$».row_at row18_checked gul t hx

/-- the formula of row 18: s6/comp/$/soft-axes/$/^0/$ -/
noncomputable def formula18 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 124)))) (C (C (A 11) (C (C (A 1851876717) (C (A 1) (A 2057427070488563480409969549402476))) (C (A 0) (A 0)))) (C (A 6) x806))))

@[link_gen] theorem bell18_formula : (bellAt store table 18).fol = formula18 := by kernel_rfl

/-- The row of `s6/comp/$/soft-axes/$`. -/
noncomputable abbrev «s6/comp/$/soft-axes/$».row : Row := row19

theorem «s6/comp/$/soft-axes/$».row_at : table.get 19 = some «s6/comp/$/soft-axes/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-axes/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-axes/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 1)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 124)))) (C (C (A 11) (C (C (A 1851876717) (C (A 1) (A 2057427070488563480409969549402476))) (C (A 0) (A 0)))) (C (A 6) x806))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 18).fol) (some (Prod.mk (bellAt store table 18) (Prod.mk none Sock.dunno))))))))

theorem «s6/comp/$/soft-axes/$».nomm_eq : nommOf store table «s6/comp/$/soft-axes/$».row.c = «s6/comp/$/soft-axes/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-axes/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-axes/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-axes/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-axes/$».row.f) = nommG lib gul t x «s6/comp/$/soft-axes/$».nomm :=
  «s6/comp/$/soft-axes/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-axes/$».row_at row19_checked gul t hx

/-- the formula of row 19: s6/comp/$/soft-axes/$ -/
noncomputable def formula19 : Noun := x807

@[link_gen] theorem bell19_formula : (bellAt store table 19).fol = formula19 := by kernel_rfl

/-- The row of `s6/comp/$/soft-fits/$/^0/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/soft-fits/$/^0/$/^0/$».row : Row := row20

theorem «s6/comp/$/soft-fits/$/^0/$/^0/$».row_at : table.get 20 = some «s6/comp/$/soft-fits/$/^0/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-fits/$/^0/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-fits/$/^0/$/^0/$».nomm : Nomm := (Nomm.n7 n357 n358)

theorem «s6/comp/$/soft-fits/$/^0/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/soft-fits/$/^0/$/^0/$».row.c = «s6/comp/$/soft-fits/$/^0/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-fits/$/^0/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-fits/$/^0/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-fits/$/^0/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-fits/$/^0/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/soft-fits/$/^0/$/^0/$».nomm :=
  «s6/comp/$/soft-fits/$/^0/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-fits/$/^0/$/^0/$».row_at row20_checked gul t hx

/-- the formula of row 20: s6/comp/$/soft-fits/$/^0/$/^0/$ -/
noncomputable def formula20 : Noun := (C (A 8) x809)

@[link_gen] theorem bell20_formula : (bellAt store table 20).fol = formula20 := by kernel_rfl

/-- The row of `s6/comp/$/soft-fits/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/soft-fits/$/^0/$».row : Row := row21

theorem «s6/comp/$/soft-fits/$/^0/$».row_at : table.get 21 = some «s6/comp/$/soft-fits/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-fits/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-fits/$/^0/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) x809)) (Nomm.n0 1))) (Nomm.n0 1)) n368)

theorem «s6/comp/$/soft-fits/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/soft-fits/$/^0/$».row.c = «s6/comp/$/soft-fits/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-fits/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-fits/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-fits/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-fits/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/soft-fits/$/^0/$».nomm :=
  «s6/comp/$/soft-fits/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-fits/$/^0/$».row_at row21_checked gul t hx

/-- the formula of row 21: s6/comp/$/soft-fits/$/^0/$ -/
noncomputable def formula21 : Noun := (C (A 8) (C (C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) (C (A 8) x809)) (C (A 0) (A 1))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 248)))) x812))))

@[link_gen] theorem bell21_formula : (bellAt store table 21).fol = formula21 := by kernel_rfl

/-- The row of `s6/comp/$/soft-fits/$`. -/
noncomputable abbrev «s6/comp/$/soft-fits/$».row : Row := row22

theorem «s6/comp/$/soft-fits/$».row_at : table.get 22 = some «s6/comp/$/soft-fits/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-fits/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-fits/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 1)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) (C (A 8) x809)) (C (A 0) (A 1))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 248)))) x812))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 21).fol) (some (Prod.mk (bellAt store table 21) (Prod.mk none Sock.dunno)))))))

theorem «s6/comp/$/soft-fits/$».nomm_eq : nommOf store table «s6/comp/$/soft-fits/$».row.c = «s6/comp/$/soft-fits/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-fits/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-fits/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-fits/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-fits/$».row.f) = nommG lib gul t x «s6/comp/$/soft-fits/$».nomm :=
  «s6/comp/$/soft-fits/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-fits/$».row_at row22_checked gul t hx

/-- the formula of row 22: s6/comp/$/soft-fits/$ -/
noncomputable def formula22 : Noun := (C (A 8) (C (C (A 1) (A 1)) (C (A 8) (C (C (A 1) (C (A 8) (C (C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) (C (A 8) x809)) (C (A 0) (A 1))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 248)))) x812))))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))

@[link_gen] theorem bell22_formula : (bellAt store table 22).fol = formula22 := by kernel_rfl

/-- The row of `s7/jmp-regs/$`. -/
noncomputable abbrev «s7/jmp-regs/$».row : Row := row23

theorem «s7/jmp-regs/$».row_at : table.get 23 = some «s7/jmp-regs/$».row := by kernel_rfl

/-- The nomm of `s7/jmp-regs/$`, as the dump has it. -/
noncomputable def «s7/jmp-regs/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 131071) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 15)) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.murn.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1852994925) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 28) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n0 131071) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 0) (A 6))) (Nomm.n0 1))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 64).fol) (some (Prod.mk (bellAt store table 64) (Prod.mk none Sock.dunno))))))

theorem «s7/jmp-regs/$».nomm_eq : nommOf store table «s7/jmp-regs/$».row.c = «s7/jmp-regs/$».nomm := by kernel_rfl

/-- **The first fact of `s7/jmp-regs/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s7/jmp-regs/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s7/jmp-regs/$».row.k x) :
    minkR lib gul t x (store.env «s7/jmp-regs/$».row.f) = nommG lib gul t x «s7/jmp-regs/$».nomm :=
  «s7/jmp-regs/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s7/jmp-regs/$».row_at row23_checked gul t hx

/-- the formula of row 23: s7/jmp-regs/$ -/
noncomputable def formula23 : Noun := (C (A 8) (C (C (A 9) (C (A 25030634) (C (A 0) (A 131071)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 97710) (C (A 0) (A 131071)))))))) (C (A 0) (A 2))))))))

@[link_gen] theorem bell23_formula : (bellAt store table 23).fol = formula23 := by kernel_rfl

/-- the formula of row 64: s15/murn/$ -/
noncomputable def formula64 : Noun := Pill.murn.battery

@[link_gen] theorem bell64_formula : (bellAt store table 64).fol = formula64 := by kernel_rfl

end Gen.SoftEmit
end Link
end Formalization
