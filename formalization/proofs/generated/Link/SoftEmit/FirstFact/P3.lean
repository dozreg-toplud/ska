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

/-- The row of `s7/get-regs/$`. -/
noncomputable abbrev «s7/get-regs/$».row : Row := row24

theorem «s7/get-regs/$».row_at : table.get 24 = some «s7/get-regs/$».row := by kernel_rfl

/-- The nomm of `s7/get-regs/$`, as the dump has it. -/
noncomputable def «s7/get-regs/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 7171433)) (Nomm.n0 12)) (Nomm.n7 (Nomm.n0 6) (Nomm.cons (Nomm.n0 7) (Nomm.n1 (A 0)))) n405)

theorem «s7/get-regs/$».nomm_eq : nommOf store table «s7/get-regs/$».row.c = «s7/get-regs/$».nomm := by kernel_rfl

/-- **The first fact of `s7/get-regs/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s7/get-regs/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s7/get-regs/$».row.k x) :
    minkR lib gul t x (store.env «s7/get-regs/$».row.f) = nommG lib gul t x «s7/get-regs/$».nomm :=
  «s7/get-regs/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s7/get-regs/$».row_at row24_checked gul t hx

/-- the formula of row 24: s7/get-regs/$ -/
noncomputable def formula24 : Noun := (C (A 6) x821)

@[link_gen] theorem bell24_formula : (bellAt store table 24).fol = formula24 := by kernel_rfl

/-- The row of `s6/comp/$/soft-free/$/^0/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/soft-free/$/^0/$/^0/$».row : Row := row25

theorem «s6/comp/$/soft-free/$/^0/$/^0/$».row_at : table.get 25 = some «s6/comp/$/soft-free/$/^0/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-free/$/^0/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-free/$/^0/$/^0/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 268435455) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 15)) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.lien.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1852139884) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 16383) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 7171938) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) x821)) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 24).fol) (some (Prod.mk (bellAt store table 24) (Prod.mk none Sock.dunno))))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 268435455) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 4091) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.has.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7561576) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 65).fol) (some (Prod.mk (bellAt store table 65) (Prod.mk none Sock.dunno))))))

theorem «s6/comp/$/soft-free/$/^0/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/soft-free/$/^0/$/^0/$».row.c = «s6/comp/$/soft-free/$/^0/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-free/$/^0/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-free/$/^0/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-free/$/^0/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-free/$/^0/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/soft-free/$/^0/$/^0/$».nomm :=
  «s6/comp/$/soft-free/$/^0/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-free/$/^0/$/^0/$».row_at row25_checked gul t hx

/-- the formula of row 25: s6/comp/$/soft-free/$/^0/$/^0/$ -/
noncomputable def formula25 : Noun := (C (A 8) (C (C (A 9) (C (A 195550) (C (A 0) (A 268435455)))) (C (A 9) (C (A 2) (C (A 10) x822)))))

@[link_gen] theorem bell25_formula : (bellAt store table 25).fol = formula25 := by kernel_rfl

/-- the formula of row 65: s15/lien/$ -/
noncomputable def formula65 : Noun := Pill.lien.battery

@[link_gen] theorem bell65_formula : (bellAt store table 65).fol = formula65 := by kernel_rfl

/-- The row of `s6/comp/$/soft-free/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/soft-free/$/^0/$».row : Row := row26

theorem «s6/comp/$/soft-free/$/^0/$».row_at : table.get 26 = some «s6/comp/$/soft-free/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-free/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-free/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 6)) (Nomm.n1 (A 0)) n429)

theorem «s6/comp/$/soft-free/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/soft-free/$/^0/$».row.c = «s6/comp/$/soft-free/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-free/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-free/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-free/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-free/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/soft-free/$/^0/$».nomm :=
  «s6/comp/$/soft-free/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-free/$/^0/$».row_at row26_checked gul t hx

/-- the formula of row 26: s6/comp/$/soft-free/$/^0/$ -/
noncomputable def formula26 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 1) (A 0)) (C (A 6) x828))))

@[link_gen] theorem bell26_formula : (bellAt store table 26).fol = formula26 := by kernel_rfl

/-- the formula of row 66: None -/
noncomputable def formula66 : Noun := Pill.by.got.battery

@[link_gen] theorem bell66_formula : (bellAt store table 66).fol = formula66 := by kernel_rfl

/-- the formula of row 67: s15/lien/$ -/
noncomputable def formula67 : Noun := Pill.lien.battery

@[link_gen] theorem bell67_formula : (bellAt store table 67).fol = formula67 := by kernel_rfl

/-- The row of `s6/comp/$/soft-free/$`. -/
noncomputable abbrev «s6/comp/$/soft-free/$».row : Row := row27

theorem «s6/comp/$/soft-free/$».row_at : table.get 27 = some «s6/comp/$/soft-free/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-free/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-free/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.cons (Nomm.n0 28) (Nomm.n1 (A 0))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 1) (A 0)) (C (A 6) x828))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 26).fol) (some (Prod.mk (bellAt store table 26) (Prod.mk none Sock.dunno))))))))

theorem «s6/comp/$/soft-free/$».nomm_eq : nommOf store table «s6/comp/$/soft-free/$».row.c = «s6/comp/$/soft-free/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-free/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-free/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-free/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-free/$».row.f) = nommG lib gul t x «s6/comp/$/soft-free/$».nomm :=
  «s6/comp/$/soft-free/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-free/$».row_at row27_checked gul t hx

/-- the formula of row 27: s6/comp/$/soft-free/$ -/
noncomputable def formula27 : Noun := (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (C (A 0) (A 28)) (C (A 1) (A 0))) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 1) (A 0)) (C (A 6) x828))))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))))

@[link_gen] theorem bell27_formula : (bellAt store table 27).fol = formula27 := by kernel_rfl

/-- The row of `s6/rets-size/$`. -/
noncomputable abbrev «s6/rets-size/$».row : Row := row28

theorem «s6/rets-size/$».row_at : table.get 28 = some «s6/rets-size/$».row := by kernel_rfl

/-- The nomm of `s6/rets-size/$`, as the dump has it. -/
noncomputable def «s6/rets-size/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 6)) (Nomm.n1 (A 1)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 524287) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.add.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6579297) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 26) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 28).fol) (some (Prod.mk (bellAt store table 28) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 27) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 28).fol) (some (Prod.mk (bellAt store table 28) (Prod.mk none Sock.dunno))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 68).fol) (some (Prod.mk (bellAt store table 68) (Prod.mk none Sock.dunno)))))))

theorem «s6/rets-size/$».nomm_eq : nommOf store table «s6/rets-size/$».row.c = «s6/rets-size/$».nomm := by kernel_rfl

/-- **The first fact of `s6/rets-size/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/rets-size/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/rets-size/$».row.k x) :
    minkR lib gul t x (store.env «s6/rets-size/$».row.f) = nommG lib gul t x «s6/rets-size/$».nomm :=
  «s6/rets-size/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/rets-size/$».row_at row28_checked gul t hx

/-- the formula of row 28: s6/rets-size/$ -/
noncomputable def formula28 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 1) (A 1)) Pill.nha70461879b8f)))

@[link_gen] theorem bell28_formula : (bellAt store table 28).fol = formula28 := by kernel_rfl

/-- the formula of row 68: s16/add/$ -/
noncomputable def formula68 : Noun := Pill.add.battery

@[link_gen] theorem bell68_formula : (bellAt store table 68).fol = formula68 := by kernel_rfl

/-- The row of `s6/comp/$/rets-regs/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/rets-regs/$/^0/$».row : Row := row29

theorem «s6/comp/$/rets-regs/$/^0/$».row_at : table.get 29 = some «s6/comp/$/rets-regs/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/rets-regs/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/rets-regs/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 14)) (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 33554431) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.flop.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1886350438) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 63).fol) (some (Prod.mk (bellAt store table 63) (Prod.mk none Sock.dunno)))))) (Nomm.n0 254)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n0 12) (Nomm.n10 2 (Nomm.n4 (Nomm.n0 12)) (Nomm.n0 6)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 510 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.n7 (Nomm.n10 14 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 134217727) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.dec.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6514020) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 62) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 57).fol) (some (Prod.mk (bellAt store table 57) (Prod.mk none Sock.dunno)))))) (Nomm.n10 6 (Nomm.cons (Nomm.n0 2) (Nomm.n0 14)) (Nomm.n0 3))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 29).fol) (some (Prod.mk (bellAt store table 29) (Prod.mk none Sock.dunno))))))))))

theorem «s6/comp/$/rets-regs/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/rets-regs/$/^0/$».row.c = «s6/comp/$/rets-regs/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/rets-regs/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/rets-regs/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/rets-regs/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/rets-regs/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/rets-regs/$/^0/$».nomm :=
  «s6/comp/$/rets-regs/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/rets-regs/$/^0/$».row_at row29_checked gul t hx

/-- the formula of row 29: s6/comp/$/rets-regs/$/^0/$ -/
noncomputable def formula29 : Noun := x830

@[link_gen] theorem bell29_formula : (bellAt store table 29).fol = formula29 := by kernel_rfl

/-- The row of `s6/comp/$/rets-regs/$`. -/
noncomputable abbrev «s6/comp/$/rets-regs/$».row : Row := row30

theorem «s6/comp/$/rets-regs/$».row_at : table.get 30 = some «s6/comp/$/rets-regs/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/rets-regs/$`, as the dump has it. -/
noncomputable def «s6/comp/$/rets-regs/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 1) (A 1)) Pill.nha70461879b8f)))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 28).fol) (some (Prod.mk (bellAt store table 28) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 x830) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 29).fol) (some (Prod.mk (bellAt store table 29) (Prod.mk none Sock.dunno))))))))

theorem «s6/comp/$/rets-regs/$».nomm_eq : nommOf store table «s6/comp/$/rets-regs/$».row.c = «s6/comp/$/rets-regs/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/rets-regs/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/rets-regs/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/rets-regs/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/rets-regs/$».row.f) = nommG lib gul t x «s6/comp/$/rets-regs/$».nomm :=
  «s6/comp/$/rets-regs/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/rets-regs/$».row_at row30_checked gul t hx

/-- the formula of row 30: s6/comp/$/rets-regs/$ -/
noncomputable def formula30 : Noun := (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 5620) (C (A 0) (A 127)))) Pill.comp.hc5808a113229)) (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) x830) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))))

@[link_gen] theorem bell30_formula : (bellAt store table 30).fol = formula30 := by kernel_rfl

/-- The row of `s6/comp/$/rtls/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/rtls/$/^0/$».row : Row := row31

theorem «s6/comp/$/rtls/$/^0/$».row_at : table.get 31 = some «s6/comp/$/rtls/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/rtls/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/rtls/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 30)) (Nomm.n1 (A 0)) (Nomm.cons (Nomm.cons (Nomm.n1 (A 7107698)) (Nomm.cons (Nomm.n0 6) (Nomm.n0 60))) (Nomm.n7 (Nomm.n10 30 (Nomm.n0 61) (Nomm.n10 6 (Nomm.n4 (Nomm.n0 6)) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 31).fol) (some (Prod.mk (bellAt store table 31) (Prod.mk none Sock.dunno)))))))

theorem «s6/comp/$/rtls/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/rtls/$/^0/$».row.c = «s6/comp/$/rtls/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/rtls/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/rtls/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/rtls/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/rtls/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/rtls/$/^0/$».nomm :=
  «s6/comp/$/rtls/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/rtls/$/^0/$».row_at row31_checked gul t hx

/-- the formula of row 31: s6/comp/$/rtls/$/^0/$ -/
noncomputable def formula31 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 30)))) (C (C (A 1) (A 0)) (C (C (C (A 1) (A 7107698)) (C (C (A 0) (A 6)) (C (A 0) (A 60)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 30) (C (A 0) (A 61))) (C (A 10) (C (C (A 6) (C (A 4) (C (A 0) (A 6)))) (C (A 0) (A 1))))))))))))

@[link_gen] theorem bell31_formula : (bellAt store table 31).fol = formula31 := by kernel_rfl

end Gen.SoftEmit
end Link
end Formalization
