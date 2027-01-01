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

/-- The row of `s6/comp/$/rtls/$`. -/
noncomputable abbrev «s6/comp/$/rtls/$».row : Row := row32

theorem «s6/comp/$/rtls/$».row_at : table.get 32 = some «s6/comp/$/rtls/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/rtls/$`, as the dump has it. -/
noncomputable def «s6/comp/$/rtls/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 1)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 30)))) (C (C (A 1) (A 0)) (C (C (C (A 1) (A 7107698)) (C (C (A 0) (A 6)) (C (A 0) (A 60)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 30) (C (A 0) (A 61))) (C (A 10) (C (C (A 6) (C (A 4) (C (A 0) (A 6)))) (C (A 0) (A 1))))))))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 31).fol) (some (Prod.mk (bellAt store table 31) (Prod.mk none Sock.dunno)))))))

theorem «s6/comp/$/rtls/$».nomm_eq : nommOf store table «s6/comp/$/rtls/$».row.c = «s6/comp/$/rtls/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/rtls/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/rtls/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/rtls/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/rtls/$».row.f) = nommG lib gul t x «s6/comp/$/rtls/$».nomm :=
  «s6/comp/$/rtls/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/rtls/$».row_at row32_checked gul t hx

/-- the formula of row 32: s6/comp/$/rtls/$ -/
noncomputable def formula32 : Noun := (C (A 8) (C (C (A 1) (A 1)) (C (A 8) x796)))

@[link_gen] theorem bell32_formula : (bellAt store table 32).fol = formula32 := by kernel_rfl

/-- The row of `s6/comp/$/conv/$`. -/
noncomputable abbrev «s6/comp/$/conv/$».row : Row := row33

theorem «s6/comp/$/conv/$».row_at : table.get 33 = some «s6/comp/$/conv/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/conv/$`, as the dump has it. -/
noncomputable def «s6/comp/$/conv/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 26)) (Nomm.n6 (Nomm.n3 (Nomm.n0 27)) (Nomm.cons (Nomm.cons (Nomm.cons (Nomm.n1 (A 7761773)) (Nomm.cons (Nomm.n0 12) (Nomm.n0 54))) (Nomm.n1 (A 0))) (Nomm.n0 30)) (Nomm.n0 0)) n454)

theorem «s6/comp/$/conv/$».nomm_eq : nommOf store table «s6/comp/$/conv/$».row.c = «s6/comp/$/conv/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/conv/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/conv/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/conv/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/conv/$».row.f) = nommG lib gul t x «s6/comp/$/conv/$».nomm :=
  «s6/comp/$/conv/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/conv/$».row_at row33_checked gul t hx

/-- the formula of row 33: s6/comp/$/conv/$ -/
noncomputable def formula33 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 26)))) (C (C (A 6) (C (C (A 3) (C (A 0) (A 27))) (C (C (C (C (C (A 1) (A 7761773)) (C (C (A 0) (A 12)) (C (A 0) (A 54)))) (C (A 1) (A 0))) (C (A 0) (A 30))) (C (A 0) (A 0))))) (C (A 8) x801))))

@[link_gen] theorem bell33_formula : (bellAt store table 33).fol = formula33 := by kernel_rfl

/-- the formula of row 69: s15/scag/$ -/
noncomputable def formula69 : Noun := Pill.scag.battery

@[link_gen] theorem bell69_formula : (bellAt store table 69).fol = formula69 := by kernel_rfl

/-- the formula of row 70: s15/slag/$ -/
noncomputable def formula70 : Noun := Pill.slag.battery

@[link_gen] theorem bell70_formula : (bellAt store table 70).fol = formula70 := by kernel_rfl

/-- The row of `s6/comp/$/soft-back/$`. -/
noncomputable abbrev «s6/comp/$/soft-back/$».row : Row := row34

theorem «s6/comp/$/soft-back/$».row_at : table.get 34 = some «s6/comp/$/soft-back/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-back/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-back/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 63487) (Nomm.n0 1)) n477)

theorem «s6/comp/$/soft-back/$».nomm_eq : nommOf store table «s6/comp/$/soft-back/$».row.c = «s6/comp/$/soft-back/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-back/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-back/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-back/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-back/$».row.f) = nommG lib gul t x «s6/comp/$/soft-back/$».nomm :=
  «s6/comp/$/soft-back/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-back/$».row_at row34_checked gul t hx

/-- the formula of row 34: s6/comp/$/soft-back/$ -/
noncomputable def formula34 : Noun := (C (A 8) (C (C (A 0) (A 63487)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) x808))))

@[link_gen] theorem bell34_formula : (bellAt store table 34).fol = formula34 := by kernel_rfl

/-- The row of `s6/comp/$/soft-emit/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/soft-emit/$/^0/$».row : Row := row35

theorem «s6/comp/$/soft-emit/$/^0/$».row_at : table.get 35 = some «s6/comp/$/soft-emit/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-emit/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-emit/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 6)) (Nomm.cons (Nomm.n0 62) (Nomm.n0 2046)) n490)

theorem «s6/comp/$/soft-emit/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/soft-emit/$/^0/$».row.c = «s6/comp/$/soft-emit/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-emit/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-emit/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-emit/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-emit/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/soft-emit/$/^0/$».nomm :=
  «s6/comp/$/soft-emit/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-emit/$/^0/$».row_at row35_checked gul t hx

/-- the formula of row 35: s6/comp/$/soft-emit/$/^0/$ -/
noncomputable def formula35 : Noun := (C (A 6) x812)

@[link_gen] theorem bell35_formula : (bellAt store table 35).fol = formula35 := by kernel_rfl

/-- The row of `s6/comp/$/soft-emit/$/^4/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/soft-emit/$/^4/$/^0/$».row : Row := row36

theorem «s6/comp/$/soft-emit/$/^4/$/^0/$».row_at : table.get 36 = some «s6/comp/$/soft-emit/$/^4/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-emit/$/^4/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-emit/$/^4/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 6)) (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 262142)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 65535) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n0 12) (Nomm.n10 2 (Nomm.n4 (Nomm.n0 12)) (Nomm.n0 6)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 524286 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 137438953471) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.dec.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6514020) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 30) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 57).fol) (some (Prod.mk (bellAt store table 57) (Prod.mk none Sock.dunno)))))) (Nomm.n0 3)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 36).fol) (some (Prod.mk (bellAt store table 36) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 1048574 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.cons (Nomm.cons (Nomm.n0 6) (Nomm.n0 2)) (Nomm.n0 1048574)))))))))))

theorem «s6/comp/$/soft-emit/$/^4/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/soft-emit/$/^4/$/^0/$».row.c = «s6/comp/$/soft-emit/$/^4/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-emit/$/^4/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-emit/$/^4/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-emit/$/^4/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-emit/$/^4/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/soft-emit/$/^4/$/^0/$».nomm :=
  «s6/comp/$/soft-emit/$/^4/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-emit/$/^4/$/^0/$».row_at row36_checked gul t hx

/-- the formula of row 36: s6/comp/$/soft-emit/$/^4/$/^0/$ -/
noncomputable def formula36 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) x814))

@[link_gen] theorem bell36_formula : (bellAt store table 36).fol = formula36 := by kernel_rfl

/-- The row of `s6/comp/$/soft-emit/$/^4/$/^1/$`. -/
noncomputable abbrev «s6/comp/$/soft-emit/$/^4/$/^1/$».row : Row := row37

theorem «s6/comp/$/soft-emit/$/^4/$/^1/$».row_at : table.get 37 = some «s6/comp/$/soft-emit/$/^4/$/^1/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-emit/$/^4/$/^1/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-emit/$/^4/$/^1/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 14)) (Nomm.cons (Nomm.cons (Nomm.n0 62) (Nomm.n0 254)) (Nomm.n0 1048574)) (Nomm.n6 (Nomm.n3 (Nomm.n0 6)) (Nomm.n7 (Nomm.cons (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 13)) (Nomm.n0 254) (Nomm.n0 26)) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 524287) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 1701736302) (A 0)) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) Pill.comp.hd82a2c215bb8)) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 498) (Nomm.cons (Nomm.n0 499) (Nomm.cons (Nomm.n0 6) (Nomm.cons (Nomm.n0 60) (Nomm.n0 254))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 12).fol) (some (Prod.mk (bellAt store table 12) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 4194302 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n10 62 (Nomm.n0 2) (Nomm.n10 14 (Nomm.n0 125) (Nomm.n10 6 (Nomm.n0 61) (Nomm.n0 7)))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 37).fol) (some (Prod.mk (bellAt store table 37) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 8388606 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.cons (Nomm.cons (Nomm.n0 4) (Nomm.n0 124)) (Nomm.n0 8388606))))))))))) (Nomm.n0 0)))

theorem «s6/comp/$/soft-emit/$/^4/$/^1/$».nomm_eq : nommOf store table «s6/comp/$/soft-emit/$/^4/$/^1/$».row.c = «s6/comp/$/soft-emit/$/^4/$/^1/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-emit/$/^4/$/^1/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-emit/$/^4/$/^1/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-emit/$/^4/$/^1/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-emit/$/^4/$/^1/$».row.f) = nommG lib gul t x «s6/comp/$/soft-emit/$/^4/$/^1/$».nomm :=
  «s6/comp/$/soft-emit/$/^4/$/^1/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-emit/$/^4/$/^1/$».row_at row37_checked gul t hx

/-- the formula of row 37: s6/comp/$/soft-emit/$/^4/$/^1/$ -/
noncomputable def formula37 : Noun := (C (A 6) x817)

@[link_gen] theorem bell37_formula : (bellAt store table 37).fol = formula37 := by kernel_rfl

/-- The row of `s6/comp/$/soft-emit/$/^4/$`. -/
noncomputable abbrev «s6/comp/$/soft-emit/$/^4/$».row : Row := row38

theorem «s6/comp/$/soft-emit/$/^4/$».row_at : table.get 38 = some «s6/comp/$/soft-emit/$/^4/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-emit/$/^4/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-emit/$/^4/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) n517)

theorem «s6/comp/$/soft-emit/$/^4/$».nomm_eq : nommOf store table «s6/comp/$/soft-emit/$/^4/$».row.c = «s6/comp/$/soft-emit/$/^4/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-emit/$/^4/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-emit/$/^4/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-emit/$/^4/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-emit/$/^4/$».row.f) = nommG lib gul t x «s6/comp/$/soft-emit/$/^4/$».nomm :=
  «s6/comp/$/soft-emit/$/^4/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-emit/$/^4/$».row_at row38_checked gul t hx

/-- the formula of row 38: s6/comp/$/soft-emit/$/^4/$ -/
noncomputable def formula38 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 8) Pill.comp.hf4ad0ec4c7b4)))

@[link_gen] theorem bell38_formula : (bellAt store table 38).fol = formula38 := by kernel_rfl

/-- the formula of row 71: s15/lent/$ -/
noncomputable def formula71 : Noun := Pill.lent.battery

@[link_gen] theorem bell71_formula : (bellAt store table 71).fol = formula71 := by kernel_rfl

/-- The row of `s6/comp/$/soft-emit/$/^6/$`. -/
noncomputable abbrev «s6/comp/$/soft-emit/$/^6/$».row : Row := row39

theorem «s6/comp/$/soft-emit/$/^6/$».row_at : table.get 39 = some «s6/comp/$/soft-emit/$/^6/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-emit/$/^6/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-emit/$/^6/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 12)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n3 (Nomm.n0 13)) (Nomm.cons (Nomm.cons (Nomm.n1 (A 7761773)) (Nomm.cons (Nomm.n0 24) (Nomm.n0 26))) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 25) (Nomm.n0 27)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 39).fol) (some (Prod.mk (bellAt store table 39) (Prod.mk none Sock.dunno)))))) (Nomm.n0 0)))

theorem «s6/comp/$/soft-emit/$/^6/$».nomm_eq : nommOf store table «s6/comp/$/soft-emit/$/^6/$».row.c = «s6/comp/$/soft-emit/$/^6/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-emit/$/^6/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-emit/$/^6/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-emit/$/^6/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-emit/$/^6/$».row.f) = nommG lib gul t x «s6/comp/$/soft-emit/$/^6/$».nomm :=
  «s6/comp/$/soft-emit/$/^6/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-emit/$/^6/$».row_at row39_checked gul t hx

/-- the formula of row 39: s6/comp/$/soft-emit/$/^6/$ -/
noncomputable def formula39 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 3) (C (A 0) (A 13))) (C (C (C (C (A 1) (A 7761773)) (C (C (A 0) (A 24)) (C (A 0) (A 26)))) Pill.comp.hb7de75ab941a) (C (A 0) (A 0))))))))

@[link_gen] theorem bell39_formula : (bellAt store table 39).fol = formula39 := by kernel_rfl

end Gen.SoftEmit
end Link
end Formalization
