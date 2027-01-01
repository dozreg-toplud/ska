import proofs.generated.Link.RunTrap.FirstFact.Defs

/-
The first fact of some arms of this table (`ARM.runs_nomm`): `+mink` on the arm's formula in the pill returns what the
Lean evaluator of nomm returns on the arm's nomm.  It follows from the row's check by the theorem of the checker.
Arms: s6/comp/$/add-ops/$ s6/comp/$/emir/$ s6/comp/$/emit/$ s6/comp/$/bomb/$ s6/comp/$/callee-compiled/$ s6/comp/$/callee-need/$ s6/comp/$/callee-sure/$ s6/scc-of/$ s6/compile-scc-in/$/^0/$ s6/compile-scc-in/$ s6/compile-scc/$ s3/compiled-nary/$ s6/compile-unary/$ s3/compiled-mono/$ s7/need/$ s7/lazy-way/$+ s15/set/$/^0/$+ s7/sure/$ s7/lazy-ent/$ s6/comp/$/flatten-need/$ s6/comp/$/lax-whole/$ s6/comp/$/insert-hop/$ s6/comp/$/copy-need-make-ops/$/^0/$ s6/comp/$/copy-need-make-ops/$ s6/comp/$/ent-ne/$ s6/comp/$/copy-lazy/$/^1/$ s6/comp/$/copy-lazy/$/^3/$ s6/comp/$/copy-lazy/$ s6/comp/$/copy/$ s6/comp/$/must/$ s6/comp/$/must-at/$ s6/comp/$/split-need/$ s6/comp/$/sure-require-look/$/^0/$/^0/$ s6/comp/$/sure-require-look/$/^0/$ s6/looks/$ s6/comp/$/sure-require-look/$+ s6/comp/$/split-sure/$/^0/$ s6/comp/$/split-sure/$+ s6/gep/$ s6/comp/$/set-tag/$ s6/comp/$/soft-rel/$ s6/comp/$/fork-need/$/^0/$ s6/comp/$/fork-need/$ s6/comp/$/fork-sure/$ s6/comp/$/forl/$ s6/comp/$/from-sure/$ s6/comp/$/from/$/^0/$ s6/comp/$/from/$ s6/comp/$/ent-if/$ s6/comp/$/lazy-bound/$ s6/comp/$/mono-try-call/$/^0/$ s6/comp/$/mono-try-call/$ s6/comp/$/need-ord-alloc-regs/$ s6/comp/$/rets-need/$ s6/comp/$/run/$/^0/mine s6/comp/$/run/$/^0/done-next s6/comp/$/run/$/^0/simple-next s6/comp/$/side/$ s6/comp/$/laze-bound/$ s6/comp/$/laze-side/$ s6/comp/$/laze-sect/$ s6/comp/$/soft-name/$ s6/comp/$/soft-new/$ s6/comp/$/soft-axes/$/^0/$ s6/comp/$/soft-axes/$ s6/hinted/$+ s6/comp/$/laze-past/$ s6/sure-at/$ s6/need-soft/$ s6/none-equivalent/$+ s6/comp/$/laze-none-equivalent/$+ s8/safe-nomm/$ s8/safe-fol-fol/$ s6/comp/$/soft-bond/$+ s6/comp/$/soft-look/$ s6/comp/$/soft-sane/$ s6/comp/$/soft-end/$ s6/comp/$/soft-from/$/^0/$ s6/comp/$/soft-from/$/^1/$ s6/comp/$/soft-from/$ s6/need-ord-edit/$ s6/sound-far/$+ s6/comp/$/sound/$ s6/need-to-ordered/$+ s6/comp/$/past-if/$ s6/rets-size/$ s6/comp/$/rets-regs/$/^0/$ s6/comp/$/rets-regs/$ s6/comp/$/rtls/$/^0/$ s6/comp/$/rtls/$ s6/comp/$/spread/$ s6/comp/$/whole-of/$ s6/comp/$/run/$/^0/$ s6/comp/$/run/$ s6/comp/$/cell-sound/$ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.RunTrap

open Nock

open SkaModel

/-- The row of `s6/comp/$/past-if/$`. -/
noncomputable abbrev «s6/comp/$/past-if/$».row : Row := row88

theorem «s6/comp/$/past-if/$».row_at : table.get 88 = some «s6/comp/$/past-if/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/past-if/$`, as the dump has it. -/
noncomputable def «s6/comp/$/past-if/$».nomm : Nomm := (Nomm.n6 n597 (Nomm.cons (Nomm.n0 12) (Nomm.n0 30)) n601)

theorem «s6/comp/$/past-if/$».nomm_eq : nommOf store table «s6/comp/$/past-if/$».row.c = «s6/comp/$/past-if/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/past-if/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/past-if/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/past-if/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/past-if/$».row.f) = nommG lib gul t x «s6/comp/$/past-if/$».nomm :=
  «s6/comp/$/past-if/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/past-if/$».row_at row88_checked gul t hx

/-- the formula of row 88: s6/comp/$/past-if/$ -/
noncomputable def formula88 : Noun := (C (A 6) x906)

@[link_gen] theorem bell88_formula : (bellAt store table 88).fol = formula88 := by kernel_rfl

/-- The row of `s6/rets-size/$`. -/
noncomputable abbrev «s6/rets-size/$».row : Row := row89

theorem «s6/rets-size/$».row_at : table.get 89 = some «s6/rets-size/$».row := by kernel_rfl

/-- The nomm of `s6/rets-size/$`, as the dump has it. -/
noncomputable def «s6/rets-size/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 6)) (Nomm.n1 (A 1)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 524287) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.add.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6579297) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 26) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 89).fol) (some (Prod.mk (bellAt store table 89) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 27) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 89).fol) (some (Prod.mk (bellAt store table 89) (Prod.mk none Sock.dunno))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 253).fol) (some (Prod.mk (bellAt store table 253) (Prod.mk none Sock.dunno)))))))

theorem «s6/rets-size/$».nomm_eq : nommOf store table «s6/rets-size/$».row.c = «s6/rets-size/$».nomm := by kernel_rfl

/-- **The first fact of `s6/rets-size/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/rets-size/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/rets-size/$».row.k x) :
    minkR lib gul t x (store.env «s6/rets-size/$».row.f) = nommG lib gul t x «s6/rets-size/$».nomm :=
  «s6/rets-size/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/rets-size/$».row_at row89_checked gul t hx

/-- the formula of row 89: s6/rets-size/$ -/
noncomputable def formula89 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 1) (A 1)) Pill.nha70461879b8f)))

@[link_gen] theorem bell89_formula : (bellAt store table 89).fol = formula89 := by kernel_rfl

/-- the formula of row 253: s16/add/$ -/
noncomputable def formula253 : Noun := Pill.add.battery

@[link_gen] theorem bell253_formula : (bellAt store table 253).fol = formula253 := by kernel_rfl

/-- The row of `s6/comp/$/rets-regs/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/rets-regs/$/^0/$».row : Row := row90

theorem «s6/comp/$/rets-regs/$/^0/$».row_at : table.get 90 = some «s6/comp/$/rets-regs/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/rets-regs/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/rets-regs/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 14)) (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 33554431) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.flop.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1886350438) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 254).fol) (some (Prod.mk (bellAt store table 254) (Prod.mk none Sock.dunno)))))) (Nomm.n0 254)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.cons (Nomm.n0 12) (Nomm.n10 2 (Nomm.n4 (Nomm.n0 12)) (Nomm.n0 6)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 510 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.n7 (Nomm.n10 14 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 134217727) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.dec.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6514020) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 62) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 239).fol) (some (Prod.mk (bellAt store table 239) (Prod.mk none Sock.dunno)))))) (Nomm.n10 6 (Nomm.cons (Nomm.n0 2) (Nomm.n0 14)) (Nomm.n0 3))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 90).fol) (some (Prod.mk (bellAt store table 90) (Prod.mk none Sock.dunno))))))))))

theorem «s6/comp/$/rets-regs/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/rets-regs/$/^0/$».row.c = «s6/comp/$/rets-regs/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/rets-regs/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/rets-regs/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/rets-regs/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/rets-regs/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/rets-regs/$/^0/$».nomm :=
  «s6/comp/$/rets-regs/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/rets-regs/$/^0/$».row_at row90_checked gul t hx

/-- the formula of row 90: s6/comp/$/rets-regs/$/^0/$ -/
noncomputable def formula90 : Noun := x908

@[link_gen] theorem bell90_formula : (bellAt store table 90).fol = formula90 := by kernel_rfl

/-- the formula of row 254: s15/flop/$ -/
noncomputable def formula254 : Noun := Pill.flop.battery

@[link_gen] theorem bell254_formula : (bellAt store table 254).fol = formula254 := by kernel_rfl

/-- The row of `s6/comp/$/rets-regs/$`. -/
noncomputable abbrev «s6/comp/$/rets-regs/$».row : Row := row91

theorem «s6/comp/$/rets-regs/$».row_at : table.get 91 = some «s6/comp/$/rets-regs/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/rets-regs/$`, as the dump has it. -/
noncomputable def «s6/comp/$/rets-regs/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 1) (A 1)) Pill.nha70461879b8f)))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 89).fol) (some (Prod.mk (bellAt store table 89) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 x908) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 90).fol) (some (Prod.mk (bellAt store table 90) (Prod.mk none Sock.dunno))))))))

theorem «s6/comp/$/rets-regs/$».nomm_eq : nommOf store table «s6/comp/$/rets-regs/$».row.c = «s6/comp/$/rets-regs/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/rets-regs/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/rets-regs/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/rets-regs/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/rets-regs/$».row.f) = nommG lib gul t x «s6/comp/$/rets-regs/$».nomm :=
  «s6/comp/$/rets-regs/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/rets-regs/$».row_at row91_checked gul t hx

/-- the formula of row 91: s6/comp/$/rets-regs/$ -/
noncomputable def formula91 : Noun := (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 5620) (C (A 0) (A 127)))) Pill.comp.hc5808a113229)) (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) x908) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))))

@[link_gen] theorem bell91_formula : (bellAt store table 91).fol = formula91 := by kernel_rfl

/-- The row of `s6/comp/$/rtls/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/rtls/$/^0/$».row : Row := row92

theorem «s6/comp/$/rtls/$/^0/$».row_at : table.get 92 = some «s6/comp/$/rtls/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/rtls/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/rtls/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 30)) (Nomm.n1 (A 0)) (Nomm.cons (Nomm.cons (Nomm.n1 (A 7107698)) (Nomm.cons (Nomm.n0 6) (Nomm.n0 60))) (Nomm.n7 (Nomm.n10 30 (Nomm.n0 61) (Nomm.n10 6 (Nomm.n4 (Nomm.n0 6)) (Nomm.n0 1))) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 92).fol) (some (Prod.mk (bellAt store table 92) (Prod.mk none Sock.dunno)))))))

theorem «s6/comp/$/rtls/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/rtls/$/^0/$».row.c = «s6/comp/$/rtls/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/rtls/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/rtls/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/rtls/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/rtls/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/rtls/$/^0/$».nomm :=
  «s6/comp/$/rtls/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/rtls/$/^0/$».row_at row92_checked gul t hx

/-- the formula of row 92: s6/comp/$/rtls/$/^0/$ -/
noncomputable def formula92 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 30)))) (C (C (A 1) (A 0)) (C (C (C (A 1) (A 7107698)) (C (C (A 0) (A 6)) (C (A 0) (A 60)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 30) (C (A 0) (A 61))) (C (A 10) (C (C (A 6) (C (A 4) (C (A 0) (A 6)))) (C (A 0) (A 1))))))))))))

@[link_gen] theorem bell92_formula : (bellAt store table 92).fol = formula92 := by kernel_rfl

/-- The row of `s6/comp/$/rtls/$`. -/
noncomputable abbrev «s6/comp/$/rtls/$».row : Row := row93

theorem «s6/comp/$/rtls/$».row_at : table.get 93 = some «s6/comp/$/rtls/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/rtls/$`, as the dump has it. -/
noncomputable def «s6/comp/$/rtls/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 1)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 30)))) (C (C (A 1) (A 0)) (C (C (C (A 1) (A 7107698)) (C (C (A 0) (A 6)) (C (A 0) (A 60)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 30) (C (A 0) (A 61))) (C (A 10) (C (C (A 6) (C (A 4) (C (A 0) (A 6)))) (C (A 0) (A 1))))))))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 92).fol) (some (Prod.mk (bellAt store table 92) (Prod.mk none Sock.dunno)))))))

theorem «s6/comp/$/rtls/$».nomm_eq : nommOf store table «s6/comp/$/rtls/$».row.c = «s6/comp/$/rtls/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/rtls/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/rtls/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/rtls/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/rtls/$».row.f) = nommG lib gul t x «s6/comp/$/rtls/$».nomm :=
  «s6/comp/$/rtls/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/rtls/$».row_at row93_checked gul t hx

/-- the formula of row 93: s6/comp/$/rtls/$ -/
noncomputable def formula93 : Noun := (C (A 8) (C (C (A 1) (A 1)) (C (A 8) x909)))

@[link_gen] theorem bell93_formula : (bellAt store table 93).fol = formula93 := by kernel_rfl

/-- The row of `s6/comp/$/spread/$`. -/
noncomputable abbrev «s6/comp/$/spread/$».row : Row := row94

theorem «s6/comp/$/spread/$».row_at : table.get 94 = some «s6/comp/$/spread/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/spread/$`, as the dump has it. -/
noncomputable def «s6/comp/$/spread/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 13)) n611 n616)

theorem «s6/comp/$/spread/$».nomm_eq : nommOf store table «s6/comp/$/spread/$».row.c = «s6/comp/$/spread/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/spread/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/spread/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/spread/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/spread/$».row.f) = nommG lib gul t x «s6/comp/$/spread/$».nomm :=
  «s6/comp/$/spread/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/spread/$».row_at row94_checked gul t hx

/-- the formula of row 94: s6/comp/$/spread/$ -/
noncomputable def formula94 : Noun := (C (A 6) x916)

@[link_gen] theorem bell94_formula : (bellAt store table 94).fol = formula94 := by kernel_rfl

/-- the formula of row 122: s6/comp/$/split/$ -/
noncomputable def formula122 : Noun := Pill.comp.split.battery

@[link_gen] theorem bell122_formula : (bellAt store table 122).fol = formula122 := by kernel_rfl

/-- the formula of row 147: s6/comp/$/kerf/$ -/
noncomputable def formula147 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x911)))

@[link_gen] theorem bell147_formula : (bellAt store table 147).fol = formula147 := by kernel_rfl

/-- The row of `s6/comp/$/whole-of/$`. -/
noncomputable abbrev «s6/comp/$/whole-of/$».row : Row := row95

theorem «s6/comp/$/whole-of/$».row_at : table.get 95 = some «s6/comp/$/whole-of/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/whole-of/$`, as the dump has it. -/
noncomputable def «s6/comp/$/whole-of/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 12)) (Nomm.n6 (Nomm.n3 (Nomm.n0 13)) (Nomm.cons (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 26)) (Nomm.n0 30)) (Nomm.n0 0)) n631)

theorem «s6/comp/$/whole-of/$».nomm_eq : nommOf store table «s6/comp/$/whole-of/$».row.c = «s6/comp/$/whole-of/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/whole-of/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/whole-of/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/whole-of/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/whole-of/$».row.f) = nommG lib gul t x «s6/comp/$/whole-of/$».nomm :=
  «s6/comp/$/whole-of/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/whole-of/$».row_at row95_checked gul t hx

/-- the formula of row 95: s6/comp/$/whole-of/$ -/
noncomputable def formula95 : Noun := (C (A 6) x921)

@[link_gen] theorem bell95_formula : (bellAt store table 95).fol = formula95 := by kernel_rfl

/-- the formula of row 255: s15/slag/$ -/
noncomputable def formula255 : Noun := Pill.slag.battery

@[link_gen] theorem bell255_formula : (bellAt store table 255).fol = formula255 := by kernel_rfl

/-- the formula of row 256: s15/scag/$ -/
noncomputable def formula256 : Noun := Pill.scag.battery

@[link_gen] theorem bell256_formula : (bellAt store table 256).fol = formula256 := by kernel_rfl

end Gen.RunTrap
end Link
end Formalization
