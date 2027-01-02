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

/-- The row of `s6/comp/$/forl/$`. -/
noncomputable abbrev «s6/comp/$/forl/$».row : Row := row48

theorem «s6/comp/$/forl/$».row_at : table.get 48 = some «s6/comp/$/forl/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/forl/$`, as the dump has it. -/
noncomputable def «s6/comp/$/forl/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) n325)

theorem «s6/comp/$/forl/$».nomm_eq : nommOf store table «s6/comp/$/forl/$».row.c = «s6/comp/$/forl/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/forl/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/forl/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/forl/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/forl/$».row.f) = nommG lib gul t x «s6/comp/$/forl/$».nomm :=
  «s6/comp/$/forl/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/forl/$».row_at row48_checked gul t hx

/-- the formula of row 48: s6/comp/$/forl/$ -/
noncomputable def formula48 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 47871) (C (A 0) (A 7)))))) (C (A 7) x884)))))

@[link_gen] theorem bell48_formula : (bellAt store table 48).fol = formula48 := by kernel_rfl

/-- The row of `s6/comp/$/from-sure/$`. -/
noncomputable abbrev «s6/comp/$/from-sure/$».row : Row := row49

theorem «s6/comp/$/from-sure/$».row_at : table.get 49 = some «s6/comp/$/from-sure/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/from-sure/$`, as the dump has it. -/
noncomputable def «s6/comp/$/from-sure/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 12)) (Nomm.n0 0) n335)

theorem «s6/comp/$/from-sure/$».nomm_eq : nommOf store table «s6/comp/$/from-sure/$».row.c = «s6/comp/$/from-sure/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/from-sure/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/from-sure/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/from-sure/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/from-sure/$».row.f) = nommG lib gul t x «s6/comp/$/from-sure/$».nomm :=
  «s6/comp/$/from-sure/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/from-sure/$».row_at row49_checked gul t hx

/-- the formula of row 49: s6/comp/$/from-sure/$ -/
noncomputable def formula49 : Noun := Pill.comp.from_sure.battery

@[link_gen] theorem bell49_formula : (bellAt store table 49).fol = formula49 := by kernel_rfl

/-- the formula of row 246: s6/comp/$/from-sure/$/^2/$ -/
noncomputable def formula246 : Noun := Pill.comp.from_sure.loop

@[link_gen] theorem bell246_formula : (bellAt store table 246).fol = formula246 := by kernel_rfl

/-- the formula of row 247: None -/
noncomputable def formula247 : Noun := Pill.in.run.battery

@[link_gen] theorem bell247_formula : (bellAt store table 247).fol = formula247 := by kernel_rfl

/-- The row of `s6/comp/$/from/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/from/$/^0/$».row : Row := row50

theorem «s6/comp/$/from/$/^0/$».row_at : table.get 50 = some «s6/comp/$/from/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/from/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/from/$/^0/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 31) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (C (A 1701736302) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C Pill.comp.h31b4a495a2b1 (C (C (A 11) (C (C (A 1851876717) (C (A 1) (A 28550114152901734))) (C (A 0) (A 0)))) (C (A 0) (A 6)))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n10 7 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 31) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 1701736302) (A 0)) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.comp.from_sure.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2057591729482588417786331557359459) (C (C (A 0) (A 524287)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 124) (Nomm.n0 59)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 49).fol) (some (Prod.mk (bellAt store table 49) (Prod.mk none Sock.dunno)))))) (Nomm.n0 6))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 28).fol) (some (Prod.mk (bellAt store table 28) (Prod.mk none Sock.dunno))))))

theorem «s6/comp/$/from/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/from/$/^0/$».row.c = «s6/comp/$/from/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/from/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/from/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/from/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/from/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/from/$/^0/$».nomm :=
  «s6/comp/$/from/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/from/$/^0/$».row_at row50_checked gul t hx

/-- the formula of row 50: s6/comp/$/from/$/^0/$ -/
noncomputable def formula50 : Noun := (C (A 8) x885)

@[link_gen] theorem bell50_formula : (bellAt store table 50).fol = formula50 := by kernel_rfl

/-- The row of `s6/comp/$/from/$`. -/
noncomputable abbrev «s6/comp/$/from/$».row : Row := row51

theorem «s6/comp/$/from/$».row_at : table.get 51 = some «s6/comp/$/from/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/from/$`, as the dump has it. -/
noncomputable def «s6/comp/$/from/$».nomm : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 1701736302) (A 0)) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.comp.from_sure.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2057591729482588417786331557359459) (C (C (A 0) (A 524287)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 28) (Nomm.n0 58)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 49).fol) (some (Prod.mk (bellAt store table 49) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 15)) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.turn.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1852994932) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 59) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (C (A 1701736302) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) x885)) (Nomm.n0 1))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 248).fol) (some (Prod.mk (bellAt store table 248) (Prod.mk none Sock.dunno)))))))

theorem «s6/comp/$/from/$».nomm_eq : nommOf store table «s6/comp/$/from/$».row.c = «s6/comp/$/from/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/from/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/from/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/from/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/from/$».row.f) = nommG lib gul t x «s6/comp/$/from/$».nomm :=
  «s6/comp/$/from/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/from/$».row_at row51_checked gul t hx

/-- the formula of row 51: s6/comp/$/from/$ -/
noncomputable def formula51 : Noun := Pill.comp.from.battery

@[link_gen] theorem bell51_formula : (bellAt store table 51).fol = formula51 := by kernel_rfl

/-- the formula of row 248: s15/turn/$ -/
noncomputable def formula248 : Noun := Pill.turn.battery

@[link_gen] theorem bell248_formula : (bellAt store table 248).fol = formula248 := by kernel_rfl

/-- The row of `s6/comp/$/ent-if/$`. -/
noncomputable abbrev «s6/comp/$/ent-if/$».row : Row := row52

theorem «s6/comp/$/ent-if/$».row_at : table.get 52 = some «s6/comp/$/ent-if/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/ent-if/$`, as the dump has it. -/
noncomputable def «s6/comp/$/ent-if/$».nomm : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) x837)) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 59) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 25)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 13)) (Nomm.n1 (A 0)) (Nomm.n6 (Nomm.n3 (Nomm.n0 13)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 26)) (Nomm.n6 (Nomm.n3 (Nomm.n0 27)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 54)) (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 55)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1)))))) (Nomm.n1 (A 0)) (Nomm.cons (Nomm.cons (Nomm.n0 12) (Nomm.cons (Nomm.n0 26) (Nomm.n0 27))) (Nomm.n1 (A 0))))

theorem «s6/comp/$/ent-if/$».nomm_eq : nommOf store table «s6/comp/$/ent-if/$».row.c = «s6/comp/$/ent-if/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/ent-if/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/ent-if/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/ent-if/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/ent-if/$».row.f) = nommG lib gul t x «s6/comp/$/ent-if/$».nomm :=
  «s6/comp/$/ent-if/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/ent-if/$».row_at row52_checked gul t hx

/-- the formula of row 52: s6/comp/$/ent-if/$ -/
noncomputable def formula52 : Noun := (C (A 6) (C Pill.comp.h31b4a495a2b1 (C (C (A 1) (A 0)) (C (C (C (A 0) (A 12)) (C (C (A 0) (A 26)) (C (A 0) (A 27)))) (C (A 1) (A 0))))))

@[link_gen] theorem bell52_formula : (bellAt store table 52).fol = formula52 := by kernel_rfl

/-- The row of `s6/comp/$/lazy-bound/$`. -/
noncomputable abbrev «s6/comp/$/lazy-bound/$».row : Row := row53

theorem «s6/comp/$/lazy-bound/$».row_at : table.get 53 = some «s6/comp/$/lazy-bound/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/lazy-bound/$`, as the dump has it. -/
noncomputable def «s6/comp/$/lazy-bound/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) n341)

theorem «s6/comp/$/lazy-bound/$».nomm_eq : nommOf store table «s6/comp/$/lazy-bound/$».row.c = «s6/comp/$/lazy-bound/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/lazy-bound/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/lazy-bound/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/lazy-bound/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/lazy-bound/$».row.f) = nommG lib gul t x «s6/comp/$/lazy-bound/$».nomm :=
  «s6/comp/$/lazy-bound/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/lazy-bound/$».row_at row53_checked gul t hx

/-- the formula of row 53: s6/comp/$/lazy-bound/$ -/
noncomputable def formula53 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C Pill.comp.h09893c2610f2 (C (A 7) (C (C (A 10) (C (C (A 62) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) x887)))))))

@[link_gen] theorem bell53_formula : (bellAt store table 53).fol = formula53 := by kernel_rfl

/-- The row of `s6/comp/$/mono-try-call/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/mono-try-call/$/^0/$».row : Row := row54

theorem «s6/comp/$/mono-try-call/$/^0/$».row_at : table.get 54 = some «s6/comp/$/mono-try-call/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/mono-try-call/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/mono-try-call/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 504)) (Nomm.cons (Nomm.n0 6) (Nomm.n0 510)) n388)

theorem «s6/comp/$/mono-try-call/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/mono-try-call/$/^0/$».row.c = «s6/comp/$/mono-try-call/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/mono-try-call/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/mono-try-call/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/mono-try-call/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/mono-try-call/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/mono-try-call/$/^0/$».nomm :=
  «s6/comp/$/mono-try-call/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/mono-try-call/$/^0/$».row_at row54_checked gul t hx

/-- the formula of row 54: s6/comp/$/mono-try-call/$/^0/$ -/
noncomputable def formula54 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 504)))) (C (C (C (A 0) (A 6)) (C (A 0) (A 510))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 504)))) (C (C (A 11) (C (C (A 1851876717) (C (A 1) (A 2057427070488563480409969549402476))) (C (A 0) (A 0)))) (C (A 6) x899)))))))

@[link_gen] theorem bell54_formula : (bellAt store table 54).fol = formula54 := by kernel_rfl

/-- The row of `s6/comp/$/mono-try-call/$`. -/
noncomputable abbrev «s6/comp/$/mono-try-call/$».row : Row := row55

theorem «s6/comp/$/mono-try-call/$».row_at : table.get 55 = some «s6/comp/$/mono-try-call/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/mono-try-call/$`, as the dump has it. -/
noncomputable def «s6/comp/$/mono-try-call/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n0 54) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 119) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 122) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 504)))) (C (C (C (A 0) (A 6)) (C (A 0) (A 510))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 504)))) (C (C (A 11) (C (C (A 1851876717) (C (A 1) (A 2057427070488563480409969549402476))) (C (A 0) (A 0)))) (C (A 6) x899)))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 54).fol) (some (Prod.mk (bellAt store table 54) (Prod.mk none Sock.dunno)))))))))

theorem «s6/comp/$/mono-try-call/$».nomm_eq : nommOf store table «s6/comp/$/mono-try-call/$».row.c = «s6/comp/$/mono-try-call/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/mono-try-call/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/mono-try-call/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/mono-try-call/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/mono-try-call/$».row.f) = nommG lib gul t x «s6/comp/$/mono-try-call/$».nomm :=
  «s6/comp/$/mono-try-call/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/mono-try-call/$».row_at row55_checked gul t hx

/-- the formula of row 55: s6/comp/$/mono-try-call/$ -/
noncomputable def formula55 : Noun := (C (A 8) (C (C (A 0) (A 54)) (C (A 8) (C (C (A 0) (A 119)) (C (A 8) (C (C (A 0) (A 122)) (C (A 8) (C x900 (C (A 9) (C (A 2) (C (A 0) (A 1))))))))))))

@[link_gen] theorem bell55_formula : (bellAt store table 55).fol = formula55 := by kernel_rfl

end Gen.RunTrap
end Link
end Formalization
