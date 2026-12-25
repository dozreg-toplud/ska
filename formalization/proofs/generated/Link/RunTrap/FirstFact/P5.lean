import proofs.generated.Link.RunTrap.FirstFact.Defs

/-
The first fact of some arms of this table (`ARM.runs_nomm`): `+mink` on the arm's formula in the pill returns what the
Lean evaluator of nomm returns on the arm's nomm.  It follows from the row's check by the theorem of the checker.
Arms: s6/comp/$/add-ops/$ s6/comp/$/emir/$ s6/comp/$/emit/$ s6/comp/$/bomb/$ s6/comp/$/callee-compiled/$ s6/comp/$/callee-need/$ s6/comp/$/callee-sure/$ s6/scc-of/$ s6/compile-scc-in/$/^0/$ s6/compile-scc-in/$ s6/compile-scc/$ s3/compiled-nary/$ s6/compile-unary/$ s3/compiled-mono/$ s7/need/$ s7/lazy-way/$+ s15/set/$/^0/$+ s7/sure/$ s7/lazy-ent/$ s6/comp/$/flatten-need/$ s6/comp/$/lax-whole/$ s6/comp/$/insert-hop/$ s6/comp/$/copy-need-make-ops/$/^0/$ s6/comp/$/copy-need-make-ops/$ s6/comp/$/ent-ne/$ s6/comp/$/copy-lazy/$/^1/$ s6/comp/$/copy-lazy/$/^3/$ s6/comp/$/copy-lazy/$ s6/comp/$/copy/$ s6/comp/$/must/$ s6/comp/$/must-at/$ s6/comp/$/split-need/$ s6/comp/$/sure-require-look/$/^0/$/^0/$ s6/comp/$/sure-require-look/$/^0/$ s6/looks/$ s6/comp/$/sure-require-look/$+ s6/comp/$/split-sure/$/^0/$ s6/comp/$/split-sure/$+ s6/gep/$ s6/comp/$/set-tag/$ s6/comp/$/soft-rel/$ s6/comp/$/fork-need/$/^0/$ s6/comp/$/fork-need/$ s6/comp/$/fork-sure/$ s6/comp/$/forl/$ s6/comp/$/from-sure/$ s6/comp/$/from/$/^0/$ s6/comp/$/from/$ s6/comp/$/ent-if/$ s6/comp/$/lazy-bound/$ s6/comp/$/mono-try-call/$/^0/$ s6/comp/$/mono-try-call/$ s6/comp/$/need-ord-alloc-regs/$ s6/comp/$/run/$/^0/simple-next s6/comp/$/side/$ s6/comp/$/laze-bound/$ s6/comp/$/laze-side/$ s6/comp/$/laze-sect/$ s6/comp/$/soft-name/$ s6/comp/$/soft-new/$ s6/comp/$/soft-axes/$/^0/$ s6/comp/$/soft-axes/$ s6/hinted/$+ s6/comp/$/laze-past/$ s6/sure-at/$ s6/need-soft/$ s6/none-equivalent/$+ s6/comp/$/laze-none-equivalent/$+ s8/safe-nomm/$ s8/safe-fol-fol/$ s6/comp/$/soft-bond/$+ s6/comp/$/soft-look/$ s6/comp/$/soft-sane/$ s6/comp/$/soft-end/$ s6/comp/$/soft-from/$/^0/$ s6/comp/$/soft-from/$/^1/$ s6/comp/$/soft-from/$ s6/need-ord-edit/$ s6/sound-far/$+ s6/comp/$/sound/$ s6/need-to-ordered/$+ s6/comp/$/past-if/$ s6/comp/$/run/$/^0/$ s6/comp/$/run/$ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.RunTrap

open Nock

open SkaModel

/-- The row of `s6/comp/$/split-sure/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/split-sure/$/^0/$».row : Row := row40

theorem «s6/comp/$/split-sure/$/^0/$».row_at : table.get 40 = some «s6/comp/$/split-sure/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/split-sure/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/split-sure/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 12)) (Nomm.n0 0) n258)

theorem «s6/comp/$/split-sure/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/split-sure/$/^0/$».row.c = «s6/comp/$/split-sure/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/split-sure/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/split-sure/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/split-sure/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/split-sure/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/split-sure/$/^0/$».nomm :=
  «s6/comp/$/split-sure/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/split-sure/$/^0/$».row_at row40_checked gul t hx

/-- the formula of row 40: s6/comp/$/split-sure/$/^0/$ -/
noncomputable def formula40 : Noun := (C (A 6) x616)

@[link_gen] theorem bell40_formula : (bellAt store table 40).fol = formula40 := by kernel_rfl

/-- the formula of row 190: None -/
noncomputable def formula190 : Noun := Pill.in.put.battery

@[link_gen] theorem bell190_formula : (bellAt store table 190).fol = formula190 := by kernel_rfl

/-- The row of `s6/comp/$/split-sure/$`. -/
noncomputable abbrev «s6/comp/$/split-sure/$».row : Row := row41

theorem «s6/comp/$/split-sure/$».row_at : table.get 41 = some «s6/comp/$/split-sure/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/split-sure/$`, as the dump has it. -/
noncomputable def «s6/comp/$/split-sure/$».nomm : Nomm := (Nomm.n7 n262 n263)

theorem «s6/comp/$/split-sure/$».nomm_eq : nommOf store table «s6/comp/$/split-sure/$».row.c = «s6/comp/$/split-sure/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/split-sure/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/split-sure/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/split-sure/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/split-sure/$».row.f) = nommG lib gul t x «s6/comp/$/split-sure/$».nomm :=
  «s6/comp/$/split-sure/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/split-sure/$».row_at row41_checked gul t hx

/-- the formula of row 41: s6/comp/$/split-sure/$ -/
noncomputable def formula41 : Noun := Pill.comp.split_sure.battery

@[link_gen] theorem bell41_formula : (bellAt store table 41).fol = formula41 := by kernel_rfl

/-- the formula of row 191: s15/roll/$ -/
noncomputable def formula191 : Noun := Pill.roll.battery

@[link_gen] theorem bell191_formula : (bellAt store table 191).fol = formula191 := by kernel_rfl

/-- The row of `s6/gep/$`. -/
noncomputable abbrev «s6/gep/$».row : Row := row42

theorem «s6/gep/$».row_at : table.get 42 = some «s6/gep/$».row := by kernel_rfl

/-- The nomm of `s6/gep/$`, as the dump has it. -/
noncomputable def «s6/gep/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 12)) (Nomm.n0 0) n275)

theorem «s6/gep/$».nomm_eq : nommOf store table «s6/gep/$».row.c = «s6/gep/$».nomm := by kernel_rfl

/-- **The first fact of `s6/gep/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/gep/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/gep/$».row.k x) :
    minkR lib gul t x (store.env «s6/gep/$».row.f) = nommG lib gul t x «s6/gep/$».nomm :=
  «s6/gep/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/gep/$».row_at row42_checked gul t hx

/-- the formula of row 42: s6/gep/$ -/
noncomputable def formula42 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) x620))

@[link_gen] theorem bell42_formula : (bellAt store table 42).fol = formula42 := by kernel_rfl

/-- the formula of row 192: s15/rsh/$ -/
noncomputable def formula192 : Noun := Pill.rsh.battery

@[link_gen] theorem bell192_formula : (bellAt store table 192).fol = formula192 := by kernel_rfl

/-- the formula of row 193: s15/dis/$ -/
noncomputable def formula193 : Noun := Pill.dis.battery

@[link_gen] theorem bell193_formula : (bellAt store table 193).fol = formula193 := by kernel_rfl

/-- the formula of row 194: s15/con/$ -/
noncomputable def formula194 : Noun := Pill.con.battery

@[link_gen] theorem bell194_formula : (bellAt store table 194).fol = formula194 := by kernel_rfl

/-- the formula of row 195: s16/dec/$ -/
noncomputable def formula195 : Noun := Pill.dec.battery

@[link_gen] theorem bell195_formula : (bellAt store table 195).fol = formula195 := by kernel_rfl

/-- the formula of row 196: s16/lth/$ -/
noncomputable def formula196 : Noun := Pill.lth.battery

@[link_gen] theorem bell196_formula : (bellAt store table 196).fol = formula196 := by kernel_rfl

/-- the formula of row 197: s15/met/$ -/
noncomputable def formula197 : Noun := Pill.met.battery

@[link_gen] theorem bell197_formula : (bellAt store table 197).fol = formula197 := by kernel_rfl

/-- the formula of row 198: s15/bex/$ -/
noncomputable def formula198 : Noun := Pill.bex.battery

@[link_gen] theorem bell198_formula : (bellAt store table 198).fol = formula198 := by kernel_rfl

/-- the formula of row 199: s16/sub/$ -/
noncomputable def formula199 : Noun := Pill.sub.battery

@[link_gen] theorem bell199_formula : (bellAt store table 199).fol = formula199 := by kernel_rfl

/-- The row of `s6/comp/$/set-tag/$`. -/
noncomputable abbrev «s6/comp/$/set-tag/$».row : Row := row43

theorem «s6/comp/$/set-tag/$».row_at : table.get 43 = some «s6/comp/$/set-tag/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/set-tag/$`, as the dump has it. -/
noncomputable def «s6/comp/$/set-tag/$».nomm : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n1 (A 1)))) (Nomm.n0 30) (Nomm.n10 126 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 4030) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.put.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7632240) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 28) (Nomm.n0 29)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 91).fol) (some (Prod.mk (bellAt store table 91) none))))) (Nomm.n0 30)))

theorem «s6/comp/$/set-tag/$».nomm_eq : nommOf store table «s6/comp/$/set-tag/$».row.c = «s6/comp/$/set-tag/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/set-tag/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/set-tag/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/set-tag/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/set-tag/$».row.f) = nommG lib gul t x «s6/comp/$/set-tag/$».nomm :=
  «s6/comp/$/set-tag/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/set-tag/$».row_at row43_checked gul t hx

/-- the formula of row 43: s6/comp/$/set-tag/$ -/
noncomputable def formula43 : Noun := Pill.comp.set_tag.battery

@[link_gen] theorem bell43_formula : (bellAt store table 43).fol = formula43 := by kernel_rfl

/-- The row of `s6/comp/$/soft-rel/$`. -/
noncomputable abbrev «s6/comp/$/soft-rel/$».row : Row := row44

theorem «s6/comp/$/soft-rel/$».row_at : table.get 44 = some «s6/comp/$/soft-rel/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-rel/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-rel/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 24)) (Nomm.n1 (C (A 0) (A 1))) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 127) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) x620))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 29) (Nomm.n0 57)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 42).fol) (some (Prod.mk (bellAt store table 42) none))))) (Nomm.n0 1)) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 2)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 255) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) x620))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 121) (Nomm.n0 61)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 42).fol) (some (Prod.mk (bellAt store table 42) none))))) (Nomm.n0 1)) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 2)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n1 (C (A 0) (A 1))) (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 33554431) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.peg.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6776176) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 248) (Nomm.n0 13)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 200).fol) (some (Prod.mk (bellAt store table 200) none))))) (Nomm.n1 (A 1))))) (Nomm.cons (Nomm.n0 56) (Nomm.n0 5)))))

theorem «s6/comp/$/soft-rel/$».nomm_eq : nommOf store table «s6/comp/$/soft-rel/$».row.c = «s6/comp/$/soft-rel/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-rel/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-rel/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-rel/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-rel/$».row.f) = nommG lib gul t x «s6/comp/$/soft-rel/$».nomm :=
  «s6/comp/$/soft-rel/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-rel/$».row_at row44_checked gul t hx

/-- the formula of row 44: s6/comp/$/soft-rel/$ -/
noncomputable def formula44 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 24)))) (C (C (A 1) (C (A 0) (A 1))) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 358358) (C (A 0) (A 127)))) Pill.comp.h9e698cb7a10b)) (C (A 6) (C Pill.comp.hea6e60cb1a1d (C (C (A 8) x621) (C (C (A 0) (A 56)) (C (A 0) (A 5)))))))))))

@[link_gen] theorem bell44_formula : (bellAt store table 44).fol = formula44 := by kernel_rfl

/-- the formula of row 200: s16/peg/$ -/
noncomputable def formula200 : Noun := Pill.peg.battery

@[link_gen] theorem bell200_formula : (bellAt store table 200).fol = formula200 := by kernel_rfl

/-- The row of `s6/comp/$/fork-need/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/fork-need/$/^0/$».row : Row := row45

theorem «s6/comp/$/fork-need/$/^0/$».row_at : table.get 45 = some «s6/comp/$/fork-need/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/fork-need/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/fork-need/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 56)) (Nomm.cons (Nomm.n1 (C (C (A 1701736302) (A 0)) (C (A 1701736302) (A 0)))) (Nomm.n0 62)) n300)

theorem «s6/comp/$/fork-need/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/fork-need/$/^0/$».row.c = «s6/comp/$/fork-need/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/fork-need/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/fork-need/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/fork-need/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/fork-need/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/fork-need/$/^0/$».nomm :=
  «s6/comp/$/fork-need/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/fork-need/$/^0/$».row_at row45_checked gul t hx

/-- the formula of row 45: s6/comp/$/fork-need/$/^0/$ -/
noncomputable def formula45 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 56)))) (C (C (C (A 1) (C (C (A 1701736302) (A 0)) (C (A 1701736302) (A 0)))) (C (A 0) (A 62))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 56)))) x633)))))

@[link_gen] theorem bell45_formula : (bellAt store table 45).fol = formula45 := by kernel_rfl

/-- The row of `s6/comp/$/fork-need/$`. -/
noncomputable abbrev «s6/comp/$/fork-need/$».row : Row := row46

theorem «s6/comp/$/fork-need/$».row_at : table.get 46 = some «s6/comp/$/fork-need/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/fork-need/$`, as the dump has it. -/
noncomputable def «s6/comp/$/fork-need/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 56)))) (C (C (C (A 1) (C (C (A 1701736302) (A 0)) (C (A 1701736302) (A 0)))) (C (A 0) (A 62))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 56)))) x633)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 45).fol) (some (Prod.mk (bellAt store table 45) none))))) (Nomm.n0 1)) n322)

theorem «s6/comp/$/fork-need/$».nomm_eq : nommOf store table «s6/comp/$/fork-need/$».row.c = «s6/comp/$/fork-need/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/fork-need/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/fork-need/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/fork-need/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/fork-need/$».row.f) = nommG lib gul t x «s6/comp/$/fork-need/$».nomm :=
  «s6/comp/$/fork-need/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/fork-need/$».row_at row46_checked gul t hx

/-- the formula of row 46: s6/comp/$/fork-need/$ -/
noncomputable def formula46 : Noun := (C (A 8) Pill.comp.hb5bbac196261)

@[link_gen] theorem bell46_formula : (bellAt store table 46).fol = formula46 := by kernel_rfl

/-- the formula of row 201: s15/turn/$ -/
noncomputable def formula201 : Noun := Pill.turn.battery

@[link_gen] theorem bell201_formula : (bellAt store table 201).fol = formula201 := by kernel_rfl

/-- The row of `s6/comp/$/fork-sure/$`. -/
noncomputable abbrev «s6/comp/$/fork-sure/$».row : Row := row47

theorem «s6/comp/$/fork-sure/$».row_at : table.get 47 = some «s6/comp/$/fork-sure/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/fork-sure/$`, as the dump has it. -/
noncomputable def «s6/comp/$/fork-sure/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1701736302) (A 0)) (C (A 0) (C (A 0) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) Pill.comp.hb5bbac196261)) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2036274395961428393219632529239907) (C (C (A 0) (A 524287)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 56) (Nomm.cons (Nomm.n0 58) (Nomm.cons (Nomm.n0 118) (Nomm.n0 119)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 46).fol) (some (Prod.mk (bellAt store table 46) none)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 62 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.cons (Nomm.cons (Nomm.cons (Nomm.n0 4) (Nomm.n0 57)) (Nomm.cons (Nomm.n0 5) (Nomm.n0 57))) (Nomm.n0 62))))))

theorem «s6/comp/$/fork-sure/$».nomm_eq : nommOf store table «s6/comp/$/fork-sure/$».row.c = «s6/comp/$/fork-sure/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/fork-sure/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/fork-sure/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/fork-sure/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/fork-sure/$».row.f) = nommG lib gul t x «s6/comp/$/fork-sure/$».nomm :=
  «s6/comp/$/fork-sure/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/fork-sure/$».row_at row47_checked gul t hx

/-- the formula of row 47: s6/comp/$/fork-sure/$ -/
noncomputable def formula47 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x634)))

@[link_gen] theorem bell47_formula : (bellAt store table 47).fol = formula47 := by kernel_rfl

end Gen.RunTrap
end Link
end Formalization
