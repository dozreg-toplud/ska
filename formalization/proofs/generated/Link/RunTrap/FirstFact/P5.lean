import proofs.generated.Link.RunTrap.FirstFact.Defs

/-
The first fact of some arms of this table (`ARM.runs_nomm`): `+mink` on the arm's formula in the pill returns what the
Lean evaluator of nomm returns on the arm's nomm.  It follows from the row's check by the theorem of the checker.
Arms: s6/comp/$/add-ops/$ s6/comp/$/emir/$ s6/comp/$/emit/$ s6/comp/$/bomb/$ s6/comp/$/callee-need/$ s6/comp/$/nary-shape/$ s6/comp/$/local-sure/$ s6/lay-fits/$ s6/lay-fits-local/$ s6/bake-need-ord/$ s7/need/$ s7/lazy-way/$+ s15/set/$/^0/$+ s7/sure/$ s7/lazy-ent/$ s6/comp/$/flatten-need/$ s6/comp/$/lax-whole/$ s6/comp/$/insert-hop/$ s6/comp/$/copy-need-make-ops/$/^0/$ s6/comp/$/copy-need-make-ops/$ s6/comp/$/ent-ne/$ s6/comp/$/copy-lazy/$/^1/$ s6/comp/$/copy-lazy/$/^3/$ s6/comp/$/copy-lazy/$ s6/comp/$/copy/$ s6/comp/$/must/$ s6/comp/$/must-at/$ s6/comp/$/split-need/$ s6/comp/$/sure-require-look/$/^0/$/^0/$ s6/comp/$/sure-require-look/$/^0/$ s6/looks/$ s6/comp/$/sure-require-look/$+ s6/comp/$/split-sure/$/^0/$ s6/comp/$/split-sure/$+ s6/gep/$ s6/comp/$/set-tag/$ s6/comp/$/soft-rel/$ s6/comp/$/fork-need/$/^0/$ s6/comp/$/fork-need/$ s6/comp/$/fork-sure/$ s6/comp/$/forl/$ s6/comp/$/from-sure/$ s6/comp/$/from/$/^0/$ s6/comp/$/from/$ s6/comp/$/ent-if/$ s6/comp/$/lazy-bound/$ s6/comp/$/mono-try-call/$/^0/$ s6/comp/$/mono-try-call/$ s6/comp/$/need-ord-alloc-regs/$ s6/comp/$/run/$/^0/simple-next s6/comp/$/side/$ s6/comp/$/laze-bound/$ s6/comp/$/laze-side/$ s6/comp/$/laze-sect/$ s6/comp/$/soft-name/$ s6/comp/$/soft-new/$ s6/comp/$/soft-axes/$/^0/$ s6/comp/$/soft-axes/$ s6/hinted/$+ s6/comp/$/laze-past/$ s6/sure-at/$ s6/need-soft/$ s6/none-equivalent/$+ s6/comp/$/laze-none-equivalent/$+ s8/safe-nomm/$ s8/safe-fol-fol/$ s6/comp/$/soft-bond/$+ s6/comp/$/soft-look/$ s6/comp/$/soft-sane/$ s6/comp/$/soft-end/$ s6/comp/$/soft-from/$/^0/$ s6/comp/$/soft-from/$/^1/$ s6/comp/$/soft-from/$ s6/need-ord-edit/$ s6/sound-far/$+ s6/comp/$/sound/$ s6/need-to-ordered/$+ s6/comp/$/past-if/$ s6/comp/$/run/$/^0/$ s6/comp/$/run/$ s6/comp/$/cell-sound/$ s6/comp/$/laze-past-if/$ s8/eval-finalized/$/^0/have/$/^0/$ s8/eval-finalized/$/^0/have/$ s8/eval-finalized/$/^0/$ s8/eval-finalized/$ s6/comp/$/mean-konst/$ s6/comp/$/soft-make/$ s6/comp/$/soft-split/$ s6/comp/$/split/$/^0/$ s6/comp/$/split/$ s6/comp/$/into-need/$/^0/$/^0/$+ s6/comp/$/into-need/$/^0/$+ s6/comp/$/into-need/$+ s6/comp/$/into-sure/$/^0/$+ s6/comp/$/into-sure/$+ s6/comp/$/need-from/$/^0/$ s6/comp/$/need-from/$ s6/comp/$/soft-into/$/^0/$ s6/comp/$/soft-into/$ s6/comp/$/into/$/^0/$ s6/comp/$/into/$ s6/comp/$/past/$ s6/comp/$/soft-ask/$ s7/need-lazy/$+ s6/comp/$/proxy/$+ s6/comp/$/kern-need/$/^0/$ s6/comp/$/kern-need/$ s6/comp/$/walk-lazy s6/comp/$/walk-lazy/$ s6/comp/$/kern/$/^0/$ s6/comp/$/kern/$ s6/comp/$/kerf/$ s6/comp/$/crash-need/$ s6/comp/$/mede/$/^0/$/^0/$ s6/comp/$/mede/$/^0/$ s6/comp/$/mede/$ s6/comp/$/collapse-lazy-atom/$/^0/$ s6/comp/$/collapse-lazy-atom/$ s6/look-ord/$/^0/$/^0/$+ s6/look-ord/$/^0/$+ s6/look-ord/$+ s6/movable/$ s6/comp/$/copy-tag/$ s6/comp/$/meet-moves/$ s6/comp/$/meet-lax/$ s6/comp/$/whole-into/$ s6/comp/$/meet/$ s6/comp/$/lazy-soft-ok/$/^0/$ s6/comp/$/lazy-soft-ok/$ s6/uni-need-ord/$ s6/lazy-want/$/^0/$ s6/lazy-want/$ s6/lay-edit/$ s6/lay-slot/$ s6/lay-join/$ s6/comp/$/lay-of/$ s6/lax-ord/$ s6/comp/$/lerf/$/^0/$ s6/comp/$/lerf/$ s6/comp/$/sect/$/^0/$ s6/comp/$/sect/$/^2/$ s6/comp/$/sect/$/^4/$ s6/comp/$/sect/$ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.RunTrap

open Nock

open SkaModel

/-- The row of `s6/comp/$/soft-rel/$`. -/
noncomputable abbrev «s6/comp/$/soft-rel/$».row : Row := row40

theorem «s6/comp/$/soft-rel/$».row_at : table.get 40 = some «s6/comp/$/soft-rel/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/soft-rel/$`, as the dump has it. -/
noncomputable def «s6/comp/$/soft-rel/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 24)) (Nomm.n1 (C (A 0) (A 1))) n263)

theorem «s6/comp/$/soft-rel/$».nomm_eq : nommOf store table «s6/comp/$/soft-rel/$».row.c = «s6/comp/$/soft-rel/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/soft-rel/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/soft-rel/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/soft-rel/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/soft-rel/$».row.f) = nommG lib gul t x «s6/comp/$/soft-rel/$».nomm :=
  «s6/comp/$/soft-rel/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/soft-rel/$».row_at row40_checked gul t hx

/-- the formula of row 40: s6/comp/$/soft-rel/$ -/
noncomputable def formula40 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 24)))) (C (C (A 1) (C (A 0) (A 1))) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 89558) (C (A 0) (A 127)))) Pill.comp.h9e698cb7a10b)) (C (A 6) (C Pill.comp.hea6e60cb1a1d (C (C (A 8) x639) (C (C (A 0) (A 56)) (C (A 0) (A 5)))))))))))

@[link_gen] theorem bell40_formula : (bellAt store table 40).fol = formula40 := by kernel_rfl

/-- the formula of row 219: s16/peg/$ -/
noncomputable def formula219 : Noun := Pill.peg.battery

@[link_gen] theorem bell219_formula : (bellAt store table 219).fol = formula219 := by kernel_rfl

/-- The row of `s6/comp/$/fork-need/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/fork-need/$/^0/$».row : Row := row41

theorem «s6/comp/$/fork-need/$/^0/$».row_at : table.get 41 = some «s6/comp/$/fork-need/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/fork-need/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/fork-need/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 56)) (Nomm.cons (Nomm.n1 (C (C (A 1701736302) (A 0)) (C (A 1701736302) (A 0)))) (Nomm.n0 62)) n284)

theorem «s6/comp/$/fork-need/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/fork-need/$/^0/$».row.c = «s6/comp/$/fork-need/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/fork-need/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/fork-need/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/fork-need/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/fork-need/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/fork-need/$/^0/$».nomm :=
  «s6/comp/$/fork-need/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/fork-need/$/^0/$».row_at row41_checked gul t hx

/-- the formula of row 41: s6/comp/$/fork-need/$/^0/$ -/
noncomputable def formula41 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 56)))) (C (C (C (A 1) (C (C (A 1701736302) (A 0)) (C (A 1701736302) (A 0)))) (C (A 0) (A 62))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 56)))) x651)))))

@[link_gen] theorem bell41_formula : (bellAt store table 41).fol = formula41 := by kernel_rfl

/-- The row of `s6/comp/$/fork-need/$`. -/
noncomputable abbrev «s6/comp/$/fork-need/$».row : Row := row42

theorem «s6/comp/$/fork-need/$».row_at : table.get 42 = some «s6/comp/$/fork-need/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/fork-need/$`, as the dump has it. -/
noncomputable def «s6/comp/$/fork-need/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 56)))) (C (C (C (A 1) (C (C (A 1701736302) (A 0)) (C (A 1701736302) (A 0)))) (C (A 0) (A 62))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 56)))) x651)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 41).fol) (some (Prod.mk (bellAt store table 41) (Prod.mk none Sock.dunno)))))) (Nomm.n0 1)) n306)

theorem «s6/comp/$/fork-need/$».nomm_eq : nommOf store table «s6/comp/$/fork-need/$».row.c = «s6/comp/$/fork-need/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/fork-need/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/fork-need/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/fork-need/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/fork-need/$».row.f) = nommG lib gul t x «s6/comp/$/fork-need/$».nomm :=
  «s6/comp/$/fork-need/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/fork-need/$».row_at row42_checked gul t hx

/-- the formula of row 42: s6/comp/$/fork-need/$ -/
noncomputable def formula42 : Noun := (C (A 8) Pill.comp.hb5bbac196261)

@[link_gen] theorem bell42_formula : (bellAt store table 42).fol = formula42 := by kernel_rfl

/-- the formula of row 220: s15/turn/$ -/
noncomputable def formula220 : Noun := Pill.turn.battery

@[link_gen] theorem bell220_formula : (bellAt store table 220).fol = formula220 := by kernel_rfl

/-- The row of `s6/comp/$/fork-sure/$`. -/
noncomputable abbrev «s6/comp/$/fork-sure/$».row : Row := row43

theorem «s6/comp/$/fork-sure/$».row_at : table.get 43 = some «s6/comp/$/fork-sure/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/fork-sure/$`, as the dump has it. -/
noncomputable def «s6/comp/$/fork-sure/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1701736302) (A 0)) (C (A 0) (C (A 0) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) Pill.comp.hb5bbac196261)) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2036274395961428393219632529239907) (C (C (A 0) (A 524287)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 56) (Nomm.cons (Nomm.n0 58) (Nomm.cons (Nomm.n0 118) (Nomm.n0 119)))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 42).fol) (some (Prod.mk (bellAt store table 42) (Prod.mk none Sock.dunno))))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 62 (Nomm.n0 5) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n0 4) (Nomm.n0 3)) (Nomm.cons (Nomm.cons (Nomm.cons (Nomm.n0 4) (Nomm.n0 57)) (Nomm.cons (Nomm.n0 5) (Nomm.n0 57))) (Nomm.n0 62))))))

theorem «s6/comp/$/fork-sure/$».nomm_eq : nommOf store table «s6/comp/$/fork-sure/$».row.c = «s6/comp/$/fork-sure/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/fork-sure/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/fork-sure/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/fork-sure/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/fork-sure/$».row.f) = nommG lib gul t x «s6/comp/$/fork-sure/$».nomm :=
  «s6/comp/$/fork-sure/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/fork-sure/$».row_at row43_checked gul t hx

/-- the formula of row 43: s6/comp/$/fork-sure/$ -/
noncomputable def formula43 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x652)))

@[link_gen] theorem bell43_formula : (bellAt store table 43).fol = formula43 := by kernel_rfl

/-- The row of `s6/comp/$/forl/$`. -/
noncomputable abbrev «s6/comp/$/forl/$».row : Row := row44

theorem «s6/comp/$/forl/$».row_at : table.get 44 = some «s6/comp/$/forl/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/forl/$`, as the dump has it. -/
noncomputable def «s6/comp/$/forl/$».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) n323)

theorem «s6/comp/$/forl/$».nomm_eq : nommOf store table «s6/comp/$/forl/$».row.c = «s6/comp/$/forl/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/forl/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/forl/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/forl/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/forl/$».row.f) = nommG lib gul t x «s6/comp/$/forl/$».nomm :=
  «s6/comp/$/forl/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/forl/$».row_at row44_checked gul t hx

/-- the formula of row 44: s6/comp/$/forl/$ -/
noncomputable def formula44 : Noun := (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 95743) (C (A 0) (A 7)))))) (C (A 7) x659)))))

@[link_gen] theorem bell44_formula : (bellAt store table 44).fol = formula44 := by kernel_rfl

/-- The row of `s6/comp/$/from-sure/$`. -/
noncomputable abbrev «s6/comp/$/from-sure/$».row : Row := row45

theorem «s6/comp/$/from-sure/$».row_at : table.get 45 = some «s6/comp/$/from-sure/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/from-sure/$`, as the dump has it. -/
noncomputable def «s6/comp/$/from-sure/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 12)) (Nomm.n0 0) n333)

theorem «s6/comp/$/from-sure/$».nomm_eq : nommOf store table «s6/comp/$/from-sure/$».row.c = «s6/comp/$/from-sure/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/from-sure/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/from-sure/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/from-sure/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/from-sure/$».row.f) = nommG lib gul t x «s6/comp/$/from-sure/$».nomm :=
  «s6/comp/$/from-sure/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/from-sure/$».row_at row45_checked gul t hx

/-- the formula of row 45: s6/comp/$/from-sure/$ -/
noncomputable def formula45 : Noun := Pill.comp.from_sure.battery

@[link_gen] theorem bell45_formula : (bellAt store table 45).fol = formula45 := by kernel_rfl

/-- the formula of row 221: None -/
noncomputable def formula221 : Noun := Pill.in.run.battery

@[link_gen] theorem bell221_formula : (bellAt store table 221).fol = formula221 := by kernel_rfl

/-- the formula of row 222: s6/comp/$/from-sure/$/^2/$ -/
noncomputable def formula222 : Noun := Pill.comp.from_sure.loop

@[link_gen] theorem bell222_formula : (bellAt store table 222).fol = formula222 := by kernel_rfl

/-- The row of `s6/comp/$/from/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/from/$/^0/$».row : Row := row46

theorem «s6/comp/$/from/$/^0/$».row_at : table.get 46 = some «s6/comp/$/from/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/from/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/from/$/^0/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 31) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (C (A 1701736302) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) (C Pill.comp.hf4c56290a723 (C (C (A 11) (C (C (A 1851876717) (C (A 1) (A 28550114152901734))) (C (A 0) (A 0)))) (C (A 0) (A 6)))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n7 (Nomm.n0 3) (Nomm.n10 7 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 31) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 1701736302) (A 0)) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.comp.from_sure.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2057591729482588417786331557359459) (C (C (A 0) (A 524287)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 124) (Nomm.n0 59)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 45).fol) (some (Prod.mk (bellAt store table 45) (Prod.mk none Sock.dunno)))))) (Nomm.n0 6))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 24).fol) (some (Prod.mk (bellAt store table 24) (Prod.mk none Sock.dunno))))))

theorem «s6/comp/$/from/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/from/$/^0/$».row.c = «s6/comp/$/from/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/from/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/from/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/from/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/from/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/from/$/^0/$».nomm :=
  «s6/comp/$/from/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/from/$/^0/$».row_at row46_checked gul t hx

/-- the formula of row 46: s6/comp/$/from/$/^0/$ -/
noncomputable def formula46 : Noun := (C (A 8) x660)

@[link_gen] theorem bell46_formula : (bellAt store table 46).fol = formula46 := by kernel_rfl

/-- The row of `s6/comp/$/from/$`. -/
noncomputable abbrev «s6/comp/$/from/$».row : Row := row47

theorem «s6/comp/$/from/$».row_at : table.get 47 = some «s6/comp/$/from/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/from/$`, as the dump has it. -/
noncomputable def «s6/comp/$/from/$».nomm : Nomm := (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 1701736302) (A 0)) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.comp.from_sure.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2057591729482588417786331557359459) (C (C (A 0) (A 524287)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 28) (Nomm.n0 58)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 45).fol) (some (Prod.mk (bellAt store table 45) (Prod.mk none Sock.dunno)))))) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 15)) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.turn.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1852994932) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 59) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (C (A 1701736302) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) x660)) (Nomm.n0 1))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 223).fol) (some (Prod.mk (bellAt store table 223) (Prod.mk none Sock.dunno)))))))

theorem «s6/comp/$/from/$».nomm_eq : nommOf store table «s6/comp/$/from/$».row.c = «s6/comp/$/from/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/from/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/from/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/from/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/from/$».row.f) = nommG lib gul t x «s6/comp/$/from/$».nomm :=
  «s6/comp/$/from/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/from/$».row_at row47_checked gul t hx

/-- the formula of row 47: s6/comp/$/from/$ -/
noncomputable def formula47 : Noun := Pill.comp.from.battery

@[link_gen] theorem bell47_formula : (bellAt store table 47).fol = formula47 := by kernel_rfl

/-- the formula of row 223: s15/turn/$ -/
noncomputable def formula223 : Noun := Pill.turn.battery

@[link_gen] theorem bell223_formula : (bellAt store table 223).fol = formula223 := by kernel_rfl

end Gen.RunTrap
end Link
end Formalization
