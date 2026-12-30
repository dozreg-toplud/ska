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

/-- The row of `s6/comp/$/sure-require-look/$/^0/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/sure-require-look/$/^0/$/^0/$».row : Row := row32

theorem «s6/comp/$/sure-require-look/$/^0/$/^0/$».row_at : table.get 32 = some «s6/comp/$/sure-require-look/$/^0/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/sure-require-look/$/^0/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/sure-require-look/$/^0/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 28)) n208 n225)

theorem «s6/comp/$/sure-require-look/$/^0/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/sure-require-look/$/^0/$/^0/$».row.c = «s6/comp/$/sure-require-look/$/^0/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/sure-require-look/$/^0/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/sure-require-look/$/^0/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/sure-require-look/$/^0/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/sure-require-look/$/^0/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/sure-require-look/$/^0/$/^0/$».nomm :=
  «s6/comp/$/sure-require-look/$/^0/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/sure-require-look/$/^0/$/^0/$».row_at row32_checked gul t hx

/-- the formula of row 32: s6/comp/$/sure-require-look/$/^0/$/^0/$ -/
noncomputable def formula32 : Noun := (C (A 6) x637)

@[link_gen] theorem bell32_formula : (bellAt store table 32).fol = formula32 := by kernel_rfl

/-- the formula of row 205: s16/mas/$ -/
noncomputable def formula205 : Noun := Pill.mas.battery

@[link_gen] theorem bell205_formula : (bellAt store table 205).fol = formula205 := by kernel_rfl

/-- the formula of row 206: s16/cap/$ -/
noncomputable def formula206 : Noun := Pill.cap.battery

@[link_gen] theorem bell206_formula : (bellAt store table 206).fol = formula206 := by kernel_rfl

/-- The row of `s6/comp/$/sure-require-look/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/sure-require-look/$/^0/$».row : Row := row33

theorem «s6/comp/$/sure-require-look/$/^0/$».row_at : table.get 33 = some «s6/comp/$/sure-require-look/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/sure-require-look/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/sure-require-look/$/^0/$».nomm : Nomm := (Nomm.n7 (Nomm.n10 126 (Nomm.n0 27) (Nomm.n0 1)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 12)) (Nomm.cons (Nomm.cons (Nomm.n0 52) (Nomm.n0 53)) (Nomm.n0 126)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 12)) (Nomm.n0 0) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 6) x637)) (Nomm.n0 1)) (Nomm.n7 (Nomm.n0 1) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 32).fol) (some (Prod.mk (bellAt store table 32) (Prod.mk none Sock.dunno)))))))))

theorem «s6/comp/$/sure-require-look/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/sure-require-look/$/^0/$».row.c = «s6/comp/$/sure-require-look/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/sure-require-look/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/sure-require-look/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/sure-require-look/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/sure-require-look/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/sure-require-look/$/^0/$».nomm :=
  «s6/comp/$/sure-require-look/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/sure-require-look/$/^0/$».row_at row33_checked gul t hx

/-- the formula of row 33: s6/comp/$/sure-require-look/$/^0/$ -/
noncomputable def formula33 : Noun := (C (A 7) x638)

@[link_gen] theorem bell33_formula : (bellAt store table 33).fol = formula33 := by kernel_rfl

/-- The row of `s6/looks/$`. -/
noncomputable abbrev «s6/looks/$».row : Row := row34

theorem «s6/looks/$».row_at : table.get 34 = some «s6/looks/$».row := by kernel_rfl

/-- The nomm of `s6/looks/$`, as the dump has it. -/
noncomputable def «s6/looks/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 262143) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 15)) (C (C (A 0) (A 0)) (C (C (A 0) (A 0)) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.sort.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1953656691) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 262143) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.in.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 28265) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 14) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 208).fol) (some (Prod.mk (bellAt store table 208) (Prod.mk none Sock.dunno))))))) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.n0 524287) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.gth.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 6845543) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 207).fol) (some (Prod.mk (bellAt store table 207) (Prod.mk none Sock.dunno))))))

theorem «s6/looks/$».nomm_eq : nommOf store table «s6/looks/$».row.c = «s6/looks/$».nomm := by kernel_rfl

/-- **The first fact of `s6/looks/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/looks/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/looks/$».row.k x) :
    minkR lib gul t x (store.env «s6/looks/$».row.f) = nommG lib gul t x «s6/looks/$».nomm :=
  «s6/looks/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/looks/$».row_at row34_checked gul t hx

/-- the formula of row 34: s6/looks/$ -/
noncomputable def formula34 : Noun := (C (A 8) (C (C (A 9) (C (A 6257662) (C (A 0) (A 262143)))) x639))

@[link_gen] theorem bell34_formula : (bellAt store table 34).fol = formula34 := by kernel_rfl

/-- the formula of row 207: s15/sort/$ -/
noncomputable def formula207 : Noun := Pill.sort.battery

@[link_gen] theorem bell207_formula : (bellAt store table 207).fol = formula207 := by kernel_rfl

/-- the formula of row 208: s15/by/tap -/
noncomputable def formula208 : Noun := Pill.by.tap.arm

@[link_gen] theorem bell208_formula : (bellAt store table 208).fol = formula208 := by kernel_rfl

/-- The row of `s6/comp/$/sure-require-look/$`. -/
noncomputable abbrev «s6/comp/$/sure-require-look/$».row : Row := row35

theorem «s6/comp/$/sure-require-look/$».row_at : table.get 35 = some «s6/comp/$/sure-require-look/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/sure-require-look/$`, as the dump has it. -/
noncomputable def «s6/comp/$/sure-require-look/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 13)) (C (C (A 0) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.roll.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1819045746) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) n238)

theorem «s6/comp/$/sure-require-look/$».nomm_eq : nommOf store table «s6/comp/$/sure-require-look/$».row.c = «s6/comp/$/sure-require-look/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/sure-require-look/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/sure-require-look/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/sure-require-look/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/sure-require-look/$».row.f) = nommG lib gul t x «s6/comp/$/sure-require-look/$».nomm :=
  «s6/comp/$/sure-require-look/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/sure-require-look/$».row_at row35_checked gul t hx

/-- the formula of row 35: s6/comp/$/sure-require-look/$ -/
noncomputable def formula35 : Noun := (C (A 8) Pill.comp.hf77c447d36ed)

@[link_gen] theorem bell35_formula : (bellAt store table 35).fol = formula35 := by kernel_rfl

/-- the formula of row 159: None -/
noncomputable def formula159 : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell159_formula : (bellAt store table 159).fol = formula159 := by kernel_rfl

/-- the formula of row 209: s15/roll/$ -/
noncomputable def formula209 : Noun := Pill.roll.battery

@[link_gen] theorem bell209_formula : (bellAt store table 209).fol = formula209 := by kernel_rfl

/-- The row of `s6/comp/$/split-sure/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/split-sure/$/^0/$».row : Row := row36

theorem «s6/comp/$/split-sure/$/^0/$».row_at : table.get 36 = some «s6/comp/$/split-sure/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/split-sure/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/split-sure/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 12)) (Nomm.n0 0) n244)

theorem «s6/comp/$/split-sure/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/split-sure/$/^0/$».row.c = «s6/comp/$/split-sure/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/split-sure/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/split-sure/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/split-sure/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/split-sure/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/split-sure/$/^0/$».nomm :=
  «s6/comp/$/split-sure/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/split-sure/$/^0/$».row_at row36_checked gul t hx

/-- the formula of row 36: s6/comp/$/split-sure/$/^0/$ -/
noncomputable def formula36 : Noun := (C (A 6) x101)

@[link_gen] theorem bell36_formula : (bellAt store table 36).fol = formula36 := by kernel_rfl

/-- the formula of row 154: None -/
noncomputable def formula154 : Noun := Pill.in.put.battery

@[link_gen] theorem bell154_formula : (bellAt store table 154).fol = formula154 := by kernel_rfl

/-- The row of `s6/comp/$/split-sure/$`. -/
noncomputable abbrev «s6/comp/$/split-sure/$».row : Row := row37

theorem «s6/comp/$/split-sure/$».row_at : table.get 37 = some «s6/comp/$/split-sure/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/split-sure/$`, as the dump has it. -/
noncomputable def «s6/comp/$/split-sure/$».nomm : Nomm := (Nomm.n7 n245 n246)

theorem «s6/comp/$/split-sure/$».nomm_eq : nommOf store table «s6/comp/$/split-sure/$».row.c = «s6/comp/$/split-sure/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/split-sure/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/split-sure/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/split-sure/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/split-sure/$».row.f) = nommG lib gul t x «s6/comp/$/split-sure/$».nomm :=
  «s6/comp/$/split-sure/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/split-sure/$».row_at row37_checked gul t hx

/-- the formula of row 37: s6/comp/$/split-sure/$ -/
noncomputable def formula37 : Noun := Pill.comp.split_sure.battery

@[link_gen] theorem bell37_formula : (bellAt store table 37).fol = formula37 := by kernel_rfl

/-- the formula of row 210: s15/roll/$ -/
noncomputable def formula210 : Noun := Pill.roll.battery

@[link_gen] theorem bell210_formula : (bellAt store table 210).fol = formula210 := by kernel_rfl

/-- The row of `s6/gep/$`. -/
noncomputable abbrev «s6/gep/$».row : Row := row38

theorem «s6/gep/$».row_at : table.get 38 = some «s6/gep/$».row := by kernel_rfl

/-- The nomm of `s6/gep/$`, as the dump has it. -/
noncomputable def «s6/gep/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 12)) (Nomm.n0 0) n258)

theorem «s6/gep/$».nomm_eq : nommOf store table «s6/gep/$».row.c = «s6/gep/$».nomm := by kernel_rfl

/-- **The first fact of `s6/gep/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/gep/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/gep/$».row.k x) :
    minkR lib gul t x (store.env «s6/gep/$».row.f) = nommG lib gul t x «s6/gep/$».nomm :=
  «s6/gep/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/gep/$».row_at row38_checked gul t hx

/-- the formula of row 38: s6/gep/$ -/
noncomputable def formula38 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) x643))

@[link_gen] theorem bell38_formula : (bellAt store table 38).fol = formula38 := by kernel_rfl

/-- the formula of row 211: s15/rsh/$ -/
noncomputable def formula211 : Noun := Pill.rsh.battery

@[link_gen] theorem bell211_formula : (bellAt store table 211).fol = formula211 := by kernel_rfl

/-- the formula of row 212: s15/dis/$ -/
noncomputable def formula212 : Noun := Pill.dis.battery

@[link_gen] theorem bell212_formula : (bellAt store table 212).fol = formula212 := by kernel_rfl

/-- the formula of row 213: s15/con/$ -/
noncomputable def formula213 : Noun := Pill.con.battery

@[link_gen] theorem bell213_formula : (bellAt store table 213).fol = formula213 := by kernel_rfl

/-- the formula of row 214: s16/dec/$ -/
noncomputable def formula214 : Noun := Pill.dec.battery

@[link_gen] theorem bell214_formula : (bellAt store table 214).fol = formula214 := by kernel_rfl

/-- the formula of row 215: s16/lth/$ -/
noncomputable def formula215 : Noun := Pill.lth.battery

@[link_gen] theorem bell215_formula : (bellAt store table 215).fol = formula215 := by kernel_rfl

/-- the formula of row 216: s15/met/$ -/
noncomputable def formula216 : Noun := Pill.met.battery

@[link_gen] theorem bell216_formula : (bellAt store table 216).fol = formula216 := by kernel_rfl

/-- the formula of row 217: s15/bex/$ -/
noncomputable def formula217 : Noun := Pill.bex.battery

@[link_gen] theorem bell217_formula : (bellAt store table 217).fol = formula217 := by kernel_rfl

/-- the formula of row 218: s16/sub/$ -/
noncomputable def formula218 : Noun := Pill.sub.battery

@[link_gen] theorem bell218_formula : (bellAt store table 218).fol = formula218 := by kernel_rfl

/-- The row of `s6/comp/$/set-tag/$`. -/
noncomputable abbrev «s6/comp/$/set-tag/$».row : Row := row39

theorem «s6/comp/$/set-tag/$».row_at : table.get 39 = some «s6/comp/$/set-tag/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/set-tag/$`, as the dump has it. -/
noncomputable def «s6/comp/$/set-tag/$».nomm : Nomm := (Nomm.n6 (Nomm.n7 (Nomm.n0 7) (Nomm.n7 (Nomm.n0 1) (Nomm.n1 (A 1)))) (Nomm.n0 30) (Nomm.n10 126 (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 4030) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.put.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 7632240) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 28) (Nomm.n0 29)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 152).fol) (some (Prod.mk (bellAt store table 152) (Prod.mk none Sock.dunno)))))) (Nomm.n0 30)))

theorem «s6/comp/$/set-tag/$».nomm_eq : nommOf store table «s6/comp/$/set-tag/$».row.c = «s6/comp/$/set-tag/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/set-tag/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/set-tag/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/set-tag/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/set-tag/$».row.f) = nommG lib gul t x «s6/comp/$/set-tag/$».nomm :=
  «s6/comp/$/set-tag/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/set-tag/$».row_at row39_checked gul t hx

/-- the formula of row 39: s6/comp/$/set-tag/$ -/
noncomputable def formula39 : Noun := Pill.comp.set_tag.battery

@[link_gen] theorem bell39_formula : (bellAt store table 39).fol = formula39 := by kernel_rfl

end Gen.RunTrap
end Link
end Formalization
