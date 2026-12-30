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

/-- The row of `s6/comp/$/lazy-soft-ok/$`. -/
noncomputable abbrev «s6/comp/$/lazy-soft-ok/$».row : Row := row136

theorem «s6/comp/$/lazy-soft-ok/$».row_at : table.get 136 = some «s6/comp/$/lazy-soft-ok/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/lazy-soft-ok/$`, as the dump has it. -/
noncomputable def «s6/comp/$/lazy-soft-ok/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 15)) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.levy.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 2037802348) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 57) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (A 0) (C (C (A 1701736302) (A 0)) (A 0))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) x907)) (Nomm.n0 1))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 241).fol) (some (Prod.mk (bellAt store table 241) (Prod.mk none Sock.dunno))))))

theorem «s6/comp/$/lazy-soft-ok/$».nomm_eq : nommOf store table «s6/comp/$/lazy-soft-ok/$».row.c = «s6/comp/$/lazy-soft-ok/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/lazy-soft-ok/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/lazy-soft-ok/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/lazy-soft-ok/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/lazy-soft-ok/$».row.f) = nommG lib gul t x «s6/comp/$/lazy-soft-ok/$».nomm :=
  «s6/comp/$/lazy-soft-ok/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/lazy-soft-ok/$».row_at row136_checked gul t hx

/-- the formula of row 136: s6/comp/$/lazy-soft-ok/$ -/
noncomputable def formula136 : Noun := (C (A 8) (C (C (A 9) (C (A 12220) (C (A 0) (A 4194303)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 57)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 1) (C (A 0) (C (A 0) (C (C (A 1701736302) (A 0)) (A 0))))) (C (C (A 1) (C (A 6) x907)) (C (A 0) (A 1))))))))) (C (A 0) (A 2))))))))

@[link_gen] theorem bell136_formula : (bellAt store table 136).fol = formula136 := by kernel_rfl

/-- the formula of row 241: s15/levy/$ -/
noncomputable def formula241 : Noun := Pill.levy.battery

@[link_gen] theorem bell241_formula : (bellAt store table 241).fol = formula241 := by kernel_rfl

/-- The row of `s6/uni-need-ord/$`. -/
noncomputable abbrev «s6/uni-need-ord/$».row : Row := row137

theorem «s6/uni-need-ord/$».row_at : table.get 137 = some «s6/uni-need-ord/$».row := by kernel_rfl

/-- The nomm of `s6/uni-need-ord/$`, as the dump has it. -/
noncomputable def «s6/uni-need-ord/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n0 12) (Nomm.n0 13)) (Nomm.n0 12) n1782)

theorem «s6/uni-need-ord/$».nomm_eq : nommOf store table «s6/uni-need-ord/$».row.c = «s6/uni-need-ord/$».nomm := by kernel_rfl

/-- **The first fact of `s6/uni-need-ord/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/uni-need-ord/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/uni-need-ord/$».row.k x) :
    minkR lib gul t x (store.env «s6/uni-need-ord/$».row.f) = nommG lib gul t x «s6/uni-need-ord/$».nomm :=
  «s6/uni-need-ord/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/uni-need-ord/$».row_at row137_checked gul t hx

/-- the formula of row 137: s6/uni-need-ord/$ -/
noncomputable def formula137 : Noun := (C (A 6) x916)

@[link_gen] theorem bell137_formula : (bellAt store table 137).fol = formula137 := by kernel_rfl

/-- the formula of row 242: None -/
noncomputable def formula242 : Noun := (C (A 8) (C (C (A 9) (C (A 86) (C (A 0) (A 31)))) (C (A 9) x908)))

@[link_gen] theorem bell242_formula : (bellAt store table 242).fol = formula242 := by kernel_rfl

/-- the formula of row 243: None -/
noncomputable def formula243 : Noun := (C (A 8) (C (C (A 9) (C (A 86) (C (A 0) (A 7)))) Pill.nh2bc75d7e5a60))

@[link_gen] theorem bell243_formula : (bellAt store table 243).fol = formula243 := by kernel_rfl

/-- the formula of row 244: None -/
noncomputable def formula244 : Noun := (C (C (A 1) (A 7889260)) (C Pill.nheacabe13a494 Pill.nha0ed403a9f57))

@[link_gen] theorem bell244_formula : (bellAt store table 244).fol = formula244 := by kernel_rfl

/-- the formula of row 245: None -/
noncomputable def formula245 : Noun := (C (A 8) (C (C (A 9) (C (A 86) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) Pill.nh1039f6d1c8a4)) (C (A 7) (C (C (A 0) (A 3)) Pill.nhb7de75ab941a)))) (C (A 0) (A 2))))))))

@[link_gen] theorem bell245_formula : (bellAt store table 245).fol = formula245 := by kernel_rfl

/-- The row of `s6/lazy-want/$/^0/$`. -/
noncomputable abbrev «s6/lazy-want/$/^0/$».row : Row := row138

theorem «s6/lazy-want/$/^0/$».row_at : table.get 138 = some «s6/lazy-want/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/lazy-want/$/^0/$`, as the dump has it. -/
noncomputable def «s6/lazy-want/$/^0/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1701736302) (A 0)) (C (A 1701736302) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) x916)) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31086843545587956346266414709) (C (C (A 0) (A 32767)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 29) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1701736302) (A 0)) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 3128828) (C (A 0) (A 262143)))) (C (A 9) (C (A 2) (C (A 10) x877)))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) (C (A 7) (C (C (A 0) (A 1)) (C (A 6) x740)))))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 521287272613397182259271341728687470) (C (C (A 0) (A 32767)) (A 0)))) (Nomm.n0 1) (store.env 4))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 230) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 80).fol) (some (Prod.mk (bellAt store table 80) (Prod.mk none Sock.dunno))))))) (Nomm.n0 231)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 128).fol) (some (Prod.mk (bellAt store table 128) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 137).fol) (some (Prod.mk (bellAt store table 137) (Prod.mk none Sock.dunno))))))

theorem «s6/lazy-want/$/^0/$».nomm_eq : nommOf store table «s6/lazy-want/$/^0/$».row.c = «s6/lazy-want/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/lazy-want/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/lazy-want/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/lazy-want/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/lazy-want/$/^0/$».row.f) = nommG lib gul t x «s6/lazy-want/$/^0/$».nomm :=
  «s6/lazy-want/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/lazy-want/$/^0/$».row_at row138_checked gul t hx

/-- the formula of row 138: s6/lazy-want/$/^0/$ -/
noncomputable def formula138 : Noun := (C (A 8) (C (C (A 9) (C (A 5492) (C (A 0) (A 63)))) (C (A 9) (C (A 2) (C (A 10) (C x917 (C (A 0) (A 2))))))))

@[link_gen] theorem bell138_formula : (bellAt store table 138).fol = formula138 := by kernel_rfl

/-- The row of `s6/lazy-want/$`. -/
noncomputable abbrev «s6/lazy-want/$».row : Row := row139

theorem «s6/lazy-want/$».row_at : table.get 139 = some «s6/lazy-want/$».row := by kernel_rfl

/-- The nomm of `s6/lazy-want/$`, as the dump has it. -/
noncomputable def «s6/lazy-want/$».nomm : Nomm := (Nomm.n7 n1792 n1793)

theorem «s6/lazy-want/$».nomm_eq : nommOf store table «s6/lazy-want/$».row.c = «s6/lazy-want/$».nomm := by kernel_rfl

/-- **The first fact of `s6/lazy-want/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/lazy-want/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/lazy-want/$».row.k x) :
    minkR lib gul t x (store.env «s6/lazy-want/$».row.f) = nommG lib gul t x «s6/lazy-want/$».nomm :=
  «s6/lazy-want/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/lazy-want/$».row_at row139_checked gul t hx

/-- the formula of row 139: s6/lazy-want/$ -/
noncomputable def formula139 : Noun := (C (A 8) x919)

@[link_gen] theorem bell139_formula : (bellAt store table 139).fol = formula139 := by kernel_rfl

/-- the formula of row 246: s15/roll/$ -/
noncomputable def formula246 : Noun := Pill.roll.battery

@[link_gen] theorem bell246_formula : (bellAt store table 246).fol = formula246 := by kernel_rfl

/-- The row of `s6/lay-edit/$`. -/
noncomputable abbrev «s6/lay-edit/$».row : Row := row140

theorem «s6/lay-edit/$».row_at : table.get 140 = some «s6/lay-edit/$».row := by kernel_rfl

/-- The nomm of `s6/lay-edit/$`, as the dump has it. -/
noncomputable def «s6/lay-edit/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 26)) (Nomm.n0 27) n1801)

theorem «s6/lay-edit/$».nomm_eq : nommOf store table «s6/lay-edit/$».row.c = «s6/lay-edit/$».nomm := by kernel_rfl

/-- **The first fact of `s6/lay-edit/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/lay-edit/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/lay-edit/$».row.k x) :
    minkR lib gul t x (store.env «s6/lay-edit/$».row.f) = nommG lib gul t x «s6/lay-edit/$».nomm :=
  «s6/lay-edit/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/lay-edit/$».row_at row140_checked gul t hx

/-- the formula of row 140: s6/lay-edit/$ -/
noncomputable def formula140 : Noun := (C (A 6) x921)

@[link_gen] theorem bell140_formula : (bellAt store table 140).fol = formula140 := by kernel_rfl

/-- The row of `s6/lay-slot/$`. -/
noncomputable abbrev «s6/lay-slot/$».row : Row := row141

theorem «s6/lay-slot/$».row_at : table.get 141 = some «s6/lay-slot/$».row := by kernel_rfl

/-- The nomm of `s6/lay-slot/$`, as the dump has it. -/
noncomputable def «s6/lay-slot/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 13)) (Nomm.n0 12) n1807)

theorem «s6/lay-slot/$».nomm_eq : nommOf store table «s6/lay-slot/$».row.c = «s6/lay-slot/$».nomm := by kernel_rfl

/-- **The first fact of `s6/lay-slot/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/lay-slot/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/lay-slot/$».row.k x) :
    minkR lib gul t x (store.env «s6/lay-slot/$».row.f) = nommG lib gul t x «s6/lay-slot/$».nomm :=
  «s6/lay-slot/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/lay-slot/$».row_at row141_checked gul t hx

/-- the formula of row 141: s6/lay-slot/$ -/
noncomputable def formula141 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 13)))) (C (C (A 0) (A 12)) (C (A 6) (C Pill.nhc636118663aa (C (C (A 0) (A 12)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 22) (C (A 0) (A 524287)))) Pill.comp.h71fd9e0501bb)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 2)) (C (A 0) (A 2)))) x922))))))))))

@[link_gen] theorem bell141_formula : (bellAt store table 141).fol = formula141 := by kernel_rfl

/-- The row of `s6/lay-join/$`. -/
noncomputable abbrev «s6/lay-join/$».row : Row := row142

theorem «s6/lay-join/$».row_at : table.get 142 = some «s6/lay-join/$».row := by kernel_rfl

/-- The nomm of `s6/lay-join/$`, as the dump has it. -/
noncomputable def «s6/lay-join/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 120)) (Nomm.n0 12)) (Nomm.n0 13) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 120)) (Nomm.n0 13)) (Nomm.n0 12) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n6 (Nomm.n3 (Nomm.n0 13)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.cons (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 24) (Nomm.n0 26)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 142).fol) (some (Prod.mk (bellAt store table 142) (Prod.mk none Sock.dunno))))) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 25) (Nomm.n0 27)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 142).fol) (some (Prod.mk (bellAt store table 142) (Prod.mk none Sock.dunno)))))) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 119)) (Nomm.n0 12)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 119)) (Nomm.n0 13)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 119)) (Nomm.n1 (A 112))))))

theorem «s6/lay-join/$».nomm_eq : nommOf store table «s6/lay-join/$».row.c = «s6/lay-join/$».nomm := by kernel_rfl

/-- **The first fact of `s6/lay-join/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/lay-join/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/lay-join/$».row.k x) :
    minkR lib gul t x (store.env «s6/lay-join/$».row.f) = nommG lib gul t x «s6/lay-join/$».nomm :=
  «s6/lay-join/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/lay-join/$».row_at row142_checked gul t hx

/-- the formula of row 142: s6/lay-join/$ -/
noncomputable def formula142 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 120)) (C (A 0) (A 12)))) (C (C (A 0) (A 13)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 120)) (C (A 0) (A 13)))) (C (C (A 0) (A 12)) (C (A 6) x923)))))))

@[link_gen] theorem bell142_formula : (bellAt store table 142).fol = formula142 := by kernel_rfl

/-- The row of `s6/comp/$/lay-of/$`. -/
noncomputable abbrev «s6/comp/$/lay-of/$».row : Row := row143

theorem «s6/comp/$/lay-of/$».row_at : table.get 143 = some «s6/comp/$/lay-of/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/lay-of/$`, as the dump has it. -/
noncomputable def «s6/comp/$/lay-of/$».nomm : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n3 (Nomm.n0 24)) (Nomm.n1 (A 1))) (Nomm.cons (Nomm.n7 (Nomm.n10 12 (Nomm.n0 24) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 143).fol) (some (Prod.mk (bellAt store table 143) (Prod.mk none Sock.dunno))))) (Nomm.n7 (Nomm.n10 12 (Nomm.n0 25) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 143).fol) (some (Prod.mk (bellAt store table 143) (Prod.mk none Sock.dunno)))))) n1822)

theorem «s6/comp/$/lay-of/$».nomm_eq : nommOf store table «s6/comp/$/lay-of/$».row.c = «s6/comp/$/lay-of/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/lay-of/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/lay-of/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/lay-of/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/lay-of/$».row.f) = nommG lib gul t x «s6/comp/$/lay-of/$».nomm :=
  «s6/comp/$/lay-of/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/lay-of/$».row_at row143_checked gul t hx

end Gen.RunTrap
end Link
end Formalization
