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

/-- The row of `s6/lazy-want/$/^0/$`. -/
noncomputable abbrev «s6/lazy-want/$/^0/$».row : Row := row166

theorem «s6/lazy-want/$/^0/$».row_at : table.get 166 = some «s6/lazy-want/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/lazy-want/$/^0/$`, as the dump has it. -/
noncomputable def «s6/lazy-want/$/^0/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1701736302) (A 0)) (C (A 1701736302) (A 0)))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 6) x1144)) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31086843545587956346266414709) (C (C (A 0) (A 32767)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 29) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (C (C (A 1701736302) (A 0)) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 8) (C (C (A 9) (C (A 3128828) (C (A 0) (A 262143)))) (C (A 9) (C (A 2) (C (A 10) x1104)))))) (Nomm.n0 1))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 63) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 1701736302) (A 0))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) (C (A 7) (C (C (A 0) (A 1)) (C (A 6) x958)))))) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 521287272613397182259271341728687470) (C (C (A 0) (A 32767)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 230) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 87).fol) (some (Prod.mk (bellAt store table 87) (Prod.mk none Sock.dunno))))))) (Nomm.n0 231)) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 156).fol) (some (Prod.mk (bellAt store table 156) (Prod.mk none Sock.dunno)))))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 165).fol) (some (Prod.mk (bellAt store table 165) (Prod.mk none Sock.dunno))))))

theorem «s6/lazy-want/$/^0/$».nomm_eq : nommOf store table «s6/lazy-want/$/^0/$».row.c = «s6/lazy-want/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/lazy-want/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/lazy-want/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/lazy-want/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/lazy-want/$/^0/$».row.f) = nommG lib gul t x «s6/lazy-want/$/^0/$».nomm :=
  «s6/lazy-want/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/lazy-want/$/^0/$».row_at row166_checked gul t hx

/-- the formula of row 166: s6/lazy-want/$/^0/$ -/
noncomputable def formula166 : Noun := (C (A 8) (C (C (A 9) (C (A 719530) (C (A 0) (A 63)))) (C (A 9) (C (A 2) (C (A 10) (C x1145 (C (A 0) (A 2))))))))

@[link_gen] theorem bell166_formula : (bellAt store table 166).fol = formula166 := by kernel_rfl

/-- The row of `s6/lazy-want/$`. -/
noncomputable abbrev «s6/lazy-want/$».row : Row := row167

theorem «s6/lazy-want/$».row_at : table.get 167 = some «s6/lazy-want/$».row := by kernel_rfl

/-- The nomm of `s6/lazy-want/$`, as the dump has it. -/
noncomputable def «s6/lazy-want/$».nomm : Nomm := (Nomm.n7 n1806 n1807)

theorem «s6/lazy-want/$».nomm_eq : nommOf store table «s6/lazy-want/$».row.c = «s6/lazy-want/$».nomm := by kernel_rfl

/-- **The first fact of `s6/lazy-want/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/lazy-want/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/lazy-want/$».row.k x) :
    minkR lib gul t x (store.env «s6/lazy-want/$».row.f) = nommG lib gul t x «s6/lazy-want/$».nomm :=
  «s6/lazy-want/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/lazy-want/$».row_at row167_checked gul t hx

/-- the formula of row 167: s6/lazy-want/$ -/
noncomputable def formula167 : Noun := (C (A 8) x1147)

@[link_gen] theorem bell167_formula : (bellAt store table 167).fol = formula167 := by kernel_rfl

/-- the formula of row 276: s15/roll/$ -/
noncomputable def formula276 : Noun := Pill.roll.battery

@[link_gen] theorem bell276_formula : (bellAt store table 276).fol = formula276 := by kernel_rfl

/-- The row of `s6/lay-edit/$`. -/
noncomputable abbrev «s6/lay-edit/$».row : Row := row168

theorem «s6/lay-edit/$».row_at : table.get 168 = some «s6/lay-edit/$».row := by kernel_rfl

/-- The nomm of `s6/lay-edit/$`, as the dump has it. -/
noncomputable def «s6/lay-edit/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 26)) (Nomm.n0 27) n1815)

theorem «s6/lay-edit/$».nomm_eq : nommOf store table «s6/lay-edit/$».row.c = «s6/lay-edit/$».nomm := by kernel_rfl

/-- **The first fact of `s6/lay-edit/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/lay-edit/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/lay-edit/$».row.k x) :
    minkR lib gul t x (store.env «s6/lay-edit/$».row.f) = nommG lib gul t x «s6/lay-edit/$».nomm :=
  «s6/lay-edit/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/lay-edit/$».row_at row168_checked gul t hx

/-- the formula of row 168: s6/lay-edit/$ -/
noncomputable def formula168 : Noun := (C (A 6) x1149)

@[link_gen] theorem bell168_formula : (bellAt store table 168).fol = formula168 := by kernel_rfl

/-- The row of `s6/lay-slot/$`. -/
noncomputable abbrev «s6/lay-slot/$».row : Row := row169

theorem «s6/lay-slot/$».row_at : table.get 169 = some «s6/lay-slot/$».row := by kernel_rfl

/-- The nomm of `s6/lay-slot/$`, as the dump has it. -/
noncomputable def «s6/lay-slot/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1)) (Nomm.n0 13)) (Nomm.n0 12) n1821)

theorem «s6/lay-slot/$».nomm_eq : nommOf store table «s6/lay-slot/$».row.c = «s6/lay-slot/$».nomm := by kernel_rfl

/-- **The first fact of `s6/lay-slot/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/lay-slot/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/lay-slot/$».row.k x) :
    minkR lib gul t x (store.env «s6/lay-slot/$».row.f) = nommG lib gul t x «s6/lay-slot/$».nomm :=
  «s6/lay-slot/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/lay-slot/$».row_at row169_checked gul t hx

/-- the formula of row 169: s6/lay-slot/$ -/
noncomputable def formula169 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 13)))) (C (C (A 0) (A 12)) (C (A 6) (C Pill.nhc636118663aa (C (C (A 0) (A 12)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 22) (C (A 0) (A 524287)))) Pill.comp.h71fd9e0501bb)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 2)) (C (A 0) (A 2)))) x1150))))))))))

@[link_gen] theorem bell169_formula : (bellAt store table 169).fol = formula169 := by kernel_rfl

/-- The row of `s6/lay-join/$`. -/
noncomputable abbrev «s6/lay-join/$».row : Row := row170

theorem «s6/lay-join/$».row_at : table.get 170 = some «s6/lay-join/$».row := by kernel_rfl

/-- The nomm of `s6/lay-join/$`, as the dump has it. -/
noncomputable def «s6/lay-join/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 120)) (Nomm.n0 12)) (Nomm.n0 13) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 120)) (Nomm.n0 13)) (Nomm.n0 12) (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n6 (Nomm.n3 (Nomm.n0 13)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.cons (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 24) (Nomm.n0 26)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 170).fol) (some (Prod.mk (bellAt store table 170) (Prod.mk none Sock.dunno))))) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 25) (Nomm.n0 27)) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 170).fol) (some (Prod.mk (bellAt store table 170) (Prod.mk none Sock.dunno)))))) (Nomm.n6 (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 119)) (Nomm.n0 12)) (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 119)) (Nomm.n0 13)) (Nomm.n1 (A 0)) (Nomm.n1 (A 1))) (Nomm.n1 (A 1))) (Nomm.n1 (A 119)) (Nomm.n1 (A 112))))))

theorem «s6/lay-join/$».nomm_eq : nommOf store table «s6/lay-join/$».row.c = «s6/lay-join/$».nomm := by kernel_rfl

/-- **The first fact of `s6/lay-join/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/lay-join/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/lay-join/$».row.k x) :
    minkR lib gul t x (store.env «s6/lay-join/$».row.f) = nommG lib gul t x «s6/lay-join/$».nomm :=
  «s6/lay-join/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/lay-join/$».row_at row170_checked gul t hx

/-- the formula of row 170: s6/lay-join/$ -/
noncomputable def formula170 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 120)) (C (A 0) (A 12)))) (C (C (A 0) (A 13)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 120)) (C (A 0) (A 13)))) (C (C (A 0) (A 12)) (C (A 6) x1151)))))))

@[link_gen] theorem bell170_formula : (bellAt store table 170).fol = formula170 := by kernel_rfl

/-- The row of `s6/comp/$/callee-rets/$`. -/
noncomputable abbrev «s6/comp/$/callee-rets/$».row : Row := row171

theorem «s6/comp/$/callee-rets/$».row_at : table.get 171 = some «s6/comp/$/callee-rets/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/callee-rets/$`, as the dump has it. -/
noncomputable def «s6/comp/$/callee-rets/$».nomm : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 13)) (Nomm.n1 (A 1)) (Nomm.n1 (A 0))) (Nomm.n11d 1851876717 (Nomm.n1 (A 2261210500488616079437773644619345389623207282)) (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 4194303) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 31074) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 258030) (Nomm.n0 2)) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.by.got.battery) (Nomm.n0 1)))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 28) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 101).fol) (some (Prod.mk (bellAt store table 101) (Prod.mk none Sock.dunno)))))) (store.env 6044)) (Nomm.n1 (A 0)))

theorem «s6/comp/$/callee-rets/$».nomm_eq : nommOf store table «s6/comp/$/callee-rets/$».row.c = «s6/comp/$/callee-rets/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/callee-rets/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/callee-rets/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/callee-rets/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/callee-rets/$».row.f) = nommG lib gul t x «s6/comp/$/callee-rets/$».nomm :=
  «s6/comp/$/callee-rets/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/callee-rets/$».row_at row171_checked gul t hx

/-- The row of `s6/comp/$/lay-of/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/lay-of/$/^0/$».row : Row := row172

theorem «s6/comp/$/lay-of/$/^0/$».row_at : table.get 172 = some «s6/comp/$/lay-of/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/lay-of/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/lay-of/$/^0/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 0)) (Nomm.n0 6)) (Nomm.n1 (A 119)) (Nomm.cons (Nomm.n7 (Nomm.n10 6 (Nomm.n0 26) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 172).fol) (some (Prod.mk (bellAt store table 172) (Prod.mk none Sock.dunno))))) (Nomm.n7 (Nomm.n10 6 (Nomm.n0 27) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 172).fol) (some (Prod.mk (bellAt store table 172) (Prod.mk none Sock.dunno)))))))

theorem «s6/comp/$/lay-of/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/lay-of/$/^0/$».row.c = «s6/comp/$/lay-of/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/lay-of/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/lay-of/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/lay-of/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/lay-of/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/lay-of/$/^0/$».nomm :=
  «s6/comp/$/lay-of/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/lay-of/$/^0/$».row_at row172_checked gul t hx

/-- the formula of row 172: s6/comp/$/lay-of/$/^0/$ -/
noncomputable def formula172 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 1) (A 119)) Pill.comp.h6888b5ca7474)))

@[link_gen] theorem bell172_formula : (bellAt store table 172).fol = formula172 := by kernel_rfl

/-- The row of `s6/comp/$/lay-of/$`. -/
noncomputable abbrev «s6/comp/$/lay-of/$».row : Row := row173

theorem «s6/comp/$/lay-of/$».row_at : table.get 173 = some «s6/comp/$/lay-of/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/lay-of/$`, as the dump has it. -/
noncomputable def «s6/comp/$/lay-of/$».nomm : Nomm := (Nomm.n6 (Nomm.n6 (Nomm.n3 (Nomm.n0 12)) (Nomm.n3 (Nomm.n0 24)) (Nomm.n1 (A 1))) (Nomm.cons (Nomm.n7 (Nomm.n10 12 (Nomm.n0 24) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 173).fol) (some (Prod.mk (bellAt store table 173) (Prod.mk none Sock.dunno))))) (Nomm.n7 (Nomm.n10 12 (Nomm.n0 25) (Nomm.n0 1)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 173).fol) (some (Prod.mk (bellAt store table 173) (Prod.mk none Sock.dunno)))))) n1836)

theorem «s6/comp/$/lay-of/$».nomm_eq : nommOf store table «s6/comp/$/lay-of/$».row.c = «s6/comp/$/lay-of/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/lay-of/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/lay-of/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/lay-of/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/lay-of/$».row.f) = nommG lib gul t x «s6/comp/$/lay-of/$».nomm :=
  «s6/comp/$/lay-of/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/lay-of/$».row_at row173_checked gul t hx

/-- the formula of row 173: s6/comp/$/lay-of/$ -/
noncomputable def formula173 : Noun := (C (A 6) (C Pill.nhf430edaa3c3b (C (C Pill.nh2473897a4bd6 Pill.nhed2e9afe1c92) (C (A 6) (C Pill.nh79b839f36a69 Pill.comp.h60a44511611d)))))

@[link_gen] theorem bell173_formula : (bellAt store table 173).fol = formula173 := by kernel_rfl

end Gen.RunTrap
end Link
end Formalization
