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

/-- The row of `s6/lax-ord/$`. -/
noncomputable abbrev «s6/lax-ord/$».row : Row := row174

theorem «s6/lax-ord/$».row_at : table.get 174 = some «s6/lax-ord/$».row := by kernel_rfl

/-- The nomm of `s6/lax-ord/$`, as the dump has it. -/
noncomputable def «s6/lax-ord/$».nomm : Nomm := (Nomm.n6 (Nomm.n5 (Nomm.n1 (A 1701736302)) (Nomm.n0 24)) (Nomm.n0 12) n1859)

theorem «s6/lax-ord/$».nomm_eq : nommOf store table «s6/lax-ord/$».row.c = «s6/lax-ord/$».nomm := by kernel_rfl

/-- **The first fact of `s6/lax-ord/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/lax-ord/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/lax-ord/$».row.k x) :
    minkR lib gul t x (store.env «s6/lax-ord/$».row.f) = nommG lib gul t x «s6/lax-ord/$».nomm :=
  «s6/lax-ord/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/lax-ord/$».row_at row174_checked gul t hx

/-- the formula of row 174: s6/lax-ord/$ -/
noncomputable def formula174 : Noun := (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 24)))) (C (C (A 0) (A 12)) (C (A 7) x1158))))

@[link_gen] theorem bell174_formula : (bellAt store table 174).fol = formula174 := by kernel_rfl

/-- The row of `s6/comp/$/lerf/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/lerf/$/^0/$».row : Row := row175

theorem «s6/comp/$/lerf/$/^0/$».row_at : table.get 175 = some «s6/comp/$/lerf/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/lerf/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/lerf/$/^0/$».nomm : Nomm := (Nomm.n7 (Nomm.n10 2046 (Nomm.n0 27) (Nomm.n0 1)) n1880)

theorem «s6/comp/$/lerf/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/lerf/$/^0/$».row.c = «s6/comp/$/lerf/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/lerf/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/lerf/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/lerf/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/lerf/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/lerf/$/^0/$».nomm :=
  «s6/comp/$/lerf/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/lerf/$/^0/$».row_at row175_checked gul t hx

/-- The row of `s6/comp/$/lerf/$`. -/
noncomputable abbrev «s6/comp/$/lerf/$».row : Row := row176

theorem «s6/comp/$/lerf/$».row_at : table.get 176 = some «s6/comp/$/lerf/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/lerf/$`, as the dump has it. -/
noncomputable def «s6/comp/$/lerf/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n10 2 (Nomm.n1 (C (C (A 1701736302) (A 0)) (A 0))) (Nomm.n0 50)) (Nomm.n0 1)) n1898)

theorem «s6/comp/$/lerf/$».nomm_eq : nommOf store table «s6/comp/$/lerf/$».row.c = «s6/comp/$/lerf/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/lerf/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/lerf/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/lerf/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/lerf/$».row.f) = nommG lib gul t x «s6/comp/$/lerf/$».nomm :=
  «s6/comp/$/lerf/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/lerf/$».row_at row176_checked gul t hx

/-- The row of `s6/comp/$/sect/$/^0/$`. -/
noncomputable abbrev «s6/comp/$/sect/$/^0/$».row : Row := row177

theorem «s6/comp/$/sect/$/^0/$».row_at : table.get 177 = some «s6/comp/$/sect/$/^0/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/sect/$/^0/$`, as the dump has it. -/
noncomputable def «s6/comp/$/sect/$/^0/$».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n7 (Nomm.n0 536870911) (Nomm.n7 (Nomm.n0 1) (Nomm.n7 (Nomm.n7 (Nomm.cons (Nomm.n1 (C (A 0) (C (C (A 0) (A 15)) (C (A 0) (C (A 0) (A 0)))))) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 Pill.lien.battery) (Nomm.n0 1))) (Nomm.n11d 1953718630 (Nomm.n1 (C (A 1852139884) (C (C (A 0) (A 7)) (A 0)))) (Nomm.n0 1) (store.env 5))))) (Nomm.n0 1)) (Nomm.n7 (Nomm.n10 6 (Nomm.cons (Nomm.n0 14) (Nomm.n7 (Nomm.n0 3) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.cons (Nomm.n1 (C (A 5) (C (C (A 0) (A 6)) (C (A 0) (A 262076))))) (Nomm.n0 1))))) (Nomm.n0 2)) (Nomm.n2 (Nomm.n0 1) (Nomm.n1 (bellAt store table 277).fol) (some (Prod.mk (bellAt store table 277) (Prod.mk none Sock.dunno))))))

theorem «s6/comp/$/sect/$/^0/$».nomm_eq : nommOf store table «s6/comp/$/sect/$/^0/$».row.c = «s6/comp/$/sect/$/^0/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/sect/$/^0/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/sect/$/^0/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/sect/$/^0/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/sect/$/^0/$».row.f) = nommG lib gul t x «s6/comp/$/sect/$/^0/$».nomm :=
  «s6/comp/$/sect/$/^0/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/sect/$/^0/$».row_at row177_checked gul t hx

/-- the formula of row 177: s6/comp/$/sect/$/^0/$ -/
noncomputable def formula177 : Noun := (C (A 8) (C (C (A 9) (C (A 195550) (C (A 0) (A 536870911)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 14)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) (C (A 5) (C (C (A 0) (A 6)) (C (A 0) (A 262076))))) (C (A 0) (A 1))))))))) (C (A 0) (A 2))))))))

@[link_gen] theorem bell177_formula : (bellAt store table 177).fol = formula177 := by kernel_rfl

/-- the formula of row 277: s15/lien/$ -/
noncomputable def formula277 : Noun := Pill.lien.battery

@[link_gen] theorem bell277_formula : (bellAt store table 277).fol = formula277 := by kernel_rfl

/-- The row of `s6/comp/$/sect/$/^2/$`. -/
noncomputable abbrev «s6/comp/$/sect/$/^2/$».row : Row := row178

theorem «s6/comp/$/sect/$/^2/$».row_at : table.get 178 = some «s6/comp/$/sect/$/^2/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/sect/$/^2/$`, as the dump has it. -/
noncomputable def «s6/comp/$/sect/$/^2/$».nomm : Nomm := (Nomm.n7 (Nomm.n10 7 (Nomm.n0 13) (Nomm.n0 1)) n1910)

theorem «s6/comp/$/sect/$/^2/$».nomm_eq : nommOf store table «s6/comp/$/sect/$/^2/$».row.c = «s6/comp/$/sect/$/^2/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/sect/$/^2/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/sect/$/^2/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/sect/$/^2/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/sect/$/^2/$».row.f) = nommG lib gul t x «s6/comp/$/sect/$/^2/$».nomm :=
  «s6/comp/$/sect/$/^2/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/sect/$/^2/$».row_at row178_checked gul t hx

/-- the formula of row 178: s6/comp/$/sect/$/^2/$ -/
noncomputable def formula178 : Noun := (C (A 7) (C (C (A 10) (C (C (A 7) (C (A 0) (A 13))) (C (A 0) (A 1)))) (C (A 6) (C Pill.comp.h1008a7f7d306 (C (C (A 0) (A 7)) (C (A 8) x1160))))))

@[link_gen] theorem bell178_formula : (bellAt store table 178).fol = formula178 := by kernel_rfl

/-- The row of `s6/comp/$/sect/$/^4/$`. -/
noncomputable abbrev «s6/comp/$/sect/$/^4/$».row : Row := row179

theorem «s6/comp/$/sect/$/^4/$».row_at : table.get 179 = some «s6/comp/$/sect/$/^4/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/sect/$/^4/$`, as the dump has it. -/
noncomputable def «s6/comp/$/sect/$/^4/$».nomm : Nomm := (Nomm.n7 (Nomm.n10 7 (Nomm.n0 13) (Nomm.n0 1)) n1924)

theorem «s6/comp/$/sect/$/^4/$».nomm_eq : nommOf store table «s6/comp/$/sect/$/^4/$».row.c = «s6/comp/$/sect/$/^4/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/sect/$/^4/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/sect/$/^4/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/sect/$/^4/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/sect/$/^4/$».row.f) = nommG lib gul t x «s6/comp/$/sect/$/^4/$».nomm :=
  «s6/comp/$/sect/$/^4/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/sect/$/^4/$».row_at row179_checked gul t hx

/-- the formula of row 179: s6/comp/$/sect/$/^4/$ -/
noncomputable def formula179 : Noun := (C (A 7) (C (C (A 10) (C (C (A 7) (C (A 0) (A 13))) (C (A 0) (A 1)))) (C (A 6) (C Pill.comp.h1008a7f7d306 (C (C (A 0) (A 7)) (C (A 8) x1162))))))

@[link_gen] theorem bell179_formula : (bellAt store table 179).fol = formula179 := by kernel_rfl

/-- The row of `s6/comp/$/sect/$`. -/
noncomputable abbrev «s6/comp/$/sect/$».row : Row := row180

theorem «s6/comp/$/sect/$».row_at : table.get 180 = some «s6/comp/$/sect/$».row := by kernel_rfl

/-- The nomm of `s6/comp/$/sect/$`, as the dump has it. -/
noncomputable def «s6/comp/$/sect/$».nomm : Nomm := (Nomm.n6 (Nomm.n3 (Nomm.n0 222)) n1978 (Nomm.n0 0))

theorem «s6/comp/$/sect/$».nomm_eq : nommOf store table «s6/comp/$/sect/$».row.c = «s6/comp/$/sect/$».nomm := by kernel_rfl

/-- **The first fact of `s6/comp/$/sect/$`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «s6/comp/$/sect/$».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s6/comp/$/sect/$».row.k x) :
    minkR lib gul t x (store.env «s6/comp/$/sect/$».row.f) = nommG lib gul t x «s6/comp/$/sect/$».nomm :=
  «s6/comp/$/sect/$».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «s6/comp/$/sect/$».row_at row180_checked gul t hx

/-- the formula of row 205: None -/
noncomputable def formula205 : Noun := Pill.by.rep.battery

@[link_gen] theorem bell205_formula : (bellAt store table 205).fol = formula205 := by kernel_rfl

/-- the formula of row 206: None -/
noncomputable def formula206 : Noun := Pill.by.dif.battery

@[link_gen] theorem bell206_formula : (bellAt store table 206).fol = formula206 := by kernel_rfl

/-- the formula of row 207: None -/
noncomputable def formula207 : Noun := Pill.by.jab.battery

@[link_gen] theorem bell207_formula : (bellAt store table 207).fol = formula207 := by kernel_rfl

/-- the formula of row 208: None -/
noncomputable def formula208 : Noun := Pill.by.jab.battery

@[link_gen] theorem bell208_formula : (bellAt store table 208).fol = formula208 := by kernel_rfl

/-- the formula of row 209: None -/
noncomputable def formula209 : Noun := Pill.by.rep.battery

@[link_gen] theorem bell209_formula : (bellAt store table 209).fol = formula209 := by kernel_rfl

/-- the formula of row 210: None -/
noncomputable def formula210 : Noun := (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C Pill.nhf238d0d84185 Pill.nh8805dadd8b8d))) Pill.comp.hbc3df32630ef))

@[link_gen] theorem bell210_formula : (bellAt store table 210).fol = formula210 := by kernel_rfl

/-- The row of `row99/`. -/
noncomputable abbrev «row99/».row : Row := row99

theorem «row99/».row_at : table.get 99 = some «row99/».row := by kernel_rfl

/-- The nomm of `row99/`, as the dump has it. -/
noncomputable def «row99/».nomm : Nomm := (Nomm.n7 (Nomm.n0 1) n1981)

theorem «row99/».nomm_eq : nommOf store table «row99/».row.c = «row99/».nomm := by kernel_rfl

/-- **The first fact of `row99/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row99/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row99/».row.k x) :
    minkR lib gul t x (store.env «row99/».row.f) = nommG lib gul t x «row99/».nomm :=
  «row99/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row99/».row_at row99_checked gul t hx

end Gen.RunTrap
end Link
end Formalization
