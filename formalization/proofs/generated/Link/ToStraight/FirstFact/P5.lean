import proofs.generated.Link.ToStraight.FirstFact.Defs

/-
The first fact of some arms of this table (`ARM.runs_nomm`): `+mink` on the arm's formula in the pill returns what the
Lean evaluator of nomm returns on the arm's nomm.  It follows from the row's check by the theorem of the checker.
Arms: s6/comp/$/to-straight/$/^3/rer/$ s6/comp/$/to-straight/$/^3/chase/$/^0/$ s6/comp/$/to-straight/$/^3/chase/$ s6/comp/$/to-straight/$/^3/rewrite-par/$/^0/$ s6/comp/$/to-straight/$/^3/rewrite-par/$+ s6/comp/$/to-straight/$/^3/rewrite-args/$/^gate/$ s6/comp/$/to-straight/$/^3/rewrite-args/$+ s6/comp/$/to-straight/$/^3/rewrite-op/$ s7/pole/$+ s6/comp/$/to-straight/$/^3/rewrite-body/$/^0/$ s6/comp/$/to-straight/$/^3/rewrite-body/$+ s6/comp/$/to-straight/$/^3/rewrite-hop/$ s6/comp/$/to-straight/$/^3/rewrite-jump/$ s6/comp/$/to-straight/$/^3/rewrite-fin/$ s6/comp/$/to-straight/$/^0/$ s6/comp/$/to-straight/$/^1/$ s6/comp/$/to-straight/$/^2/$ s7/map-regs/$/$/^1/$+ s7/map-regs/$/$+ s6/comp/$/to-straight/$/^3/chase-fin/$/^0/$ s6/comp/$/to-straight/$/^3/chase-fin/$+ s6/comp/$/to-straight/$/^3/rewrite-input/$/^0/$ s6/comp/$/to-straight/$/^3/rewrite-input/$+ s6/comp/$/to-straight/$/^3/$/^0/$+ s6/comp/$/to-straight/$/^3/$/^gate/$+ s6/count-args/$ s6/comp/$/flatten-need/$ s7/termin/$+ s7/blob/$+ s15/map/$/^0/$+ s6/comp/$/to-straight/$/^3/$+ s6/comp/$/to-straight/$+ (firstfact.py --alone).
Written by the link script proofs/generated/tools/linkgen/firstfact.py from the dump of the compiler's analysis of itself
(pill/skadump.jam) and the certificates that check.py found for it; do not edit.
-/

set_option maxRecDepth 100000

namespace Formalization
namespace Link
namespace Gen.ToStraight

open Nock

open SkaModel

/-- The row of `row45/`. -/
noncomputable abbrev «row45/».row : Row := row45

theorem «row45/».row_at : table.get 45 = some «row45/».row := by kernel_rfl

/-- The nomm of `row45/`, as the dump has it. -/
noncomputable def «row45/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row45/».nomm_eq : nommOf store table «row45/».row.c = «row45/».nomm := by kernel_rfl

/-- **The first fact of `row45/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row45/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row45/».row.k x) :
    minkR lib gul t x (store.env «row45/».row.f) = nommG lib gul t x «row45/».nomm :=
  «row45/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row45/».row_at row45_checked gul t hx

/-- The row of `row46/`. -/
noncomputable abbrev «row46/».row : Row := row46

theorem «row46/».row_at : table.get 46 = some «row46/».row := by kernel_rfl

/-- The nomm of `row46/`, as the dump has it. -/
noncomputable def «row46/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row46/».nomm_eq : nommOf store table «row46/».row.c = «row46/».nomm := by kernel_rfl

/-- **The first fact of `row46/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row46/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row46/».row.k x) :
    minkR lib gul t x (store.env «row46/».row.f) = nommG lib gul t x «row46/».nomm :=
  «row46/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row46/».row_at row46_checked gul t hx

/-- The row of `row47/`. -/
noncomputable abbrev «row47/».row : Row := row47

theorem «row47/».row_at : table.get 47 = some «row47/».row := by kernel_rfl

/-- The nomm of `row47/`, as the dump has it. -/
noncomputable def «row47/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row47/».nomm_eq : nommOf store table «row47/».row.c = «row47/».nomm := by kernel_rfl

/-- **The first fact of `row47/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row47/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row47/».row.k x) :
    minkR lib gul t x (store.env «row47/».row.f) = nommG lib gul t x «row47/».nomm :=
  «row47/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row47/».row_at row47_checked gul t hx

/-- The row of `row48/`. -/
noncomputable abbrev «row48/».row : Row := row48

theorem «row48/».row_at : table.get 48 = some «row48/».row := by kernel_rfl

/-- The nomm of `row48/`, as the dump has it. -/
noncomputable def «row48/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row48/».nomm_eq : nommOf store table «row48/».row.c = «row48/».nomm := by kernel_rfl

/-- **The first fact of `row48/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row48/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row48/».row.k x) :
    minkR lib gul t x (store.env «row48/».row.f) = nommG lib gul t x «row48/».nomm :=
  «row48/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row48/».row_at row48_checked gul t hx

/-- The row of `row49/`. -/
noncomputable abbrev «row49/».row : Row := row49

theorem «row49/».row_at : table.get 49 = some «row49/».row := by kernel_rfl

/-- The nomm of `row49/`, as the dump has it. -/
noncomputable def «row49/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row49/».nomm_eq : nommOf store table «row49/».row.c = «row49/».nomm := by kernel_rfl

/-- **The first fact of `row49/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row49/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row49/».row.k x) :
    minkR lib gul t x (store.env «row49/».row.f) = nommG lib gul t x «row49/».nomm :=
  «row49/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row49/».row_at row49_checked gul t hx

/-- The row of `row50/`. -/
noncomputable abbrev «row50/».row : Row := row50

theorem «row50/».row_at : table.get 50 = some «row50/».row := by kernel_rfl

/-- The nomm of `row50/`, as the dump has it. -/
noncomputable def «row50/».nomm : Nomm := (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n7 (Nomm.cons (Nomm.n1 (A 0)) (Nomm.n0 1)) (Nomm.n1 (A 0))))

theorem «row50/».nomm_eq : nommOf store table «row50/».row.c = «row50/».nomm := by kernel_rfl

/-- **The first fact of `row50/`**, as an equation: a direct call is `+mink` on the callee's Nock. -/
theorem «row50/».runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row50/».row.k x) :
    minkR lib gul t x (store.env «row50/».row.f) = nommG lib gul t x «row50/».nomm :=
  «row50/».nomm_eq ▸ link_run lib store_ok store_below table_socks_normal table_claims_checked «row50/».row_at row50_checked gul t hx

end Gen.ToStraight
end Link
end Formalization
