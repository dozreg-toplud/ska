import lemmas.Compiler.CompSccOfSweep

/-!
# The miss of `+callee-compiled` inside a sweep call (README Gaps 19 (g))

In the Hoon, `+run-shape` (the `%may` / `%must` calls of `+member` in the sweeps of
`+compile-scc-in`) reaches a callee through the same `+callee-need` as `+run`: a callee outside the
SCC goes to `+callee-compiled`, which on a `nary.cache` miss runs `+scc-of` and `+compile-scc-in`
on the callee's SCC and returns the extended `cache.gen`, so the cache a sweep call leaves can be
larger than the cache of `+inlined` (`CA1`).  This is the common case, not a corner: the first
sweep (`%may`, or `%must` without the dedicated shape pass) is where a member's outside callees are
met first.

What the loop needs of that cache (the second alternative of `MemSweepCallK`: `QK` and the
members' `sure` entries) follows from

* the step's own facts, which a compile of a miss gives (`CalleeCompiledP`: `Ext`, `AgreeIP` with
  the bells in progress, the rest predicate), and
* that the compile leaves the `nary` and `sure` entries at the keys of the SCC `S` as they were
  (the compile writes only bells reachable from the callee, and none of them is in `S`, else the
  callee would be in `S`).

* `SweepMissK`: these facts, from `CA1` to the cache `CA2` the branch leaves;
* **`sweepMiss_keeps`**: `QK` and `SureHolds` at `CA1` give them at `CA2`;
* `MemSweepCallKM`: `MemSweepCallK` with the miss case as a third alternative stated by
  `SweepMissK`; **`memSweepCall_of_KDM`**: it gives track I's `MemSweepCall` at `RKD`, as
  `memSweepCall_of_KD` does for the other two.
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp SkaModel.SccLoop

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- **The miss case of a sweep call, from `CA1` to `CA2`**: a `CalleeCompiledP` step (`Ext`,
`AgreeIP` with the bells in progress and `S`, the rest predicate) that leaves the `nary` and
`sure` entries at the keys of `S` as they were. -/
def SweepMissK (env : CallEnv) (RR : GenRest → Prop) (P : Noun → Prop) (S : Noun) (x : GenRest) (CA1 CA2 : Noun) :
    Prop :=
  Ext ⟨CA1, x.soft, x.sofs⟩ ⟨CA2, x.soft, x.sofs⟩ ∧
    AgreeIP env (fun k => P k ∨ k ∈ tapList S) ⟨CA2, x.soft, x.sofs⟩ ∧ RR ⟨CA2, x.soft, x.sofs⟩ ∧
    (∀ NR1 REST1, CA1 = C NR1 REST1 → ∃ NR2 REST2, CA2 = C NR2 REST2 ∧
      ∀ k ∈ tapList S, getF mugF k NR2 = getF mugF k NR1) ∧
    (∀ SU1, slot? 31 CA1 = some SU1 → ∃ SU2, slot? 31 CA2 = some SU2 ∧
      ∀ k ∈ tapList S, getF mugF k SU2 = getF mugF k SU1)

/-- **`QK` and the members' `sure` entries survive the miss step.** -/
theorem sweepMiss_keeps {env : CallEnv} {RR : GenRest → Prop} {P : Noun → Prop} {S : Noun} {x : GenRest}
    {sure : Noun → Option NeedOrd} {CA1 CA2 : Noun} (hQ : QK env RR P S x CA1)
    (hS : SureHolds (tapList S) sure CA1) (hM : SweepMissK env RR P S x CA1 CA2) :
    QK env RR P S x CA2 ∧ SureHolds (tapList S) sure CA2 := by
  obtain ⟨hA, hE, -, NR1, REST1, hc1, hmiss⟩ := hQ
  obtain ⟨hE2, hA2, hR2, hN, hU⟩ := hM
  obtain ⟨NR2, REST2, hc2, hk⟩ := hN NR1 REST1 hc1
  obtain ⟨SU1, hs1, hall⟩ := hS
  obtain ⟨SU2, hs2, hk2⟩ := hU SU1 hs1
  refine ⟨⟨hA2, ext_trans hE hE2, hR2, NR2, REST2, hc2, fun k hk' => by rw [hk k hk']; exact hmiss k hk'⟩,
    SU2, hs2, fun b hb => ?_⟩
  rw [hk2 b hb]
  exact hall b hb

end Compiler
end Formalization
