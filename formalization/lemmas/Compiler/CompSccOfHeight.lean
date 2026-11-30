import lemmas.Compiler.CompSccOfOneAny

/-!
# Nested misses closed by induction on height (README Gaps 19 (g))

A member run of the loop on an SCC `S` may miss an outside callee `b'`; that miss compiles the SCC
of `b'` inside the run, at the bells in progress `(PeS P S st, PfS Pf S)`.  Here:

* `CtxK`: the four slots of the context `calleeCompiled_sccA` reads (`ctxK_memD`: a member
  context has them).
* `HtScc SC0 ht`: the heights `ht` are constant on every SCC of `sccs.cache`.
* `Above ht h P Pf`: `P ⊆ Pf` and every bell in progress is higher than `h` (the invariant of the
  nesting: the SCCs in progress are the callers' SCCs, all higher); `above_memS`: a member run
  of an SCC of height `h` keeps it for every callee of smaller height.
* `CCBelow ... D h`: every callee in the domain `D` of height below `h` is `CalleeCompiledP` at
  every `(P, Pf)` above it, at every context with `CtxK` (the induction hypothesis).
* `CalleeH`: the table's data of one callee: a one-bell callee (`OneCalleeA`, no `BakeRunO`:
  `calleeCompiled_oneKA`) or an SCC with
  the data of `SccCalleeR` at every `(P, Pf)` above it, where each `%done` call's
  `MemDoneRest` may use `CCBelow` at the callee's height.
* **`calleeCompiled_stepH`** (one step) and **`calleeCompiled_heights`**: every callee of `D`
  is `CalleeCompiledP env (RKP SC0 inl Pf) P` at every `(P, Pf)` above it.
* `calleeCompiled_heights0`: at `(∅, ∅)`, `CalleeCompiled` with `RK` (what the gate takes).
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp SkaModel.SccLoop

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- The slots of a context that `calleeCompiled_sccA` and `calleeCompiled_oneKP` read. -/
def CtxK (CODE JETS CALLS JH ctx : Noun) : Prop :=
  slot? 7 ctx = some compK ∧ slot? 26 ctx = some (C CODE (C JETS CALLS)) ∧ slot? 54 ctx = some JH ∧
    slot? 107 ctx = some CALLS

theorem ctxK_memD (CODE JETS CALLS JH SCC ML TOP B : Noun) :
    CtxK CODE JETS CALLS JH (memDCtx SCC (C CODE (C JETS CALLS)) JH ML TOP B) :=
  ⟨rfl, by simp [memDCtx, nock_exec], by simp [memDCtx, nock_exec], by simp [memDCtx, nock_exec]⟩

theorem ctxK_cu (FUNC SCC CODE JETS CALLS JH NM : Noun) :
    CtxK CODE JETS CALLS JH (cuCtx FUNC SCC CODE (C JETS CALLS) JH NM) :=
  ⟨rfl, by simp [cuCtx, nock_exec], cuCtx_hot _ _ _ _ _ _, by simp [cuCtx, nock_exec]⟩

/-- **The heights are constant on the SCCs of `sccs.cache`.** -/
def HtScc (SC0 : Noun) (ht : Noun → Nat) : Prop :=
  ∀ k S, getF mugF k SC0 = some (C (A 0) S) → ∀ k' ∈ tapList S, ht k' = ht k

/-- **The bells in progress are above the height `h`** (and `P ⊆ Pf`). -/
def Above (ht : Noun → Nat) (h : Nat) (P Pf : Noun → Prop) : Prop :=
  (∀ k, P k → Pf k) ∧ ∀ k, Pf k → h < ht k

theorem above_empty (ht : Noun → Nat) (h : Nat) : Above ht h (fun _ => False) (fun _ => False) :=
  ⟨fun _ h => h, fun _ h => h.elim⟩

/-- **A member run keeps `Above` for the callees of smaller height**: the bells in progress
of a member run of `S` (of height `h`, `HtScc`) are those of the loop and the members of `S`. -/
theorem above_memS {ht : Noun → Nat} {h h' : Nat} {P Pf : Noun → Prop} {S : Noun}
    {st : St Noun NeedOrd} (hab : Above ht h P Pf) (hS : ∀ k ∈ tapList S, ht k = h) (hlt : h' < h) :
    Above ht h' (PeS P S st) (PfS Pf S) := by
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · rcases hk with hk | ⟨hk, -⟩
    · exact Or.inl (hab.1 k hk)
    · exact Or.inr hk
  · rcases hk with hk | hk
    · exact Nat.lt_trans hlt (hab.2 k hk)
    · rw [hS k hk]; exact hlt

end Compiler
end Formalization
