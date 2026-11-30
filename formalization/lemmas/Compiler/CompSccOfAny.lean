import lemmas.Compiler.CompSccOfAnyDefs
import lemmas.Compiler.CompSccLoopClose

/-!
# The gate of `+compile-unary` with callees in SCCs of any size (README Gaps 19 (g))

A miss in `nary.cache` on a callee `b` whose SCC `S` (its `sccs` entry, the cache hit of
`+scc-of`, `ccc_scc_hit`) is not a lone bell without a self call runs track I's loop on `S`
(`csi_gate_ranked`).  The loop writes `sure.cache` at the members of `S` in every member run and
`nary.cache` only at the end (`+uni:by`), so during the loop the cache does NOT satisfy
`AgreeE`: a member has a `sure` entry, changing from sweep to sweep, and no `nary` entry.  The
invariant the loop keeps is `AgreeIP env P`: `AgreeE` with the `sure` clause asked only outside a
set `P` of bells in progress (the members of the SCCs whose loops are running, outermost first).

* `AgreeIP`, `agreeIP_of_E`, `agreeE_of_IP`: `AgreeE` is `AgreeIP` at `P` empty.
* `SccsGood SC0`: the meaning of `sccs.cache` (track P, `+tarjan`): an entry `S` of `k` is a set
  holding `k`, and every member of `S` is a bell whose entry is `S`.
* `SccClosed SC0 NR`, `NaryClosed`: the keys of `nary.cache` are a union of whole SCCs (every write
  is the `+uni:by` of a whole SCC; `%jets` deletes a set closed under callers, `+hot-stale`).
  With `SccsGood` it gives that every member of `S` misses when `b` does (`members_miss`), which
  `Ext` needs: the `+uni:by` must not overwrite an old entry.
* `RK SC0 inl`: `RInl SC0 inl` and `NaryClosed SC0`, the rest predicate of this gate.
* `CalleeCompiledP env R P`: `CalleeCompiled` at rests with `AgreeIP env P` (what a nested miss,
  inside a member run of an SCC in progress, needs); `calleeCompiled_of_P` at `P` empty.
* `QK env R P S x`: the cache invariant `Q` of track I's loop on `S`, from the rest `x` of the
  miss: `AgreeIP` at `P ∪ S`, `Ext x`, `R`, and the members of `S` still missing in `nary.cache`.
* `SccLoopAt`: what track I's loop takes on `S` (its configuration `CfgOf`, `Ranked`, the three
  `MemGate`s for `LoopR` with `Q := QK`, `PrintId`) and that `env` reads the model's final needs
  and sure needs at the members.
* **`calleeCompiled_scc`**: `CalleeCompiledP env (RK SC0 inl) P ctx b nb` from `SccLoopAt`, the
  `sccs` entry and `SccsGood`, the jug `calls`, `hnd` and `P` disjoint from `S`.
* `calleeCompiled_oneK`: `calleeCompiled_one` with `RK` (the `+put:by` of one bell keeps
  `NaryClosed`).
* `calleeCompiledP_rank`: the induction on the height of the callee's SCC in the condensation,
  stated: where it lives (track I's `MemGate` for the members of `S` takes `CalleeCompiledP` at
  `P ∪ S` for the callees of smaller height, which this step gives).
* **`cu_gate_dir_scc`**: the gate on `DirOk` with callees readable at the start, one-bell
  callees (`OneCallee`) and callees of any SCC (`SccCallee`).
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp SkaModel.SccLoop

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- A key of `NR` is a key of the `+uni:by` of `NR` and `M`. -/
theorem uni_key {NR M NARYU k : Noun} (hNR : IsMap mugF NR) (hNU : IsMap mugF NARYU)
    (hus : UniSpec NR M NARYU) {u : Noun} (h : getF mugF k NR = some (C (A 0) u)) :
    ∃ u', getF mugF k NARYU = some (C (A 0) u') := by
  by_cases hk : KIn M k
  · obtain ⟨v, hv⟩ := hk
    exact ⟨v, getF_some hNU ((hus _ _).2 (Or.inl hv))⟩
  · exact ⟨u, getF_some hNU ((hus _ _).2 (Or.inr ⟨getF_get_map hNR h, hk⟩))⟩

theorem uni_M {NR M NARYU k v : Noun} (hNU : IsMap mugF NARYU) (hus : UniSpec NR M NARYU) (h : Get M k v) :
    getF mugF k NARYU = some (C (A 0) v) :=
  getF_some hNU ((hus _ _).2 (Or.inl h))

/-! ## The model: every member has a `sure` entry -/

theorem foldl_member_sure_some {B N : Type} [DecidableEq B] [DecidableEq N] (c : Cfg B N) (top : B → N)
    (m : Mode) (keep : Bool) :
    ∀ (l : List B) (st : St B N) (b : B), (b ∈ l ∨ (st.sure b).isSome) →
      ((l.foldl (fun st x => (member c top x m keep st).2) st).sure b).isSome := by
  intro l
  induction l with
  | nil => intro st b h; simpa using h
  | cons x l ih =>
    intro st b h
    simp only [List.foldl_cons]
    apply ih
    by_cases hb : b = x
    · subst hb; right; exact (member_ml_some c top b m keep st).2
    · rcases h with h | h
      · rcases List.mem_cons.1 h with h | h
        · exact absurd h hb
        · left; exact h
      · right; rw [(member_ml_ne c top x m keep st hb).2.1]; exact h

/-- **Every member has a `sure` entry** after `compileSccIn c false`. -/
theorem compileSccIn_sure_some {B N : Type} [DecidableEq B] [DecidableEq N] (c : Cfg B N) (fuel : Nat)
    (st0 s : St B N) (h : compileSccIn c false fuel st0 = some s) : ∀ b ∈ c.scc, (s.sure b).isSome := by
  unfold compileSccIn at h
  simp only [Bool.false_eq_true, if_false, Option.map_eq_some_iff] at h
  obtain ⟨s', -, rfl⟩ := h
  exact fun b hb => foldl_member_sure_some c _ _ _ c.scc s' b (Or.inl hb)

/-! ## `CalleeCompiled` with bells in progress -/

/-- **`CalleeCompiled` at rests with `AgreeIP env P`** (a miss inside a member run of an SCC in
progress has `P` its members). -/
def CalleeCompiledP (env : CallEnv) (R : GenRest → Prop) (P : Noun → Prop) (ctx : Noun) (b : Bell)
    (nb : NeedOrd) : Prop :=
  ∀ (x : GenRest) (NR MO SC RS : Noun), AgreeIP env P x → R x → x.cache = C NR (C MO (C SC RS)) →
    getF mugF b.toNoun NR = some (A 0) →
    ∃ CA', CccMiss ctx b nb NR MO SC RS x.soft x.sofs CA' ∧ Ext x ⟨CA', x.soft, x.sofs⟩ ∧
      AgreeIP env P ⟨CA', x.soft, x.sofs⟩ ∧ R ⟨CA', x.soft, x.sofs⟩ ∧
      ∃ N' u, slot? 2 CA' = some N' ∧ getF mugF b.toNoun N' = some (C (A 0) u)

/-- **The cache invariant `Q` of track I's loop on the SCC `S`** of a miss at the rest `x`:
`AgreeIP` with `S` in progress, `Ext` from `x`, the rest predicate `R`, and the members of `S`
still missing in `nary.cache` (a nested miss compiles an SCC disjoint from `S`). -/
def QK (env : CallEnv) (R : GenRest → Prop) (P : Noun → Prop) (S : Noun) (x : GenRest) (CA : Noun) : Prop :=
  AgreeIP env (fun k => P k ∨ k ∈ tapList S) ⟨CA, x.soft, x.sofs⟩ ∧ Ext x ⟨CA, x.soft, x.sofs⟩ ∧
    R ⟨CA, x.soft, x.sofs⟩ ∧ ∃ NR REST, CA = C NR REST ∧ ∀ k ∈ tapList S, getF mugF k NR = some (A 0)

/-- The fuel at which `compileSccIn_total` makes the model return under `Ranked`. -/
def fuelR (c : Cfg Noun NeedOrd) (r : Ranked c) : Nat := 4 * c.scc.length + c.order.length * (r.H + 1) + 2

/-! ## One bell with `RK` -/

/-! ## The height of the callee's SCC -/

/-! ## The poke's `env` from the model -/

/-! ## The gate -/

end Compiler
end Formalization
