import lemmas.Glue.SccFinalSide

/-!
# The rest predicate that carries the nested writes (track I15, LEDGER 10 row 17)

`LoopHyp.nested` (`Glue/SccFinalOf.lean`) is a leaf because the rest predicate of the loop gate,
`RK SC0 inl`, says nothing of the CONTENT of `nary.cache` nor of `mono.cache`.  Here is the rest
predicate that does, with the facts a loop gate over a general rest predicate asks of it, and the
consumer: `nested` from the gate's own conclusion at this predicate.

* `RNest F st NARY MONO SC0 inl x`: `RK SC0 inl x`, `mono.cache` of `x` is `MONO`, and every pair
  of its `nary.cache` is a pair of `NARY` or a `FinW` (the soft model's straight at data of `F`).
* `rNest_rk` (it implies `RK`), `rNest_sure` (it does not read `sure.cache`: `hRR` of
  `memGate_sweep_real`, `memGate_done_realS2`), `rNest_inl` (kept when `inl.cache` is replaced as
  `+inlined` does, `InlKeep`: the sweeps), `rNest_start` (it holds of the sample).
* **`nested_of_rNest`**: the statement of `LoopHyp.nested` from the relation `LoopRS .. (QK env
  (RNest ..) ..)` at the loop's last cache `[NR REST]` and `UniSpec NR M NARYU`, which are in the
  conclusion of `csi_gate_ranked_soft2F`.

NOT done (the brief's aim 3): the gate `csi_gate_ranked_soft2F` still takes `RK SC0 inl`.  Its
uses of `RK` are `rK_sure` (through `memGate_may_K`, `memGate_must_K`, `memGate_done_KS2`) and
`eM_start` under `InlKeep` (through `memSweepCall_of_A`, `memSweepCall_of_KR`): the three facts
above.  Once the gate is over a rest predicate with them, `nested` is this theorem, and what is
left of it is in the leaf `doneCall` at `RNest`: a nested compile of a callee's SCC writes `FinW`s
(K's `CalleeCompiledP` at `RNest`, by induction on heights).
-/

set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Ana Bake PokeM Compiler Pill Hoon AnnotSF SccLoop

/-- **The rest predicate with the nested writes**: `RK`, `mono.cache` is `MONO`, and every pair of
`nary.cache` is a pair of `NARY` (the sample's) or a `FinW`. -/
def RNest (F : FinData) (st : PSt) (NARY MONO SC0 : Noun) (inl : Noun → Option Nomm) (x : GenRest) : Prop :=
  Compiler.RK SC0 inl x ∧ ∃ NR REST, x.cache = C NR (C MONO REST) ∧
    ∀ k v, Get NR k v → Get NARY k v ∨ FinW F st k v

theorem rNest_rk {F : FinData} {st : PSt} {NARY MONO SC0 : Noun} {inl : Noun → Option Nomm} {x : GenRest}
    (h : RNest F st NARY MONO SC0 inl x) : Compiler.RK SC0 inl x := h.1

/-- `RNest` does not read `sure.cache`. -/
theorem rNest_sure {F : FinData} {st : PSt} {NARY MONO SC0 : Noun} {inl : Noun → Option Nomm} :
    ∀ NR MO SC INL SU SU' s f : Noun, RNest F st NARY MONO SC0 inl ⟨cacheN NR MO SC INL SU, s, f⟩ →
      RNest F st NARY MONO SC0 inl ⟨cacheN NR MO SC INL SU', s, f⟩ := by
  intro NR MO SC INL SU SU' s f ⟨hk, NR1, REST, hc, hw⟩
  simp only [cacheN, Noun.cell.injEq] at hc
  obtain ⟨rfl, rfl, rfl⟩ := hc
  exact ⟨rK_sure _ _ _ _ _ _ _ _ hk, NR, _, rfl, hw⟩

/-- `RNest` is kept when `inl.cache` is replaced by a map whose entries at the keys of `inl` are
absent or `inl`'s nomm (what `InlKeep` gives of `+inlined`). -/
theorem rNest_inl {F : FinData} {st : PSt} {NARY MONO SC0 : Noun} {inl : Noun → Option Nomm}
    {NR MO SC INL INL' SU s f : Noun} (h : RNest F st NARY MONO SC0 inl ⟨cacheN NR MO SC INL SU, s, f⟩)
    (hm : IsMap mugF INL')
    (hin : ∀ k nm, inl k = some nm → getF mugF k INL' = some (A 0) ∨ getF mugF k INL' = some (C (A 0) nm.toNoun)) :
    RNest F st NARY MONO SC0 inl ⟨cacheN NR MO SC INL' SU, s, f⟩ := by
  obtain ⟨⟨⟨NR1, MO1, INL1, SU1, hc1, -, -⟩, NRc, hNRc, hcl⟩, NR2, REST, hc, hw⟩ := h
  have e : slot? 2 (cacheN NR MO SC INL SU) = some NRc := hNRc
  rw [cacheN_slot2] at e
  simp only [cacheN, Noun.cell.injEq] at hc1 hc
  obtain ⟨-, -, rfl, -, -⟩ := hc1
  obtain ⟨rfl, rfl, -⟩ := hc
  exact ⟨⟨⟨_, _, INL', _, rfl, hm, hin⟩, NRc, (cacheN_slot2 _ _ _ _ _).trans e, hcl⟩, _, _, rfl, hw⟩

/-- `RNest` holds of the sample: its `nary.cache` is `NARY`, its `mono.cache` is `MONO`. -/
theorem rNest_start {F : FinData} {st : PSt} {NARY MONO SC0 REST : Noun} {inl : Noun → Option Nomm} {x : GenRest}
    (hk : Compiler.RK SC0 inl x) (hc : x.cache = C NARY (C MONO REST)) : RNest F st NARY MONO SC0 inl x :=
  ⟨hk, NARY, REST, hc, fun _ _ h => Or.inl h⟩

/-- **`nested` FROM THE GATE'S CONCLUSION AT `RNest`**: the loop's relation at its last cache `[NR
REST]` holds `QK` with the rest predicate, so `REST` starts with `MONO` and the pairs of `NR` are
old ones or `FinW`s; the returned `nary.cache` is the `+uni:by` of `NR` and the returned map. -/
theorem nested_of_rNest {F : FinData} {st : PSt} {NARY MONO SC0 : Noun} {inl : Noun → Option Nomm}
    {bs : List Noun} {outC : Noun → List Noun} {nout : Noun → NeedOrd} {env : Comp.CallEnv} {P : Noun → Prop}
    {SCC : Noun} {x : GenRest} {ml sure : Noun → Option NeedOrd} {M NR REST NARYU : Noun}
    (hLR : LoopRS bs outC nout (QK env (RNest F st NARY MONO SC0 inl) P SCC x) ml sure M (C NR REST))
    (hus : UniSpec NR M NARYU) :
    (∃ REST', REST = C MONO REST') ∧ ∀ k v, Get NARYU k v → Get M k v ∨ Get NARY k v ∨ FinW F st k v := by
  obtain ⟨-, -, ⟨-, NR1, REST1, hc, hw⟩, -⟩ := hLR.1.2.2.2
  simp only [Noun.cell.injEq] at hc
  obtain ⟨rfl, rfl⟩ := hc
  refine ⟨⟨REST1, rfl⟩, fun k v hg => ?_⟩
  rcases (hus k v).1 hg with h | h
  · exact Or.inl h
  · exact Or.inr (hw k v h.1)

end Glue
end SkaModel
end Formalization
