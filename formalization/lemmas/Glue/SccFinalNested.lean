import lemmas.Glue.SccLeaf
import lemmas.Compiler.CompSccLoopSoft2Ent

/-!
# The rest predicate that carries the nested writes (tracks I15, I16, LEDGER 10 row 17)

The rest predicate `RK SC0 inl` says nothing of the CONTENT of `nary.cache` nor of `mono.cache`, so
with the loop gate stated at it the writes of nested compiles were a leaf (`LoopHyp.nested`).  Since
track I16 the gate `csi_gate_ranked_soft2F` (and since track I17 the gate `LoopHyp` is stated for,
`csi_gate_ranked_soft2T`) is over any rest predicate with `RestOK`
(`Compiler/CompSccLoopMemStep.lean`), and here is the one `LoopHyp` (`Glue/SccFinalOf.lean`, which
imports this file) is stated at:

* `FinW F st k v`: the pair `[k v]` is a bell and the noun of the soft model's straight
  (`finishLFCS2`) at data `F` admits.
* `RNest F st NARY MONO SC0 inl x`: `RK SC0 inl x`, `mono.cache` of `x` is `MONO`, and every pair
  of its `nary.cache` is a pair of `NARY` or a `FinW`.
* `rNest_rk`, `rNest_sure`, `rNest_inl`: the three fields of `RestOK`; the instance `restOK_rNest`.
  `rNest_start`: it holds of the sample.
* **`nested_of_rNest`**: what was `LoopHyp.nested`, from the relation `LoopRS .. (QK env (RNest ..)
  ..)` at the loop's last cache `[NR REST]` and `UniSpec NR M NARYU`, which are in the conclusion of
  `csi_gate_ranked_soft2F` and of `csi_gate_ranked_soft2T`.

What is left of `nested` is in the leaf `doneCall` at `RNest`, and for a callee a sweep compiles
in K's leaf `SweepMissStep` at `RNest` (track I17): a nested compile of a callee's SCC
writes `FinW`s and keeps `mono.cache` (K's `CalleeCompiledP` at `RNest`, by induction on heights).
-/

set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Ana Bake PokeM Compiler Pill Hoon AnnotSF SccLoop

/-- **A pair of the new `nary.cache` that is the soft model's straight at the final pass's data**
(the right disjunct of `SccFinal.nary`, as nouns). -/
def FinW (F : FinData) (st : PSt) (k v : Noun) : Prop :=
  ∃ (b' : Bell) (env : Comp.CallEnv) (nm : Nomm) (ord : NeedOrd) (pes : Option NeedOrd) (cape : Cape) (data : Noun)
    (s : Straight (TreapMap mugF)), k = b'.toNoun ∧ v = s.toNoun ∧ F st b' env nm ord pes ∧
    b'.less = Sock.mk cape data ∧ (realOf st.long.code b').isSome ∧
    Comp.finishLFCS2 (S := CSet) (Map := TreapMap mugF) env (snP st.long) TreapMap.tap nm ord cape
      (fun n => Comp.bakeNeed n (Sock.mk cape data)) (pes.map fun np => (b', np)) = some s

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

/-- `RNest` is kept when `inl.cache` is replaced by a map whose every entry is `inl`'s nomm of its
key (`InlEnt`, what `InlKeep` gives of `+inlined`). -/
theorem rNest_inl {F : FinData} {st : PSt} {NARY MONO SC0 : Noun} {inl : Noun → Option Nomm}
    {NR MO SC INL INL' SU s f : Noun} (h : RNest F st NARY MONO SC0 inl ⟨cacheN NR MO SC INL SU, s, f⟩)
    (hm : IsMap mugF INL')
    (hin : Compiler.InlEnt inl INL') :
    RNest F st NARY MONO SC0 inl ⟨cacheN NR MO SC INL' SU, s, f⟩ := by
  obtain ⟨⟨⟨NR1, MO1, INL1, SU1, hc1, -, -⟩, NRc, hNRc, hcl⟩, NR2, REST, hc, hw⟩ := h
  have e : slot? 2 (cacheN NR MO SC INL SU) = some NRc := hNRc
  rw [cacheN_slot2] at e
  simp only [cacheN, Noun.cell.injEq] at hc1 hc
  obtain ⟨-, -, rfl, -, -⟩ := hc1
  obtain ⟨rfl, rfl, -⟩ := hc
  exact ⟨⟨⟨_, _, INL', _, rfl, hm, hin⟩, NRc, (cacheN_slot2 _ _ _ _ _).trans e, hcl⟩, _, _, rfl, hw⟩

instance restOK_rNest {F : FinData} {st : PSt} {NARY MONO SC0 : Noun} {inl : Noun → Option Nomm} :
    RestOK SC0 inl (RNest F st NARY MONO SC0 inl) where
  rk := fun _ h => rNest_rk h
  sure := rNest_sure
  inl := fun _ _ _ _ _ _ _ _ h hm hin => rNest_inl h hm hin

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
