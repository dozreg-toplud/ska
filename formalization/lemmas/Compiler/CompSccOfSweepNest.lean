import lemmas.Compiler.CompSccOfSweepMiss
import lemmas.Compiler.CompRunShapeSweepT

/-!
# The miss inside a sweep from the induction on heights (track K29, LEDGER 10 row 17)

Track A's leaf `SweepMissStep ctx env RR P S x CA1 b nb` (`CompRunShapeSweepT.lean`: a callee `b`
outside the SCC `S` misses `nary.cache` inside `+run-shape` of a sweep and is compiled there) is
a theorem from the tower's induction hypothesis:

* `sweepMissStep_congr`: the leaf reads its rest predicate only through its extension;
* **`sweepMissStep_of_below`**: at the rest predicate `RKD SC0 MO0 inl Pf` of ANY kind
  (`NestKind`, `CompSccOfDecDefs.lean`), from `CCBelowD` at the height `h` of `S`, a callee of the
  domain below `h`, and the loop's `QK` and the members' `sure` entries at the cache `CA1` of
  `+inlined` (what `qK_inlKeep` gives a sweep's call).  The rest of the run is in `EMD` of the
  member run (`sweepMiss_keeps`, then `AgreeIP` at `PeS` and `RKD` at `PfS` as `eMD_start` has
  them), the compile is `CCBelowD` at the bells in progress of the member run (`above_memS`), and
  `eMD_step` carries `QK` and the `sure` entries over it; the keys of `S` (`hkeys` of
  `sweepMissStep_of_P`, which is not a `CalleeCompiledP` fact at `P ∨ S`) follow from those two:
  the members stay missing in `nary`, and their `sure` entries are the loop state's on both sides.

The instance at the loop's `Glue.RNest` is `Glue.sweepMissStep_rNest` (`Glue/SccNestCallee.lean`).
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp SkaModel.SccLoop

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- `SweepMissStep` reads its rest predicate only through its extension. -/
theorem sweepMissStep_congr {ctx : Noun} {env : CallEnv} {RR RR' : GenRest → Prop} {P : Noun → Prop} {S : Noun}
    {x : GenRest} {CA1 : Noun} {b : Bell} {nb : NeedOrd} (hRR : ∀ y, RR y ↔ RR' y)
    (H : SweepMissStep ctx env RR P S x CA1 b nb) : SweepMissStep ctx env RR' P S x CA1 b nb := by
  intro CA2 st NR MO SC RS hM hc h0
  obtain ⟨CA', h1, h2, h3⟩ := H CA2 st NR MO SC RS ⟨hM.1, hM.2.1, (hRR _).2 hM.2.2.1, hM.2.2.2⟩ hc h0
  exact ⟨CA', h1, ⟨h2.1, h2.2.1, (hRR _).1 h2.2.2.1, h2.2.2.2⟩, h3⟩

/-- **`SweepMissStep` from the induction hypothesis of the tower** (any kind of cache predicate):
`S` is the SCC whose sweep runs, at the height `h`, with the bells `(P, Pf)` above it in progress;
`b` is a callee of the domain below `h` with the need `nb`; `CA1` is the cache of `+inlined`, with
the loop's `QK` and the members' `sure` entries at the loop state `st`. -/
theorem sweepMissStep_of_below {μ : Type} [NestKind μ] {env : CallEnv} {SC0 : Noun} {MO0 : μ}
    {CODE JETS CALLS JH : Noun} {inl : Noun → Option Nomm} {ht : Noun → Nat} {D : Bell → Prop} {h : Nat}
    {P Pf : Noun → Prop} {S : Noun} {x : GenRest} {st : St Noun NeedOrd} {CA1 ctx : Noun} {b : Bell} {nb : NeedOrd}
    (hIH : CCBelowD env SC0 MO0 CODE JETS CALLS JH inl ht D h)
    (hab : Above ht h P Pf) (hS : ∀ k ∈ tapList S, ht k = h)
    (hbell : ∀ k ∈ tapList S, ∃ b' : Bell, b'.toNoun = k)
    (hD : D b) (hlt : ht b.toNoun < h) (hctx : CtxK CODE JETS CALLS JH ctx) (hnb : env.need b = some nb)
    (hQ : QK env (RKD SC0 MO0 inl Pf) P S x CA1) (hsh : SureHolds (tapList S) st.sure CA1) :
    SweepMissStep ctx env (RKD SC0 MO0 inl Pf) P S x CA1 b nb := by
  intro CA2 rst NR MO SC RS hM hc h0
  obtain ⟨hQ2, hS2⟩ := sweepMiss_keeps hQ hsh hM
  have hPS : ∀ k ∈ tapList S, ¬ P k := fun k hk hp => Nat.lt_irrefl _ (hS k hk ▸ hab.2 k (hab.1 k hp))
  have hns : (⟨CA2, A 0, HoonSet.toNoun rst.sofs⟩ : GenRest).NoSoft := fun o => rfl
  obtain ⟨hA2, -, hR2, NR2, REST2, hc2, hmiss2⟩ := id hQ2
  have hR0 : RKD SC0 MO0 inl Pf ⟨CA2, A 0, HoonSet.toNoun rst.sofs⟩ := rKD_mono (fun _ h => h) rfl hR2
  have hAy : AgreeIP env (PeS P S st) ⟨CA2, A 0, HoonSet.toNoun rst.sofs⟩ := by
    obtain ⟨-, NRa, MOa, SCa, INLa, SUa, hca, hnr, hsu, hag, hsa⟩ := hA2
    refine ⟨hns, NRa, MOa, SCa, INLa, SUa, hca, hnr, hsu, hag, fun b' v hv hn => ?_⟩
    by_cases hb : b'.toNoun ∈ tapList S
    · obtain ⟨S0, h31, hall⟩ := hS2
      have hca' : CA2 = cacheN NRa MOa SCa INLa SUa := hca
      have eS : S0 = SUa := by
        rw [hca', cacheN_slot31] at h31; exact (Option.some.inj h31).symm
      subst eS
      rcases hall _ hb with ⟨w, hw, -⟩ | ⟨hw, hg⟩
      · exact absurd (Or.inr ⟨hb, by rw [hw]; rfl⟩) hn
      · rw [hg] at hv; cases hv
    · exact hsa b' v hv (fun h => h.elim (fun h => hn (Or.inl h)) hb)
  have hRy : RKD SC0 MO0 inl (PfS Pf S) ⟨CA2, A 0, HoonSet.toNoun rst.sofs⟩ := by
    refine ⟨⟨hR0.1.1, fun N hN k hk => ?_⟩, hR0.2⟩
    rcases hk with hk | hk
    · exact hR0.1.2 N hN k hk
    · have e : N = NR2 := by
        have hN' : slot? 2 CA2 = some N := hN
        rw [hc2] at hN'; simpa [nock_exec] using hN'.symm
      rw [e]; exact hmiss2 k hk
  have hEy : EMD env SC0 MO0 inl P Pf S st x ⟨CA2, A 0, HoonSet.toNoun rst.sofs⟩ := ⟨hAy, hRy, hQ2, hS2⟩
  obtain ⟨CA', hmiss, hE', hA', hR', hit⟩ :=
    hIH b (PeS P S st) (PfS Pf S) ctx nb hD hlt (above_memS hab hS hlt) hctx hnb
      ⟨CA2, A 0, HoonSet.toNoun rst.sofs⟩ NR MO SC RS hAy hRy hc h0
  obtain ⟨-, -, hQ', hS'⟩ := eMD_step hPS hbell hEy hE' hA' hR'
  obtain ⟨hAq, -, hRq, NRq, RESTq, hcq, hmissq⟩ := hQ'
  refine ⟨CA', hmiss, ⟨⟨rfl, rfl, hE'.2.2.1, hE'.2.2.2⟩, hAq, hRq, fun NR1 REST1 e => ⟨NRq, RESTq, hcq, fun k hk => ?_⟩,
    fun SU1 h31 => ?_⟩, hit⟩
  · have e2 : NR1 = NR2 := by
      rw [hc2] at e; exact ((Noun.cell.inj e).1).symm
    rw [e2, hmissq k hk, hmiss2 k hk]
  · obtain ⟨Sa, ha, halla⟩ := hS2
    obtain ⟨Sb, hb', hallb⟩ := hS'
    have e1 : Sa = SU1 := Option.some.inj (ha.symm.trans h31)
    subst e1
    refine ⟨Sb, hb', fun k hk => ?_⟩
    rcases halla k hk with ⟨v, hv, hg⟩ | ⟨hv, hg⟩ <;> rcases hallb k hk with ⟨w, hw, hg'⟩ | ⟨hw, hg'⟩
    · rw [hv] at hw; cases hw; rw [hg, hg']
    · rw [hv] at hw; cases hw
    · rw [hv] at hw; cases hw
    · rw [hg, hg']

end Compiler
end Formalization
