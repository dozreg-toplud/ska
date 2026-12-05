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

Track K35: **`sweepLeftT_of_below`**, the whole sweep leaf `SweepLeftT` at `RKD .. Pf` from its
static part (`SweepLeftT` at the rest predicate `fun _ => False`) and `CalleeLow` of every callee
of the member's nomm (`shapeOKQT_and`).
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

/-! ## The sweeps' leaf at the tower's rest predicate, from its static part (track K35) -/

/-- `ShapeOKQT` of two families of per-call predicates gives it of a third that follows from both
at every call. -/
theorem shapeOKQT_and {Q1 Q2 Q3 : Nomm → Nomm → Bell → Option Noun → Option Nomm → Prop} {Qm1 Qm2 Qm3 : Bell → Option Noun → Prop}
    (hQ : ∀ p q b k sup, Q1 p q b k sup → Q2 p q b k sup → Q3 p q b k sup)
    (hQm : ∀ b k, Qm1 b k → Qm2 b k → Qm3 b k) :
    ∀ (n : Nomm) (sup : Option Nomm), ShapeOKQT Q1 Qm1 sup n → ShapeOKQT Q2 Qm2 sup n → ShapeOKQT Q3 Qm3 sup n
  | Nomm.n0 _, _, _, _ => trivial
  | Nomm.n1 _, _, _, _ => trivial
  | Nomm.n3 p, sup, h1, h2 => shapeOKQT_and hQ hQm p sup h1 h2
  | Nomm.n4 p, sup, h1, h2 => shapeOKQT_and hQ hQm p sup h1 h2
  | Nomm.n7 p q, sup, ⟨a1, a2⟩, ⟨b1, b2⟩ =>
    ⟨shapeOKQT_and hQ hQm p sup a1 b1, shapeOKQT_and hQ hQm q (some p) a2 b2⟩
  | Nomm.cons p q, sup, ⟨a1, a2⟩, ⟨b1, b2⟩ => ⟨shapeOKQT_and hQ hQm p sup a1 b1, shapeOKQT_and hQ hQm q sup a2 b2⟩
  | Nomm.n5 p q, sup, ⟨a1, a2⟩, ⟨b1, b2⟩ => ⟨shapeOKQT_and hQ hQm p sup a1 b1, shapeOKQT_and hQ hQm q sup a2 b2⟩
  | Nomm.n10 _ v q, sup, ⟨a1, a2⟩, ⟨b1, b2⟩ => ⟨shapeOKQT_and hQ hQm v sup a1 b1, shapeOKQT_and hQ hQm q sup a2 b2⟩
  | Nomm.n6 p q r, sup, ⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩ =>
    ⟨shapeOKQT_and hQ hQm p sup a1 b1, shapeOKQT_and hQ hQm q sup a2 b2, shapeOKQT_and hQ hQm r sup a3 b3⟩
  | Nomm.n2 p q Option.none, sup, ⟨a1, a2⟩, ⟨b1, b2⟩ =>
    ⟨shapeOKQT_and hQ hQm p sup a1 b1, shapeOKQT_and hQ hQm q sup a2 b2⟩
  | Nomm.n2 p q (some (b, k)), sup, ⟨a0, a1, a2⟩, ⟨b0, b1, b2⟩ =>
    ⟨hQ p q b k sup a0 b0, shapeOKQT_and hQ hQm p sup a1 b1, shapeOKQT_and hQ hQm q sup a2 b2⟩
  | Nomm.n11s _ q _, sup, h1, h2 => shapeOKQT_and hQ hQm q sup h1 h2
  | Nomm.n11d _ hh q _, sup, ⟨a1, a2⟩, ⟨b1, b2⟩ =>
    ⟨shapeOKQT_and hQ hQm hh sup a1 b1, shapeOKQT_and hQ hQm q sup a2 b2⟩
  | Nomm.n12 p q, sup, ⟨a1, a2⟩, ⟨b1, b2⟩ => ⟨shapeOKQT_and hQ hQm p sup a1 b1, shapeOKQT_and hQ hQm q sup a2 b2⟩
  | Nomm.mean p b q _ k, sup, ⟨a0, a1, a2⟩, ⟨b0, b1, b2⟩ =>
    ⟨hQm b k a0 b0, shapeOKQT_and hQ hQm p sup a1 b1, shapeOKQT_and hQ hQm q sup a2 b2⟩

/-- **A callee of a member's nomm is a member or a bell of the domain below the height `h`** (the
static fact of the call graph that `sweepMissStep_of_below` takes of an outside callee). -/
def CalleeLow (scc : List Noun) (ht : Noun → Nat) (D : Bell → Prop) (h : Nat) (c : Bell) : Prop :=
  c.toNoun ∈ scc ∨ (D c ∧ ht c.toNoun < h)

/-- **THE SWEEPS' LEAF `SweepLeftT` AT THE TOWER'S REST PREDICATE `RKD .. Pf`, any bells in
progress `(P, Pf)` above the SCC, FROM ITS STATIC PART** (track K35): `SweepLeftT` at the rest
predicate `fun _ => False` asks everything but K's miss leaf (`SweepMissStep` there is vacuous:
its premise `SweepMissK` holds the rest predicate of a rest); the miss leaf of every outside
callee is `sweepMissStep_of_below` at `(P, Pf)`, from the induction hypothesis `CCBelowD` at the
height `h` of the SCC, for the callees `CalleeLow` names (`hlow`: every direct callee and `%mean`
bell of the member's nomm is a member, or a bell of the domain below `h`). -/
theorem sweepLeftT_of_below {μ : Type} [NestKind μ] {env : CallEnv} {SC0 : Noun} {MO0 : μ} {CODE JETS CALLS JH : Noun}
    {inl : Noun → Option Nomm} {ht : Noun → Nat} {D : Bell → Prop} {h : Nat} {P Pf : Noun → Prop} {S : Noun}
    {x : GenRest} {r : RealCfg} {xs : ShapeX} {order : List Noun} {kids : Noun → List Noun} {mode : Mode}
    {top : Noun → NeedOrd} {TOP : Noun} {st : St Noun NeedOrd} {b ML CACHE : Noun}
    (hIH : CCBelowD env SC0 MO0 CODE JETS CALLS JH inl ht D h) (hab : Above ht h P Pf)
    (hS : ∀ k ∈ tapList S, ht k = h) (hbell : ∀ k ∈ tapList S, ∃ b' : Bell, b'.toNoun = k)
    (hQ : QK env (RKD SC0 MO0 inl Pf) P S x CACHE) (hsh : SureHolds (tapList S) st.sure CACHE)
    (hlow : ShapeOKQT (fun _ _ c _ _ => CalleeLow r.scc ht D h c) (fun c _ => CalleeLow r.scc ht D h c) Option.none
      (r.info b).nm)
    (H : SweepLeftT r xs order kids inl env (fun _ => False) P S x mode top TOP st S CODE (C JETS CALLS) JH b ML CACHE) :
    SweepLeftT r xs order kids inl env (RKD SC0 MO0 inl Pf) P S x mode top TOP st S CODE (C JETS CALLS) JH b ML
      CACHE := by
  obtain ⟨cape, DATA, FOL, nm, fuel, hb, hinfo, CA1, hinl, hik, hcls, hcc, hcalls, hlr⟩ := H
  have hPS : ∀ k ∈ tapList S, ¬ P k := fun k hk hp => Nat.lt_irrefl _ (hS k hk ▸ hab.2 k (hab.1 k hp))
  obtain ⟨hQ1, hS1⟩ := qK_inlKeep hPS hQ hsh hik
  rw [hinfo] at hlow
  have key : ∀ (c : Bell) (rd : Prop), CalleeLow r.scc ht D h c →
      SweepCallee r.scc (memDCtx S (C CODE (C JETS CALLS)) JH ML TOP b) env (fun _ => False) P S x CA1 c rd →
      SweepCallee r.scc (memDCtx S (C CODE (C JETS CALLS)) JH ML TOP b) env (RKD SC0 MO0 inl Pf) P S x CA1 c rd := by
    intro c rd hc hcal
    rcases hcal with hm | ⟨hnp, hn⟩
    · exact Or.inl hm
    · rcases hc with hm | ⟨hD, hlt⟩
      · exact Or.inl hm
      · refine Or.inr ⟨hnp, fun hr => ?_⟩
        obtain ⟨nb, hnb, -⟩ := hn hr
        exact ⟨nb, hnb, sweepMissStep_of_below hIH hab hS hbell hD hlt (ctxK_memD _ _ _ _ _ _ _ _) hnb hQ1 hS1⟩
  exact ⟨cape, DATA, FOL, nm, fuel, hb, hinfo, CA1, hinl, hik, hcls, hcc,
    shapeOKQT_and (fun p q c k sup h1 h2 => ⟨key c _ h1 h2.callee, h2.jet, h2.soft⟩)
      (fun c k h1 h2 hk => ⟨key c _ h1 (h2 hk).callee⟩) nm Option.none hlow hcalls, hlr⟩

end Compiler
end Formalization

-- Track I25 (2026-12-04): `ShapeOKQT`'s `Qm` takes the key of the `%mean`.
#check @Formalization.Compiler.shapeOKQT_and
#check @Formalization.Compiler.sweepLeftT_of_below
#print axioms Formalization.Compiler.shapeOKQT_and
#print axioms Formalization.Compiler.sweepLeftT_of_below
