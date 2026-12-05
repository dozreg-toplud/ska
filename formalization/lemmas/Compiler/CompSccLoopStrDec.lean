import lemmas.Compiler.CompSccLoopStrGen

/-! # The loop's product decoded (README Gaps 21.17)

* **`csi_gate_ranked_dec`**: `csi_gate_rankedStr` with `PrintId` discharged (`printId_pill`) and
  the members bells: the gate's `M` is `FinMap.toNoun Straight.toNoun m` for a map of straights
  `m` whose needs are the model's final `ml` (the shape `unaryImageAt_of_gate` asks of `NM`).
* `CsiDecI` (track K's `CsiDec` of `CompSccOfDecDefs.lean`, restated: that file is not on this
  base) and **`csiDec_of_loop`**: decoding (a) at a loop under `csi_gate_ranked_dec`'s hypotheses.
* `finUni`, **`uni_decode`** (the same as track K's `FinMap.uniBy_toNoun`): the `+uni:by` of two maps of straights (`UniSpec`, as the loop's
  `NARYU`) is the noun of their union, the second's pairs winning: so `nary` after the loop
  decodes once the `nary` the last member run leaves decodes (track K's decoding (b)). -/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp SkaModel.SccLoop SkaModel.Ana

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- **The loop's gate with its `M` decoded.**  Track I11: with the invariant `J` of the final pass
(`DoneInv`, trivial by default), whose `I` at all members holds of `M`, of the state `sw` the
sweeps left and of the final state `s` (the last conjunct; the states since track I14).
Track K55: the `%done` gate at `keep` `&` and at the states of `D` (`MemGateAt`); `hD`: `D` holds at
every state of the model's final pass. -/
theorem csi_gate_ranked_dec (c : Cfg Noun NeedOrd) (r : Ranked c) (bs : List Noun)
    (outC : Noun → List Noun) (nout : Noun → NeedOrd) (Q : Noun → Prop)
    (SCC CODE JETS CALLS JH NARY CR : Noun) (hsam : SamOK SCC CALLS NARY)
    (hmiss : ∃ b ∈ tapList SCC, getF mugF b NARY = some (A 0))
    (hnd : (∀ n, SCC ≠ C n (C (A 0) (A 0))) ∨ ∃ n, SCC = C n (C (A 0) (A 0)) ∧ CalleeIn CALLS n n)
    (hcfg : CfgOf c SCC (kidsOf SCC (C CODE (C JETS CALLS)) JH (C NARY CR)))
    (hbell : ∀ k ∈ tapList SCC, ∃ b' : Bell, b'.toNoun = k)
    {Dm Du : St Noun NeedOrd → Prop}
    (hmay : MemGateAt Dm c (LoopRS bs outC nout Q) (csiCtx (A 1) (kidsOf SCC (C CODE (C JETS CALLS)) JH (C NARY CR))
      SCC (C CODE (C JETS CALLS)) JH (C NARY CR)) (fun _ => c.none) (A 0) Mode.may (A 0x79616d) false)
    {D : St Noun NeedOrd → Prop}
    (hdone : MemGateAt D c (LoopRS bs outC nout Q) (csiCtx (A 1) (kidsOf SCC (C CODE (C JETS CALLS)) JH (C NARY CR))
      SCC (C CODE (C JETS CALLS)) JH (C NARY CR)) (fun _ => c.none) (A 0) Mode.done (A 0x656e6f64) true)
    (st0 : St Noun NeedOrd)
    (hmust : ∀ TOP, TopN (maySweep c st0).ml TOP → ∀ keep, MemGateAt Du c (LoopRS bs outC nout Q)
      (csiCtx (A 1) (kidsOf SCC (C CODE (C JETS CALLS)) JH (C NARY CR)) SCC (C CODE (C JETS CALLS)) JH (C NARY CR))
      (topOf c (maySweep c st0)) TOP Mode.must (A 0x7473756d) keep)
    (hQ : ∀ CA, Q CA → ∃ NR REST, CA = C NR REST ∧ IsMap mugF NR)
    (hml0 : ∀ b, st0.ml b = none) (hsu0 : SureHolds bs st0.sure (C NARY CR)) (hq0 : Q (C NARY CR))
    (J : DoneInv c (LoopRS bs outC nout Q) (csiCtx (A 1) (kidsOf SCC (C CODE (C JETS CALLS)) JH (C NARY CR))
      SCC (C CODE (C JETS CALLS)) JH (C NARY CR)) D := DoneInv.triv _ _ _ D)
    (hD : ∀ sw, sweepsOf c (r.fuel st0) st0 = some sw → (∀ b ∈ c.scc, b ∈ c.order) → ∀ pre post,
      c.scc = pre ++ post → D (pre.foldl (fun st b => (member c (fun _ => c.none) b Mode.done true st).2) sw) := by intros; trivial)
    (hDm : ∀ s, MaySt c st0 s → Dm s := by intros; trivial)
    (hDu : ∀ s, MustSt c st0 s → Du s := by intros; trivial) :
    ∃ s, compileSccIn c false (r.fuel st0) st0 = some s ∧
      (∀ b ∈ c.scc, (s.ml b).isSome) ∧ (∀ k, k ∉ c.scc → s.ml k = none) ∧
      ∃ M NR REST NARYU, LoopRS bs outC nout Q s.ml s.sure M (C NR REST) ∧ IsMap mugF NR ∧
        IsMap mugF NARYU ∧ UniSpec NR M NARYU ∧
        nock (C csiBody (C (csiSam SCC (C CODE (C JETS CALLS)) JH (C NARY CR)) compK)) csiBody
          = some (C M (C NARYU REST)) ∧
        ∃ m : FinMap Bell (Straight (TreapMap mugF)), M = m.toNoun Straight.toNoun ∧
          (∀ b : Bell, (m.1 b).map Straight.need = s.ml b.toNoun) ∧
          ∃ sw, sweepsOf c (r.fuel st0) st0 = some sw ∧ J.I sw c.scc.reverse s M := by
  obtain ⟨s, hs, hin, hout, M, NR, REST, NARYU, hR, hNR, hU, hus, hgo, hJ⟩ :=
    csi_gate_rankedStr c r bs outC nout Q SCC CODE JETS CALLS JH NARY CR hsam hmiss hnd hcfg hmay hdone st0
      hmust hQ (fun _ _ => printId_pill _) hml0 hsu0 hq0 J hD hDm hDu
  obtain ⟨m, hm, hneed⟩ := ml_decode hR.1.1 hR.2 fun k hk => by
    have hk' : k ∈ c.scc := Classical.byContradiction fun h => by rw [hout k h] at hk; cases hk
    rw [hcfg.scc] at hk'
    exact hbell k hk'
  exact ⟨s, hs, hin, hout, M, NR, REST, NARYU, hR, hNR, hU, hus, hgo, m, hm, hneed, hJ⟩

/-- **Track K's `CsiDec`, restated** (`CompSccOfDecDefs.lean` is not on this base; the body is
the same, so at the merge `CsiDecI = CsiDec` by `rfl`): the map `+compile-scc-in` returns on the
SCC `S` at the cache `[NR CR]` is the noun of a map of straights. -/
def CsiDecI (S CODE JETS CALLS JH NR CR : Noun) : Prop :=
  ∀ M T, nock (C csiBody (C (csiSam S (C CODE (C JETS CALLS)) JH (C NR CR)) compK)) csiBody = some (C M T) →
    ∃ m : FinMap Bell (Straight (TreapMap mugF)), M = m.toNoun Straight.toNoun

/-- **Decoding (a) at a loop**: `CsiDecI` (track K's `CsiDec`) under the hypotheses of
`csi_gate_ranked_dec` (the member gates at `LoopRS`, the members bells). -/
theorem csiDec_of_loop (c : Cfg Noun NeedOrd) (r : Ranked c) (bs : List Noun)
    (outC : Noun → List Noun) (nout : Noun → NeedOrd) (Q : Noun → Prop)
    (SCC CODE JETS CALLS JH NARY CR : Noun) (hsam : SamOK SCC CALLS NARY)
    (hmiss : ∃ b ∈ tapList SCC, getF mugF b NARY = some (A 0))
    (hnd : (∀ n, SCC ≠ C n (C (A 0) (A 0))) ∨ ∃ n, SCC = C n (C (A 0) (A 0)) ∧ CalleeIn CALLS n n)
    (hcfg : CfgOf c SCC (kidsOf SCC (C CODE (C JETS CALLS)) JH (C NARY CR)))
    (hbell : ∀ k ∈ tapList SCC, ∃ b' : Bell, b'.toNoun = k)
    {Dm Du : St Noun NeedOrd → Prop}
    (hmay : MemGateAt Dm c (LoopRS bs outC nout Q) (csiCtx (A 1) (kidsOf SCC (C CODE (C JETS CALLS)) JH (C NARY CR))
      SCC (C CODE (C JETS CALLS)) JH (C NARY CR)) (fun _ => c.none) (A 0) Mode.may (A 0x79616d) false)
    {D : St Noun NeedOrd → Prop}
    (hdone : MemGateAt D c (LoopRS bs outC nout Q) (csiCtx (A 1) (kidsOf SCC (C CODE (C JETS CALLS)) JH (C NARY CR))
      SCC (C CODE (C JETS CALLS)) JH (C NARY CR)) (fun _ => c.none) (A 0) Mode.done (A 0x656e6f64) true)
    (st0 : St Noun NeedOrd)
    (hmust : ∀ TOP, TopN (maySweep c st0).ml TOP → ∀ keep, MemGateAt Du c (LoopRS bs outC nout Q)
      (csiCtx (A 1) (kidsOf SCC (C CODE (C JETS CALLS)) JH (C NARY CR)) SCC (C CODE (C JETS CALLS)) JH (C NARY CR))
      (topOf c (maySweep c st0)) TOP Mode.must (A 0x7473756d) keep)
    (hQ : ∀ CA, Q CA → ∃ NR REST, CA = C NR REST ∧ IsMap mugF NR)
    (hml0 : ∀ b, st0.ml b = none) (hsu0 : SureHolds bs st0.sure (C NARY CR)) (hq0 : Q (C NARY CR))
    (hD : ∀ sw, sweepsOf c (r.fuel st0) st0 = some sw → (∀ b ∈ c.scc, b ∈ c.order) → ∀ pre post,
      c.scc = pre ++ post → D (pre.foldl (fun st b => (member c (fun _ => c.none) b Mode.done true st).2) sw) := by intros; trivial)
    (hDm : ∀ s, MaySt c st0 s → Dm s := by intros; trivial)
    (hDu : ∀ s, MustSt c st0 s → Du s := by intros; trivial) :
    CsiDecI SCC CODE JETS CALLS JH NARY CR := by
  intro M' T h
  obtain ⟨s, -, -, -, M, NR, REST, NARYU, -, -, -, -, hgo, m, hm, -⟩ :=
    csi_gate_ranked_dec c r bs outC nout Q SCC CODE JETS CALLS JH NARY CR hsam hmiss hnd hcfg hbell hmay hdone
      st0 hmust hQ hml0 hsu0 hq0 (DoneInv.triv _ _ _ D) hD hDm hDu
  rw [hgo] at h
  simp only [Option.some.injEq, Noun.cell.injEq] at h
  exact ⟨m, h.1.symm.trans hm⟩

/-- The union of two maps with the pairs of `m` over those of `n` (`(~(uni by n) m)`). -/
def finUni {κ ν : Type} (m n : FinMap κ ν) : FinMap κ ν :=
  ⟨fun k => match m.1 k with
    | some v => some v
    | none => n.1 k, by
    obtain ⟨l1, h1⟩ := m.2
    obtain ⟨l2, h2⟩ := n.2
    exact ⟨l1 ++ l2, fun k h => by
      cases e : m.1 k with
      | some v => exact List.mem_append_left _ (h1 k (by rw [e]; simp))
      | none => simp only [e] at h; exact List.mem_append_right _ (h2 k h)⟩⟩

/-- **`+uni:by` of two maps of straights decoded**: a map `NARYU` with the pairs `UniSpec` gives
for `NR` and `M` (as at the end of the loop) is the noun of `finUni m n`. -/
theorem uni_decode {n m : FinMap Bell (Straight (TreapMap mugF))} {NARYU : Noun} (hu : IsMap mugF NARYU)
    (hs : UniSpec (n.toNoun Straight.toNoun) (m.toNoun Straight.toNoun) NARYU) :
    NARYU = (finUni m n).toNoun Straight.toNoun := by
  refine isMap_ext hu (FinMap.isMap_toNoun _ _) (fun kn vn => ?_)
  rw [hs, FinMap.get_toNoun, FinMap.get_toNoun, FinMap.get_toNoun]
  constructor
  · rintro (⟨k, v, h1, rfl, rfl⟩ | ⟨⟨k, v, h1, rfl, rfl⟩, hn⟩)
    · exact ⟨k, v, by simp [finUni, h1], rfl, rfl⟩
    · refine ⟨k, v, ?_, rfl, rfl⟩
      cases e : m.1 k with
      | some w => exact absurd ⟨w.toNoun, (FinMap.get_toNoun _ m _ _).2 ⟨k, w, e, rfl, rfl⟩⟩ hn
      | none => simp [finUni, e, h1]
  · rintro ⟨k, v, h1, rfl, rfl⟩
    cases e : m.1 k with
    | some w =>
      simp only [finUni, e, Option.some.injEq] at h1
      subst h1
      exact Or.inl ⟨k, w, e, rfl, rfl⟩
    | none =>
      simp only [finUni, e] at h1
      refine Or.inr ⟨⟨k, v, h1, rfl, rfl⟩, ?_⟩
      rintro ⟨w, hw⟩
      obtain ⟨k', w', h2, h3, -⟩ := (FinMap.get_toNoun _ m _ _).1 hw
      obtain rfl := TKey.enc_inj _ _ h3
      rw [e] at h2; cases h2

end Compiler
end Formalization
