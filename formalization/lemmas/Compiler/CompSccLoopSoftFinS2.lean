import lemmas.Compiler.CompSccLoopSoftMemDone2

/-! # The gate `finish` on the fixed soft model (README Gaps 21.22)

`FinGateS2` (`CompSccLoopSoftMemDone2.lean`, the named hypothesis of the `%done` step on `runLCS2` /
`finishLFCS2`) from the run invariant `SoftOkS2`: every soft call left after `+coerce-lazy` is `SeOk`,
so the pill's `+soft-emit` is `softEmit` on it (`seTry_gate`) and `fin_gate_ts_BS` applies at
`E := softEmit`. -/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp SkaModel.SccLoop

/-- **The soft calls of the final pass** (the run invariant, a named hypothesis): every entry of
the soft map after `+coerce-lazy` of a run `runLCS2` from `gen0` is a `%tail` / `%call` with a ring
noun (`SoftKR`), or (track I9) the push of a deferred `%mean` (kind 2; `FinGateS2` asks `MeanTN` of
those). -/
def SoftOkS2 (env : CallEnv) (snd : Nomm → NeedOrd → Bool) : Prop :=
  ∀ (nm : Nomm) (nex : NextL CSet) (g1 : GenSf (TreapMap mugF)),
    runLCS2 (S := CSet) (Map := TreapMap mugF) env snd Option.none nm (CGoalL.done : CGoalL CSet) []
      (GenSf.ofGen gen0) = some (nex, g1) →
    ∀ (ord : NeedOrd) (nedF : Need) (g2 : Gen (TreapMap mugF)), needOrdAllocRegs ord g1.g = some (nedF, g2) →
    ∀ (less : Cape) u (st : GenSf (TreapMap mugF)),
      coerceLazyLS nedF less nex.th.there nex.laz ⟨g2, g1.soft⟩ = some (u, st) →
    ∀ p ∈ TreapMap.tap st.soft, SoftKR p.2 ∨ p.2.kin = 2

/-- **`FinGateS2` from the run invariant `SoftOkS2`**: `+soft-done` by `seTry_gate`, the rest by
`fin_gate_ts_BS` at `E := softEmit`; at a pessimized need (`pes := some (b, np)`: the sample
`[~ np]`) for the bell of the door (axis `223` of its context), whose entry in `call.cole` is
`env.ring b`, a ring noun, with `+coerce-soft` by `cos_gate` and `+to-straight` of the coerced
subject by `tsAny_holds`. -/
theorem finGateS2 (env : CallEnv) (snd : Nomm → NeedOrd → Bool) {ctx : Noun} (h7 : slot? 7 ctx = some compK)
    (hok : SoftOkS2 env snd) (pes : Option (Bell × NeedOrd) := Option.none)
    (hps : ∀ b np, pes = some (b, np) →
      slot? 223 ctx = some b.toNoun ∧ ColeIs ctx b (env.ring b) ∧ RinOk (env.ring b) := by
        intro b np h; cases h) : FinGateS2 env snd ctx pes := by
  intro c2 c6 c14 NEWN SUR REST G0 less hcomp hdone hless hl2 x nm ord nex g1 g2 nedF know hx hrunL hargs hnoar
    hrun hmt
  unfold finishLFCS2
  rw [hrunL]
  simp only [Option.bind_some, hargs, ne_eq, not_true_eq_false, if_false, hnoar]
  exact fin_gate_ts_BS softEmit (fun _ => True) tsMapAt_holds h7 c2 c6 c14 NEWN SUR REST G0 less hcomp hdone hless
    hl2 g2 x g1.soft hx trivial nedF know env.ring pes hrun hps nex.th.there nex.laz
    (comp_coerce_lazy_allS h7 x g1.soft hx nedF nex.th.there nex.laz less g2)
    (fun u st h g' x' p hp => seTry_gate h7 g' x' p.1 p.2
      ((hok nm nex g1 hrunL ord nedF g2 hnoar less u st h p hp).elim Or.inl fun h2 => Or.inr (hmt u st h p hp h2)))
    (fun _ _ _ _ => trivial)

end Compiler
end Formalization
