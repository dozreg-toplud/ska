import lemmas.Compiler.CompSccLoopSoft2Loop
import lemmas.Compiler.CompSccLoopDoneEntries

/-! # The entries of the loop on the fixed soft model (track I11, LEDGER 10 row 17)

`csi_gate_ranked_soft2F` (`CompSccLoopSoft2Loop.lean`) takes an invariant of the final pass
(`DoneInv`, `CompSccLoopFin.lean`) and returns its `I` at all members of the map `M` it returns.

* **`doneInvS2`**: the invariant "the model state is the fold of the `%done` steps over the members
  done so far from the state the sweeps left, and each of them has its entry `FinEnt` at the state
  before its own step" (`PassDone`, `CompSccLoopDoneEntries.lean`; the states since track I14), from
  the hypotheses of `csi_gate_ranked_soft2F` about the `%done` calls (`MemDoneCallS2`) and the rings
  (`finGateS2_cole`); its step is `memDoneEnt_realS2`.
* **`soft2_entries`**: with it, every value of the returned `M` is a `FinEnt`: the noun of the
  straight of `finishLFCS2` at the data of the member's `%done` compile, on the state the pass
  reaches from the sweeps' state over the members before it (`PassEnt`). -/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp SkaModel.SccLoop

set_option linter.unusedVariables false

/-- One step of the model's final pass on the fixed soft model: `member b %done &`. -/
noncomputable def doneStep (r : RealCfg) (xs : ShapeX) (snd : Nomm → NeedOrd → Bool) (order : List Noun)
    (kids : Noun → List Noun) (st : St Noun NeedOrd) (b : Noun) : St Noun NeedOrd :=
  (member (cfgRealSS2 r xs snd order kids) (fun _ => (cfgRealSS2 r xs snd order kids).none) b Mode.done true st).2

/-- **The invariant of the final pass on the fixed soft model**: `PassDone (FinEnt ..)` of the
members done so far: the model state reached is the fold of `doneStep` over them from the state
`s0` the pass started from, and each has in `map-local` the `FinEnt` value AT THE STATE the pass
had reached before it (track I14; before, at some state).  The hypotheses are those of
`csi_gate_ranked_soft2F` that its `%done` gate takes.  Track K55: over the predicate `D` of the
states at which the `%done` leaf `hcallDone` is asked (`DoneInv .. D`: its step may use `D st`). -/
noncomputable def doneInvS2 (r : RealCfg) (xs : ShapeX) (snd : Nomm → NeedOrd → Bool) (order : List Noun)
    (kids : Noun → List Noun) (nout : Noun → NeedOrd) (env : CallEnv) {SC0 : Noun} {inl : Noun → Option Nomm}
    (R : GenRest → Prop) [RestOK SC0 inl R] (P : Noun → Prop) (x : GenRest) (SCC CODE JETS CALLS JH NARY CR : Noun)
    (hS : ∀ b ∈ r.scc, b ∈ tapList SCC)
    (hxS : ∀ b ∈ r.scc, ∀ N u, slot? 31 x.cache = some N → getF mugF b N ≠ some (C (A 0) u))
    (hring : ∀ b, RinOk (r.env.ring b))
    (COLE : Noun) (hcs : slot? 190 (C JETS CALLS) = some COLE)
    (hcole : ∀ b : Bell, getF mugF b.toNoun COLE = some (unitNoun id (r.env.ring b)))
    {D : St Noun NeedOrd → Prop}
    (hcallDone : ∀ (st : St Noun NeedOrd) (keep : Bool) (b ML CACHE : Noun), b ∈ r.scc → D st →
      LoopR r.scc (fun _ => []) nout (QK env R P SCC x) st.ml st.sure ML CACHE →
      MemDoneCallS2 { r with laze := lazeReal xs } snd order kids (fun _ => []) nout env R P SCC x st keep
        (A 1) (kidsOf SCC (C CODE (C JETS CALLS)) JH (C NARY CR)) (A 0) csiBody SCC CODE (C JETS CALLS) JH (C NARY CR)
        b ML CACHE) :
    DoneInv (cfgRealSS2 r xs snd order kids) (LoopRS r.scc (fun _ => []) nout (QK env R P SCC x))
      (csiCtx (A 1) (kidsOf SCC (C CODE (C JETS CALLS)) JH (C NARY CR)) SCC (C CODE (C JETS CALLS)) JH (C NARY CR)) D where
  I := PassDone (FinEnt { r with laze := lazeReal xs } snd order kids) (doneStep r xs snd order kids)
  nil := passDone_nil _ _
  step := fun s0 done st b ML CA CHG ML1 CA1 hb hDs hR hJ hn => by
    obtain ⟨ML2, CA2, h1, -, hv⟩ := memDoneEnt_realS2 { r with laze := lazeReal xs } snd order kids (fun _ => []) nout
      env R P SCC x RestOK.sure hS hxS (A 1) (kidsOf SCC (C CODE (C JETS CALLS)) JH (C NARY CR)) (A 0) csiBody
      SCC CODE (C JETS CALLS) JH (C NARY CR) hcallDone
      (fun st bl ML pes => finGateS2_cole (envDoneS2 { r with laze := lazeReal xs } snd order kids st) snd hring hcs
        hcole SCC CODE JH ML bl pes) st true b ML CA hb hDs hR
    have e := Option.some.inj (hn.symm.trans h1)
    have e2 : ML1 = ML2 := by
      simp only [Noun.cell.injEq] at e
      exact e.2.1
    subst e2
    exact passDone_step hJ hR.1.1.1 hv

/-- **Every value of the map the loop returns is a `FinEnt` at its state of the pass**: from the
last conjunct of `csi_gate_ranked_soft2F` at `doneInvS2` (`hJ`), the relation of the loop on the
returned map (`hR`: its keys are those of the model's `ml`) and the model's `ml` being empty
outside the SCC (`hout`).  Each value is `W`'s at the state the pass reaches from `s0` (the state
the sweeps left) over the members before its key (`PassEnt`), and the final state is the fold. -/
theorem soft2_entries {σ : Type} {W : σ → Noun → Noun → Prop} {f : σ → Noun → σ} {s0 s : σ} {scc : List Noun}
    {outC : Noun → List Noun} {nout : Noun → NeedOrd}
    {Q : Noun → Prop} {ml sure : Noun → Option NeedOrd} {M CA : Noun} (hR : LoopRS scc outC nout Q ml sure M CA)
    (hout : ∀ k, k ∉ scc → ml k = none) (hJ : PassDone W f s0 scc.reverse s M) :
    s = scc.foldl f s0 ∧ ∀ k v, Get M k v → PassEnt W f s0 scc k v := by
  refine ⟨by simpa using hJ.1, ?_⟩
  have hJ2 : MlDone (PassEnt W f s0 scc) scc.reverse M := by simpa using hJ.2
  refine mlDone_all hR.1.1.1 hJ2 fun k v hv => ?_
  obtain ⟨n, t, hn, -⟩ := hR.1.1.2.1 k v hv
  refine Classical.byContradiction fun hk => ?_
  rw [hout k fun h => hk (List.mem_reverse.2 h)] at hn
  cases hn

end Compiler
end Formalization
