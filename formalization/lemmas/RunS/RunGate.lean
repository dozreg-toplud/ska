import lemmas.Run.OracleAt

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-!
# An oracle cut to the set of the class `BlurAt`

Track RN1, run forty-two, 2026-12-23.  The clause `trace` of `OracleAtA` (`lemmas/Run/OracleAt.lean`) is asked at
EVERY pair of traces alike as trace registers, not only at the traces of the set `traceG` of the class: the laws
that compare code with code ((SOFT-EMIT), `runSoft_blur`) run the oracle at traces on which the code has pushed
its own frames, and nothing says those are in the set.  An oracle that is right at the traces of the set only is
first cut to the set: `gate G O` answers a direct call as `O` at a trace of `G` and has no answer elsewhere.

* `gate_trace`: **the cut oracle has the clause `trace` at every pair of traces**, from the clause at the traces
  of the set, by the law `same` of the class (the set does not tell apart two traces alike as trace registers).
* `gate_same`: an answer of `O` at a trace of the set is the answer of the cut oracle (the clauses `args`, `subj`,
  `soft` of `OracleAtA`, which end with `traceG t`).
* `gate_call_le`, `gate_nok`: the cut oracle answers less than `O` (what `OracleLe` of `lemmas/Bwd/BwdMono.lean`
  asks, stated here without that file), so a run with it is a run with `O` (`runFrom_mono`, `execEntry_mono`).
* `OracleAtA.gate`: the clauses of `OracleAtA` pass to the cut oracle (a check of the forms above against the
  fields).

No premise.
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp

variable {σ : Type}
variable {ans : CallAns}
variable {gul : Noun}

/-- **The oracle cut to a set of traces**: a direct call is answered as `O` answers it at a trace of the set, and
has no answer at another trace; an indirect call (which takes no trace) is answered as `O` answers it. -/
noncomputable def gate (G : Trace → Prop) (O : Oracle σ) : Oracle σ where
  call := fun st b m vals t gul => open Classical in if G t then O.call st b m vals t gul else none
  nok := O.nok

theorem gate_call_in {G : Trace → Prop} (O : Oracle σ) {t : Trace} (h : G t) (st : σ) (b : Bell) (m : Bool)
    (vals : List Noun) (gul : Noun) : (gate G O).call st b m vals t gul = O.call st b m vals t gul := by
  show (open Classical in if G t then O.call st b m vals t gul else none) = _
  rw [if_pos h]

theorem gate_call_out {G : Trace → Prop} (O : Oracle σ) {t : Trace} (h : ¬ G t) (st : σ) (b : Bell) (m : Bool)
    (vals : List Noun) (gul : Noun) : (gate G O).call st b m vals t gul = none := by
  show (open Classical in if G t then O.call st b m vals t gul else none) = _
  rw [if_neg h]

/-- An answer of the cut oracle is an answer of the oracle. -/
theorem gate_call_le {G : Trace → Prop} (O : Oracle σ) (st : σ) (b : Bell) (m : Bool) (vals : List Noun)
    (t : Trace) (gul : Noun) (r : Tone × σ) (h : (gate G O).call st b m vals t gul = some r) :
    O.call st b m vals t gul = some r := by
  by_cases hG : G t
  · rw [gate_call_in O hG] at h; exact h
  · rw [gate_call_out O hG] at h; cases h

/-- The cut oracle answers an indirect call as the oracle does. -/
theorem gate_nok {G : Trace → Prop} (O : Oracle σ) (st : σ) (u f gul : Noun) :
    (gate G O).nok st u f gul = O.nok st u f gul := rfl

/-- **The cut oracle does not tell apart two traces alike as trace registers, at EVERY pair of traces**, where
the oracle does not at the traces of the set. -/
theorem gate_trace {O : Oracle σ}
    (h : ∀ st b m vals t t' gul, traceG t → traceG t' → t.map blurT = t'.map blurT →
      sameAnswer (O.call st b m vals t gul) (O.call st b m vals t' gul)) :
    ∀ st b m vals t t' gul, t.map blurT = t'.map blurT →
      sameAnswer ((gate traceG O).call st b m vals t gul) ((gate traceG O).call st b m vals t' gul) := by
  intro st b m vals t t' gul e
  have hiff : traceG t ↔ traceG t' := BlurAt.same (bfT := blT) (bfO := blO) (G := blG) t t' e
  by_cases hG : traceG t
  · rw [gate_call_in O hG, gate_call_in O (hiff.1 hG)]
    exact h st b m vals t t' gul hG (hiff.1 hG) e
  · rw [gate_call_out O hG, gate_call_out O (fun h' => hG (hiff.2 h'))]
    exact ⟨rfl, rfl⟩

/-- An answer of the oracle at a trace of the set is the answer of the cut oracle. -/
theorem gate_same {O : Oracle σ} {st : σ} {b : Bell} {m : Bool} {vals : List Noun} {t : Trace} {gul : Noun}
    {x : Option (Tone × σ)} (hG : traceG t) (h : sameAnswer (O.call st b m vals t gul) x) :
    sameAnswer ((gate traceG O).call st b m vals t gul) x := by
  rw [gate_call_in O hG]; exact h

/-- **The clauses of `OracleAtA` pass to the cut oracle.** -/
theorem OracleAtA.gate {O : Oracle σ} {code : Bell → Option Nomm} {env : CallEnv} {n k : Nat}
    (h : OracleAtA O ans gul code env n k) : OracleAtA (gate traceG O) ans gul code env n k where
  args := fun st b nm x vals t r m hm hb hx hv hr hG => gate_same hG (h.args st b nm x vals t r m hm hb hx hv hr hG)
  subj := fun st b nm x t r m hm hb hx hr hG => gate_same hG (h.subj st b nm x t r m hm hb hx hr hG)
  soft := fun st b nm nd x y t r m hm hb hn hx hy hr hG =>
    gate_same hG (h.soft st b nm nd x y t r m hm hb hn hx hy hr hG)
  nok := h.nok
  trace := gate_trace (fun st b m vals t t' gul _ _ e => h.trace st b m vals t t' gul e)
  mono := h.mono
  monoN := h.monoN
  mkTr := h.mkTr
  prod := h.prod
  prodN := h.prodN
  tr := h.tr
  frm := h.frm
  mean := h.mean
  pure := h.pure
  sure := h.sure
  read := h.read

#print axioms gate_trace
#print axioms gate_same
#print axioms gate_call_le
#print axioms OracleAtA.gate

end Formalization.SkaModel.RunSpec
