import lemmas.Fin.FinNommAns
import lemmas.Bwd.BwdCap

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The oracle of the laws over answers, at the answers of the run (track FIN, run eighteen; item (c3))

The forward clause of the contract is concluded with the oracle asked on the calls of THIS run: the answers are
`CallAns.capM code gul c` (`lemmas/Fin/FinNommAns.lean`: the capped answers, restricted to the direct calls that
`+mink` finishes with the fuel `c`).  The laws of the walk over answers take `OracleAtA O ans gul code env n k`
(`lemmas/Run/OracleAt.lean`).  Here that predicate at `capM` is reduced to FIVE facts of the oracle, each stated
against `+mink` with the fuel `c` (the vocabulary of `OracleFwdAt`, `lemmas/Ska/Contract.lean`):

* `OracleMink O gul code env c n k`: the oracle answers a call of a bell with code, on a subject that fits, as
  `+mink` with the fuel `c` answers on the formula of the bell (by arguments at the split of the subject; by
  subject; by subject on the subject that `+soft-cons` rebuilds); an indirect call as `+mink` with the fuel
  `min m c`; and it does not see the content of mean frames.
* `OracleAtA.ofMink` (THEOREM): `OracleMink` gives `OracleAtA` at `capM`, under `CodeOK`.  The eleven other
  fields of `OracleAtA` are facts of the answers alone.

`OracleMink` is NOT `OracleFwdAt`, and it is NOT a fact of the oracle of `ContractFwdAt`: like `OracleAtA` it
asks that a call leave the state as it is (`sameAnswer .. (some (r, st))`), which an oracle with a compile cache
does not do.  It is meant for the oracle of item (a) of the plan (the report of the track, 79.9: an oracle that
answers `+mink` and keeps no state, against which the interpreter of the code is compared ONCE with the
interpreter against the real oracle).  What separates `OracleMink` from `OracleFwdAt`, clause by clause, is in
the report (section 79.21): the state, every state against the states with the invariant, `blur` against
`ToneRel`, one trace against two traces related by `FrameRel`, the split by `env.need` against `argsFor (ν st)`,
and the clause `soft` (no counterpart in `OracleFwdAt`; it is (NEED-DET) of `+mink`, `QRet.needDet_real`).  No
instance of `OracleMink` is proved here.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp

variable {σ : Type}

/-- **The oracle answers as `+mink` with the fuel `c`**, on the calls of bells with code at subjects that fit,
and as `+mink` with the fuel `min m c` on the indirect calls below `n`. -/
structure OracleMink (O : Oracle σ) (gul : Noun) (code : Bell → Option Nomm) (env : CallEnv) (c n k : Nat) :
    Prop where
  args : ∀ st b nm x vals t r, code b = some nm → SkaModel.Fits b.less x →
    (env.need b).bind (fun nd => split nd x) = some vals → minkF libT gul c t x b.fol = some r →
    sameAnswer (O.call st b false vals t gul) (some (r, st))
  subj : ∀ st b nm x t r, code b = some nm → SkaModel.Fits b.less x →
    minkF libT gul c t x b.fol = some r → sameAnswer (O.call st b true [x] t gul) (some (r, st))
  soft : ∀ st b nm nd x y t r, code b = some nm → env.need b = some nd →
    SkaModel.Fits b.less x → Reb nd b.less x y →
    minkF libT gul c t x b.fol = some r → sameAnswer (O.call st b true [y] t gul) (some (r, st))
  nok : ∀ st u f r m, m < n → minkF libT gul (min m c) [] u f = some r → O.nok st u f gul = some (r, st)
  trace : ∀ st b m vals t t' gul, t.map blurFrame = t'.map blurFrame →
    sameAnswer (O.call st b m vals t gul) (O.call st b m vals t' gul)

/-- The guard of `capM` does not read the trace. -/
theorem capM_guard (gul : Noun) (c : Nat) (t t' : Trace) (x f : Noun) :
    (minkF libT gul c t x f).isSome = (minkF libT gul c t' x f).isSome := by
  rw [minkF_trace libT gul c t x f, minkF_trace libT gul c t' x f]
  cases minkF libT gul c [] x f <;> rfl

/-- **`OracleAtA` at the answers of the run**, from the five facts of the oracle against `+mink`. -/
theorem OracleAtA.ofMink {O : Oracle σ} {gul : Noun} {code : Bell → Option Nomm} (hc : CodeOK libT code)
    {env : CallEnv} {c n k : Nat} (h : OracleMink O gul code env c n k) :
    OracleAtA O (CallAns.capM code gul c) gul code env n k where
  args := fun st b nm x vals t r m _ hb hx hv hr _ =>
    h.args st b nm x vals t r hb hx hv (capM_ask_mink hc hb hx hr)
  subj := fun st b nm x t r m _ hb hx hr _ => h.subj st b nm x t r hb hx (capM_ask_mink hc hb hx hr)
  soft := fun st b nm nd x y t r m _ hb hn hx hy hr _ =>
    h.soft st b nm nd x y t r hb hn hx hy (capM_ask_mink hc hb hx hr)
  nok := fun st u f r m hm hr => h.nok st u f r m hm hr
  trace := h.trace
  mean := MeanFrames.coarse env code
  mono := fun m t x b r hr => by
    obtain ⟨hg, hcap⟩ := capM_ask_some hr
    rw [capM_ask_of hg]
    exact (CallAns.cap_mono code gul c).ask m t x b r hcap
  monoN := fun m t u f r hr => (CallAns.cap_mono code gul c).askN m t u f r hr
  mkTr := fun m t u f => minkF_trace libT gul (min m c) t u f
  prod := fun m t x b v hr => by
    obtain ⟨nb, hb, hr'⟩ := cap_ask_some (capM_ask_some hr).2
    exact ⟨nb, m, hb, nommC_le_nommF gul code c m t x nb _ hr'⟩
  prodN := fun m u f v hr => ⟨min m c, hr⟩
  tr := fun m b x t t' ht => by
    show RunSpec.blur (if (minkF libT gul c t x b.fol).isSome then (CallAns.cap code gul c).ask m t x b else none) =
      RunSpec.blur (if (minkF libT gul c t' x b.fol).isSome then (CallAns.cap code gul c).ask m t' x b else none)
    rw [capM_guard gul c t t' x b.fol]
    split
    · exact cap_tr code gul c m b x t t' ht
    · rfl
  frm := fun b k trap => rfl
  pure := fun hp m b nb hpb hb x hx t r hr =>
    hp b nb hpb hb x hx m t r
      (nommC_le_nommF gul code c m t x nb _ (by rw [← cap_ask hb]; exact (capM_ask_some hr).2))
  sure := fun m b ned hn hns hs nb hb x hx hp t r hr =>
    hs nb hb x hx hp m t r
      (nommC_le_nommF gul code c m t x nb _ (by rw [← cap_ask hb]; exact (capM_ask_some hr).2))
  read := fun hrd m b nb hb x hx z a hz hza t r hr =>
    hrd b nb hb x hx z a hz hza m t r
      (nommC_le_nommF gul code c m t x nb _ (by rw [← cap_ask hb]; exact (capM_ask_some hr).2))

end Formalization.SkaModel.RunSpec

#print axioms Formalization.SkaModel.RunSpec.OracleAtA.ofMink
