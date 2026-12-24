import lemmas.Fin.FinNommCap
import lemmas.RunS.RunBlurTrace

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The oracle of the laws over answers, at the capped answers of the forward assembly

Track FIN's forward induction of the assembly goes over the answers `CallAns.cap code gul c`
(`lemmas/Fin/FinNommCap.lean`): a direct call answered by `nommC` of the callee (the reference with its indirect
calls capped), an indirect call by `+mink` at the fuel handed or `c`, the lesser.  The walk of (RUN) over answers
asks `OracleAtA` of the answers.  Here: **`OracleAtA` holds of the capped answers as soon as the oracle of the
code answers as they do** (`OracleCap`: the five fields of `OracleAt`, said of `nommC` and `askNCap`); every
other field is a fact of the capped answers themselves:

* `mono`, `monoN`: `CallAns.cap_mono` (FIN);
* `mkTr`: `minkF_trace`; `prodN`: an answer of `askNCap` is an answer of `+mink`;
* `prod` and the three guarded fields (PURE), (SURE), (SURE-READ): `nommC_le_nommF`, what the capped reference
  returns the reference returns with the same fuel;
* `tr`: `cap_tr`, by induction on the fuel through `nommA_blur_lt` (`lemmas/RunS/RunBlurTrace.lean`) and
  `nommA_cap`;
* `frm`: `rfl` (the capped answers push the frame of the reference).

No field says that `ask` is `nommF` or that `askN n` is `minkF n`.

Track BWD (Fable 5.2), 2026-12-22.  No premise. -/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp

variable {σ : Type}

/-- What the capped reference returns, the reference returns with the same fuel. -/
theorem nommC_le_nommF (gul : Noun) (code : Bell → Option Nomm) (c : Nat) :
    ∀ (n : Nat) (t : Trace) (s : Noun) (nm : Nomm),
      OptLe (nommC libT gul code c n t s nm) (nommF libT gul code n t s nm)
  | 0, _, _, _ => fun _ h => by cases h
  | n + 1, t, s, nm => nommStep_mono libT gul code (fun t s nm => nommC_le_nommF gul code c n t s nm)
      (fun t s f r h => minkF_le libT gul (Nat.min_le_left n c) _ _ _ _ h) t s nm

/-- The capped answer at a bell that has code. -/
theorem cap_ask {code : Bell → Option Nomm} {gul : Noun} {c n : Nat} {t : Trace} {x : Noun} {b : Bell} {nm : Nomm}
    (hb : code b = some nm) : (CallAns.cap code gul c).ask n t x b = nommC libT gul code c n t x nm := by
  show (code b).bind (fun nb => nommC libT gul code c n t x nb) = _
  rw [hb]; rfl

theorem cap_ask_none {code : Bell → Option Nomm} {gul : Noun} {c n : Nat} {t : Trace} {x : Noun} {b : Bell}
    (hb : code b = none) : (CallAns.cap code gul c).ask n t x b = none := by
  show (code b).bind (fun nb => nommC libT gul code c n t x nb) = _
  rw [hb]; rfl

/-- A capped answer is at a bell that has code. -/
theorem cap_ask_some {code : Bell → Option Nomm} {gul : Noun} {c n : Nat} {t : Trace} {x : Noun} {b : Bell}
    {r : Tone} (hr : (CallAns.cap code gul c).ask n t x b = some r) :
    ∃ nb, code b = some nb ∧ nommC libT gul code c n t x nb = some r := by
  cases hb : code b with
  | none => rw [cap_ask_none hb] at hr; cases hr
  | some nb => rw [cap_ask hb] at hr; exact ⟨nb, rfl, hr⟩

/-- **The capped answers do not read the content of mean frames.** -/
theorem cap_tr (code : Bell → Option Nomm) (gul : Noun) (c : Nat) :
    ∀ (m : Nat) (b : Bell) (x : Noun) (t t' : Trace), t.map blurFrame = t'.map blurFrame →
      RunSpec.blur ((CallAns.cap code gul c).ask m t x b) = RunSpec.blur ((CallAns.cap code gul c).ask m t' x b) := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro b x t t' h
    cases hb : code b with
    | none => rw [cap_ask_none hb, cap_ask_none hb]
    | some nb =>
      rw [cap_ask hb, cap_ask hb, ← nommA_cap code gul c m]
      exact nommA_blur_lt gul (CallAns.cap code gul c) m (fun m' hm => ih m' hm)
        (fun m' _ t u f => minkF_trace libT gul (min m' c) t u f) t t' x nb h

/-- **The oracle of the code answers as the capped reference answers, below a fuel**: `OracleAt` with `nommC` in
the place of `nommF` and `askNCap` in the place of `minkF`, at the gate `gul`. -/
structure OracleCap (O : Oracle σ) (gul : Noun) (code : Bell → Option Nomm) (env : CallEnv) (c n k : Nat) :
    Prop where
  args : ∀ st b nm x vals t r m, m < n → code b = some nm → SkaModel.Fits b.less x →
    (env.need b).bind (fun nd => split nd x) = some vals → nommC libT gul code c m t x nm = some r →
    sameAnswer (O.call st b false vals t gul) (some (r, st))
  subj : ∀ st b nm x t r m, m < n + k → code b = some nm → SkaModel.Fits b.less x →
    nommC libT gul code c m t x nm = some r → sameAnswer (O.call st b true [x] t gul) (some (r, st))
  soft : ∀ st b nm nd x y t r m, m < n + k → code b = some nm → env.need b = some nd →
    SkaModel.Fits b.less x → Reb nd b.less x y →
    nommC libT gul code c m t x nm = some r → sameAnswer (O.call st b true [y] t gul) (some (r, st))
  nok : ∀ st u f r m, m < n → askNCap libT gul c m [] u f = some r → O.nok st u f gul = some (r, st)
  trace : ∀ st b m vals t t' gul, t.map blurFrame = t'.map blurFrame →
    sameAnswer (O.call st b m vals t gul) (O.call st b m vals t' gul)

/-- **`OracleAtA` at the capped answers**, from the five facts of the oracle alone. -/
theorem OracleAtA.ofCap {O : Oracle σ} {gul : Noun} {code : Bell → Option Nomm} {env : CallEnv} {c n k : Nat}
    (h : OracleCap O gul code env c n k) : OracleAtA O (CallAns.cap code gul c) gul code env n k where
  args := fun st b nm x vals t r m hm hb hx hv hr _ =>
    h.args st b nm x vals t r m hm hb hx hv (by rw [← cap_ask hb]; exact hr)
  subj := fun st b nm x t r m hm hb hx hr _ => h.subj st b nm x t r m hm hb hx (by rw [← cap_ask hb]; exact hr)
  soft := fun st b nm nd x y t r m hm hb hn hx hy hr _ =>
    h.soft st b nm nd x y t r m hm hb hn hx hy (by rw [← cap_ask hb]; exact hr)
  nok := fun st u f r m hm hr => h.nok st u f r m hm hr
  trace := h.trace
  mean := MeanFrames.coarse env code
  mono := fun m t x b r hr => (CallAns.cap_mono code gul c).ask m t x b r hr
  monoN := fun m t u f r hr => (CallAns.cap_mono code gul c).askN m t u f r hr
  mkTr := fun m t u f => minkF_trace libT gul (min m c) t u f
  prod := fun m t x b v hr => by
    obtain ⟨nb, hb, hr'⟩ := cap_ask_some hr
    exact ⟨nb, m, hb, nommC_le_nommF gul code c m t x nb _ hr'⟩
  prodN := fun m u f v hr => ⟨min m c, hr⟩
  tr := cap_tr code gul c
  frm := fun b k trap => rfl
  pure := fun hp m b nb hpb hb x hx t r hr =>
    hp b nb hpb hb x hx m t r (nommC_le_nommF gul code c m t x nb _ (by rw [← cap_ask hb]; exact hr))
  sure := fun m b ned hn hns hs nb hb x hx hp t r hr =>
    hs nb hb x hx hp m t r (nommC_le_nommF gul code c m t x nb _ (by rw [← cap_ask hb]; exact hr))
  read := fun hrd m b nb hb x hx z a hz hza t r hr =>
    hrd b nb hb x hx z a hz hza m t r (nommC_le_nommF gul code c m t x nb _ (by rw [← cap_ask hb]; exact hr))

#print axioms nommC_le_nommF
#print axioms cap_tr
#print axioms OracleAtA.ofCap

end Formalization.SkaModel.RunSpec
