import lemmas.Bwd.BwdContractB

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # (CALL-TRACE) from ONE clause of the law over answers (track BWD, run four, 2026-12-23)

`TraceIn` (`BwdContractB.lean`) is the named hypothesis of the backward clause of the contract: the code makes
its calls at traces that stand for a trace of `+mink`.  Here it is a THEOREM from the forward law over answers
(`RunEqO` of `BwdAbs.lean`, at the straight) with ONE clause changed: **the law asks its oracle clause only at
traces that stand**.

* `OracleOAt G O code need ask mk0`: `OracleO` (`BwdAbs.lean`) with every clause of a direct call asked at the
  traces of `G` only (`args`, `subj`, `soft` under `G t`; `trace` under `G t` and `G t'`).  `OracleO.at`: an
  oracle that is right at every trace is right at those of `G`.  `OracleOAt.congr`: so is any oracle that agrees
  with it at the traces of `G`.
* `LawIn env N code b nm str`, `LawInMono`: **THE CLAUSE** (a named hypothesis; owners: the walk of track RN1
  with "the trace is good" as a field of its invariant, the node facts of track FIN, and FIN's composition to the
  straight).  For every needs `N'` above `N`: the straight, entered at a trace that stands (`Stands libT N'`)
  under an oracle that is right for the answers `ask`, `mk0` AT THE TRACES THAT STAND, is the reference over
  those answers, up to the content of mean frames, where that reference returns.  It is the law over answers at
  the straight with `Stands libT N' trace` added and `OracleO` weakened to `OracleOAt (Stands libT N')`.
* `traceIn_of_law`, `traceInMono_of_law`: **`TraceIn` from `LawIn`**, (FIN) of the straight (`FinAt`), the two
  directions of (NEED-DET) and the two total facts.  The argument: the oracle of the converse with the escape at
  the traces that stand for none, TOTALIZED, agrees at the traces that stand with the totalization of the oracle
  of the converse, which is right for the totalized answers (`oracleO_tot`); so the clause makes the outcome of
  the run the outcome of the totalized reference at BOTH fakes, hence the reference returns (`ret_of_fakes`) and
  the outcome is its outcome; (FIN) makes the run under the oracle of the converse itself that outcome too.

* `Stands.push_stop`, `Stands.of_same`: the set of traces of the clause against the two laws that the walk
  asks of a goodness predicate (kept by a push of a frame the reference pushes; the same on two traces whose
  frames stand for the same frames).

Why the clause is at the oracle hypothesis and cannot be a corollary of the law as it is: an oracle gated on
`Stands` is not blind to the content of mean frames (`OracleO.trace`: `[%meaf junk]` and `[%meaf good]` blur
alike and only one stands), so it is not an oracle of the present law.
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {gul : Noun}

/-! ## 1. The oracle clause at the traces of a set -/

/-- **The oracle answers what `ask` and `mk0` answer, at the traces of `G`**: `OracleO` with the clauses of a
direct call asked at the traces of `G` only. -/
structure OracleOAt (G : Trace → Prop) (O : Oracle σ) (code : Bell → Option Nomm) (need : Bell → Option NeedOrd)
    (ask : Trace → Noun → Bell → Option Tone) (mk0 : Noun → Noun → Option Tone) (gul : Noun := A 0) : Prop where
  args : ∀ st b nm x vals t r, G t → code b = some nm → SkaModel.Fits b.less x →
    (need b).bind (fun nd => split nd x) = some vals → ask t x b = some r →
    sameAnswer (O.call st b false vals t gul) (some (r, st))
  subj : ∀ st b nm x t r, G t → code b = some nm → SkaModel.Fits b.less x → ask t x b = some r →
    sameAnswer (O.call st b true [x] t gul) (some (r, st))
  soft : ∀ st b nm nd x y t r, G t → code b = some nm → need b = some nd → SkaModel.Fits b.less x →
    Reb nd b.less x y → ask t x b = some r → sameAnswer (O.call st b true [y] t gul) (some (r, st))
  nok : ∀ st u f r, mk0 u f = some r → O.nok st u f gul = some (r, st)
  trace : ∀ st b m vals t t' gul, G t → G t' → t.map blurFrame = t'.map blurFrame →
    sameAnswer (O.call st b m vals t gul) (O.call st b m vals t' gul)

section
variable {G : Trace → Prop} {O O' : Oracle σ} {code : Bell → Option Nomm} {need need' : Bell → Option NeedOrd}
  {ask : Trace → Noun → Bell → Option Tone} {mk0 : Noun → Noun → Option Tone}

/-- An oracle that is right at every trace is right at the traces of `G`. -/
theorem OracleO.at (h : OracleO (gul := gul) O code need ask mk0) : OracleOAt (gul := gul) G O code need ask mk0 :=
  ⟨fun st b nm x vals t r _ => h.args st b nm x vals t r, fun st b nm x t r _ => h.subj st b nm x t r,
   fun st b nm nd x y t r _ => h.soft st b nm nd x y t r, h.nok,
   fun st b m vals t t' gul _ _ => h.trace st b m vals t t' gul⟩

/-- An oracle that agrees at the traces of `G` with one that is right there is right there. -/
theorem OracleOAt.congr (h : OracleOAt (gul := gul) G O code need ask mk0)
    (hc : ∀ st b m vals t gul, G t → O'.call st b m vals t gul = O.call st b m vals t gul)
    (hn : ∀ st u f gul, O'.nok st u f gul = O.nok st u f gul) : OracleOAt (gul := gul) G O' code need ask mk0 where
  args := fun st b nm x vals t r hG hb hx hv ha => by
    rw [hc st b false vals t gul hG]
    exact h.args st b nm x vals t r hG hb hx hv ha
  subj := fun st b nm x t r hG hb hx ha => by
    rw [hc st b true [x] t gul hG]
    exact h.subj st b nm x t r hG hb hx ha
  soft := fun st b nm nd x y t r hG hb hn' hx hr ha => by
    rw [hc st b true [y] t gul hG]
    exact h.soft st b nm nd x y t r hG hb hn' hx hr ha
  nok := fun st u f r hr => by
    rw [hn st u f gul]
    exact h.nok st u f r hr
  trace := fun st b m vals t t' gul hG hG' ht => by
    rw [hc st b m vals t gul hG, hc st b m vals t' gul hG']
    exact h.trace st b m vals t t' gul hG hG' ht

/-- At a table that has fewer needs, less is asked. -/
theorem OracleOAt.need_le (h : OracleOAt (gul := gul) G O code need ask mk0)
    (hle : ∀ a nd, need' a = some nd → need a = some nd) : OracleOAt (gul := gul) G O code need' ask mk0 where
  args := fun st b nm x vals t r hG hb hx hv ha => by
    refine h.args st b nm x vals t r hG hb hx ?_ ha
    cases hn : need' b with
    | none => rw [hn] at hv; cases hv
    | some nd => rw [hn] at hv; rw [hle b nd hn]; exact hv
  subj := h.subj
  soft := fun st b nm nd x y t r hG hb hn hx hr ha => h.soft st b nm nd x y t r hG hb (hle b nd hn) hx hr ha
  nok := h.nok
  trace := h.trace

end

/-- The totalization of an oracle with the escape outside `G` is, at the traces of `G`, the totalization of the
oracle. -/
theorem totO_escAt_call {G : Trace → Prop} {e : Tone} {fk : Trace → Tone} {fk0 : Tone} {O : Oracle σ} {t : Trace}
    (hG : G t) (st : σ) (b : Bell) (m : Bool) (vals : List Noun) (g : Noun) :
    (totO (gul := gul) fk fk0 (O.escAt G e)).call st b m vals t g = (totO (gul := gul) fk fk0 O).call st b m vals t g := by
  show (match (O.escAt G e).call st b m vals t g with
    | some a => some a
    | none => if g = gul then some (fk t, st) else none) =
    (match O.call st b m vals t g with
    | some a => some a
    | none => if g = gul then some (fk t, st) else none)
  rw [Oracle.escAt_in hG]

/-- **What the reference returns, the reference over totalized answers returns.** -/
theorem nommO_tot_of_nommF (code : Bell → Option Nomm) (fk : Trace → Tone) (fk0 : Tone) {fuel : Nat} {t : Trace}
    {s : Noun} {nm : Nomm} {r : Tone} (h : nommF libT gul code fuel t s nm = some r) :
    nommO libT gul (askT (gul := gul) code fk) (mkOf (mkTAt gul fk0)) t s nm = some r := by
  cases fuel with
  | zero => cases h
  | succ n =>
    refine nommO_mono libT gul (fun t s b r h => ?_) (fun t s f r h => ?_) nm t s r
      (nommO_of_nommF code gul n t s nm r h)
    · have h' : ((code b).bind fun nb => nommF libT gul code n t s nb) = some r := h
      cases hb : code b with
      | none => rw [hb] at h'; cases h'
      | some nb =>
        rw [hb] at h'
        exact askT_some (gul := gul) (refS_eq hb h')
    · rw [← mkOf_fuel n] at h
      obtain ⟨r0, h0, rfl⟩ :=
        Option.map_eq_some_iff.1 (show (minkF libT gul n [] s f).map (Tone.app t) = some r from h)
      show (mkTAt gul fk0 s f).map (Tone.app t) = some (Tone.app t r0)
      rw [mkT_some (refN_eq h0)]
      rfl

/-! ## 2. The clause -/

/-- **(LAW-IN), by arguments: the law over answers at the straight, its oracle asked at the traces that stand.**
A NAMED HYPOTHESIS.  `N` is what the code was compiled against.  For every needs `N'` above `N`, every answers
`ask`, `mk0` with what the law takes of answers (`AskOK`), every oracle that is right for them at the traces that
stand for a trace of `+mink` (`OracleOAt (Stands libT N')`), every subject that fits and its split: the code,
entered at a trace that stands, is the reference over the answers, up to the content of mean frames, where that
reference returns. -/
def LawIn (env : CallEnv) (N : Needs) (code : Bell → Option Nomm) (b : Bell) (nm : Nomm) (str : Straight TM) (gul : Noun := A 0) :
    Prop :=
  ∀ {σ : Type} (N' : Needs) (O : Oracle σ) (st : σ) (trace : Trace) (subj : Noun) (vals : List Noun)
    (ask : Trace → Noun → Bell → Option Tone) (mk0 : Noun → Noun → Option Tone),
    N ≤ N' → Stands libT N' trace → AskOK (gul := gul) env code ask mk0 →
    OracleOAt (gul := gul) (Stands libT N') O code env.need ask mk0 → Fits (gul := gul) code nm subj → SkaModel.Fits b.less subj →
    split str.need subj = some vals → (nommO libT gul ask (mkOf mk0) trace subj nm).isSome = true →
    blur ((execEntry libT O st str vals trace gul).map (·.1)) =
      blur (nommO libT gul ask (mkOf mk0) trace subj nm)

/-- **(LAW-IN) at `mono` `&`.**  A NAMED HYPOTHESIS. -/
def LawInMono (env : CallEnv) (N : Needs) (code : Bell → Option Nomm) (nm : Nomm) (str : Straight TM) (gul : Noun := A 0) : Prop :=
  ∀ {σ : Type} (N' : Needs) (O : Oracle σ) (st : σ) (trace : Trace) (subj : Noun)
    (ask : Trace → Noun → Bell → Option Tone) (mk0 : Noun → Noun → Option Tone),
    N ≤ N' → Stands libT N' trace → AskOK (gul := gul) env code ask mk0 →
    OracleOAt (gul := gul) (Stands libT N') O code env.need ask mk0 → Fits (gul := gul) code nm subj →
    (nommO libT gul ask (mkOf mk0) trace subj nm).isSome = true →
    blur ((execEntry libT O st str [subj] trace gul).map (·.1)) =
      blur (nommO libT gul ask (mkOf mk0) trace subj nm)

/-! ## 3. `TraceIn` from the clause -/

section
variable {code : Bell → Option Nomm} {need : Bell → Option NeedOrd}

/-- **The escape for a trace is not taken, at one run** (the argument, for one entry of a straight).  `hL`: the
law over answers of this run, its oracle asked at the traces of `G`.  `hF`: (FIN) of this run under the oracle of
the converse.  A run that returns under the oracle of the converse with the escape outside `G` returns under the
oracle of the converse itself, the same up to the content of mean frames. -/
theorem traceIn_core (env : CallEnv) (hle : ∀ a nd, env.need a = some nd → need a = some nd) (nm : Nomm)
    {G : Trace → Prop} {e : Tone} {q : σ} {str : Straight TM} {vals : List Noun} {t : Trace} {subj : Noun}
    {a : Tone × σ} (hdet : NeedDet (gul := (A 0)) code need) (hdetT : NeedDetT (gul := (A 0)) code need)
    (hpT : Drv.PureOKT (gul := (A 0)) env code) (hrT : Drv.SureReadT (gul := (A 0)) env code)
    (hL : ∀ (O : Oracle σ) (ask : Trace → Noun → Bell → Option Tone) (mk0 : Noun → Noun → Option Tone),
      AskOK (gul := (A 0)) env code ask mk0 → OracleOAt (gul := (A 0)) G O code env.need ask mk0 →
      (nommO libT (A 0) ask (mkOf mk0) t subj nm).isSome = true →
      blur ((execEntry libT O q str vals t (A 0)).map (·.1)) = blur (nommO libT (A 0) ask (mkOf mk0) t subj nm))
    (hF : ∀ fuel, (nommF libT (A 0) code fuel t subj nm).isSome = true →
      blur ((execEntry libT (escH (gul := (A 0)) code need e) q str vals t (A 0)).map (·.1)) =
        blur (nommF libT (A 0) code fuel t subj nm))
    (hrun : execEntry libT ((escH (gul := (A 0)) code need e).escAt G e) q str vals t (A 0) = some a) :
    ∃ a', execEntry libT (escH (gul := (A 0)) code need e) q str vals t (A 0) = some a' ∧
      blur (some a.1) = blur (some a'.1) := by
  have hX := escH_exact (gul := A 0) (σ := σ) hdet hdetT e
  have step : ∀ (fk : Trace → Tone) (fk0 : Tone) (Bad : Tone → Prop), FakeOK fk fk0 Bad →
      blur (some a.1) = blur (nommO libT (A 0) (askT (gul := (A 0)) code fk) (mkOf (mkTAt (A 0) fk0)) t subj nm) := by
    intro fk fk0 Bad hf
    obtain ⟨r, hr⟩ := nommO_tot_ret code fk fk0 nm t subj
    have hOO : OracleOAt (gul := (A 0)) G (totO (gul := (A 0)) fk fk0 ((escH (gul := (A 0)) code need e).escAt G e)) code env.need (askT (gul := (A 0)) code fk)
        (mkTAt (A 0) fk0) :=
      (((oracleO_tot (gul := A 0) hX hf).at (G := G)).congr (fun st b m vals t g hG => totO_escAt_call (gul := A 0) hG st b m vals g)
        (fun _ _ _ _ => rfl)).need_le hle
    have e1 := hL _ _ _
      (askOK_tot hf hpT (fun b _ _ hn => Drv.sureAtT_of_sureReadAtT (hrT b) hn) hrT) hOO (by rw [hr]; rfl)
    rw [execEntry_mono (totO_le fk fk0 _) str q vals t (A 0) a hrun] at e1
    exact e1
  obtain ⟨fuel, hfu⟩ := ret_of_fakes code nm t subj a.1 step
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hfu
  have e1 := step Tone.two (Tone.two []) _ fakeCrash
  rw [nommO_tot_of_nommF code Tone.two (Tone.two []) hr] at e1
  have e2 := hF fuel hfu
  rw [hr] at e2
  obtain ⟨r', hr', hb'⟩ := isSome_of_blur e2.symm rfl
  obtain ⟨a', ha', rfl⟩ := Option.map_eq_some_iff.1 hr'
  exact ⟨a', ha', e1.trans hb'⟩

/-- **`TraceIn` from (LAW-IN)**, by arguments. -/
theorem traceIn_of_law {env : CallEnv} (hle : ∀ a nd, env.need a = some nd → need a = some nd) {N : Needs}
    {b : Bell} {nm : Nomm} {str : Straight TM} (hL : LawIn (gul := (A 0)) env N code b nm str) (hF : FinAt (gul := (A 0)) need code b nm str)
    (hdet : NeedDet (gul := (A 0)) code need) (hdetT : NeedDetT (gul := (A 0)) code need)
    (hpT : Drv.PureOKT (gul := (A 0)) env code) (hrT : Drv.SureReadT (gul := (A 0)) env code) : TraceIn (gul := (A 0)) N need code b nm str := by
  intro σ N' e q t subj vals a hN _ hst hf hb hs hrun
  exact traceIn_core env hle nm hdet hdetT hpT hrT
    (fun O ask mk0 hA hO hs' => hL N' O q t subj vals ask mk0 hN hst hA hO hf hb hs hs')
    (fun fuel hfu => hF _ q t subj vals fuel
      (((escH_exact hdet hdetT e).fwd (fuel + 1)).weaken (Nat.le_succ _) (Nat.le_refl _)) hf hb hfu hs) hrun

/-- **`TraceInMono` from (LAW-IN) at `mono` `&`.** -/
theorem traceInMono_of_law {env : CallEnv} (hle : ∀ a nd, env.need a = some nd → need a = some nd) {N : Needs}
    {nm : Nomm} {str : Straight TM} (hL : LawInMono (gul := (A 0)) env N code nm str) (hF : FinMonoAt (gul := (A 0)) need code nm str)
    (hdet : NeedDet (gul := (A 0)) code need) (hdetT : NeedDetT (gul := (A 0)) code need)
    (hpT : Drv.PureOKT (gul := (A 0)) env code) (hrT : Drv.SureReadT (gul := (A 0)) env code) : TraceInMono (gul := (A 0)) N need code nm str := by
  intro σ N' e q t subj a hN _ hst hf hrun
  exact traceIn_core env hle nm hdet hdetT hpT hrT
    (fun O ask mk0 hA hO hs' => hL N' O q t subj ask mk0 hN hst hA hO hf hs')
    (fun fuel hfu => hF.2 _ q t subj fuel ((escH_exact hdet hdetT e).fwd fuel) hf hfu) hrun

end

/-! ## 4. The set of traces of the clause against the two laws of a goodness predicate

`Stands lib N` is the set that (LAW-IN) asks its oracle at.  The walk of track RN1 takes a goodness predicate of
traces with two laws; here they are for this set, against `FrameRel` as it is. -/

/-- **A frame that the reference pushes keeps the set**: a frame with a tag that `+mink` keeps (`stopTag`: a
hint frame, the frame `[%mean trap]` of the reference, the `%hunk` frame of `%12`) stands for itself. -/
theorem Stands.push_stop {lib : Lib} {N : Needs} {t : Trace} {tag : Nat} {d : Noun} (ht : stopTag tag = true)
    (h : Stands lib N t) : Stands lib N ((tag, d) :: t) :=
  let ⟨tm, htm⟩ := h
  ⟨(tag, d) :: tm, Forall2.cons (FrameRel.same ht) htm⟩

/-- A trace that stands has a tail that stands. -/
theorem Stands.tail {lib : Lib} {N : Needs} {f : Frame} {t : Trace} (h : Stands lib N (f :: t)) : Stands lib N t := by
  obtain ⟨tm, htm⟩ := h
  cases htm with
  | cons _ h2 => exact ⟨_, h2⟩

/-- **Two traces whose frames stand for the same frames of `+mink` are both in the set or both out of it.** -/
theorem Stands.of_same {lib : Lib} {N : Needs} {t t' : Trace}
    (h : Forall2 (fun f g => ∀ m, FrameRel lib N f m ↔ FrameRel lib N g m) t t') :
    Stands lib N t ↔ Stands lib N t' := by
  induction h with
  | nil => exact Iff.rfl
  | cons hab _ ih =>
    constructor
    · rintro ⟨tm, htm⟩
      cases htm with
      | cons h1 h2 =>
        obtain ⟨tm', h'⟩ := ih.1 ⟨_, h2⟩
        exact ⟨_ :: tm', Forall2.cons ((hab _).1 h1) h'⟩
    · rintro ⟨tm, htm⟩
      cases htm with
      | cons h1 h2 =>
        obtain ⟨tm', h'⟩ := ih.2 ⟨_, h2⟩
        exact ⟨_ :: tm', Forall2.cons ((hab _).2 h1) h'⟩

end Formalization.SkaModel.RunSpec

#print axioms Formalization.SkaModel.RunSpec.Stands.push_stop
#print axioms Formalization.SkaModel.RunSpec.Stands.of_same
#print axioms Formalization.SkaModel.RunSpec.OracleOAt.congr
#print axioms Formalization.SkaModel.RunSpec.nommO_tot_of_nommF
#print axioms Formalization.SkaModel.RunSpec.traceIn_core
#print axioms Formalization.SkaModel.RunSpec.traceIn_of_law
#print axioms Formalization.SkaModel.RunSpec.traceInMono_of_law
