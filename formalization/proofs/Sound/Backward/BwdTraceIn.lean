import proofs.Sound.Backward.BwdSimC
import proofs.Sound.Backward.BwdProgTop

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # (CALL-TRACE) from ONE clause of the law over answers

(CALL-TRACE) is a hypothesis of the backward clause of the contract: the code makes
its calls at traces that stand for a trace of `+mink`.  Here it is a THEOREM from the forward law over answers
(`RunEqO` of `BwdAbs.lean`, at the straight) with ONE clause changed: **the law asks its oracle clause only at
traces that stand**.

* `OracleOAt G O code need rts ask mk0`: `OracleO` (`BwdAbs.lean`) with every clause of a direct call asked at the
  traces of `G` only (`args`, `subj`, `soft` under `G t`; `trace` under `G t` and `G t'`).  `OracleO.at`: an
  oracle that is right at every trace is right at those of `G`.  `OracleOAt.congr`: so is any oracle that agrees
  with it at the traces of `G`.
* `LawInMono`: **THE CLAUSE** of a straight by subject, a statement here (by arguments it is `LawInF`,
  `BwdLawInF.lean`); the theorems of `BwdLawInB.lean` give both at the model's compiles.
  For every needs `N'` above `N`: the straight, entered at a trace that stands (`Stands libT N'`)
  under an oracle that is right for the answers `ask`, `mk0` AT THE TRACES THAT STAND, is the reference over
  those answers, up to the content of mean frames, where that reference returns.  It is the law over answers at
  the straight with `Stands libT N' trace` added and `OracleO` weakened to `OracleOAt (Stands libT N')`.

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
    (rts : Bell → Option Rets)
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
  /-- the oracle reads the shapes of the table `rts`, at every state (not only at the traces of `G`) -/
  rets : OracleRetsLe O rts

section
variable {G : Trace → Prop} {O O' : Oracle σ} {code : Bell → Option Nomm} {need need' : Bell → Option NeedOrd}
  {rts rts' : Bell → Option Rets}
  {ask : Trace → Noun → Bell → Option Tone} {mk0 : Noun → Noun → Option Tone}

/-- An oracle that is right at every trace is right at the traces of `G`. -/
theorem OracleO.at (h : OracleO (gul := gul) O code need rts ask mk0) :
    OracleOAt (gul := gul) G O code need rts ask mk0 :=
  ⟨fun st b nm x vals t r _ => h.args st b nm x vals t r, fun st b nm x t r _ => h.subj st b nm x t r,
   fun st b nm nd x y t r _ => h.soft st b nm nd x y t r, h.nok,
   fun st b m vals t t' gul _ _ => h.trace st b m vals t t' gul, h.rets⟩

/-- An oracle that agrees at the traces of `G` with one that is right there, and reads the same shapes, is right
there. -/
theorem OracleOAt.congr (h : OracleOAt (gul := gul) G O code need rts ask mk0)
    (hc : ∀ st b m vals t gul, G t → O'.call st b m vals t gul = O.call st b m vals t gul)
    (hn : ∀ st u f gul, O'.nok st u f gul = O.nok st u f gul)
    (hr : ∀ st, O'.rets st = O.rets st) : OracleOAt (gul := gul) G O' code need rts ask mk0 where
  rets := h.rets.of_rets hr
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
theorem OracleOAt.need_le (h : OracleOAt (gul := gul) G O code need rts ask mk0)
    (hle : ∀ a nd, need' a = some nd → need a = some nd) : OracleOAt (gul := gul) G O code need' rts ask mk0 where
  rets := h.rets
  args := fun st b nm x vals t r hG hb hx hv ha => by
    refine h.args st b nm x vals t r hG hb hx ?_ ha
    cases hn : need' b with
    | none => rw [hn] at hv; cases hv
    | some nd => rw [hn] at hv; rw [hle b nd hn]; exact hv
  subj := h.subj
  soft := fun st b nm nd x y t r hG hb hn hx hr ha => h.soft st b nm nd x y t r hG hb (hle b nd hn) hx hr ha
  nok := h.nok
  trace := h.trace

/-- At a table that has fewer shapes, less is asked. -/
theorem OracleOAt.rets_le (h : OracleOAt (gul := gul) G O code need rts ask mk0)
    (hle : ∀ a r, rts' a = some r → rts a = some r) : OracleOAt (gul := gul) G O code need rts' ask mk0 :=
  { h with rets := h.rets.mono hle }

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

/-- **(LAW-IN) at `mono` `&`** (proved by `monoLawIn`, `BwdLawInB.lean`). -/
def LawInMono (env : CallEnv) (N : Needs) (code : Bell → Option Nomm) (nm : Nomm) (str : Straight TM) (gul : Noun := A 0) : Prop :=
  ∀ {σ : Type} (N' : Needs) (O : Oracle σ) (st : σ) (trace : Trace) (subj : Noun)
    (ask : Trace → Noun → Bell → Option Tone) (mk0 : Noun → Noun → Option Tone),
    N ≤ N' → Stands libT N' trace → AskOK (gul := gul) env code ask mk0 →
    OracleOAt (gul := gul) (Stands libT N') O code env.need env.rets ask mk0 → Fits (gul := gul) code nm subj →
    (nommO libT gul ask (mkOf mk0) trace subj nm).isSome = true →
    blur ((execEntry libT O st str [subj] trace gul).map (·.1)) =
      blur (nommO libT gul ask (mkOf mk0) trace subj nm)

/-! ## 3. The code table and the needs of the clause -/

section
variable {code : Bell → Option Nomm} {need : Bell → Option NeedOrd}

end

/-! ## 4. The set of traces of the clause against the two laws of a goodness predicate

`Stands lib N` is the set that (LAW-IN) asks its oracle at.  The walk of `proofs/Sound/Run` takes a goodness predicate
of traces with two laws; here they are for this set, against `FrameRel` as it is. -/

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
