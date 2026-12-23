import lemmas.Bwd.BwdRet

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # (BWD), part six: it is enough to prove (BWD) for the exact oracles (track BWD, run one, 2026-12-22)

A walk of (BWD) over the nomm wants the forward law (RUN) of a part as soon as the part is known to return: "the
run of the code of `p` is the continuation on the product of `p`".  (RUN) asks an oracle that is RIGHT wherever
the reference returns (`OracleAt`), and the oracles of (BWD) are only right where they answer (`OracleBwd`): the
oracle of the compiled program at a small depth answers few calls.  This file closes the gap once, outside the
walk:

* `hybL code need O`: **the hybrid of an oracle with the limit of the reference**.  Where `O` answers, its
  answer; where it does not (at the scry gate `0`), the outcome of the reference of the callee if it returns with
  some fuel (classical: `refS` on the subject of a call by subject, `refA` on some subject that fits the bell and
  splits to the arguments of a call by arguments, `refN` for an indirect call).
* `hybL_le`: `O` is below its hybrid (`OracleLe`), so a code that returns under `O` returns the same under the
  hybrid (`execEntry_mono`).
* `hybL_exact`: the hybrid of a backward oracle that does not read the content of mean frames is EXACT
  (`OracleX`: right at every fuel, and backward), from (NEED-DET) both ways and `ArgsDet`.
* `finBwd_of_exact`, `finMonoBwd_of_exact`: **(BWD) for the exact oracles gives (BWD)**: `FinBwdX → FinBwd`.

So the walk may assume of its oracle everything the forward laws assume, at every fuel, and besides that an
answer is a return of the reference.  Also here: `finBwd_noCall`, (BWD) of a function whose nomm has no call
(it holds of ANY code: the reference returns whatever the code does). -/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {gul : Noun}

/-! ## 1. The limit of the reference -/

/-- The outcome of the reference of the bell on a subject, if it returns with some fuel. -/
noncomputable def refS (code : Bell → Option Nomm) (b : Bell) (y : Noun) (t : Trace) (gul : Noun := A 0) : Option Tone :=
  open Classical in
  if h : ∃ r, ∃ nm m, code b = some nm ∧ nommF libT gul code m t y nm = some r then some (Classical.choose h)
  else none

theorem refS_eq {code : Bell → Option Nomm} {b : Bell} {y : Noun} {t : Trace} {nm : Nomm} {m : Nat} {r : Tone}
    (hb : code b = some nm) (hr : nommF libT gul code m t y nm = some r) : refS (gul := gul) code b y t = some r := by
  have h : ∃ r, ∃ nm m, code b = some nm ∧ nommF libT gul code m t y nm = some r := ⟨r, nm, m, hb, hr⟩
  unfold refS
  rw [dif_pos h]
  obtain ⟨nm', m', hb', hr'⟩ := Classical.choose_spec h
  rw [hb] at hb'
  cases hb'
  exact congrArg some (nommF_det code gul hr' hr)

theorem refS_some {code : Bell → Option Nomm} {b : Bell} {y : Noun} {t : Trace} {r : Tone}
    (h : refS (gul := gul) code b y t = some r) : ∃ nm m, code b = some nm ∧ nommF libT gul code m t y nm = some r := by
  unfold refS at h
  by_cases hex : ∃ r, ∃ nm m, code b = some nm ∧ nommF libT gul code m t y nm = some r
  · rw [dif_pos hex] at h
    cases h
    exact Classical.choose_spec hex
  · rw [dif_neg hex] at h
    cases h

/-- The outcome of the reference of the bell on SOME subject that fits it and splits to the arguments, if it
returns with some fuel. -/
noncomputable def refA (code : Bell → Option Nomm) (need : Bell → Option NeedOrd) (b : Bell) (vals : List Noun)
    (t : Trace) (gul : Noun := A 0) : Option Tone :=
  open Classical in
  if h : ∃ r, ∃ nm x m, code b = some nm ∧ SkaModel.Fits b.less x ∧
      (need b).bind (fun nd => split nd x) = some vals ∧ nommF libT gul code m t x nm = some r
  then some (Classical.choose h) else none

theorem refA_some {code : Bell → Option Nomm} {need : Bell → Option NeedOrd} {b : Bell} {vals : List Noun}
    {t : Trace} {r : Tone} (h : refA (gul := gul) code need b vals t = some r) :
    ∃ nm x m, code b = some nm ∧ SkaModel.Fits b.less x ∧
      (need b).bind (fun nd => split nd x) = some vals ∧ nommF libT gul code m t x nm = some r := by
  unfold refA at h
  by_cases hex : ∃ r, ∃ nm x m, code b = some nm ∧ SkaModel.Fits b.less x ∧
      (need b).bind (fun nd => split nd x) = some vals ∧ nommF libT gul code m t x nm = some r
  · rw [dif_pos hex] at h
    cases h
    exact Classical.choose_spec hex
  · rw [dif_neg hex] at h
    cases h

theorem refA_of {code : Bell → Option Nomm} {need : Bell → Option NeedOrd} {b : Bell} {vals : List Noun}
    {t : Trace} {nm : Nomm} {x : Noun} {m : Nat} {r : Tone} (hb : code b = some nm)
    (hx : SkaModel.Fits b.less x) (hv : (need b).bind (fun nd => split nd x) = some vals)
    (hr : nommF libT gul code m t x nm = some r) : ∃ r0, refA (gul := gul) code need b vals t = some r0 := by
  have h : ∃ r, ∃ nm x m, code b = some nm ∧ SkaModel.Fits b.less x ∧
      (need b).bind (fun nd => split nd x) = some vals ∧ nommF libT gul code m t x nm = some r :=
    ⟨r, nm, x, m, hb, hx, hv, hr⟩
  exact ⟨Classical.choose h, by unfold refA; rw [dif_pos h]⟩

/-- The outcome of `+mink` on an indirect call, if it returns with some fuel. -/
noncomputable def refN (u f : Noun) (gul : Noun := A 0) : Option Tone :=
  open Classical in
  if h : ∃ r, ∃ m, minkF libT gul m [] u f = some r then some (Classical.choose h) else none

theorem minkF_det {m m' : Nat} {t : Trace} {u f : Noun} {r r' : Tone} (h : minkF libT gul m t u f = some r)
    (h' : minkF libT gul m' t u f = some r') : r = r' := by
  have e := minkF_le libT gul (Nat.le_max_left m m') t u f r h
  have e' := minkF_le libT gul (Nat.le_max_right m m') t u f r' h'
  rw [e] at e'
  exact Option.some.inj e'

theorem refN_eq {u f : Noun} {m : Nat} {r : Tone} (hr : minkF libT gul m [] u f = some r) :
    refN (gul := gul) u f = some r := by
  have h : ∃ r, ∃ m, minkF libT gul m [] u f = some r := ⟨r, m, hr⟩
  unfold refN
  rw [dif_pos h]
  obtain ⟨m', hr'⟩ := Classical.choose_spec h
  exact congrArg some (minkF_det hr' hr)

theorem refN_some {u f : Noun} {r : Tone} (h : refN (gul := gul) u f = some r) :
    ∃ m, minkF libT gul m [] u f = some r := by
  unfold refN at h
  by_cases hex : ∃ r, ∃ m, minkF libT gul m [] u f = some r
  · rw [dif_pos hex] at h
    cases h
    exact Classical.choose_spec hex
  · rw [dif_neg hex] at h
    cases h

/-! ## 2. The hybrid -/

/-- What the hybrid answers where the oracle does not. -/
noncomputable def fallL (code : Bell → Option Nomm) (need : Bell → Option NeedOrd) (b : Bell) (m : Bool)
    (vals : List Noun) (t : Trace) (gul : Noun := A 0) : Option Tone :=
  if m = true then
    match vals with
    | [y] => refS (gul := gul) code b y t
    | _ => none
  else refA (gul := gul) code need b vals t

/-- **The hybrid of an oracle with the limit of the reference.** -/
noncomputable def hybL (code : Bell → Option Nomm) (need : Bell → Option NeedOrd) (O : Oracle σ) (gul : Noun := A 0) : Oracle σ :=
  ⟨fun st b m vals t g =>
    match O.call st b m vals t g with
    | some a => some a
    | none => if g = gul then (fallL (gul := gul) code need b m vals t).map fun r => (r, st) else none,
   fun st u f g =>
    match O.nok st u f g with
    | some a => some a
    | none => if g = gul then (refN (gul := gul) u f).map fun r => (r, st) else none⟩

section Hyb

variable {code : Bell → Option Nomm} {need : Bell → Option NeedOrd} {O : Oracle σ}

theorem hybL_call_some {st : σ} {b : Bell} {m : Bool} {vals : List Noun} {t : Trace} {g : Noun} {a : Tone × σ}
    (h : O.call st b m vals t g = some a) : (hybL (gul := gul) code need O).call st b m vals t g = some a := by
  show (match O.call st b m vals t g with
    | some a => some a
    | none => if g = gul then (fallL (gul := gul) code need b m vals t).map fun r => (r, st) else none) = some a
  rw [h]

theorem hybL_call_none {st : σ} {b : Bell} {m : Bool} {vals : List Noun} {t : Trace} {g : Noun}
    (h : O.call st b m vals t g = none) :
    (hybL (gul := gul) code need O).call st b m vals t g =
      if g = gul then (fallL (gul := gul) code need b m vals t).map fun r => (r, st) else none := by
  show (match O.call st b m vals t g with
    | some a => some a
    | none => if g = gul then (fallL (gul := gul) code need b m vals t).map fun r => (r, st) else none) = _
  rw [h]

theorem hybL_nok_some {st : σ} {u f g : Noun} {a : Tone × σ} (h : O.nok st u f g = some a) :
    (hybL (gul := gul) code need O).nok st u f g = some a := by
  show (match O.nok st u f g with
    | some a => some a
    | none => if g = gul then (refN (gul := gul) u f).map fun r => (r, st) else none) = some a
  rw [h]

theorem hybL_nok_none {st : σ} {u f g : Noun} (h : O.nok st u f g = none) :
    (hybL (gul := gul) code need O).nok st u f g = if g = gul then (refN (gul := gul) u f).map fun r => (r, st) else none := by
  show (match O.nok st u f g with
    | some a => some a
    | none => if g = gul then (refN (gul := gul) u f).map fun r => (r, st) else none) = _
  rw [h]

/-- **An oracle is below its hybrid.** -/
theorem hybL_le (code : Bell → Option Nomm) (need : Bell → Option NeedOrd) (O : Oracle σ) :
    OracleLe O (hybL (gul := gul) code need O) :=
  ⟨fun _ _ _ _ _ _ _ h => hybL_call_some (gul := gul) h, fun _ _ _ _ _ h => hybL_nok_some (gul := gul) h⟩

theorem sameAnswer_of_blur {r0 r : Tone} (st : σ) (h : blur (some r0) = blur (some r)) :
    sameAnswer (some (r0, st)) (some (r, st)) := ⟨h, rfl⟩

theorem sameAnswer_det {a : Tone × σ} {r r' : Tone} {st : σ} (e : r' = r)
    (h : sameAnswer (some a) (some (r', st))) : sameAnswer (some a) (some (r, st)) := by
  subst e; exact h

/-- Two options that return together, with the same outcome up to the content of mean frames. -/
theorem blur_opt {o o' : Option Tone}
    (h1 : ∀ r, o = some r → ∃ r', o' = some r' ∧ blur (some r) = blur (some r'))
    (h2 : ∀ r', o' = some r' → ∃ r, o = some r) : blur o = blur o' := by
  cases ho : o with
  | some r =>
    obtain ⟨r', hr', hb⟩ := h1 r ho
    rw [hr']; exact hb
  | none =>
    cases ho' : o' with
    | none => rfl
    | some r' =>
      obtain ⟨r, hr⟩ := h2 r' ho'
      rw [ho] at hr; cases hr

theorem isSome_of_blur {o o' : Option Tone} {r : Tone} (h : blur o = blur o') (ho : o = some r) :
    ∃ r', o' = some r' ∧ blur (some r) = blur (some r') := by
  have hs := blur_isSome h
  rw [ho] at hs h
  cases ho' : o' with
  | none => rw [ho'] at hs; cases hs
  | some r' => rw [ho'] at h; exact ⟨r', rfl, h⟩

/-- The limit of the reference on a subject does not read the content of mean frames. -/
theorem refS_blur (code : Bell → Option Nomm) (b : Bell) (y : Noun) {t t' : Trace}
    (ht : t.map blurFrame = t'.map blurFrame) : blur (refS (gul := gul) code b y t) = blur (refS (gul := gul) code b y t') := by
  have key : ∀ {t t' : Trace}, t.map blurFrame = t'.map blurFrame → ∀ r, refS (gul := gul) code b y t = some r →
      ∃ r', refS (gul := gul) code b y t' = some r' ∧ blur (some r) = blur (some r') := by
    intro t t' ht r h
    obtain ⟨nm, m, hb, hr⟩ := refS_some (gul := gul) h
    obtain ⟨r', hr', hbl⟩ := isSome_of_blur (nommF_blur code gul m t t' y nm ht) hr
    exact ⟨r', refS_eq hb hr', hbl⟩
  exact blur_opt (key ht) (fun r' h' => by obtain ⟨r, hr, _⟩ := key ht.symm r' h'; exact ⟨r, hr⟩)

/-- The limit of the reference on the arguments does not read the content of mean frames, where the reference
does not see what the need leaves out. -/
theorem refA_blur (hargs : ArgsDet (gul := gul) code need) (b : Bell) (vals : List Noun) {t t' : Trace}
    (ht : t.map blurFrame = t'.map blurFrame) :
    blur (refA (gul := gul) code need b vals t) = blur (refA (gul := gul) code need b vals t') := by
  have key : ∀ {t t' : Trace}, t.map blurFrame = t'.map blurFrame → ∀ r, refA (gul := gul) code need b vals t = some r →
      ∃ r', refA (gul := gul) code need b vals t' = some r' ∧ blur (some r) = blur (some r') := by
    intro t t' ht r h
    obtain ⟨nm, x, m, hb, hx, hv, hr⟩ := refA_some (gul := gul) h
    obtain ⟨r1, hr1, hbl1⟩ := isSome_of_blur (nommF_blur code gul m t t' x nm ht) hr
    obtain ⟨r0, h0⟩ := refA_of (gul := gul) hb hx hv hr1
    obtain ⟨nm0, x0, m0, hb0, hx0, hv0, hr0⟩ := refA_some (gul := gul) h0
    rw [hb] at hb0
    cases hb0
    obtain ⟨m', r', hr', hbl'⟩ := hargs b nm x x0 vals t' m r1 hb hx hx0 hv hv0 hr1
    have e : r' = r0 := nommF_det code gul hr' hr0
    subst e
    exact ⟨r', h0, hbl1.trans hbl'.symm⟩
  exact blur_opt (key ht) (fun r' h' => by obtain ⟨r, hr, _⟩ := key ht.symm r' h'; exact ⟨r, hr⟩)

theorem fallL_blur (hargs : ArgsDet (gul := gul) code need) (b : Bell) (m : Bool) (vals : List Noun) {t t' : Trace}
    (ht : t.map blurFrame = t'.map blurFrame) :
    blur (fallL (gul := gul) code need b m vals t) = blur (fallL (gul := gul) code need b m vals t') := by
  unfold fallL
  cases m with
  | false => exact refA_blur (gul := gul) hargs b vals ht
  | true =>
    cases vals with
    | nil => rfl
    | cons y ys =>
      cases ys with
      | nil => exact refS_blur (gul := gul) code b y ht
      | cons _ _ => rfl

/-- The hybrid does not read the content of mean frames where the oracle does not. -/
theorem hybL_trace (hT : TraceBlind O) (hargs : ArgsDet (gul := gul) code need) : TraceBlind (hybL (gul := gul) code need O) := by
  intro st b m vals t t' g ht
  have hs := hT st b m vals t t' g ht
  cases h1 : O.call st b m vals t g with
  | some a =>
    cases h2 : O.call st b m vals t' g with
    | none => rw [h1, h2] at hs; cases hs.2
    | some a' =>
      rw [hybL_call_some h1, hybL_call_some h2]
      rw [h1, h2] at hs
      exact hs
  | none =>
    cases h2 : O.call st b m vals t' g with
    | some a' => rw [h1, h2] at hs; cases hs.2
    | none =>
      rw [hybL_call_none h1, hybL_call_none h2]
      by_cases hg : g = gul
      · rw [if_pos hg, if_pos hg]
        exact sameAnswer_map st (fallL_blur hargs b m vals ht)
      · rw [if_neg hg, if_neg hg]
        exact ⟨rfl, rfl⟩

/-- **The hybrid of a backward oracle is right at every fuel.** -/
theorem hybL_at (hO : OracleBwd (gul := gul) O code need) (hT : TraceBlind O) (hdet : NeedDet (gul := gul) code need)
    (hargs : ArgsDet (gul := gul) code need) (n k : Nat) : OracleAt (gul := gul) (hybL (gul := gul) code need O) code need n k where
  args := fun st b nm x vals t r m _ hb hx hv hr => by
    cases h1 : O.call st b false vals t gul with
    | some a =>
      rw [hybL_call_some h1]
      obtain ⟨m', r', hr', hsa⟩ := hO.args st b nm x vals t a hb hx hv h1
      exact sameAnswer_det (nommF_det code gul hr' hr) hsa
    | none =>
      rw [hybL_call_none h1, if_pos rfl]
      obtain ⟨r0, h0⟩ := refA_of (gul := gul) hb hx hv hr
      obtain ⟨nm0, x0, m0, hb0, hx0, hv0, hr0⟩ := refA_some (gul := gul) h0
      rw [hb] at hb0
      cases hb0
      obtain ⟨m', r', hr', hbl'⟩ := hargs b nm x x0 vals t m r hb hx hx0 hv hv0 hr
      have e : r' = r0 := nommF_det code gul hr' hr0
      subst e
      have e2 : fallL (gul := gul) code need b false vals t = some r' := h0
      rw [e2]
      exact sameAnswer_of_blur st hbl'
  subj := fun st b nm x t r m _ hb hx hr => by
    cases h1 : O.call st b true [x] t gul with
    | some a =>
      rw [hybL_call_some h1]
      obtain ⟨m', r', hr', hsa⟩ := hO.subj st b nm x t a hb hx h1
      exact sameAnswer_det (nommF_det code gul hr' hr) hsa
    | none =>
      rw [hybL_call_none h1, if_pos rfl]
      have e2 : fallL (gul := gul) code need b true [x] t = some r := refS_eq (gul := gul) hb hr
      rw [e2]
      exact ⟨rfl, rfl⟩
  soft := fun st b nm nd x y t r m _ hb hn hx hxy hr => by
    cases h1 : O.call st b true [y] t gul with
    | some a =>
      rw [hybL_call_some h1]
      obtain ⟨m', r', hr', hsa⟩ := hO.soft st b nm nd x y t a hb hn hx hxy h1
      exact sameAnswer_det (nommF_det code gul hr' hr) hsa
    | none =>
      rw [hybL_call_none h1, if_pos rfl]
      obtain ⟨r', hr', hbl⟩ := hdet b nm nd x y t m r hb hn hx hxy hr
      have e2 : fallL (gul := gul) code need b true [y] t = some r' := refS_eq (gul := gul) hb hr'
      rw [e2]
      exact sameAnswer_of_blur st hbl
  nok := fun st u f r m _ hr => by
    cases h1 : O.nok st u f gul with
    | some a =>
      rw [hybL_nok_some h1]
      obtain ⟨m', r', hr', ha⟩ := hO.nok st u f a h1
      rw [ha, minkF_det hr' hr]
    | none =>
      rw [hybL_nok_none h1, if_pos rfl, refN_eq hr]
      rfl
  trace := hybL_trace (gul := gul) hT hargs

/-- **The hybrid of a backward oracle is backward.** -/
theorem hybL_bwd (hO : OracleBwd (gul := gul) O code need) (hdet : NeedDet (gul := gul) code need) (hdetT : NeedDetT (gul := gul) code need)
    (hargs : ArgsDet (gul := gul) code need) : OracleBwd (gul := gul) (hybL (gul := gul) code need O) code need where
  args := fun st b nm x vals t a hb hx hv h => by
    cases h1 : O.call st b false vals t gul with
    | some a' =>
      rw [hybL_call_some h1] at h
      cases h
      exact hO.args st b nm x vals t a hb hx hv h1
    | none =>
      rw [hybL_call_none h1, if_pos rfl] at h
      obtain ⟨r0, h0, ha⟩ := Option.map_eq_some_iff.1 h
      have h0' : refA (gul := gul) code need b vals t = some r0 := h0
      obtain ⟨nm0, x0, m0, hb0, hx0, hv0, hr0⟩ := refA_some (gul := gul) h0'
      rw [hb] at hb0
      cases hb0
      obtain ⟨m', r', hr', hbl'⟩ := hargs b nm x0 x vals t m0 r0 hb hx0 hx hv0 hv hr0
      subst ha
      exact ⟨m', r', hr', sameAnswer_of_blur st hbl'.symm⟩
  subj := fun st b nm x t a hb hx h => by
    cases h1 : O.call st b true [x] t gul with
    | some a' =>
      rw [hybL_call_some h1] at h
      cases h
      exact hO.subj st b nm x t a hb hx h1
    | none =>
      rw [hybL_call_none h1, if_pos rfl] at h
      obtain ⟨r0, h0, ha⟩ := Option.map_eq_some_iff.1 h
      have h0' : refS (gul := gul) code b x t = some r0 := h0
      obtain ⟨nm0, m0, hb0, hr0⟩ := refS_some (gul := gul) h0'
      rw [hb] at hb0
      cases hb0
      subst ha
      exact ⟨m0, r0, hr0, ⟨rfl, rfl⟩⟩
  soft := fun st b nm nd x y t a hb hn hx hxy h => by
    cases h1 : O.call st b true [y] t gul with
    | some a' =>
      rw [hybL_call_some h1] at h
      cases h
      exact hO.soft st b nm nd x y t a hb hn hx hxy h1
    | none =>
      rw [hybL_call_none h1, if_pos rfl] at h
      obtain ⟨r0, h0, ha⟩ := Option.map_eq_some_iff.1 h
      have h0' : refS (gul := gul) code b y t = some r0 := h0
      obtain ⟨nm0, m0, hb0, hr0⟩ := refS_some (gul := gul) h0'
      rw [hb] at hb0
      cases hb0
      obtain ⟨mx, hmx⟩ := hdetT b nm nd x y t m0 hb hn hx hxy (by rw [hr0]; rfl)
      obtain ⟨rx, hrx⟩ := Option.isSome_iff_exists.1 hmx
      obtain ⟨ry, hry, hbl⟩ := hdet b nm nd x y t mx rx hb hn hx hxy hrx
      have e : ry = r0 := nommF_det code gul hry hr0
      subst e
      subst ha
      exact ⟨mx, rx, hrx, sameAnswer_of_blur st hbl⟩
  nok := fun st u f a h => by
    cases h1 : O.nok st u f gul with
    | some a' =>
      rw [hybL_nok_some h1] at h
      cases h
      exact hO.nok st u f a h1
    | none =>
      rw [hybL_nok_none h1, if_pos rfl] at h
      obtain ⟨r0, h0, ha⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨m, hm⟩ := refN_some (gul := gul) h0
      exact ⟨m, r0, hm, ha.symm⟩

/-- **The hybrid of a backward oracle that does not read the content of mean frames is exact.** -/
theorem hybL_exact (hO : OracleBwd (gul := gul) O code need) (hT : TraceBlind O) (hdet : NeedDet (gul := gul) code need)
    (hdetT : NeedDetT (gul := gul) code need) (hargs : ArgsDet (gul := gul) code need) : OracleX (gul := gul) (hybL (gul := gul) code need O) code need :=
  ⟨fun n => hybL_at (gul := gul) hO hT hdet hargs n 0, hybL_bwd hO hdet hdetT hargs⟩

end Hyb

/-! ## 3. (BWD) for the exact oracles gives (BWD) -/

/-- **(BWD) at a straight by arguments, from (BWD) for the exact oracles.** -/
theorem finBwd_of_exact {need : Bell → Option NeedOrd} {code : Bell → Option Nomm} {b : Bell} {nm : Nomm}
    {str : Straight TM} (hdet : NeedDet (gul := gul) code need) (hdetT : NeedDetT (gul := gul) code need) (hargs : ArgsDet (gul := gul) code need)
    (h : FinBwdX (gul := gul) need code b nm str) : FinBwd (gul := gul) need code b nm str := by
  intro σ O st trace subj vals hO hT hf hx hv hr
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 hr
  have ha' := execEntry_mono (hybL_le (gul := gul) code need O) str st vals trace gul a ha
  exact h (hybL (gul := gul) code need O) st trace subj vals (hybL_exact hO hT hdet hdetT hargs) hf hx hv (by rw [ha']; rfl)

/-- **(BWD) at `mono` `&`, from (BWD) for the exact oracles.** -/
theorem finMonoBwd_of_exact {need : Bell → Option NeedOrd} {code : Bell → Option Nomm} {nm : Nomm}
    {str : Straight TM} (hdet : NeedDet (gul := gul) code need) (hdetT : NeedDetT (gul := gul) code need) (hargs : ArgsDet (gul := gul) code need)
    (h : FinMonoBwdX (gul := gul) need code nm str) : FinMonoBwd (gul := gul) need code nm str := by
  intro σ O st trace subj hO hT hf hr
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 hr
  have ha' := execEntry_mono (hybL_le (gul := gul) code need O) str st [subj] trace gul a ha
  exact h (hybL (gul := gul) code need O) st trace subj (hybL_exact hO hT hdet hdetT hargs) hf (by rw [ha']; rfl)

/-! ## 4. A function with no call -/

/-- **(BWD) of a function whose nomm has no call**, whatever its code: the reference returns. -/
theorem finBwd_noCall {need : Bell → Option NeedOrd} {code : Bell → Option Nomm} {b : Bell} {nm : Nomm}
    (str : Straight TM) (h : noCall nm = true) : FinBwd (gul := (A 0)) need code b nm str := by
  intro σ O st trace subj vals _ _ _ _ _ _
  obtain ⟨m, r, hr⟩ := nommF_noCall code h trace subj
  exact ⟨m, by rw [hr]; rfl⟩

theorem finMonoBwd_noCall {need : Bell → Option NeedOrd} {code : Bell → Option Nomm} {nm : Nomm}
    (str : Straight TM) (h : noCall nm = true) : FinMonoBwd (gul := (A 0)) need code nm str := by
  intro σ O st trace subj _ _ _ _
  obtain ⟨m, r, hr⟩ := nommF_noCall code h trace subj
  exact ⟨m, by rw [hr]; rfl⟩

end Formalization.SkaModel.RunSpec

open Formalization.SkaModel.RunSpec in
#print axioms hybL_exact
open Formalization.SkaModel.RunSpec in
#print axioms finBwd_of_exact
open Formalization.SkaModel.RunSpec in
#print axioms finMonoBwd_of_exact
open Formalization.SkaModel.RunSpec in
#print axioms finBwd_noCall
