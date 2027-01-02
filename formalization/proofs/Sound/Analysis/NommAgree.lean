import proofs.Sound.Analysis.NommSem
import proofs.Sound.Interpreter.MinkTrace

/-!
# A nomm that satisfies the invariant runs as `+mink` runs its formula

`nomm_fwd`: if `Annot lib code P f n`, the table satisfies `CodeOK`, and `x`
is in `P`, then whatever `+mink` returns on `[x f]`, `nommF` returns on `n`
once its fuel is large enough.  `nomm_bwd` is the converse.  Both go by
induction on the fuel and by cases on `Annot`; a direct call is the induction
hypothesis on the callee's nomm, whose annotation `CodeOK` gives.

`Ev F r`: the family `F` of fuelled runs returns `r` from some fuel on.
-/

namespace Formalization
namespace SkaModel

open Nock

/-! ## Eventually -/

def Ev (F : Nat → Option Tone) (r : Tone) : Prop := ∃ m0, ∀ m, m0 ≤ m → F m = some r

theorem Ev.const (r : Tone) : Ev (fun _ => some r) r := ⟨0, fun _ _ => rfl⟩

theorem Ev.succ {F : Nat → Option Tone} {r : Tone} (h : Ev (fun m => F (m + 1)) r) : Ev F r := by
  obtain ⟨m0, h⟩ := h
  refine ⟨m0 + 1, fun m hm => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  exact h k (by omega)

theorem Ev.exists {F : Nat → Option Tone} {r : Tone} (h : Ev F r) : ∃ m, F m = some r := by
  obtain ⟨m0, h⟩ := h
  exact ⟨m0, h m0 (Nat.le_refl _)⟩

theorem ev_tbind {x : Option Tone} {k : Noun → Option Tone} {F : Nat → Option Tone}
    {K : Noun → Nat → Option Tone} {r : Tone}
    (hx : ∀ r', x = some r' → Ev F r')
    (hk : ∀ p r', x = some (Tone.zero p) → k p = some r' → Ev (K p) r')
    (h : tbind x k = some r) : Ev (fun m => tbind (F m) (fun p => K p m)) r := by
  rcases tbind_eq_some h with ⟨p, hp, hkp⟩ | ⟨hx', hnz⟩
  · obtain ⟨m1, h1⟩ := hx _ hp
    obtain ⟨m2, h2⟩ := hk p r hp hkp
    exact ⟨max m1 m2, fun m hm => by show tbind (F m) _ = _; rw [h1 m (by omega)]; exact h2 m (by omega)⟩
  · obtain ⟨m1, h1⟩ := hx _ hx'
    refine ⟨m1, fun m hm => ?_⟩
    show tbind (F m) _ = _
    rw [h1 m hm]
    cases r with
    | zero p => exact absurd rfl (hnz p)
    | one _ => rfl
    | two _ => rfl

theorem Ev.minkF {lib : Lib} {gul : Noun} {n : Nat} {t : Trace} {s f : Noun} {r : Tone}
    (h : minkF lib gul n t s f = some r) : Ev (fun m => minkF lib gul m t s f) r :=
  ⟨n, fun _ hm => minkF_le lib gul hm _ _ _ _ h⟩

theorem mink_nil_of_zero {lib : Lib} {gul : Noun} {n : Nat} {t : Trace} {s f y : Noun}
    (h : minkF lib gul n t s f = some (Tone.zero y)) : minkF lib gul n [] s f = some (Tone.zero y) := by
  rw [minkF_trace] at h
  obtain ⟨r0, h0, he⟩ := Option.map_eq_some_iff.mp h
  cases r0 <;> simp [Tone.app] at he
  subst he; exact h0

theorem mink_t_of_nil_zero {lib : Lib} {gul : Noun} {n : Nat} (t : Trace) {s f y : Noun}
    (h : minkF lib gul n [] s f = some (Tone.zero y)) : minkF lib gul n t s f = some (Tone.zero y) := by
  rw [minkF_trace, h]; rfl

/-! ## Fuel for nomm -/

theorem nommStep_mono (lib : Lib) (gul : Noun) (code : Bell → Option Nomm)
    {go go' : Trace → Noun → Nomm → Option Tone} {mk mk' : Trace → Noun → Noun → Option Tone}
    (hg : ∀ t s n, OptLe (go t s n) (go' t s n)) (hm : ∀ t s f, OptLe (mk t s f) (mk' t s f))
    (t : Trace) (s : Noun) (nm : Nomm) :
    OptLe (nommStep lib gul code go mk t s nm) (nommStep lib gul code go' mk' t s nm) := by
  cases nm with
  | cons p q => exact OptLe.tbind (hg _ _ _) fun _ => OptLe.tbind (hg _ _ _) fun _ => OptLe.refl _
  | n0 _ => exact OptLe.refl _
  | n1 _ => exact OptLe.refl _
  | n2 p q info =>
    cases info with
    | none => exact OptLe.tbind (hg _ _ _) fun _ => OptLe.tbind (hg _ _ _) fun _ => hm _ _ _
    | some i =>
      exact OptLe.tbind (hg _ _ _) fun _ => OptLe.tbind (hg _ _ _) fun _ =>
        OptLe.bind (OptLe.refl _) fun _ => hg _ _ _
  | n3 p => exact OptLe.tbind (hg _ _ _) fun _ => OptLe.refl _
  | n4 p => exact OptLe.tbind (hg _ _ _) fun _ => OptLe.refl _
  | n5 p q => exact OptLe.tbind (hg _ _ _) fun _ => OptLe.tbind (hg _ _ _) fun _ => OptLe.refl _
  | n6 p q r =>
    refine OptLe.tbind (hg _ _ _) fun v => ?_
    split
    · exact hg _ _ _
    · exact hg _ _ _
    · exact OptLe.refl _
  | n7 p q => exact OptLe.tbind (hg _ _ _) fun _ => hg _ _ _
  | n10 a v q =>
    simp only [nommStep]
    split
    · exact OptLe.refl _
    · exact OptLe.tbind (hg _ _ _) fun _ => OptLe.tbind (hg _ _ _) fun _ => OptLe.refl _
  | n11s _ q _ => exact OptLe.tbind (hg _ _ _) fun _ => OptLe.refl _
  | n11d _ h q _ => exact OptLe.tbind (hg _ _ _) fun _ => OptLe.tbind (hg _ _ _) fun _ => OptLe.refl _
  | n12 p q => exact OptLe.tbind (hg _ _ _) fun _ => OptLe.tbind (hg _ _ _) fun _ => OptLe.refl _
  | mean p _ q _ _ => exact OptLe.tbind (hg _ _ _) fun _ => OptLe.tbind (hg _ _ _) fun _ => OptLe.refl _

theorem nommF_succ_le (lib : Lib) (gul : Noun) (code : Bell → Option Nomm) :
    ∀ (n : Nat) (t : Trace) (s : Noun) (nm : Nomm),
      OptLe (nommF lib gul code n t s nm) (nommF lib gul code (n + 1) t s nm)
  | 0, _, _, _ => fun _ h => by simp [nommF] at h
  | n + 1, t, s, nm => nommStep_mono lib gul code (fun t s nm => nommF_succ_le lib gul code n t s nm)
      (fun t s f => minkF_succ lib gul n t s f) t s nm

theorem nommF_le (lib : Lib) (gul : Noun) (code : Bell → Option Nomm) {n m : Nat} (hle : n ≤ m)
    (t : Trace) (s : Noun) (nm : Nomm) :
    OptLe (nommF lib gul code n t s nm) (nommF lib gul code m t s nm) := by
  induction hle with
  | refl => exact OptLe.refl _
  | step _ ih => exact fun r h => nommF_succ_le lib gul code _ t s nm r (ih r h)

theorem Ev.nommF {lib : Lib} {gul : Noun} {code : Bell → Option Nomm} {n : Nat} {t : Trace}
    {s : Noun} {nm : Nomm} {r : Tone} (h : nommF lib gul code n t s nm = some r) :
    Ev (fun m => nommF lib gul code m t s nm) r :=
  ⟨n, fun _ hm => nommF_le lib gul code hm _ _ _ _ h⟩

theorem nommF_succ (lib : Lib) (gul : Noun) (code : Bell → Option Nomm) (n : Nat) :
    nommF lib gul code (n + 1) = nommStep lib gul code (nommF lib gul code n) (minkF lib gul n) :=
  rfl

/-! ## Helpers -/

theorem minkF_slot1' (lib : Lib) (gul : Noun) (k : Nat) (t : Trace) (s : Noun) :
    minkF lib gul (k + 1) t s (slot 1) = some (Tone.zero s) := by
  simp [minkF_succ_eq, minkStep]

theorem minkF_slot (lib : Lib) (gul : Noun) (k : Nat) (t : Trace) (s : Noun) (axis : Nat) :
    minkF lib gul (k + 1) t s (slot axis) =
      (match slot? axis s with | none => some (Tone.two t) | some p => some (Tone.zero p)) := by
  rw [minkF_succ_eq]; simp only [minkStep]; cases slot? axis s <;> rfl

theorem minkF_invoke (lib : Lib) (gul : Noun) (k : Nat) (t : Trace) (core : Noun) (axis : Nat) :
    minkF lib gul (k + 2) t core (n3 (A 2) (slot 1) (slot axis)) =
      (match slot? axis core with
        | none => some (Tone.two t)
        | some arm => minkF lib gul (k + 1) t core arm) := by
  rw [minkF_succ_eq]; simp only [minkStep]
  rw [minkF_slot1', tbind_zero, minkF_slot]
  cases slot? axis core <;> rfl

theorem nommF_n0 (lib : Lib) (gul : Noun) (code : Bell → Option Nomm) (m : Nat) (t : Trace)
    (s : Noun) (axis : Nat) :
    nommF lib gul code (m + 1) t s (Nomm.n0 axis) =
      (match slot? axis s with | none => some (Tone.two t) | some p => some (Tone.zero p)) := by
  simp only [nommF_succ, nommStep]; cases slot? axis s <;> rfl

theorem img_of {lib : Lib} {P : Noun → Prop} {x b y gul : Noun} {n : Nat} {t : Trace}
    (hP : P x) (h : minkF lib gul n t x b = some (Tone.zero y)) : Img lib P b y :=
  ⟨x, gul, hP, n, mink_nil_of_zero h⟩

theorem mink_det_zero {lib : Lib} {gul : Noun} {n : Nat} {t : Trace} {x c g : Noun} {r : Tone}
    (htot : Mink lib gul [] x c (Tone.zero g)) (h : minkF lib gul n t x c = some r) :
    r = Tone.zero g := by
  obtain ⟨n0, h0⟩ := htot
  exact minkF_det lib gul h (mink_t_of_nil_zero t h0)

theorem tbind_nonzero' {x : Tone} (h : ∀ p, x ≠ Tone.zero p) (k : Noun → Option Tone) :
    tbind (some x) k = some x := by
  cases x with
  | zero p => exact absurd rfl (h p)
  | one _ => rfl
  | two _ => rfl

theorem nommF_cons_n0 (lib : Lib) (gul : Noun) (code : Bell → Option Nomm) (k : Nat) (t : Trace)
    (x : Noun) (p : Nomm) :
    nommF lib gul code (k + 2) t x (Nomm.cons p (Nomm.n0 1)) =
      tbind (nommF lib gul code (k + 1) t x p) (fun a => some (Tone.zero (C a x))) := by
  rw [nommF_succ]
  simp only [nommStep]
  rw [nommF_n0]
  simp

theorem nommF_cons (lib : Lib) (gul : Noun) (code : Bell → Option Nomm) (k : Nat) (t : Trace)
    (x : Noun) (p q : Nomm) :
    nommF lib gul code (k + 1) t x (Nomm.cons p q) =
      tbind (nommF lib gul code k t x p) fun a =>
        tbind (nommF lib gul code k t x q) fun b => some (Tone.zero (C a b)) := rfl

/-- **The nomm of a fold that keeps its operands**, run by any of the semantics of nomm: what its operands decide. -/
theorem ev_keep {F G H : Nat → Option Tone} {v : Noun} {r : Tone}
    (hH : ∀ m, H (m + 1) = tbind (tbind (F m) fun a => tbind (G m) fun b => some (Tone.zero (C a b)))
      fun _ => some (Tone.zero v))
    (h : Ev (fun m => tbind (F m) fun _ => tbind (G m) fun _ => some (Tone.zero v)) r) : Ev H r := by
  obtain ⟨m0, h⟩ := h
  refine ⟨m0 + 1, fun m hm => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have := h k (by omega)
  rw [hH, ← this]
  show _ = tbind (F k) _
  cases F k with
  | none => rfl
  | some a =>
    cases a with
    | zero a =>
      cases G k with
      | none => rfl
      | some b => cases b <;> rfl
    | _ => rfl

/-- What the nomm of a fold that keeps its operands returns, its operands decide. -/
theorem nommF_keep_inv {lib : Lib} {gul : Noun} {code : Bell → Option Nomm} {m : Nat} {t : Trace} {x v : Noun}
    {p q : Nomm} {r : Tone} (h : nommF lib gul code (m + 1) t x (Nomm.n7 (Nomm.cons p q) (Nomm.n1 v)) = some r) :
    (tbind (nommF lib gul code m t x p) fun _ => tbind (nommF lib gul code m t x q) fun _ =>
      some (Tone.zero v)) = some r := by
  cases m with
  | zero => cases h
  | succ m =>
    have h : tbind (tbind (nommF lib gul code m t x p) fun a => tbind (nommF lib gul code m t x q) fun b =>
      some (Tone.zero (C a b))) (fun _ => some (Tone.zero v)) = some r := h
    cases hp : nommF lib gul code m t x p with
    | none => rw [hp] at h; cases h
    | some a =>
      rw [nommF_succ_le lib gul code m _ _ _ _ hp]
      rw [hp] at h
      cases a with
      | zero a =>
        simp only [tbind_zero] at h ⊢
        cases hq : nommF lib gul code m t x q with
        | none => rw [hq] at h; cases h
        | some b =>
          rw [nommF_succ_le lib gul code m _ _ _ _ hq]
          rw [hq] at h
          cases b <;> exact h
      | _ => exact h

theorem nommF_n1 (lib : Lib) (gul : Noun) (code : Bell → Option Nomm) (k : Nat) (t : Trace)
    (x v : Noun) : nommF lib gul code (k + 1) t x (Nomm.n1 v) = some (Tone.zero v) := rfl

/-- A formula that returns `v` from any trace, from a run of the empty one. -/
theorem Ev.of_mink_nil {lib : Lib} {gul : Noun} {t : Trace} {x f v : Noun}
    (h : Mink lib gul [] x f (Tone.zero v)) :
    Ev (fun n => minkStep lib gul (SkaModel.minkF lib gul n) t x f) (Tone.zero v) := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨m0, e0⟩ := Ev.minkF (mink_t_of_nil_zero t hk)
  refine ⟨m0, fun n hn => ?_⟩
  have e : SkaModel.minkF lib gul (n + 1) t x f = some (Tone.zero v) := e0 (n + 1) (by omega)
  rw [minkF_succ_eq] at e
  exact e

theorem tbind_zero_id (x : Option Tone) : tbind x (fun p => some (Tone.zero p)) = x := by
  match x with
  | none => rfl
  | some (Tone.zero _) => rfl
  | some (Tone.one _) => rfl
  | some (Tone.two _) => rfl

/-- `%$` (`0`) is not a tag that leaves a frame. -/
theorem stopTag_zero : stopTag 0 = false := by decide

/-- **A hint whose tag is a cell runs as under the tag `%$`**: `+mink`
computes the clue, drops it and runs the hinted formula, with no frame,
at every fuel and from every trace. -/
theorem minkF_ctag (lib : Lib) (gul : Noun) (n : Nat) (t : Trace) (s x y h f : Noun) :
    minkF lib gul n t s (n3 (A 11) (C (C x y) h) f) = minkF lib gul n t s (n3 (A 11) (C (A 0) h) f) := by
  cases n with
  | zero => rfl
  | succ n => simp only [minkF_succ_eq, minkStep, stopTag_zero, Bool.false_eq_true, ite_false]

/-- A call `[2 b c]` that `+mink` runs with fuel `n + 1`, from the
induction hypothesis at fuel `n`: by cases on its annotation. -/
theorem two_fwd (lib : Lib) (gul : Noun) (code : Bell → Option Nomm) (hc : CodeOK lib code)
    (n : Nat)
    (IH : ∀ {P f nm t x r}, Annot lib code P f nm → P x → minkF lib gul n t x f = some r →
      Ev (fun m => nommF lib gul code m t x nm) r)
    {P : Noun → Prop} {b c : Noun} {nm : Nomm} {t : Trace} {x : Noun} {r : Tone}
    (hA : Annot lib code P (n3 (A 2) b c) nm) (hP : P x)
    (hrun : minkF lib gul (n + 1) t x (n3 (A 2) b c) = some r) :
    Ev (fun m => nommF lib gul code m t x nm) r := by
  have hrun' := hrun
  rw [minkF_succ_eq] at hrun'
  simp only [minkStep] at hrun'
  apply Ev.succ
  simp only [nommF_succ]
  cases hA with
  | indirect hp hq =>
    simp only [nommStep]
    exact ev_tbind (fun _ e1 => IH hp hP e1) (fun _ _ _ e1 => ev_tbind (fun _ e2 => IH hq hP e2)
      (fun _ _ _ e3 => Ev.minkF e3) e1) hrun'
  | direct hp hq hcode hy hg _hka =>
    rename_i p' q' bl k ka nb
    simp only [nommStep]
    refine ev_tbind (fun _ e1 => IH hp hP e1) (fun y _ hxy e1 => ev_tbind (fun _ e2 => IH hq hP e2)
      (fun g r2 hxg e2 => ?_) e1) hrun'
    have hgf := hg x gul g hP ⟨_, mink_nil_of_zero hxg⟩
    have hfit := hy x gul y hP ⟨_, mink_nil_of_zero hxy⟩
    subst hgf
    simp only [hcode, Option.bind_some]
    exact IH (hc bl nb hcode) hfit e2
  | foldKeep hp hq hg hv _ =>
    refine ev_keep (fun _ => rfl) (ev_tbind (fun _ e1 => IH hp hP e1) (fun y _ hxy e1 =>
      ev_tbind (fun _ e2 => IH hq hP e2) (fun g r3 hxg e3 => ?_) e1) hrun')
    cases hg x gul g hP ⟨_, mink_nil_of_zero hxg⟩
    cases mink_det_zero (hv y gul (img_of hP hxy)) e3
    exact Ev.const _
  | inline hp htot hq _hfs =>
    rename_i g p' q'
    simp only [nommStep]
    refine ev_tbind (fun _ e1 => IH hp hP e1) (fun y r2 hxy e1 => ?_) hrun'
    rcases tbind_eq_some e1 with ⟨g', hg', e2⟩ | ⟨hrc, hnz⟩
    · have := mink_det_zero (htot x gul hP) hg'
      cases this
      exact IH hq (img_of hP hxy) e2
    · exact absurd (mink_det_zero (htot x gul hP) hrc) (hnz g)
  | bare hb => simp [isBare] at hb
  | crash hcr =>
    obtain ⟨k, hk⟩ := hcr gul t x
    have := minkF_det lib gul hrun hk
    subst this
    refine ⟨0, fun _ _ => ?_⟩
    simp only [nommStep]
    rfl
  | fold hv _hfs =>
    cases mink_det_zero (hv x gul hP) hrun
    exact ⟨0, fun _ _ => rfl⟩
  | bareLit hb => simp [isBare] at hb

/-! ## The forward direction -/

/-- **What `+mink` returns on a formula, its nomm returns.** -/
theorem nomm_fwd (lib : Lib) (gul : Noun) (code : Bell → Option Nomm) (hc : CodeOK lib code) :
    ∀ n P f nm t x r, Annot lib code P f nm → P x → minkF lib gul n t x f = some r →
      Ev (fun m => nommF lib gul code m t x nm) r := by
  intro n
  induction n with
  | zero => intro P f nm t x r _ _ h; simp [minkF] at h
  | succ n ih =>
  intro P f nm t x r hA hP h
  have IH : ∀ {P f nm t x r}, Annot lib code P f nm → P x → minkF lib gul n t x f = some r →
      Ev (fun m => nommF lib gul code m t x nm) r := fun hA hP h => ih _ _ _ _ _ _ hA hP h
  have h0 := h
  rw [minkF_succ_eq] at h
  apply Ev.succ
  simp only [nommF_succ]
  cases hA with
  | cons hA1 hA2 =>
    simp only [minkStep] at h
    simp only [nommStep]
    exact ev_tbind (fun _ h1 => IH hA1 hP h1) (fun _ _ _ h1 => ev_tbind (fun _ h2 => IH hA2 hP h2)
      (fun _ _ _ h3 => by cases h3; exact Ev.const _) h1) h
  | @n0 _ axis =>
    simp only [minkStep] at h
    refine ⟨0, fun _ _ => ?_⟩
    simp only [nommStep]
    cases hs : slot? axis x <;> simp only [hs] at h ⊢ <;> exact h
  | n1 =>
    simp only [minkStep] at h
    exact ⟨0, fun _ _ => h⟩
  | indirect hA1 hA2 =>
    simp only [minkStep] at h
    simp only [nommStep]
    exact ev_tbind (fun _ h1 => IH hA1 hP h1) (fun _ _ _ h1 => ev_tbind (fun _ h2 => IH hA2 hP h2)
      (fun _ _ _ h3 => Ev.minkF h3) h1) h
  | direct hA1 hA2 hcode hy hg _hka =>
    rename_i b c p q bl k ka nb
    simp only [minkStep] at h
    simp only [nommStep]
    refine ev_tbind (fun _ h1 => IH hA1 hP h1) (fun y _ hxy h1 => ev_tbind (fun _ h2 => IH hA2 hP h2)
      (fun g r2 hxg h2 => ?_) h1) h
    have hgf := hg x gul g hP ⟨n, mink_nil_of_zero hxg⟩
    have hfit := hy x gul y hP ⟨n, mink_nil_of_zero hxy⟩
    subst hgf
    simp only [hcode, Option.bind_some]
    exact IH (hc bl nb hcode) hfit h2
  | foldKeep hp hq hg hv _ =>
    simp only [minkStep] at h
    refine ev_keep (fun _ => rfl) (ev_tbind (fun _ e1 => IH hp hP e1) (fun y _ hxy e1 =>
      ev_tbind (fun _ e2 => IH hq hP e2) (fun g r3 hxg e3 => ?_) e1) h)
    cases hg x gul g hP ⟨_, mink_nil_of_zero hxg⟩
    cases mink_det_zero (hv y gul (img_of hP hxy)) e3
    exact Ev.const _
  | inline hA1 htot hA2 _hfs =>
    rename_i b c g p q
    simp only [minkStep] at h
    simp only [nommStep]
    refine ev_tbind (fun _ h1 => IH hA1 hP h1) (fun y r1 hxy h1 => ?_) h
    rcases tbind_eq_some h1 with ⟨g', hg', h2⟩ | ⟨hrc, hnz⟩
    · have := mink_det_zero (htot x gul hP) hg'
      cases this
      exact IH hA2 (img_of hP hxy) h2
    · exact absurd (mink_det_zero (htot x gul hP) hrc) (hnz g)
  | n3 hA1 =>
    simp only [minkStep] at h
    simp only [nommStep]
    exact ev_tbind (fun _ h1 => IH hA1 hP h1) (fun _ _ _ h1 => by cases h1; exact Ev.const _) h
  | n4 hA1 =>
    simp only [minkStep] at h
    simp only [nommStep]
    refine ev_tbind (fun _ h1 => IH hA1 hP h1) (fun v _ _ h1 => ⟨0, fun _ _ => ?_⟩) h
    cases v <;> exact h1
  | n5 hA1 hA2 =>
    simp only [minkStep] at h
    simp only [nommStep]
    exact ev_tbind (fun _ h1 => IH hA1 hP h1) (fun _ _ _ h1 => ev_tbind (fun _ h2 => IH hA2 hP h2)
      (fun _ _ _ h3 => by cases h3; exact Ev.const _) h1) h
  | n6 hA1 hA2 hA3 =>
    simp only [minkStep] at h
    simp only [nommStep]
    refine ev_tbind (fun _ h1 => IH hA1 hP h1) (fun v _ _ h1 => ?_) h
    match v, h1 with
    | Noun.cell _ _, h1 => exact ⟨0, fun _ _ => h1⟩
    | Noun.atom 0, h1 => exact IH hA2 hP h1
    | Noun.atom 1, h1 => exact IH hA3 hP h1
    | Noun.atom (k + 2), h1 => exact ⟨0, fun _ _ => h1⟩
  | n7 hA1 hA2 =>
    simp only [minkStep] at h
    simp only [nommStep]
    exact ev_tbind (fun _ h1 => IH hA1 hP h1) (fun _ _ hxy h1 => IH hA2 (img_of hP hxy) h1) h
  | n8 hA1 hA2 =>
    rename_i b c p q
    simp only [minkStep] at h
    simp only [nommStep]
    rcases tbind_eq_some h with ⟨y, hy, h1⟩ | ⟨hb, hnz⟩
    · obtain ⟨m1, e1⟩ := IH hA1 hP hy
      obtain ⟨m2, e2⟩ := IH hA2 ⟨x, y, gul, hP, ⟨n, mink_nil_of_zero hy⟩, rfl⟩ h1
      refine ⟨m1 + m2 + 2, fun m hm => ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
      show tbind _ _ = _
      have e1' : nommF lib gul code (k + 1) t x p = some (Tone.zero y) := e1 (k + 1) (by omega)
      rw [nommF_cons_n0, e1', tbind_zero, tbind_zero]
      exact e2 (k + 2) (by omega)
    · obtain ⟨m1, e1⟩ := IH hA1 hP hb
      refine ⟨m1 + 2, fun m hm => ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
      show tbind _ _ = _
      have e1' : nommF lib gul code (k + 1) t x p = some r := e1 (k + 1) (by omega)
      rw [nommF_cons_n0, e1', tbind_nonzero' hnz, tbind_nonzero' hnz]
  | n9 hA1 hA2 =>
    rename_i axis c q rr
    simp only [minkStep] at h
    simp only [nommStep]
    refine ev_tbind (fun _ h1 => IH hA1 hP h1) (fun core r1 hxc h1 => ?_) h
    have hQ : Img lib P c core := img_of hP hxc
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := by
      cases n with
      | zero => simp [minkF] at hxc
      | succ n' => exact ⟨n', rfl⟩
    have hrun : minkF lib gul (n' + 2) t core (n3 (A 2) (slot 1) (slot axis)) = some r1 := by
      rw [minkF_invoke]
      cases hs : slot? axis core <;> simp only [hs] at h1 ⊢ <;> exact h1
    exact two_fwd lib gul code hc (n' + 1) IH hA2 hQ hrun
  | bare hb =>
    refine ⟨n + 2, fun m hm => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp only [nommStep]
    rw [nommF_n0]
    simp only [slot?_one, tbind_zero]
    rw [show nommF lib gul code (k + 1) t x (Nomm.n1 f) = some (Tone.zero f) from rfl, tbind_zero]
    exact minkF_le lib gul (by omega) _ _ _ _ h0
  | @memo _ hh f' nm' htot hA1 _hfs =>
    have hst : stopTag Tag.memo = false := by decide
    simp only [minkStep, hst, Bool.false_eq_true, ite_false] at h
    have hf : minkF lib gul n t x f' = some r := by
      rcases tbind_eq_some h with ⟨_, _, h1⟩ | ⟨hh', hnz⟩
      · rw [tbind_zero_id] at h1; exact h1
      · obtain ⟨c0, hc0⟩ := htot x gul hP
        exact absurd (mink_det_zero hc0 hh') (hnz c0)
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := by
      cases n with
      | zero => simp [minkF] at hf
      | succ n' => exact ⟨n', rfl⟩
    have hrun : minkF lib gul (n' + 2) t x (n3 (A 2) (slot 1) (quote f')) = some r := by
      rw [minkF_succ_eq]; simp only [minkStep]
      rw [minkF_slot1', tbind_zero,
        show minkF lib gul (n' + 1) t x (quote f') = some (Tone.zero f') from rfl, tbind_zero]
      exact hf
    obtain ⟨m0, e0⟩ := two_fwd lib gul code hc (n' + 1) IH hA1 hP hrun
    exact ⟨m0, fun m hm => e0 (m + 1) (by omega)⟩
  | n10 hax hA1 hA2 =>
    simp only [minkStep, hax, ite_false] at h
    simp only [nommStep, hax, ite_false]
    refine ev_tbind (fun _ h1 => IH hA2 hP h1) (fun _ _ _ h1 => ev_tbind (fun _ h2 => IH hA1 hP h2)
      (fun _ _ _ h3 => ⟨0, fun _ _ => ?_⟩) h1) h
    split at h3 <;> simp_all
  | n11s hA1 =>
    simp only [minkStep] at h
    simp only [nommStep]
    exact ev_tbind (fun _ h1 => IH hA1 hP h1) (fun _ _ _ h1 => by cases h1; exact Ev.const _) h
  | n11d hA1 hA2 =>
    simp only [minkStep] at h
    simp only [nommStep]
    exact ev_tbind (fun _ h1 => IH hA1 hP h1) (fun _ _ _ h1 => ev_tbind (fun _ h2 => IH hA2 hP h2)
      (fun _ _ _ h3 => by cases h3; exact Ev.const _) h1) h
  | n11c hA1 hA2 =>
    simp only [minkStep] at h
    simp only [nommStep, stopTag_zero, Bool.false_eq_true, ite_false]
    exact ev_tbind (fun _ h1 => IH hA1 hP h1) (fun _ _ _ h1 => ev_tbind (fun _ h2 => IH hA2 hP h2)
      (fun _ _ _ h3 => by cases h3; exact Ev.const _) h1) h
  | mean hA1 hA2 =>
    have hst : stopTag Tag.mean = true := by decide
    simp only [minkStep, hst, ite_true] at h
    simp only [nommStep]
    exact ev_tbind (fun _ h1 => IH hA1 hP h1) (fun _ _ _ h1 => ev_tbind (fun _ h2 => IH hA2 hP h2)
      (fun _ _ _ h3 => by cases h3; exact Ev.const _) h1) h
  | n12 hA1 hA2 =>
    simp only [minkStep] at h
    simp only [nommStep]
    refine ev_tbind (fun _ h1 => IH hA1 hP h1) (fun _ _ _ h1 => ev_tbind (fun _ h2 => IH hA2 hP h2)
      (fun _ _ _ h3 => ⟨0, fun _ _ => ?_⟩) h1) h
    split at h3
    · simp_all
    · rw [ite_eq_right (by assumption)]
      cases hsl : lib.slam gul _ <;> simp only [hsl, Option.bind_none, Option.bind_some] at h3 ⊢
      · exact h3
      · rename_i res
        cases hd : scryDecode res <;> simp only [hd, Option.bind_none, Option.bind_some] at h3 ⊢
        · exact h3
        · rename_i d; cases d <;> exact h3
  | crash hcr =>
    obtain ⟨k, hk⟩ := hcr gul t x
    have := minkF_det lib gul h0 hk
    subst this
    refine ⟨0, fun _ _ => ?_⟩
    simp only [nommStep]
    rfl
  | fold hv _hfs =>
    cases mink_det_zero (hv x gul hP) h0
    exact ⟨0, fun _ _ => rfl⟩
  | six0 hb hA2 _hfs =>
    simp only [minkStep] at h
    show Ev (fun m => nommF lib gul code (m + 1) t x _) r
    rcases tbind_eq_some h with ⟨v, hv, h1⟩ | ⟨hv, hnz⟩
    · cases mink_det_zero (hb x gul hP) hv
      obtain ⟨m0, e⟩ := IH hA2 hP h1
      exact ⟨m0, fun m hm => e (m + 1) (by omega)⟩
    · exact absurd (mink_det_zero (hb x gul hP) hv) (hnz _)
  | six1 hb hA2 _hfs =>
    simp only [minkStep] at h
    show Ev (fun m => nommF lib gul code (m + 1) t x _) r
    rcases tbind_eq_some h with ⟨v, hv, h1⟩ | ⟨hv, hnz⟩
    · cases mink_det_zero (hb x gul hP) hv
      obtain ⟨m0, e⟩ := IH hA2 hP h1
      exact ⟨m0, fun m hm => e (m + 1) (by omega)⟩
    · exact absurd (mink_det_zero (hb x gul hP) hv) (hnz _)
  | n8g hA1 hA2 hA3 =>
    rename_i b c p r' q
    simp only [minkStep] at h
    simp only [nommStep]
    rcases tbind_eq_some h with ⟨y, hy, h1⟩ | ⟨hb, hnz⟩
    · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := by
        cases n with
        | zero => simp [minkF] at hy
        | succ n' => exact ⟨n', rfl⟩
      obtain ⟨m1, e1⟩ := IH hA1 hP hy
      obtain ⟨m3, e3⟩ := IH hA2 hP (minkF_slot1' lib gul n' t x)
      obtain ⟨m2, e2⟩ := IH hA3 ⟨x, y, gul, hP, ⟨_, mink_nil_of_zero hy⟩, rfl⟩ h1
      refine ⟨m1 + m2 + m3 + 1, fun m hm => ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      show tbind (nommF lib gul code (k + 1) t x (Nomm.cons p r')) _ = _
      have e1' : nommF lib gul code k t x p = some (Tone.zero y) := e1 k (by omega)
      have e3' : nommF lib gul code k t x r' = some (Tone.zero x) := e3 k (by omega)
      rw [nommF_cons, e1', tbind_zero, e3', tbind_zero, tbind_zero]
      exact e2 (k + 1) (by omega)
    · obtain ⟨m1, e1⟩ := IH hA1 hP hb
      refine ⟨m1 + 1, fun m hm => ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      show tbind (nommF lib gul code (k + 1) t x (Nomm.cons p r')) _ = _
      have e1' : nommF lib gul code k t x p = some r := e1 k (by omega)
      rw [nommF_cons, e1', tbind_nonzero' hnz, tbind_nonzero' hnz]
  | n8l hb hA =>
    rename_i b c y d q
    simp only [minkStep] at h
    simp only [nommStep]
    obtain ⟨hby, rfl⟩ := hb x gul hP
    rcases tbind_eq_some h with ⟨y', hy', h1⟩ | ⟨hb', hnz⟩
    · cases mink_det_zero hby hy'
      obtain ⟨m2, e2⟩ := IH hA ⟨x, y, gul, hP, hby, rfl⟩ h1
      refine ⟨m2 + 1, fun m hm => ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      show tbind (nommF lib gul code (k + 1) t x (Nomm.n1 _)) _ = _
      rw [nommF_n1, tbind_zero]
      exact e2 (k + 1) (by omega)
    · exact absurd (mink_det_zero hby hb') (hnz _)
  | bareLit hb hd =>
    obtain rfl := hd x hP
    refine ⟨n + 2, fun m hm => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp only [nommStep]
    rw [nommF_n1, tbind_zero, nommF_n1, tbind_zero]
    exact minkF_le lib gul (by omega) _ _ _ _ h0

/-! ## The backward direction -/

theorem Ev.mink_nil {lib : Lib} {gul : Noun} {t : Trace} {x b y : Noun}
    (h : Ev (fun n => SkaModel.minkF lib gul n t x b) (Tone.zero y)) :
    Mink lib gul [] x b (Tone.zero y) := by
  obtain ⟨n, hn⟩ := h.exists
  exact ⟨n, mink_nil_of_zero hn⟩

theorem nommF_cons_n0_inv {lib : Lib} {gul : Noun} {code : Bell → Option Nomm} {m : Nat}
    {t : Trace} {x : Noun} {p : Nomm} {r : Tone}
    (h : nommF lib gul code m t x (Nomm.cons p (Nomm.n0 1)) = some r) :
    (∃ y, nommF lib gul code m t x p = some (Tone.zero y) ∧ r = Tone.zero (C y x)) ∨
      (nommF lib gul code m t x p = some r ∧ ∀ p', r ≠ Tone.zero p') := by
  match m, h with
  | 0, h => simp [nommF] at h
  | 1, h =>
    simp only [nommF_succ, nommStep] at h
    rcases tbind_eq_some h with ⟨a, ha, h1⟩ | ⟨ha, hnz⟩
    · simp [nommF] at h1
    · exact Or.inr ⟨nommF_succ_le lib gul code 0 t x p r ha, hnz⟩
  | k + 2, h =>
    rw [nommF_cons_n0] at h
    rcases tbind_eq_some h with ⟨a, ha, h1⟩ | ⟨ha, hnz⟩
    · cases h1
      exact Or.inl ⟨a, nommF_succ_le lib gul code _ t x p _ ha, rfl⟩
    · exact Or.inr ⟨nommF_succ_le lib gul code _ t x p r ha, hnz⟩

/-- A call `[2 b c]` whose nomm runs with fuel `m + 1`, from the induction
hypothesis at fuel `m`: by cases on its annotation. -/
theorem two_bwd (lib : Lib) (gul : Noun) (code : Bell → Option Nomm) (hc : CodeOK lib code)
    (m : Nat)
    (IH : ∀ {P f nm t x r}, Annot lib code P f nm → P x → nommF lib gul code m t x nm = some r →
      Ev (fun n => minkF lib gul n t x f) r)
    {P : Noun → Prop} {b c : Noun} {nm : Nomm} {t : Trace} {x : Noun} {r : Tone}
    (hA : Annot lib code P (n3 (A 2) b c) nm) (hP : P x)
    (h0 : nommF lib gul code (m + 1) t x nm = some r) :
    Ev (fun n => minkF lib gul n t x (n3 (A 2) b c)) r := by
  have h := h0
  rw [nommF_succ] at h
  apply Ev.succ
  simp only [minkF_succ_eq]
  cases hA with
  | indirect hA1 hA2 =>
    simp only [nommStep] at h
    simp only [minkStep]
    exact ev_tbind (fun _ h1 => IH hA1 hP h1) (fun _ _ _ h1 => ev_tbind (fun _ h2 => IH hA2 hP h2)
      (fun _ _ _ h3 => Ev.minkF h3) h1) h
  | direct hA1 hA2 hcode hy hg _hka =>
    rename_i p q bl k ka nb
    simp only [nommStep] at h
    simp only [minkStep]
    refine ev_tbind (fun _ h1 => IH hA1 hP h1) (fun y _ hxy h1 => ev_tbind (fun _ h2 => IH hA2 hP h2)
      (fun g r2 hxg h2 => ?_) h1) h
    have hgf := hg x gul g hP (IH hA2 hP hxg).mink_nil
    have hfit := hy x gul y hP (IH hA1 hP hxy).mink_nil
    subst hgf
    simp only [hcode, Option.bind_some] at h2
    exact IH (hc bl nb hcode) hfit h2
  | foldKeep hA1 hA2 hg hv _ =>
    rename_i g p q v
    simp only [minkStep]
    refine ev_tbind (fun _ h1 => IH hA1 hP h1) (fun y _ hxy h1 => ev_tbind (fun _ h2 => IH hA2 hP h2)
      (fun g' r2 hxg h2 => ?_) h1) (nommF_keep_inv h0)
    cases hg x gul g' hP (IH hA2 hP hxg).mink_nil
    cases h2
    obtain ⟨k, hk⟩ := hv y gul ⟨x, gul, hP, (IH hA1 hP hxy).mink_nil⟩
    exact Ev.minkF (mink_t_of_nil_zero t hk)
  | inline hA1 htot hA2 _hfs =>
    rename_i g p q
    simp only [nommStep] at h
    simp only [minkStep]
    refine ev_tbind (fun _ h1 => IH hA1 hP h1) (fun y r1 hxy h1 => ?_) h
    have hy := (IH hA1 hP hxy).mink_nil
    obtain ⟨m2, e2⟩ := IH hA2 ⟨x, gul, hP, hy⟩ h1
    obtain ⟨n0, hn0⟩ := htot x gul hP
    refine ⟨max m2 n0, fun n hn => ?_⟩
    have ec : minkF lib gul n t x c = some (Tone.zero g) :=
      minkF_le lib gul (show n0 ≤ n by omega) _ _ _ _ (mink_t_of_nil_zero t hn0)
    have ey : minkF lib gul n t y g = some r1 := e2 n (by omega)
    show tbind _ _ = _
    rw [ec, tbind_zero]; exact ey
  | bare hb => simp [isBare] at hb
  | crash hcr =>
    simp only [nommStep] at h
    rw [show slot? 0 x = none from rfl] at h
    simp only [Option.some.injEq] at h
    subst h
    obtain ⟨k, hk⟩ := hcr gul t x
    obtain ⟨m0, e0⟩ := Ev.minkF hk
    refine ⟨m0, fun n hn => ?_⟩
    have e : minkF lib gul (n + 1) t x (n3 (A 2) b c) = some (Tone.two t) := e0 (n + 1) (by omega)
    rw [minkF_succ_eq] at e
    exact e
  | fold hv _hfs =>
    simp only [nommStep, Option.some.injEq] at h
    subst h
    exact Ev.of_mink_nil (hv x gul hP)
  | bareLit hb => simp [isBare] at hb

/-- **What a nomm returns, `+mink` returns on its formula.** -/
theorem nomm_bwd (lib : Lib) (gul : Noun) (code : Bell → Option Nomm) (hc : CodeOK lib code) :
    ∀ m P f nm t x r, Annot lib code P f nm → P x → nommF lib gul code m t x nm = some r →
      Ev (fun n => minkF lib gul n t x f) r := by
  intro m
  induction m with
  | zero => intro P f nm t x r _ _ h; simp [nommF] at h
  | succ m ih =>
  have IH : ∀ {P f nm t x r}, Annot lib code P f nm → P x → nommF lib gul code m t x nm = some r →
      Ev (fun n => minkF lib gul n t x f) r := fun hA hP h => ih _ _ _ _ _ _ hA hP h
  intro P f nm t x r hA
  induction hA generalizing t x r with
  | cons hA1 hA2 _ih1 _ih2 =>
    intro hP h; have h0 := h; rw [nommF_succ] at h; apply Ev.succ; simp only [minkF_succ_eq]
    simp only [nommStep] at h
    simp only [minkStep]
    exact ev_tbind (fun _ h1 => IH hA1 hP h1) (fun _ _ _ h1 => ev_tbind (fun _ h2 => IH hA2 hP h2)
      (fun _ _ _ h3 => by cases h3; exact Ev.const _) h1) h
  | @n0 _ axis =>
    intro hP h; have h0 := h; rw [nommF_succ] at h; apply Ev.succ; simp only [minkF_succ_eq]
    simp only [nommStep] at h
    refine ⟨0, fun _ _ => ?_⟩
    simp only [minkStep]
    cases hs : slot? axis x <;> simp only [hs] at h ⊢ <;> exact h
  | n1 =>
    intro hP h; have h0 := h; rw [nommF_succ] at h; apply Ev.succ; simp only [minkF_succ_eq]
    simp only [nommStep] at h
    exact ⟨0, fun _ _ => h⟩
  | indirect hA1 hA2 _ih1 _ih2 =>
    intro hP h; have h0 := h; rw [nommF_succ] at h; apply Ev.succ; simp only [minkF_succ_eq]
    simp only [nommStep] at h
    simp only [minkStep]
    exact ev_tbind (fun _ h1 => IH hA1 hP h1) (fun _ _ _ h1 => ev_tbind (fun _ h2 => IH hA2 hP h2)
      (fun _ _ _ h3 => Ev.minkF h3) h1) h
  | direct hA1 hA2 hcode hy hg _hka _ih1 _ih2 =>
    intro hP h; have h0 := h; rw [nommF_succ] at h; apply Ev.succ; simp only [minkF_succ_eq]
    rename_i b c p q bl k ka nb
    simp only [nommStep] at h
    simp only [minkStep]
    refine ev_tbind (fun _ h1 => IH hA1 hP h1) (fun y _ hxy h1 => ev_tbind (fun _ h2 => IH hA2 hP h2)
      (fun g r2 hxg h2 => ?_) h1) h
    have hgf := hg x gul g hP (IH hA2 hP hxg).mink_nil
    have hfit := hy x gul y hP (IH hA1 hP hxy).mink_nil
    subst hgf
    simp only [hcode, Option.bind_some] at h2
    exact IH (hc bl nb hcode) hfit h2
  | foldKeep hA1 hA2 hg hv _ _ih1 _ih2 =>
    intro hP h; have h0 := h; rw [nommF_succ] at h; apply Ev.succ; simp only [minkF_succ_eq]
    rename_i b c g p q v
    simp only [minkStep]
    refine ev_tbind (fun _ h1 => IH hA1 hP h1) (fun y _ hxy h1 => ev_tbind (fun _ h2 => IH hA2 hP h2)
      (fun g' r2 hxg h2 => ?_) h1) (nommF_keep_inv h0)
    cases hg x gul g' hP (IH hA2 hP hxg).mink_nil
    cases h2
    obtain ⟨k, hk⟩ := hv y gul ⟨x, gul, hP, (IH hA1 hP hxy).mink_nil⟩
    exact Ev.minkF (mink_t_of_nil_zero t hk)
  | inline hA1 htot hA2 _hfs _ih1 _ih2 =>
    intro hP h; have h0 := h; rw [nommF_succ] at h; apply Ev.succ; simp only [minkF_succ_eq]
    rename_i b c g p q
    simp only [nommStep] at h
    simp only [minkStep]
    refine ev_tbind (fun _ h1 => IH hA1 hP h1) (fun y r1 hxy h1 => ?_) h
    have hy := (IH hA1 hP hxy).mink_nil
    obtain ⟨m2, e2⟩ := IH hA2 ⟨x, gul, hP, hy⟩ h1
    obtain ⟨n0, hn0⟩ := htot x gul hP
    refine ⟨max m2 n0, fun n hn => ?_⟩
    have ec : minkF lib gul n t x c = some (Tone.zero g) :=
      minkF_le lib gul (show n0 ≤ n by omega) _ _ _ _ (mink_t_of_nil_zero t hn0)
    have ey : minkF lib gul n t y g = some r1 := e2 n (by omega)
    show tbind _ _ = _
    rw [ec, tbind_zero]; exact ey
  | n3 hA1 _ih1 =>
    intro hP h; have h0 := h; rw [nommF_succ] at h; apply Ev.succ; simp only [minkF_succ_eq]
    simp only [nommStep] at h
    simp only [minkStep]
    exact ev_tbind (fun _ h1 => IH hA1 hP h1) (fun _ _ _ h1 => by cases h1; exact Ev.const _) h
  | n4 hA1 _ih1 =>
    intro hP h; have h0 := h; rw [nommF_succ] at h; apply Ev.succ; simp only [minkF_succ_eq]
    simp only [nommStep] at h
    simp only [minkStep]
    refine ev_tbind (fun _ h1 => IH hA1 hP h1) (fun v _ _ h1 => ⟨0, fun _ _ => ?_⟩) h
    cases v <;> exact h1
  | n5 hA1 hA2 _ih1 _ih2 =>
    intro hP h; have h0 := h; rw [nommF_succ] at h; apply Ev.succ; simp only [minkF_succ_eq]
    simp only [nommStep] at h
    simp only [minkStep]
    exact ev_tbind (fun _ h1 => IH hA1 hP h1) (fun _ _ _ h1 => ev_tbind (fun _ h2 => IH hA2 hP h2)
      (fun _ _ _ h3 => by cases h3; exact Ev.const _) h1) h
  | n6 hA1 hA2 hA3 _ih1 _ih2 _ih3 =>
    intro hP h; have h0 := h; rw [nommF_succ] at h; apply Ev.succ; simp only [minkF_succ_eq]
    simp only [nommStep] at h
    simp only [minkStep]
    refine ev_tbind (fun _ h1 => IH hA1 hP h1) (fun v _ _ h1 => ?_) h
    match v, h1 with
    | Noun.cell _ _, h1 => exact ⟨0, fun _ _ => h1⟩
    | Noun.atom 0, h1 => exact IH hA2 hP h1
    | Noun.atom 1, h1 => exact IH hA3 hP h1
    | Noun.atom (k + 2), h1 => exact ⟨0, fun _ _ => h1⟩
  | n7 hA1 hA2 _ih1 _ih2 =>
    intro hP h; have h0 := h; rw [nommF_succ] at h; apply Ev.succ; simp only [minkF_succ_eq]
    simp only [nommStep] at h
    simp only [minkStep]
    exact ev_tbind (fun _ h1 => IH hA1 hP h1)
      (fun _ _ hxy h1 => IH hA2 ⟨x, gul, hP, (IH hA1 hP hxy).mink_nil⟩ h1) h
  | n8 hA1 hA2 _ih1 _ih2 =>
    intro hP h; have h0 := h; rw [nommF_succ] at h; apply Ev.succ; simp only [minkF_succ_eq]
    rename_i b c p q
    simp only [nommStep] at h
    simp only [minkStep]
    rcases tbind_eq_some h with ⟨z, hz, h1⟩ | ⟨hz, hnz⟩
    · rcases nommF_cons_n0_inv hz with ⟨y, hy, hzy⟩ | ⟨_, hnz⟩
      · cases hzy
        obtain ⟨m1, e1⟩ := IH hA1 hP hy
        obtain ⟨m2, e2⟩ := IH hA2 ⟨x, y, gul, hP, (IH hA1 hP hy).mink_nil, rfl⟩ h1
        refine ⟨max m1 m2, fun n hn => ?_⟩
        have e1' : minkF lib gul n t x b = some (Tone.zero y) := e1 n (by omega)
        have e2' : minkF lib gul n t (C y x) c = some r := e2 n (by omega)
        show tbind _ _ = _
        rw [e1', tbind_zero]; exact e2'
      · exact absurd rfl (hnz z)
    · rcases nommF_cons_n0_inv hz with ⟨y, _, hzy⟩ | ⟨hp, _⟩
      · exact absurd hzy (hnz _)
      · obtain ⟨m1, e1⟩ := IH hA1 hP hp
        refine ⟨m1, fun n hn => ?_⟩
        have e1' : minkF lib gul n t x b = some r := e1 n hn
        show tbind _ _ = _
        rw [e1', tbind_nonzero' hnz]
  | n9 hA1 hA2 _ih1 _ih2 =>
    intro hP h; have h0 := h; rw [nommF_succ] at h; apply Ev.succ; simp only [minkF_succ_eq]
    rename_i axis c q rr
    simp only [nommStep] at h
    simp only [minkStep]
    refine ev_tbind (fun _ h1 => IH hA1 hP h1) (fun core r1 hxc h1 => ?_) h
    have hQ : Img lib _ c core := ⟨x, gul, hP, (IH hA1 hP hxc).mink_nil⟩
    obtain ⟨m0, e0⟩ := IH hA2 hQ h1
    refine ⟨m0 + 1, fun n hn => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have e : minkF lib gul (k + 2) t core (n3 (A 2) (slot 1) (slot axis)) = some r1 := e0 (k + 2) (by omega)
    rw [minkF_invoke] at e
    cases hs : slot? axis core <;> simp only [hs] at e ⊢ <;> exact e
  | n10 hax hA1 hA2 _ih1 _ih2 =>
    intro hP h; have h0 := h; rw [nommF_succ] at h; apply Ev.succ; simp only [minkF_succ_eq]
    simp only [nommStep, hax, ite_false] at h
    simp only [minkStep, hax, ite_false]
    refine ev_tbind (fun _ h1 => IH hA2 hP h1) (fun _ _ _ h1 => ev_tbind (fun _ h2 => IH hA1 hP h2)
      (fun _ _ _ h3 => ⟨0, fun _ _ => ?_⟩) h1) h
    split at h3 <;> simp_all
  | n11s hA1 _ih1 =>
    intro hP h; have h0 := h; rw [nommF_succ] at h; apply Ev.succ; simp only [minkF_succ_eq]
    simp only [nommStep] at h
    simp only [minkStep]
    exact ev_tbind (fun _ h1 => IH hA1 hP h1) (fun _ _ _ h1 => by cases h1; exact Ev.const _) h
  | n11d hA1 hA2 _ih1 _ih2 =>
    intro hP h; have h0 := h; rw [nommF_succ] at h; apply Ev.succ; simp only [minkF_succ_eq]
    simp only [nommStep] at h
    simp only [minkStep]
    exact ev_tbind (fun _ h1 => IH hA1 hP h1) (fun _ _ _ h1 => ev_tbind (fun _ h2 => IH hA2 hP h2)
      (fun _ _ _ h3 => by cases h3; exact Ev.const _) h1) h
  | n11c hA1 hA2 _ih1 _ih2 =>
    intro hP h; have h0 := h; rw [nommF_succ] at h; apply Ev.succ; simp only [minkF_succ_eq]
    simp only [nommStep, stopTag_zero, Bool.false_eq_true, ite_false] at h
    simp only [minkStep]
    exact ev_tbind (fun _ h1 => IH hA1 hP h1) (fun _ _ _ h1 => ev_tbind (fun _ h2 => IH hA2 hP h2)
      (fun _ _ _ h3 => by cases h3; exact Ev.const _) h1) h
  | mean hA1 hA2 _ _ _ _hfc _ih1 _ih2 =>
    intro hP h; have h0 := h; rw [nommF_succ] at h; apply Ev.succ; simp only [minkF_succ_eq]
    have hst : stopTag Tag.mean = true := by decide
    simp only [nommStep] at h
    simp only [minkStep, hst, ite_true]
    exact ev_tbind (fun _ h1 => IH hA1 hP h1) (fun _ _ _ h1 => ev_tbind (fun _ h2 => IH hA2 hP h2)
      (fun _ _ _ h3 => by cases h3; exact Ev.const _) h1) h
  | n12 hA1 hA2 _ih1 _ih2 =>
    intro hP h; have h0 := h; rw [nommF_succ] at h; apply Ev.succ; simp only [minkF_succ_eq]
    simp only [nommStep] at h
    simp only [minkStep]
    refine ev_tbind (fun _ h1 => IH hA1 hP h1) (fun _ _ _ h1 => ev_tbind (fun _ h2 => IH hA2 hP h2)
      (fun _ _ _ h3 => ⟨0, fun _ _ => ?_⟩) h1) h
    split at h3
    · simp_all
    · rw [ite_eq_right (by assumption)]
      cases hsl : lib.slam gul _ <;> simp only [hsl, Option.bind_none, Option.bind_some] at h3 ⊢
      · exact h3
      · rename_i res
        cases hd : scryDecode res <;> simp only [hd, Option.bind_none, Option.bind_some] at h3 ⊢
        · exact h3
        · rename_i d; cases d <;> exact h3
  | @bare _ f' hb =>
    intro hP h; have h0 := h; rw [nommF_succ] at h; apply Ev.succ; simp only [minkF_succ_eq]
    simp only [nommStep] at h
    cases m with
    | zero => simp [nommF] at h
    | succ k =>
      rw [nommF_n0] at h
      simp only [slot?_one, tbind_zero] at h
      rw [show nommF lib gul code (k + 1) t x (Nomm.n1 f') = some (Tone.zero f') from rfl,
        tbind_zero] at h
      show Ev (fun n => minkF lib gul (n + 1) t x f') r
      obtain ⟨m0, e0⟩ := Ev.minkF h
      exact ⟨m0, fun n hn => e0 (n + 1) (by omega)⟩
  | @memo _ hh f' nm' htot hA1 _hfs _ih1 =>
    intro hP h; have h0 := h; rw [nommF_succ] at h; apply Ev.succ; simp only [minkF_succ_eq]
    obtain ⟨m0, e0⟩ := two_bwd lib gul code hc m IH hA1 hP h0
    have hst : stopTag Tag.memo = false := by decide
    simp only [minkStep, hst, Bool.false_eq_true, ite_false]
    obtain ⟨c0, k0, hk0⟩ := htot x gul hP
    refine ⟨m0 + k0 + 1, fun n hn => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have eh : minkF lib gul (k + 1) t x hh = some (Tone.zero c0) :=
      minkF_le lib gul (by omega) _ _ _ _ (mink_t_of_nil_zero t hk0)
    have e2 : minkF lib gul (k + 2) t x (n3 (A 2) (slot 1) (quote f')) = some r := e0 (k + 2) (by omega)
    rw [minkF_succ_eq] at e2
    simp only [minkStep] at e2
    rw [minkF_slot1', tbind_zero,
      show minkF lib gul (k + 1) t x (quote f') = some (Tone.zero f') from rfl, tbind_zero] at e2
    show tbind _ _ = _
    rw [eh, tbind_zero, tbind_zero_id]
    exact e2
  | @crash _ f' hcr =>
    intro hP h; have h0 := h; rw [nommF_succ] at h; apply Ev.succ; simp only [minkF_succ_eq]
    simp only [nommStep] at h
    rw [show slot? 0 x = none from rfl] at h
    simp only [Option.some.injEq] at h
    subst h
    obtain ⟨k, hk⟩ := hcr gul t x
    obtain ⟨m0, e0⟩ := Ev.minkF hk
    refine ⟨m0, fun n hn => ?_⟩
    have e : minkF lib gul (n + 1) t x f' = some (Tone.two t) := e0 (n + 1) (by omega)
    rw [minkF_succ_eq] at e
    exact e
  | fold hv _hfs =>
    intro hP h
    rw [nommF_n1, Option.some.injEq] at h
    subst h
    obtain ⟨k, hk⟩ := hv x gul hP
    exact Ev.minkF (mink_t_of_nil_zero t hk)
  | six0 hb _ _hfs ih2 =>
    intro hP h
    obtain ⟨m2, e2⟩ := ih2 t x r hP h
    obtain ⟨k, hk⟩ := hb x gul hP
    refine ⟨max m2 k + 1, fun n hn => ?_⟩
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    show minkF lib gul (n' + 1) t x _ = some r
    rw [minkF_succ_eq]; simp only [minkStep]
    rw [minkF_le lib gul (show k ≤ n' by omega) _ _ _ _ (mink_t_of_nil_zero t hk), tbind_zero]
    exact e2 n' (by omega)
  | six1 hb _ _hfs ih2 =>
    intro hP h
    obtain ⟨m2, e2⟩ := ih2 t x r hP h
    obtain ⟨k, hk⟩ := hb x gul hP
    refine ⟨max m2 k + 1, fun n hn => ?_⟩
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    show minkF lib gul (n' + 1) t x _ = some r
    rw [minkF_succ_eq]; simp only [minkStep]
    rw [minkF_le lib gul (show k ≤ n' by omega) _ _ _ _ (mink_t_of_nil_zero t hk), tbind_zero]
    exact e2 n' (by omega)
  | n8g hA1 hA2 hA3 _ih1 _ih2 _ih3 =>
    rename_i b c p r' q
    intro hP h
    rw [nommF_succ] at h
    apply Ev.succ
    simp only [minkF_succ_eq]
    simp only [nommStep] at h
    simp only [minkStep]
    have hs1 : ∀ {r0 : Tone}, Ev (fun n => minkF lib gul n t x (slot 1)) r0 → r0 = Tone.zero x := by
      intro r0 hr
      obtain ⟨n0, e⟩ := hr
      have e' : minkF lib gul (n0 + 1) t x (slot 1) = some r0 := e (n0 + 1) (by omega)
      rw [minkF_slot1'] at e'
      exact (Option.some.inj e').symm
    cases m with
    | zero => simp [nommF] at h
    | succ m' =>
      rw [nommF_cons] at h
      have hle := Nat.le_succ m'
      rcases tbind_eq_some h with ⟨z, hz, h1⟩ | ⟨hz, hnz⟩
      · rcases tbind_eq_some hz with ⟨y, hy, hz2⟩ | ⟨_, hnz⟩
        · rcases tbind_eq_some hz2 with ⟨w, hw, hz3⟩ | ⟨hw, hnz⟩
          · cases hz3
            cases hs1 (IH hA2 hP (nommF_le lib gul code hle _ _ _ _ hw))
            have Ey := IH hA1 hP (nommF_le lib gul code hle _ _ _ _ hy)
            have Eyn := Ey.mink_nil
            obtain ⟨m1, e1⟩ := Ey
            obtain ⟨m2, e2⟩ := IH hA3 ⟨x, y, gul, hP, Eyn, rfl⟩ h1
            refine ⟨max m1 m2, fun n hn => ?_⟩
            show tbind _ _ = _
            have e1' : minkF lib gul n t x b = some (Tone.zero y) := e1 n (by omega)
            rw [e1', tbind_zero]; exact e2 n (by omega)
          · exact absurd (hs1 (IH hA2 hP (nommF_le lib gul code hle _ _ _ _ hw))) (hnz _)
        · exact absurd rfl (hnz z)
      · rcases tbind_eq_some hz with ⟨y, hy, hz2⟩ | ⟨hp, _⟩
        · rcases tbind_eq_some hz2 with ⟨w, hw, hz3⟩ | ⟨hw, hnz2⟩
          · cases hz3; exact absurd rfl (hnz _)
          · exact absurd (hs1 (IH hA2 hP (nommF_le lib gul code hle _ _ _ _ hw))) (hnz2 _)
        · obtain ⟨m1, e1⟩ := IH hA1 hP (nommF_le lib gul code hle _ _ _ _ hp)
          refine ⟨m1, fun n hn => ?_⟩
          show tbind _ _ = _
          have e1' : minkF lib gul n t x b = some r := e1 n hn
          rw [e1', tbind_nonzero' hnz]
  | n8l hb hA _ih =>
    rename_i b c y d q
    intro hP h
    obtain ⟨hby, rfl⟩ := hb x gul hP
    rw [nommF_succ] at h
    simp only [nommStep] at h
    cases m with
    | zero => simp [nommF] at h
    | succ m' =>
      rw [nommF_n1, tbind_zero] at h
      obtain ⟨m2, e2⟩ := IH hA ⟨x, y, gul, hP, hby, rfl⟩ h
      obtain ⟨k, hk⟩ := hby
      refine ⟨max m2 k + 1, fun n hn => ?_⟩
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      show minkF lib gul (n' + 1) t x _ = some r
      rw [minkF_succ_eq]; simp only [minkStep]
      rw [minkF_le lib gul (show k ≤ n' by omega) _ _ _ _ (mink_t_of_nil_zero t hk), tbind_zero]
      exact e2 n' (by omega)
  | bareLit _ hd =>
    intro hP h
    obtain rfl := hd x hP
    rw [nommF_succ] at h
    simp only [nommStep] at h
    cases m with
    | zero => simp [nommF] at h
    | succ k =>
      rw [nommF_n1, tbind_zero, nommF_n1, tbind_zero] at h
      exact Ev.minkF h

/-- **A nomm that satisfies the invariant agrees with `+mink` on its
formula**: they return the same tones. -/
theorem nomm_agree (lib : Lib) (gul : Noun) (code : Bell → Option Nomm) (hc : CodeOK lib code)
    {P : Noun → Prop} {f : Noun} {nm : Nomm} (hA : Annot lib code P f nm) {x : Noun} (hP : P x)
    (t : Trace) (r : Tone) :
    Mink lib gul t x f r ↔ ∃ m, nommF lib gul code m t x nm = some r :=
  ⟨fun ⟨n, hn⟩ => (nomm_fwd lib gul code hc n P f nm t x r hA hP hn).exists,
   fun ⟨m, hm⟩ => (nomm_bwd lib gul code hc m P f nm t x r hA hP hm).exists⟩

end SkaModel
end Formalization
