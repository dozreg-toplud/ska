import proofs.Sound.Rets.FormFacts
import proofs.Sound.Analysis.NommAgree

/-!
# `+form-of` is true of every run that returns

`formGo_sound`: let the nomm `nm` stand for the formula `f` on the subjects of `P` (`Annot`), let `x` be in `P`
and fit the form `sub`, and let `+mink` return the product `y` on `[x f]`.  Then `y` fits the form that `+form-of`
gives for `nm` from `sub`, and `x` fits the form of the subject that `+form-of` hands on (what the formula fetched
from the subject is a cell).

The theorem is about `+mink` on the formula, not about a run of the nomm.  It goes by induction on the fuel of
`+mink` and by cases on `Annot`, as `nomm_fwd` does (`proofs/Sound/Analysis/NommAgree.lean`): the run of the formula
is taken apart, its parts have less fuel, and the case of `+form-of` at the nomm is true of them.  At a direct call
`Annot.direct` says that the callee's subject fits its bell and that the formula run is the bell's, and the
product of that run is assumed to fit the form of the call (`CallsFit`, at less fuel).  `RetsSound.lean` closes
that assumption for the forms that `+rets-scc` ends with.
-/

namespace Formalization
namespace SkaModel

open Nock

/-- The form that `+form-of` gives a direct call of `bl` with no memo key: the form so far of a member of the SCC
(`%top` with no entry), the shape of a function outside (`~` with no entry). -/
def callForm (scc : List Bell) (loc : Bell → Option ProdForm) (ext : Bell → Option Rets) (bl : Bell) : ProdForm :=
  if bl ∈ scc then (loc bl).getD ProdForm.top else retsForm ((ext bl).getD Rets.one)

/-- **The products of the bells fit the forms `Φ`, at the fuel `n` of `+mink`**: on a subject that fits the bell. -/
def CallsFit (lib : Lib) (Φ : Bell → ProdForm) (n : Nat) : Prop :=
  ∀ (bl : Bell) (x y gul : Noun) (t : Trace), Fits bl.less x →
    minkF lib gul n t x bl.fol = some (Tone.zero y) → FFits (Φ bl) y

/-- **`+form-of` is true at the fuel `n` of `+mink`.** -/
def GoFit (lib : Lib) (gul : Noun) (code : Bell → Option Nomm) (scc : List Bell) (loc : Bell → Option ProdForm)
    (ext : Bell → Option Rets) (n : Nat) : Prop :=
  ∀ {P : Noun → Prop} {f : Noun} {nm : Nomm} {t : Trace} {x y : Noun} {sub : ProdForm} {out : ProdForm × ProdForm},
    Annot lib code P f nm → P x → minkF lib gul n t x f = some (Tone.zero y) → FFits sub x →
    formGo scc loc ext nm sub = some out → FFits out.1 y ∧ FFits out.2 x

section

variable {lib : Lib} {gul : Noun} {code : Bell → Option Nomm}
variable {scc : List Bell} {loc : Bell → Option ProdForm} {ext : Bell → Option Rets}

/-! ## Small tools -/

theorem tbz {x : Option Tone} {k : Noun → Option Tone} {p : Noun} (h : tbind x k = some (Tone.zero p)) :
    ∃ y, x = some (Tone.zero y) ∧ k y = some (Tone.zero p) := by
  rcases tbind_eq_some h with h | ⟨_, hnz⟩
  · exact h
  · exact absurd rfl (hnz p)

theorem obind {α β : Type} {o : Option α} {f : α → Option β} {b : β} (h : o.bind f = some b) :
    ∃ a, o = some a ∧ f a = some b := Option.bind_eq_some_iff.mp h

theorem omap {α β : Type} {o : Option α} {f : α → β} {b : β} (h : o.map f = some b) :
    ∃ a, o = some a ∧ f a = b := Option.map_eq_some_iff.mp h

theorem ffits_wut (p : Noun) : FFits ProdForm.a (wut p) := by
  cases p <;> exact ffits_a_atom _

theorem ffits_eqCode (p q : Noun) : FFits ProdForm.a (eqCode p q) := by
  unfold eqCode; split <;> exact ffits_a_atom _

/-! ## `+form-of`, case by case -/

theorem formGo_cons (p q : Nomm) (sub : ProdForm) :
    formGo scc loc ext (Nomm.cons p q) sub =
      (formGo scc loc ext p sub).bind fun a =>
      (formGo scc loc ext q a.2).map fun b => (ProdForm.c a.1 b.1, b.2) := by
  simp only [formGo]

theorem formGo_n0 (p : Nat) (sub : ProdForm) :
    formGo scc loc ext (Nomm.n0 p) sub =
      if p = 0 then some (ProdForm.top, ProdForm.top) else
      (formKnow p sub false).bind fun s => (formSlot p s).map fun x => (x, s) := by
  simp only [formGo]

theorem formGo_n1 (p : Noun) (sub : ProdForm) :
    formGo scc loc ext (Nomm.n1 p) sub = some (ProdForm.k p, sub) := by
  simp only [formGo]

theorem formGo_n2 (p q : Nomm) (info : Option (Bell × Option Noun × SiteK)) (sub : ProdForm) :
    formGo scc loc ext (Nomm.n2 p q info) sub =
      (formGo scc loc ext p sub).bind fun a =>
      (formGo scc loc ext q a.2).map fun b => (formCall scc loc ext info, b.2) := by
  simp only [formGo]

theorem formGo_n7 (p q : Nomm) (sub : ProdForm) :
    formGo scc loc ext (Nomm.n7 p q) sub =
      (formGo scc loc ext p sub).bind fun a =>
      (formGo scc loc ext q a.1).map fun b => (b.1, a.2) := by
  simp only [formGo]

theorem formSlot_one (f : ProdForm) : formSlot 1 f = some f := by
  rw [formSlot.eq_def]; simp

theorem formGo_n0_one (sub : ProdForm) : formGo scc loc ext (Nomm.n0 1) sub = some (sub, sub) := by
  rw [formGo_n0]
  simp [formKnow_one_false, formSlot_one]

/-- An indirect call of a constant formula on the subject (`%bare`): any noun, and the subject as it was. -/
theorem formGo_bare (f : Noun) (sub : ProdForm) :
    formGo scc loc ext (Nomm.n2 (Nomm.n0 1) (Nomm.n1 f) none) sub = some (ProdForm.one, sub) := by
  rw [formGo_n2, formGo_n0_one]
  simp [formGo_n1, formCall]

theorem formGo_bareLit (d f : Noun) (sub : ProdForm) :
    formGo scc loc ext (Nomm.n2 (Nomm.n1 d) (Nomm.n1 f) none) sub = some (ProdForm.one, sub) := by
  rw [formGo_n2]
  simp [formGo_n1, formCall]

/-! ## The cell test of a fork -/

/-- A cell test `[%3 %0 axe]` that returned yes found a cell at the axis. -/
theorem nommF_cellTest {m : Nat} {t : Trace} {x : Noun} {axe : Nat}
    (h : nommF lib gul code m t x (Nomm.n3 (Nomm.n0 axe)) = some (Tone.zero (A 0))) :
    ∃ p q, slot? axe x = some (Noun.cell p q) := by
  cases m with
  | zero => simp [nommF] at h
  | succ m =>
    rw [nommF_succ] at h
    simp only [nommStep] at h
    cases m with
    | zero => simp [nommF, tbind] at h
    | succ m =>
      rw [nommF_n0] at h
      cases hs : slot? axe x with
      | none => rw [hs] at h; simp [tbind] at h
      | some u =>
        rw [hs] at h
        simp only [tbind_zero] at h
        cases u with
        | atom a => simp [wut] at h
        | cell p q => exact ⟨p, q, rfl⟩

/-- **`+form-test`**: the subject fits the form of the no branch, and that of the yes branch when the condition
returned yes.  The condition is read through its nomm (`nomm_fwd`): a nomm `[%3 %0 axe]` may stand for a formula
that is no bare cell test (a `%6` that `+know` folded to one branch). -/
theorem formTest_sound (hc : CodeOK lib code) {P : Noun → Prop} {b : Noun} {p : Nomm} {t : Trace} {x v : Noun}
    {s0 : ProdForm} {yn : ProdForm × ProdForm} {n : Nat} (hA : Annot lib code P b p) (hP : P x)
    (h1 : minkF lib gul n t x b = some (Tone.zero v)) (hs : FFits s0 x) (ht : formTest p s0 = some yn) :
    FFits yn.2 x ∧ (v = A 0 → FFits yn.1 x) := by
  unfold formTest at ht
  split at ht
  · rename_i _ _ axe
    by_cases h0 : axe = 0
    · rw [ite_eq_left h0] at ht; cases ht; exact ⟨hs, fun _ => hs⟩
    · rw [ite_eq_right h0] at ht
      obtain ⟨y1, hy1, rfl⟩ := omap ht
      refine ⟨hs, fun hv => ?_⟩
      subst hv
      obtain ⟨m, hm⟩ := (nomm_fwd lib gul code hc n P b _ t x _ hA hP h1).exists
      obtain ⟨p', q', hsl⟩ := nommF_cellTest hm
      exact formKnow_sound _ _ _ _ _ _ hy1 hs hsl (fun _ => ⟨p', q', rfl⟩)
  · cases ht; exact ⟨hs, fun _ => hs⟩

/-! ## A call `[2 b c]` -/

/-- A call `[2 b c]` that `+mink` runs with fuel `n + 1`, from the theorem at fuel `n`: by cases on its
annotation. -/
theorem two_sound (n : Nat) (IH : GoFit lib gul code scc loc ext n)
    (hcall : CallsFit lib (callForm scc loc ext) n)
    {P : Noun → Prop} {b c : Noun} {nm : Nomm} {t : Trace} {x y : Noun} {sub : ProdForm}
    {out : ProdForm × ProdForm}
    (hA : Annot lib code P (n3 (A 2) b c) nm) (hP : P x)
    (hrun : minkF lib gul (n + 1) t x (n3 (A 2) b c) = some (Tone.zero y)) (hsub : FFits sub x)
    (hg : formGo scc loc ext nm sub = some out) : FFits out.1 y ∧ FFits out.2 x := by
  have h := hrun
  rw [minkF_succ_eq] at h
  simp only [minkStep] at h
  cases hA with
  | indirect hp hq =>
    obtain ⟨s', h1, h⟩ := tbz h
    obtain ⟨f', h2, _⟩ := tbz h
    rw [formGo_n2] at hg
    obtain ⟨a, ha, hg⟩ := obind hg
    obtain ⟨b', hb, rfl⟩ := omap hg
    have e1 := IH hp hP h1 hsub ha
    have e2 := IH hq hP h2 e1.2 hb
    exact ⟨ffits_one y, e2.2⟩
  | direct hp hq hcode hy hgf _hka =>
    rename_i p' q' bl k ka nb
    obtain ⟨s', h1, h⟩ := tbz h
    obtain ⟨g, h2, h3⟩ := tbz h
    rw [formGo_n2] at hg
    obtain ⟨a, ha, hg⟩ := obind hg
    obtain ⟨b', hb, rfl⟩ := omap hg
    have e1 := IH hp hP h1 hsub ha
    have e2 := IH hq hP h2 e1.2 hb
    refine ⟨?_, e2.2⟩
    have hgf' := hgf x gul g hP ⟨n, mink_nil_of_zero h2⟩
    have hfit := hy x gul s' hP ⟨n, mink_nil_of_zero h1⟩
    subst hgf'
    cases k with
    | some kk => exact ffits_one y
    | none => exact hcall bl s' y gul t hfit h3
  | inline hp htot hq _hfs =>
    rename_i g p' q'
    obtain ⟨s', h1, h⟩ := tbz h
    obtain ⟨g', h2, h3⟩ := tbz h
    cases mink_det_zero (htot x gul hP) h2
    rw [formGo_n7] at hg
    obtain ⟨a, ha, hg⟩ := obind hg
    obtain ⟨b', hb, rfl⟩ := omap hg
    have e1 := IH hp hP h1 hsub ha
    have e2 := IH hq (img_of hP h1) h3 e1.1 hb
    exact ⟨e2.1, e1.2⟩
  | foldKeep hp hq hgf hv _hfs =>
    obtain ⟨s', h1, h⟩ := tbz h
    obtain ⟨g', h2, h3⟩ := tbz h
    cases hgf x gul g' hP ⟨n, mink_nil_of_zero h2⟩
    cases mink_det_zero (hv s' gul (img_of hP h1)) h3
    rw [formGo_n7] at hg
    obtain ⟨o, ho, hg⟩ := obind hg
    rw [formGo_cons] at ho
    obtain ⟨a, ha, ho⟩ := obind ho
    obtain ⟨b', hb, rfl⟩ := omap ho
    have e1 := IH hp hP h1 hsub ha
    have e2 := IH hq hP h2 e1.2 hb
    rw [formGo_n1] at hg
    cases hg
    exact ⟨ffits_k _, e2.2⟩
  | bare hb => simp [isBare] at hb
  | crash hcr =>
    obtain ⟨k, hk⟩ := hcr gul t x
    cases minkF_det lib gul hrun hk
  | fold hv _hfs =>
    cases mink_det_zero (hv x gul hP) hrun
    rw [formGo_n1] at hg
    cases hg
    exact ⟨ffits_k _, hsub⟩
  | bareLit hb => simp [isBare] at hb

/-! ## The theorem -/

/-- **`+form-of` is true of every run of `+mink` that returns**, at every fuel up to `N`, when the products of
the bells fit the forms of their calls at every fuel below `N`. -/
theorem formGo_sound (hc : CodeOK lib code) (N : Nat)
    (hcall : ∀ j, j < N → CallsFit lib (callForm scc loc ext) j) :
    ∀ n, n ≤ N → GoFit lib gul code scc loc ext n := by
  intro n
  induction n with
  | zero => intro _ P f nm t x y sub out _ _ h; simp [minkF] at h
  | succ n ih =>
  intro hn P f nm t x y sub out hA hP h hsub hg
  have IH : GoFit lib gul code scc loc ext n := ih (by omega)
  have hcn : CallsFit lib (callForm scc loc ext) n := hcall n (by omega)
  have h0 := h
  rw [minkF_succ_eq] at h
  cases hA with
  | cons hA1 hA2 =>
    simp only [minkStep] at h
    obtain ⟨ph, h1, h⟩ := tbz h
    obtain ⟨pt, h2, h⟩ := tbz h
    cases h
    rw [formGo_cons] at hg
    obtain ⟨a, ha, hg⟩ := obind hg
    obtain ⟨b', hb, rfl⟩ := omap hg
    have e1 := IH hA1 hP h1 hsub ha
    have e2 := IH hA2 hP h2 e1.2 hb
    exact ⟨ffits_c.mpr ⟨ph, pt, rfl, e1.1, e2.1⟩, e2.2⟩
  | @n0 _ axis =>
    simp only [minkStep] at h
    rw [formGo_n0] at hg
    cases hs : slot? axis x with
    | none => rw [hs] at h; cases h
    | some v =>
      rw [hs] at h
      cases h
      by_cases hax : axis = 0
      · subst hax; rw [slot?_zero] at hs; cases hs
      · rw [ite_eq_right hax] at hg
        obtain ⟨s, hk, hg⟩ := obind hg
        obtain ⟨x', hsl, rfl⟩ := omap hg
        have e1 := formKnow_sound _ _ _ _ _ _ hk hsub hs (fun hc => by cases hc)
        exact ⟨formSlot_sound _ _ _ _ _ hsl e1 hs, e1⟩
  | n1 =>
    simp only [minkStep] at h
    cases h
    rw [formGo_n1] at hg
    cases hg
    exact ⟨ffits_k _, hsub⟩
  | indirect hA1 hA2 => exact two_sound n IH hcn (Annot.indirect hA1 hA2) hP h0 hsub hg
  | direct hA1 hA2 hcode hy hgf hka =>
    exact two_sound n IH hcn (Annot.direct hA1 hA2 hcode hy hgf hka) hP h0 hsub hg
  | inline hA1 htot hA2 hfs => exact two_sound n IH hcn (Annot.inline hA1 htot hA2 hfs) hP h0 hsub hg
  | foldKeep hA1 hA2 hgf hv hfs =>
    exact two_sound n IH hcn (Annot.foldKeep hA1 hA2 hgf hv hfs) hP h0 hsub hg
  | n3 hA1 =>
    simp only [minkStep] at h
    obtain ⟨p, h1, h⟩ := tbz h
    cases h
    simp only [formGo] at hg
    obtain ⟨a, ha, rfl⟩ := omap hg
    exact ⟨ffits_wut p, (IH hA1 hP h1 hsub ha).2⟩
  | n4 hA1 =>
    simp only [minkStep] at h
    obtain ⟨p, h1, h⟩ := tbz h
    simp only [formGo] at hg
    obtain ⟨a, ha, rfl⟩ := omap hg
    cases p with
    | cell _ _ => cases h
    | atom k => cases h; exact ⟨ffits_a_atom _, (IH hA1 hP h1 hsub ha).2⟩
  | n5 hA1 hA2 =>
    simp only [minkStep] at h
    obtain ⟨p, h1, h⟩ := tbz h
    obtain ⟨q, h2, h⟩ := tbz h
    cases h
    simp only [formGo] at hg
    obtain ⟨a, ha, hg⟩ := obind hg
    obtain ⟨b', hb, rfl⟩ := omap hg
    have e1 := IH hA1 hP h1 hsub ha
    exact ⟨ffits_eqCode p q, (IH hA2 hP h2 e1.2 hb).2⟩
  | n6 hA1 hA2 hA3 =>
    simp only [minkStep] at h
    obtain ⟨v, h1, h⟩ := tbz h
    simp only [formGo] at hg
    obtain ⟨c0, hc0, hg⟩ := obind hg
    obtain ⟨yn, hyn, hg⟩ := obind hg
    obtain ⟨y0, hy0, hg⟩ := obind hg
    obtain ⟨n0, hn0, rfl⟩ := omap hg
    have e1 := IH hA1 hP h1 hsub hc0
    have et := formTest_sound hc hA1 hP h1 e1.2 hyn
    match v, h, et with
    | Noun.cell _ _, h, _ => cases h
    | Noun.atom 0, h, et =>
      have e2 := IH hA2 hP h (et.2 rfl) hy0
      by_cases ht : y0.1 = ProdForm.top
      · rw [ht] at e2; exact (ffits_top e2.1).elim
      · rw [ite_eq_right ht]
        by_cases hn' : n0.1 = ProdForm.top
        · rw [ite_eq_left hn']; exact e2
        · rw [ite_eq_right hn']; exact ⟨formMeet_sound _ _ _ _ (Or.inl e2.1), e1.2⟩
    | Noun.atom 1, h, et =>
      have e3 := IH hA3 hP h et.1 hn0
      by_cases ht : y0.1 = ProdForm.top
      · rw [ite_eq_left ht]; exact e3
      · rw [ite_eq_right ht]
        by_cases hn' : n0.1 = ProdForm.top
        · rw [hn'] at e3; exact (ffits_top e3.1).elim
        · rw [ite_eq_right hn']; exact ⟨formMeet_sound _ _ _ _ (Or.inr e3.1), e1.2⟩
    | Noun.atom (k + 2), h, _ => cases h
  | n7 hA1 hA2 =>
    simp only [minkStep] at h
    obtain ⟨s', h1, h2⟩ := tbz h
    rw [formGo_n7] at hg
    obtain ⟨a, ha, hg⟩ := obind hg
    obtain ⟨b', hb, rfl⟩ := omap hg
    have e1 := IH hA1 hP h1 hsub ha
    have e2 := IH hA2 (img_of hP h1) h2 e1.1 hb
    exact ⟨e2.1, e1.2⟩
  | n8 hA1 hA2 =>
    rename_i b c p q
    simp only [minkStep] at h
    obtain ⟨hh, h1, h2⟩ := tbz h
    rw [formGo_n7, formGo_cons] at hg
    obtain ⟨a0, ha0, hg⟩ := obind hg
    obtain ⟨b', hb, rfl⟩ := omap hg
    obtain ⟨a, ha, ha0⟩ := obind ha0
    rw [formGo_n0_one] at ha0
    cases ha0
    have e1 := IH hA1 hP h1 hsub ha
    have e2 := IH hA2 ⟨x, hh, gul, hP, ⟨n, mink_nil_of_zero h1⟩, rfl⟩ h2
      (ffits_c.mpr ⟨hh, x, rfl, e1.1, e1.2⟩) hb
    exact ⟨e2.1, e1.2⟩
  | n9 hA1 hA2 =>
    rename_i axis c q rr
    simp only [minkStep] at h
    obtain ⟨core, h1, h2⟩ := tbz h
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := by
      cases n with
      | zero => simp [minkF] at h1
      | succ n' => exact ⟨n', rfl⟩
    have hrun : minkF lib gul (n' + 2) t core (n3 (A 2) (slot 1) (slot axis)) = some (Tone.zero y) := by
      rw [minkF_invoke]
      cases hs : slot? axis core <;> simp only [hs] at h2 ⊢ <;> exact h2
    rw [formGo_n7] at hg
    obtain ⟨a, ha, hg⟩ := obind hg
    obtain ⟨b', hb, rfl⟩ := omap hg
    have e1 := IH hA1 hP h1 hsub ha
    have e2 := two_sound (n' + 1) IH hcn hA2 (img_of hP h1) hrun e1.1 hb
    exact ⟨e2.1, e1.2⟩
  | bare hb =>
    rw [formGo_bare] at hg
    cases hg
    exact ⟨ffits_one y, hsub⟩
  | @memo _ hh f' nm' htot hA1 _hfs =>
    have hst : stopTag Tag.memo = false := by decide
    simp only [minkStep, hst, Bool.false_eq_true, ite_false] at h
    obtain ⟨c0, _, h⟩ := tbz h
    obtain ⟨p0, hf, h⟩ := tbz h
    cases h
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := by
      cases n with
      | zero => simp [minkF] at hf
      | succ n' => exact ⟨n', rfl⟩
    have hrun : minkF lib gul (n' + 2) t x (n3 (A 2) (slot 1) (quote f')) = some (Tone.zero y) := by
      rw [minkF_succ_eq]; simp only [minkStep]
      rw [minkF_slot1', tbind_zero,
        show minkF lib gul (n' + 1) t x (quote f') = some (Tone.zero f') from rfl, tbind_zero]
      exact hf
    exact two_sound (n' + 1) IH hcn hA1 hP hrun hsub hg
  | n10 hax hA1 hA2 =>
    simp only [minkStep, hax, ite_false] at h
    obtain ⟨t0, h1, h⟩ := tbz h
    obtain ⟨x0, h2, h⟩ := tbz h
    simp only [formGo] at hg
    obtain ⟨a, ha, hg⟩ := obind hg
    obtain ⟨b', hb, hg⟩ := obind hg
    obtain ⟨x', hx', rfl⟩ := omap hg
    have e1 := IH hA1 hP h2 hsub ha
    have e2 := IH hA2 hP h1 e1.2 hb
    cases he : edit? _ x0 t0 with
    | none => rw [he] at h; cases h
    | some r =>
      rw [he] at h
      cases h
      exact ⟨formEdit_sound _ _ _ _ _ _ _ hx' e1.1 e2.1 he, e2.2⟩
  | n11s hA1 =>
    simp only [minkStep] at h
    obtain ⟨p, h1, h⟩ := tbz h
    cases h
    simp only [formGo] at hg
    exact IH hA1 hP h1 hsub hg
  | n11d hA1 hA2 =>
    simp only [minkStep] at h
    obtain ⟨c0, h1, h⟩ := tbz h
    obtain ⟨p, h2, h⟩ := tbz h
    cases h
    simp only [formGo] at hg
    obtain ⟨a, ha, hg⟩ := obind hg
    exact IH hA2 hP h2 (IH hA1 hP h1 hsub ha).2 hg
  | n11c hA1 hA2 =>
    simp only [minkStep] at h
    obtain ⟨c0, h1, h⟩ := tbz h
    obtain ⟨p, h2, h⟩ := tbz h
    cases h
    simp only [formGo] at hg
    obtain ⟨a, ha, hg⟩ := obind hg
    exact IH hA2 hP h2 (IH hA1 hP h1 hsub ha).2 hg
  | mean hA1 hA2 =>
    have hst : stopTag Tag.mean = true := by decide
    simp only [minkStep, hst, ite_true] at h
    obtain ⟨c0, h1, h⟩ := tbz h
    obtain ⟨p, h2, h⟩ := tbz h
    cases h
    simp only [formGo] at hg
    obtain ⟨a, ha, hg⟩ := obind hg
    exact IH hA2 hP h2 (IH hA1 hP h1 hsub ha).2 hg
  | n12 hA1 hA2 =>
    simp only [minkStep] at h
    obtain ⟨r0, h1, h⟩ := tbz h
    obtain ⟨p0, h2, _⟩ := tbz h
    simp only [formGo] at hg
    obtain ⟨a, ha, hg⟩ := obind hg
    obtain ⟨b', hb, rfl⟩ := omap hg
    exact ⟨ffits_one y, (IH hA2 hP h2 (IH hA1 hP h1 hsub ha).2 hb).2⟩
  | crash hcr =>
    obtain ⟨k, hk⟩ := hcr gul t x
    cases minkF_det lib gul h0 hk
  | fold hv _hfs =>
    cases mink_det_zero (hv x gul hP) h0
    rw [formGo_n1] at hg
    cases hg
    exact ⟨ffits_k _, hsub⟩
  | six0 hb hA2 _hfs =>
    simp only [minkStep] at h
    obtain ⟨v, hv, h1⟩ := tbz h
    cases mink_det_zero (hb x gul hP) hv
    exact IH hA2 hP h1 hsub hg
  | six1 hb hA2 _hfs =>
    simp only [minkStep] at h
    obtain ⟨v, hv, h1⟩ := tbz h
    cases mink_det_zero (hb x gul hP) hv
    exact IH hA2 hP h1 hsub hg
  | n8g hA1 hA2 hA3 =>
    rename_i b c p r' q
    simp only [minkStep] at h
    obtain ⟨hh, h1, h2⟩ := tbz h
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := by
      cases n with
      | zero => simp [minkF] at h1
      | succ n' => exact ⟨n', rfl⟩
    rw [formGo_n7, formGo_cons] at hg
    obtain ⟨a0, ha0, hg⟩ := obind hg
    obtain ⟨b', hb, rfl⟩ := omap hg
    obtain ⟨a, ha, ha0⟩ := obind ha0
    obtain ⟨r0, hr0, rfl⟩ := omap ha0
    have e1 := IH hA1 hP h1 hsub ha
    have e3 := IH hA2 hP (minkF_slot1' lib gul n' t x) e1.2 hr0
    have e2 := IH hA3 ⟨x, hh, gul, hP, ⟨_, mink_nil_of_zero h1⟩, rfl⟩ h2
      (ffits_c.mpr ⟨hh, x, rfl, e1.1, e3.1⟩) hb
    exact ⟨e2.1, e3.2⟩
  | n8l hb hA =>
    rename_i b c y0 d q
    simp only [minkStep] at h
    obtain ⟨hby, rfl⟩ := hb x gul hP
    obtain ⟨y', hy', h1⟩ := tbz h
    cases mink_det_zero hby hy'
    rw [formGo_n7, formGo_n1] at hg
    obtain ⟨b', hb', rfl⟩ := omap hg
    have e2 := IH hA ⟨x, y0, gul, hP, hby, rfl⟩ h1 (ffits_k _) hb'
    exact ⟨e2.1, hsub⟩
  | bareLit hb hd =>
    rw [formGo_bareLit] at hg
    cases hg
    exact ⟨ffits_one y, hsub⟩

end

end SkaModel
end Formalization
