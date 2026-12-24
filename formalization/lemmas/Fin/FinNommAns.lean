import lemmas.Fin.FinNommCap

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The reference over answers follows `+mink`, for any answers; the answers of the run (track FIN, run eighteen)

`Sound` (`lemmas/Ska/Contract.lean`) gives an oracle that is right on the calls that `+mink` runs below the fuel
`n` of THIS run (`OracleFwdAt`).  The capped answers `CallAns.cap code gul c` (`FinNommCap.lean`) answer a direct
call by `nommC` of the callee, in which only the INDIRECT calls are capped: they answer at a bell that the run
never calls and that `+mink` cannot finish within the cap (a folded part costs the reference by nomm nothing).
An oracle clause over them asks more than `OracleFwdAt` gives.  Here:

* `nommA_fwd_ans` (GENERATED from `nomm_fwd_cap` by `fin/r18/ans/gen_ans.py`, the same walk over the cases of
  `Annot`): what `+mink` returns with a fuel `n ≤ cp + 1` on the formula of an annotated nomm, the reference over
  ANY answers `ans` returns, if `ans` answers the indirect calls (`hN`) and the direct calls at a subject that
  fits (`hD`) that `+mink` runs within `cp`, and pushes the reference's frame at `%mean` (`hfrm`).
* `CallAns.capM code gul c`: the capped answers RESTRICTED to the direct calls that `+mink` finishes within `c`.
* `nommA_fwd_capM`: the sub-run fact over `capM` (the form of `nommA_fwd_cap`).
* `capM_ask_mink`: an answer of `capM` at a bell with code, on a subject that fits, IS the answer of `+mink` with
  the fuel `c`.  So an oracle clause over `capM` asks only what `OracleFwdAt lib Inv ν O (c + 1) k` gives.

Everything here is at `libT` where `FinNommCap.lean` is (`CallAns.cap`, `nommA_fwd_capM`, `capM_ask_mink`) until
the library is threaded (stage three of the backward track's port); `nommA_fwd_ans` is at a variable `lib`.
-/

namespace Formalization
namespace SkaModel

open Nock Formalization.SkaModel.Comp

theorem nommAS_succ (lib : Lib) (gul : Noun) (ans : CallAns) (n : Nat) :
    nommA lib gul ans (n + 1) = nommStepA lib gul (ans.ask n) (nommA lib gul ans n) (ans.askN n) ans.frm :=
  rfl

theorem nommAS_n0 (lib : Lib) (gul : Noun) (ans : CallAns) (m : Nat) (t : Trace)
    (s : Noun) (axis : Nat) :
    nommA lib gul ans (m + 1) t s (Nomm.n0 axis) =
      (match slot? axis s with | none => some (Tone.two t) | some p => some (Tone.zero p)) := by
  simp only [nommAS_succ, nommStepA]; cases slot? axis s <;> rfl

theorem nommAS_cons_n0 (lib : Lib) (gul : Noun) (ans : CallAns) (k : Nat) (t : Trace)
    (x : Noun) (p : Nomm) :
    nommA lib gul ans (k + 2) t x (Nomm.cons p (Nomm.n0 1)) =
      tbind (nommA lib gul ans (k + 1) t x p) (fun a => some (Tone.zero (C a x))) := by
  rw [nommAS_succ]
  simp only [nommStepA]
  rw [nommAS_n0]
  simp

theorem nommAS_cons (lib : Lib) (gul : Noun) (ans : CallAns) (k : Nat) (t : Trace)
    (x : Noun) (p q : Nomm) :
    nommA lib gul ans (k + 1) t x (Nomm.cons p q) =
      tbind (nommA lib gul ans k t x p) fun a =>
        tbind (nommA lib gul ans k t x q) fun b => some (Tone.zero (C a b)) := rfl

theorem nommAS_n1 (lib : Lib) (gul : Noun) (ans : CallAns) (k : Nat) (t : Trace)
    (x v : Noun) : nommA lib gul ans (k + 1) t x (Nomm.n1 v) = some (Tone.zero v) := rfl

/-! ## The call -/

/-- A call `[2 b c]` that `+mink` runs with fuel `n + 1`, `n` within the cap, from the induction hypothesis at
fuel `n`: by cases on its annotation.  (GENERATED from `two_fwdC`.) -/
theorem two_fwdA (lib : Lib) (gul : Noun) (code : Bell → Option Nomm) (ans : CallAns) (cp : Nat)
    (hN : ∀ {n : Nat} {t : Trace} {s f : Noun} {r : Tone}, n ≤ cp → minkF lib gul n t s f = some r →
      Ev (fun m => ans.askN m t s f) r)
    (hD : ∀ {n : Nat} {bl : Bell} {nb : Nomm} {t : Trace} {y : Noun} {r : Tone}, n ≤ cp → code bl = some nb →
      Fits bl.less y → minkF lib gul n t y bl.fol = some r → Ev (fun m => ans.ask m t y bl) r)
    (n : Nat) (hn : n ≤ cp)
    (IH : ∀ {P f nm t x r}, Annot lib code P f nm → P x → minkF lib gul n t x f = some r →
      Ev (fun m => nommA lib gul ans m t x nm) r)
    {P : Noun → Prop} {b c : Noun} {nm : Nomm} {t : Trace} {x : Noun} {r : Tone}
    (hA : Annot lib code P (n3 (A 2) b c) nm) (hP : P x)
    (hrun : minkF lib gul (n + 1) t x (n3 (A 2) b c) = some r) :
    Ev (fun m => nommA lib gul ans m t x nm) r := by
  have hrun' := hrun
  rw [minkF_succ_eq] at hrun'
  simp only [minkStep] at hrun'
  apply Ev.succ
  simp only [nommAS_succ]
  cases hA with
  | indirect hp hq =>
    simp only [nommStepA]
    exact ev_tbind (fun _ e1 => IH hp hP e1) (fun _ _ _ e1 => ev_tbind (fun _ e2 => IH hq hP e2)
      (fun _ _ _ e3 => hN hn e3) e1) hrun'
  | direct hp hq hcode hy hg =>
    rename_i p' q' bl k nb
    simp only [nommStepA]
    refine ev_tbind (fun _ e1 => IH hp hP e1) (fun y _ hxy e1 => ev_tbind (fun _ e2 => IH hq hP e2)
      (fun g r2 hxg e2 => ?_) e1) hrun'
    have hgf := hg x gul g hP ⟨_, mink_nil_of_zero hxg⟩
    have hfit := hy x gul y hP ⟨_, mink_nil_of_zero hxy⟩
    subst hgf
    exact hD hn hcode hfit e2
  | inline hp htot hq _hfs =>
    rename_i g p' q'
    simp only [nommStepA]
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
    simp only [nommStepA]
    rfl
  | fold hv =>
    cases mink_det_zero (hv x gul hP) hrun
    exact ⟨0, fun _ _ => rfl⟩
  | bareLit hb => simp [isBare] at hb

/-! ## The forward direction, capped -/

/-- **What `+mink` returns on a formula with a fuel `n ≤ cp + 1`, the reference over the answers `ans` returns**,
for any answers that answer the indirect calls (`hN`) and the direct calls at a subject that fits (`hD`) that
`+mink` runs within `cp`, and push the frame of the reference at `%mean` (`hfrm`).  (GENERATED from
`nomm_fwd_cap`.) -/
theorem nommA_fwd_ans (lib : Lib) (gul : Noun) (code : Bell → Option Nomm) (ans : CallAns) (cp : Nat)
    (hN : ∀ {n : Nat} {t : Trace} {s f : Noun} {r : Tone}, n ≤ cp → minkF lib gul n t s f = some r →
      Ev (fun m => ans.askN m t s f) r)
    (hD : ∀ {n : Nat} {bl : Bell} {nb : Nomm} {t : Trace} {y : Noun} {r : Tone}, n ≤ cp → code bl = some nb →
      Fits bl.less y → minkF lib gul n t y bl.fol = some r → Ev (fun m => ans.ask m t y bl) r)
    (hfrm : ∀ b k trap, ans.frm b k trap = (Tag.mean, trap)) :
    ∀ n P f nm t x r, n ≤ cp + 1 → (isBare f = true → n ≤ cp) → Annot lib code P f nm → P x →
      minkF lib gul n t x f = some r →
      Ev (fun m => nommA lib gul ans m t x nm) r := by
  intro n
  induction n with
  | zero => intro P f nm t x r _ _ _ _ h; simp [minkF] at h
  | succ n ih =>
  intro P f nm t x r hn1 hbare hA hP h
  have hn : n ≤ cp := by omega
  have IH : ∀ {P f nm t x r}, Annot lib code P f nm → P x → minkF lib gul n t x f = some r →
      Ev (fun m => nommA lib gul ans m t x nm) r := fun hA hP h => ih _ _ _ _ _ _ (by omega) (fun _ => hn) hA hP h
  have h0 := h
  rw [minkF_succ_eq] at h
  apply Ev.succ
  simp only [nommAS_succ]
  cases hA with
  | cons hA1 hA2 =>
    simp only [minkStep] at h
    simp only [nommStepA]
    exact ev_tbind (fun _ h1 => IH hA1 hP h1) (fun _ _ _ h1 => ev_tbind (fun _ h2 => IH hA2 hP h2)
      (fun _ _ _ h3 => by cases h3; exact Ev.const _) h1) h
  | @n0 _ axis =>
    simp only [minkStep] at h
    refine ⟨0, fun _ _ => ?_⟩
    simp only [nommStepA]
    cases hs : slot? axis x <;> simp only [hs] at h ⊢ <;> exact h
  | n1 =>
    simp only [minkStep] at h
    exact ⟨0, fun _ _ => h⟩
  | indirect hA1 hA2 =>
    simp only [minkStep] at h
    simp only [nommStepA]
    exact ev_tbind (fun _ h1 => IH hA1 hP h1) (fun _ _ _ h1 => ev_tbind (fun _ h2 => IH hA2 hP h2)
      (fun _ _ _ h3 => hN hn h3) h1) h
  | direct hA1 hA2 hcode hy hg =>
    rename_i b c p q bl k nb
    simp only [minkStep] at h
    simp only [nommStepA]
    refine ev_tbind (fun _ h1 => IH hA1 hP h1) (fun y _ hxy h1 => ev_tbind (fun _ h2 => IH hA2 hP h2)
      (fun g r2 hxg h2 => ?_) h1) h
    have hgf := hg x gul g hP ⟨n, mink_nil_of_zero hxg⟩
    have hfit := hy x gul y hP ⟨n, mink_nil_of_zero hxy⟩
    subst hgf
    exact hD hn hcode hfit h2
  | inline hA1 htot hA2 _hfs =>
    rename_i b c g p q
    simp only [minkStep] at h
    simp only [nommStepA]
    refine ev_tbind (fun _ h1 => IH hA1 hP h1) (fun y r1 hxy h1 => ?_) h
    rcases tbind_eq_some h1 with ⟨g', hg', h2⟩ | ⟨hrc, hnz⟩
    · have := mink_det_zero (htot x gul hP) hg'
      cases this
      exact IH hA2 (img_of hP hxy) h2
    · exact absurd (mink_det_zero (htot x gul hP) hrc) (hnz g)
  | n3 hA1 =>
    simp only [minkStep] at h
    simp only [nommStepA]
    exact ev_tbind (fun _ h1 => IH hA1 hP h1) (fun _ _ _ h1 => by cases h1; exact Ev.const _) h
  | n4 hA1 =>
    simp only [minkStep] at h
    simp only [nommStepA]
    refine ev_tbind (fun _ h1 => IH hA1 hP h1) (fun v _ _ h1 => ⟨0, fun _ _ => ?_⟩) h
    cases v <;> exact h1
  | n5 hA1 hA2 =>
    simp only [minkStep] at h
    simp only [nommStepA]
    exact ev_tbind (fun _ h1 => IH hA1 hP h1) (fun _ _ _ h1 => ev_tbind (fun _ h2 => IH hA2 hP h2)
      (fun _ _ _ h3 => by cases h3; exact Ev.const _) h1) h
  | n6 hA1 hA2 hA3 =>
    simp only [minkStep] at h
    simp only [nommStepA]
    refine ev_tbind (fun _ h1 => IH hA1 hP h1) (fun v _ _ h1 => ?_) h
    match v, h1 with
    | Noun.cell _ _, h1 => exact ⟨0, fun _ _ => h1⟩
    | Noun.atom 0, h1 => exact IH hA2 hP h1
    | Noun.atom 1, h1 => exact IH hA3 hP h1
    | Noun.atom (k + 2), h1 => exact ⟨0, fun _ _ => h1⟩
  | n7 hA1 hA2 =>
    simp only [minkStep] at h
    simp only [nommStepA]
    exact ev_tbind (fun _ h1 => IH hA1 hP h1) (fun _ _ hxy h1 => IH hA2 (img_of hP hxy) h1) h
  | n8 hA1 hA2 =>
    rename_i b c p q
    simp only [minkStep] at h
    simp only [nommStepA]
    rcases tbind_eq_some h with ⟨y, hy, h1⟩ | ⟨hb, hnz⟩
    · obtain ⟨m1, e1⟩ := IH hA1 hP hy
      obtain ⟨m2, e2⟩ := IH hA2 ⟨x, y, gul, hP, ⟨n, mink_nil_of_zero hy⟩, rfl⟩ h1
      refine ⟨m1 + m2 + 2, fun m hm => ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
      show tbind _ _ = _
      have e1' : nommA lib gul ans (k + 1) t x p = some (Tone.zero y) := e1 (k + 1) (by omega)
      rw [nommAS_cons_n0, e1', tbind_zero, tbind_zero]
      exact e2 (k + 2) (by omega)
    · obtain ⟨m1, e1⟩ := IH hA1 hP hb
      refine ⟨m1 + 2, fun m hm => ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
      show tbind _ _ = _
      have e1' : nommA lib gul ans (k + 1) t x p = some r := e1 (k + 1) (by omega)
      rw [nommAS_cons_n0, e1', tbind_nonzero' hnz, tbind_nonzero' hnz]
  | n9 hA1 hA2 =>
    rename_i axis c q rr
    simp only [minkStep] at h
    simp only [nommStepA]
    refine ev_tbind (fun _ h1 => IH hA1 hP h1) (fun core r1 hxc h1 => ?_) h
    have hQ : Img lib P c core := img_of hP hxc
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := by
      cases n with
      | zero => simp [minkF] at hxc
      | succ n' => exact ⟨n', rfl⟩
    have hrun : minkF lib gul (n' + 2) t core (n3 (A 2) (slot 1) (slot axis)) = some r1 := by
      rw [minkF_invoke]
      cases hs : slot? axis core <;> simp only [hs] at h1 ⊢ <;> exact h1
    exact two_fwdA lib gul code ans cp hN hD (n' + 1) hn IH hA2 hQ hrun
  | bare hb =>
    obtain ⟨N0, e0⟩ := hN (hbare hb) h0
    refine ⟨N0 + 2, fun m hm => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp only [nommStepA]
    rw [nommAS_n0]
    simp only [slot?_one, tbind_zero]
    rw [show nommA lib gul ans (k + 1) t x (Nomm.n1 f) = some (Tone.zero f) from rfl, tbind_zero]
    exact e0 (k + 1) (by omega)
  | @memo _ hh f' nm' htot hA1 =>
    have hst : stopTag Tag.memo = false := by decide
    simp only [minkStep, hst, Bool.false_eq_true, if_false] at h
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
    obtain ⟨m0, e0⟩ := two_fwdA lib gul code ans cp hN hD (n' + 1) hn IH hA1 hP hrun
    exact ⟨m0, fun m hm => e0 (m + 1) (by omega)⟩
  | n10 hax hA1 hA2 =>
    simp only [minkStep, hax, if_false] at h
    simp only [nommStepA, hax, if_false]
    refine ev_tbind (fun _ h1 => IH hA2 hP h1) (fun _ _ _ h1 => ev_tbind (fun _ h2 => IH hA1 hP h2)
      (fun _ _ _ h3 => ⟨0, fun _ _ => ?_⟩) h1) h
    split at h3 <;> simp_all
  | n11s hA1 =>
    simp only [minkStep] at h
    simp only [nommStepA]
    exact ev_tbind (fun _ h1 => IH hA1 hP h1) (fun _ _ _ h1 => by cases h1; exact Ev.const _) h
  | n11d hA1 hA2 =>
    simp only [minkStep] at h
    simp only [nommStepA]
    exact ev_tbind (fun _ h1 => IH hA1 hP h1) (fun _ _ _ h1 => ev_tbind (fun _ h2 => IH hA2 hP h2)
      (fun _ _ _ h3 => by cases h3; exact Ev.const _) h1) h
  | n11c hA1 hA2 =>
    simp only [minkStep] at h
    simp only [nommStepA, stopTag_zero, Bool.false_eq_true, if_false]
    exact ev_tbind (fun _ h1 => IH hA1 hP h1) (fun _ _ _ h1 => ev_tbind (fun _ h2 => IH hA2 hP h2)
      (fun _ _ _ h3 => by cases h3; exact Ev.const _) h1) h
  | mean hA1 hA2 =>
    have hst : stopTag Tag.mean = true := by decide
    simp only [minkStep, hst, if_true] at h
    simp only [nommStepA, hfrm]
    exact ev_tbind (fun _ h1 => IH hA1 hP h1) (fun _ _ _ h1 => ev_tbind (fun _ h2 => IH hA2 hP h2)
      (fun _ _ _ h3 => by cases h3; exact Ev.const _) h1) h
  | n12 hA1 hA2 =>
    simp only [minkStep] at h
    simp only [nommStepA]
    refine ev_tbind (fun _ h1 => IH hA1 hP h1) (fun _ _ _ h1 => ev_tbind (fun _ h2 => IH hA2 hP h2)
      (fun _ _ _ h3 => ⟨0, fun _ _ => ?_⟩) h1) h
    split at h3
    · simp_all
    · rw [if_neg (by assumption)]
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
    simp only [nommStepA]
    rfl
  | fold hv =>
    cases mink_det_zero (hv x gul hP) h0
    exact ⟨0, fun _ _ => rfl⟩
  | six0 hb hA2 =>
    simp only [minkStep] at h
    show Ev (fun m => nommA lib gul ans (m + 1) t x _) r
    rcases tbind_eq_some h with ⟨v, hv, h1⟩ | ⟨hv, hnz⟩
    · cases mink_det_zero (hb x gul hP) hv
      obtain ⟨m0, e⟩ := IH hA2 hP h1
      exact ⟨m0, fun m hm => e (m + 1) (by omega)⟩
    · exact absurd (mink_det_zero (hb x gul hP) hv) (hnz _)
  | six1 hb hA2 =>
    simp only [minkStep] at h
    show Ev (fun m => nommA lib gul ans (m + 1) t x _) r
    rcases tbind_eq_some h with ⟨v, hv, h1⟩ | ⟨hv, hnz⟩
    · cases mink_det_zero (hb x gul hP) hv
      obtain ⟨m0, e⟩ := IH hA2 hP h1
      exact ⟨m0, fun m hm => e (m + 1) (by omega)⟩
    · exact absurd (mink_det_zero (hb x gul hP) hv) (hnz _)
  | n8g hA1 hA2 hA3 =>
    rename_i b c p r' q
    simp only [minkStep] at h
    simp only [nommStepA]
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
      show tbind (nommA lib gul ans (k + 1) t x (Nomm.cons p r')) _ = _
      have e1' : nommA lib gul ans k t x p = some (Tone.zero y) := e1 k (by omega)
      have e3' : nommA lib gul ans k t x r' = some (Tone.zero x) := e3 k (by omega)
      rw [nommAS_cons, e1', tbind_zero, e3', tbind_zero, tbind_zero]
      exact e2 (k + 1) (by omega)
    · obtain ⟨m1, e1⟩ := IH hA1 hP hb
      refine ⟨m1 + 1, fun m hm => ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      show tbind (nommA lib gul ans (k + 1) t x (Nomm.cons p r')) _ = _
      have e1' : nommA lib gul ans k t x p = some r := e1 k (by omega)
      rw [nommAS_cons, e1', tbind_nonzero' hnz, tbind_nonzero' hnz]
  | n8l hb hA =>
    rename_i b c y d q
    simp only [minkStep] at h
    simp only [nommStepA]
    obtain ⟨hby, rfl⟩ := hb x gul hP
    rcases tbind_eq_some h with ⟨y', hy', h1⟩ | ⟨hb', hnz⟩
    · cases mink_det_zero hby hy'
      obtain ⟨m2, e2⟩ := IH hA ⟨x, y, gul, hP, hby, rfl⟩ h1
      refine ⟨m2 + 1, fun m hm => ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      show tbind (nommA lib gul ans (k + 1) t x (Nomm.n1 _)) _ = _
      rw [nommAS_n1, tbind_zero]
      exact e2 (k + 1) (by omega)
    · exact absurd (mink_det_zero hby hb') (hnz _)
  | bareLit hb hd =>
    obtain rfl := hd x hP
    obtain ⟨N0, e0⟩ := hN (hbare hb) h0
    refine ⟨N0 + 2, fun m hm => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp only [nommStepA]
    rw [nommAS_n1, tbind_zero, nommAS_n1, tbind_zero]
    exact e0 (k + 1) (by omega)

/-! ## The answers of the run -/

/-- The capped reference grows with the fuel. -/
theorem nommC_le (lib : Lib) (gul : Noun) (code : Bell → Option Nomm) (c : Nat) {n m : Nat} (hle : n ≤ m)
    (t : Trace) (s : Noun) (nm : Nomm) :
    OptLe (nommC lib gul code c n t s nm) (nommC lib gul code c m t s nm) := by
  induction hle with
  | refl => exact fun _ h => h
  | step _ ih => exact fun a h => nommC_succ_le lib gul code c _ t s nm a (ih a h)

/-- **The answers of the run**: the capped answers, restricted to the direct calls that `+mink` finishes with the
fuel `c`.  (At `libT`, as `CallAns.cap`.) -/
def CallAns.capM (code : Bell → Option Nomm) (gul : Noun) (c : Nat) : CallAns where
  ask := fun n t s b =>
    if (minkF libT gul c t s b.fol).isSome then (CallAns.cap code gul c).ask n t s b else none
  askN := askNCap libT gul c

theorem capM_ask_of {code : Bell → Option Nomm} {gul : Noun} {c n : Nat} {t : Trace} {s : Noun} {b : Bell}
    (hg : (minkF libT gul c t s b.fol).isSome = true) :
    (CallAns.capM code gul c).ask n t s b = (CallAns.cap code gul c).ask n t s b := by
  show (if (minkF libT gul c t s b.fol).isSome then (CallAns.cap code gul c).ask n t s b else none) = _
  rw [if_pos hg]

/-- An answer of `capM` is a capped answer at a call that `+mink` finishes within the cap. -/
theorem capM_ask_some {code : Bell → Option Nomm} {gul : Noun} {c n : Nat} {t : Trace} {s : Noun} {b : Bell}
    {r : Tone} (h : (CallAns.capM code gul c).ask n t s b = some r) :
    (minkF libT gul c t s b.fol).isSome = true ∧ (CallAns.cap code gul c).ask n t s b = some r := by
  have h' : (if (minkF libT gul c t s b.fol).isSome then (CallAns.cap code gul c).ask n t s b else none) =
      some r := h
  by_cases hg : (minkF libT gul c t s b.fol).isSome = true
  · rw [if_pos hg] at h'
    exact ⟨hg, h'⟩
  · rw [if_neg hg] at h'
    cases h'

/-- **The sub-run fact over the answers of the run**: where `+mink` returns with the fuel `n ≤ c + 1` on the
formula of an annotated nomm, a formula not under `%bare`, the reference over `capM` returns the same at some
fuel. -/
theorem nommA_fwd_capM {code : Bell → Option Nomm} (hc : CodeOK libT code) {gul : Noun} {c n : Nat}
    {P : Noun → Prop} {f : Noun} {nm : Nomm} {t : Trace} {x : Noun} {r : Tone} (hn : n ≤ c + 1)
    (hb : isBare f = false) (hA : Annot libT code P f nm) (hP : P x) (h : minkF libT gul n t x f = some r) :
    ∃ m, nommA libT gul (CallAns.capM code gul c) m t x nm = some r := by
  refine (nommA_fwd_ans libT gul code (CallAns.capM code gul c) c (fun hn' h' => ev_ask hn' h') ?_
    (fun _ _ _ => rfl) n P f nm t x r hn (fun e => by rw [hb] at e; cases e) hA hP h).exists
  intro n' bl nb t' y r' hn' hcode hfit h'
  have hg : (minkF libT gul c t' y bl.fol).isSome = true := by
    rw [minkF_le libT gul hn' t' y bl.fol r' h']
    rfl
  obtain ⟨m0, e0⟩ := nomm_fwd_cap libT gul code hc c n' _ bl.fol nb t' y r' (by omega) (fun _ => hn')
    (hc bl nb hcode) hfit h'
  refine ⟨m0, fun m hm => ?_⟩
  show (CallAns.capM code gul c).ask m t' y bl = some r'
  rw [capM_ask_of hg]
  show (code bl).bind (fun nb => nommC libT gul code c m t' y nb) = some r'
  rw [hcode]
  exact e0 m hm

/-- **An answer of `capM` at a bell with code, on a subject that fits, is the answer of `+mink` with the fuel
`c`.**  (Forward and the answers are functions: no converse of the agreement is used.) -/
theorem capM_ask_mink {code : Bell → Option Nomm} (hc : CodeOK libT code) {gul : Noun} {c m : Nat} {t : Trace}
    {x : Noun} {b : Bell} {nb : Nomm} {r : Tone} (hb : code b = some nb) (hx : Fits b.less x)
    (h : (CallAns.capM code gul c).ask m t x b = some r) : minkF libT gul c t x b.fol = some r := by
  obtain ⟨hg, hcap⟩ := capM_ask_some h
  obtain ⟨r', hr'⟩ := Option.isSome_iff_exists.mp hg
  obtain ⟨m0, e0⟩ := nomm_fwd_cap libT gul code hc c c _ b.fol nb t x r' (by omega) (fun _ => Nat.le_refl c)
    (hc b nb hb) hx hr'
  have h1 : nommC libT gul code c m t x nb = some r := by
    have h0 : (code b).bind (fun nb => nommC libT gul code c m t x nb) = some r := hcap
    rw [hb] at h0
    exact h0
  have h2 := nommC_le libT gul code c (Nat.le_max_left m m0) t x nb r h1
  have h3 : nommC libT gul code c (max m m0) t x nb = some r' := e0 (max m m0) (Nat.le_max_right m m0)
  rw [h2] at h3
  cases h3
  exact hr'

end SkaModel
end Formalization

#print axioms Formalization.SkaModel.nommA_fwd_ans
#print axioms Formalization.SkaModel.nommA_fwd_capM
#print axioms Formalization.SkaModel.capM_ask_mink
