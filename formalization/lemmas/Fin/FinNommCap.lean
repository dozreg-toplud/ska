import lemmas.Run.NommAFacts
import lemmas.Ska.NommAgree
import lemmas.Run.Model.Ska.Interp

/-!
# The nomm agrees with `+mink` with the indirect calls answered below the fuel of `+mink` (track FIN, run sixteen)

The forward induction of the assembly (`FinContract.lean`) goes by the fuel of the reference BY FORMULA
(`minkF`).  (PROG) is about the reference BY NOMM (`nommF`), which hands its own fuel to `+mink` at an indirect
call; that fuel is not below the fuel of `+mink` on the formula (the nomm of `[9 a c]` needs one more).  What is
true, and what the induction needs, is the sub-run fact: THE INDIRECT CALLS THAT THE RUN OF THE NOMM MEETS RETURN
BELOW THE FUEL OF `+mink` ON THE FORMULA.  It is said here over the reference over answers (`nommA`,
`lemmas/Run/Model/Ska/NommA.lean`):

* `askNCap lib gul c`: the indirect call answered by `+mink` at the fuel handed or `c`, the lesser; a formula
  under `%bare` is answered by `+mink` at the fuel handed (ONE EXCEPTION, and a needed one: the nomm of a formula
  under `%bare` is the indirect call of the formula itself, which has the fuel of the whole; the interpreter runs
  `+mink` at such a formula with no compile, `topBody`, so the induction of the assembly needs no hypothesis
  there);
* `nommC lib gul code c`: the reference by nomm with that answer at the indirect call (the text of `nommF`), and
  `CallAns.cap code gul c`, the answers whose `nommA` it is (`nommA_cap`): `ask` is `nommC` of the callee at the
  fuel handed, by its own recursion, since the direct callees meet indirect calls too; `CallAns.cap_mono`;
* **`nomm_fwd_cap`**: where `+mink` returns on the formula with the fuel `n ≤ c + 1`, the nomm returns the same
  over the answers capped at `c`, at every fuel from some fuel on.  `nommA_fwd_cap` says it of `nommA` at `libT`.

The proof is the script of `nomm_fwd` (`lemmas/Ska/NommAgree.lean`); the indirect call is the one place that
differs (`ev_ask`), with the two `%bare` cases (`askNCap_bare`).
-/

namespace Formalization
namespace SkaModel

open Nock Formalization.SkaModel.Comp

/-! ## The capped answers -/

/-- **The indirect call, capped at `c`**: `+mink` at the fuel handed or `c`, the lesser; under `%bare`, `+mink`
at the fuel handed. -/
def askNCap (lib : Lib) (gul : Noun) (c n : Nat) : Trace → Noun → Noun → Option Tone :=
  fun t s f => if isBare f = true then minkF lib gul n t s f else minkF lib gul (min n c) t s f

/-- **The reference by nomm with the indirect calls capped at `c`**: the text of `nommF`. -/
def nommC (lib : Lib) (gul : Noun) (code : Bell → Option Nomm) (c : Nat) : Nat → Trace → Noun → Nomm → Option Tone
  | 0 => fun _ _ _ => none
  | n + 1 => nommStep lib gul code (nommC lib gul code c n) (askNCap lib gul c n)

theorem nommC_succ (lib : Lib) (gul : Noun) (code : Bell → Option Nomm) (c n : Nat) :
    nommC lib gul code c (n + 1) = nommStep lib gul code (nommC lib gul code c n) (askNCap lib gul c n) :=
  rfl

theorem nommC_n0 (lib : Lib) (gul : Noun) (code : Bell → Option Nomm) (c m : Nat) (t : Trace)
    (s : Noun) (axis : Nat) :
    nommC lib gul code c (m + 1) t s (Nomm.n0 axis) =
      (match slot? axis s with | none => some (Tone.two t) | some p => some (Tone.zero p)) := by
  simp only [nommC_succ, nommStep]; cases slot? axis s <;> rfl

theorem nommC_cons_n0 (lib : Lib) (gul : Noun) (code : Bell → Option Nomm) (c k : Nat) (t : Trace)
    (x : Noun) (p : Nomm) :
    nommC lib gul code c (k + 2) t x (Nomm.cons p (Nomm.n0 1)) =
      tbind (nommC lib gul code c (k + 1) t x p) (fun a => some (Tone.zero (C a x))) := by
  rw [nommC_succ]
  simp only [nommStep]
  rw [nommC_n0]
  simp

theorem nommC_cons (lib : Lib) (gul : Noun) (code : Bell → Option Nomm) (c k : Nat) (t : Trace)
    (x : Noun) (p q : Nomm) :
    nommC lib gul code c (k + 1) t x (Nomm.cons p q) =
      tbind (nommC lib gul code c k t x p) fun a =>
        tbind (nommC lib gul code c k t x q) fun b => some (Tone.zero (C a b)) := rfl

theorem nommC_n1 (lib : Lib) (gul : Noun) (code : Bell → Option Nomm) (c k : Nat) (t : Trace)
    (x v : Noun) : nommC lib gul code c (k + 1) t x (Nomm.n1 v) = some (Tone.zero v) := rfl

/-- What `+mink` returns with a fuel within the cap, the capped answer returns from that fuel on. -/
theorem ev_ask {lib : Lib} {gul : Noun} {c n : Nat} (hn : n ≤ c) {t : Trace} {s f : Noun} {r : Tone}
    (h : minkF lib gul n t s f = some r) : Ev (fun m => askNCap lib gul c m t s f) r := by
  refine ⟨n, fun m hm => ?_⟩
  show (if isBare f = true then minkF lib gul m t s f else minkF lib gul (min m c) t s f) = some r
  split
  · exact minkF_le lib gul hm _ _ _ _ h
  · exact minkF_le lib gul (Nat.le_min.2 ⟨hm, hn⟩) _ _ _ _ h

/-- Under `%bare` the capped answer is `+mink`. -/
theorem askNCap_bare {lib : Lib} {gul : Noun} {c m : Nat} {t : Trace} {s f : Noun} {r : Tone}
    (hb : isBare f = true) (h : minkF lib gul m t s f = some r) : askNCap lib gul c m t s f = some r := by
  show (if isBare f = true then minkF lib gul m t s f else minkF lib gul (min m c) t s f) = some r
  rw [if_pos hb]; exact h

/-! ## The call -/

/-- A call `[2 b c]` that `+mink` runs with fuel `n + 1`, `n` within the cap, from the induction hypothesis at
fuel `n`: by cases on its annotation. -/
theorem two_fwdC (lib : Lib) (gul : Noun) (code : Bell → Option Nomm) (hc : CodeOK lib code)
    (cp n : Nat) (hn : n ≤ cp)
    (IH : ∀ {P f nm t x r}, Annot lib code P f nm → P x → minkF lib gul n t x f = some r →
      Ev (fun m => nommC lib gul code cp m t x nm) r)
    {P : Noun → Prop} {b c : Noun} {nm : Nomm} {t : Trace} {x : Noun} {r : Tone}
    (hA : Annot lib code P (n3 (A 2) b c) nm) (hP : P x)
    (hrun : minkF lib gul (n + 1) t x (n3 (A 2) b c) = some r) :
    Ev (fun m => nommC lib gul code cp m t x nm) r := by
  have hrun' := hrun
  rw [minkF_succ_eq] at hrun'
  simp only [minkStep] at hrun'
  apply Ev.succ
  simp only [nommC_succ]
  cases hA with
  | indirect hp hq =>
    simp only [nommStep]
    exact ev_tbind (fun _ e1 => IH hp hP e1) (fun _ _ _ e1 => ev_tbind (fun _ e2 => IH hq hP e2)
      (fun _ _ _ e3 => ev_ask hn e3) e1) hrun'
  | direct hp hq hcode hy hg =>
    rename_i p' q' bl k nb
    simp only [nommStep]
    refine ev_tbind (fun _ e1 => IH hp hP e1) (fun y _ hxy e1 => ev_tbind (fun _ e2 => IH hq hP e2)
      (fun g r2 hxg e2 => ?_) e1) hrun'
    have hgf := hg x gul g hP ⟨_, mink_nil_of_zero hxg⟩
    have hfit := hy x gul y hP ⟨_, mink_nil_of_zero hxy⟩
    subst hgf
    simp only [hcode, Option.bind_some]
    exact IH (hc bl nb hcode) hfit e2
  | inline hp htot hq =>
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
  | fold hv =>
    cases mink_det_zero (hv x gul hP) hrun
    exact ⟨0, fun _ _ => rfl⟩
  | bareLit hb => simp [isBare] at hb

/-! ## The forward direction, capped -/

/-- **What `+mink` returns on a formula with a fuel `n ≤ c + 1`, its nomm returns with the indirect calls capped
at `c`.** -/
theorem nomm_fwd_cap (lib : Lib) (gul : Noun) (code : Bell → Option Nomm) (hc : CodeOK lib code) (cp : Nat) :
    ∀ n P f nm t x r, n ≤ cp + 1 → Annot lib code P f nm → P x → minkF lib gul n t x f = some r →
      Ev (fun m => nommC lib gul code cp m t x nm) r := by
  intro n
  induction n with
  | zero => intro P f nm t x r _ _ _ h; simp [minkF] at h
  | succ n ih =>
  intro P f nm t x r hn1 hA hP h
  have hn : n ≤ cp := by omega
  have IH : ∀ {P f nm t x r}, Annot lib code P f nm → P x → minkF lib gul n t x f = some r →
      Ev (fun m => nommC lib gul code cp m t x nm) r := fun hA hP h => ih _ _ _ _ _ _ (by omega) hA hP h
  have h0 := h
  rw [minkF_succ_eq] at h
  apply Ev.succ
  simp only [nommC_succ]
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
      (fun _ _ _ h3 => ev_ask hn h3) h1) h
  | direct hA1 hA2 hcode hy hg =>
    rename_i b c p q bl k nb
    simp only [minkStep] at h
    simp only [nommStep]
    refine ev_tbind (fun _ h1 => IH hA1 hP h1) (fun y _ hxy h1 => ev_tbind (fun _ h2 => IH hA2 hP h2)
      (fun g r2 hxg h2 => ?_) h1) h
    have hgf := hg x gul g hP ⟨n, mink_nil_of_zero hxg⟩
    have hfit := hy x gul y hP ⟨n, mink_nil_of_zero hxy⟩
    subst hgf
    simp only [hcode, Option.bind_some]
    exact IH (hc bl nb hcode) hfit h2
  | inline hA1 htot hA2 =>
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
      have e1' : nommC lib gul code cp (k + 1) t x p = some (Tone.zero y) := e1 (k + 1) (by omega)
      rw [nommC_cons_n0, e1', tbind_zero, tbind_zero]
      exact e2 (k + 2) (by omega)
    · obtain ⟨m1, e1⟩ := IH hA1 hP hb
      refine ⟨m1 + 2, fun m hm => ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
      show tbind _ _ = _
      have e1' : nommC lib gul code cp (k + 1) t x p = some r := e1 (k + 1) (by omega)
      rw [nommC_cons_n0, e1', tbind_nonzero' hnz, tbind_nonzero' hnz]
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
    exact two_fwdC lib gul code hc cp (n' + 1) hn IH hA2 hQ hrun
  | bare hb =>
    refine ⟨n + 2, fun m hm => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp only [nommStep]
    rw [nommC_n0]
    simp only [slot?_one, tbind_zero]
    rw [show nommC lib gul code cp (k + 1) t x (Nomm.n1 f) = some (Tone.zero f) from rfl, tbind_zero]
    exact askNCap_bare hb (minkF_le lib gul (by omega) _ _ _ _ h0)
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
    obtain ⟨m0, e0⟩ := two_fwdC lib gul code hc cp (n' + 1) hn IH hA1 hP hrun
    exact ⟨m0, fun m hm => e0 (m + 1) (by omega)⟩
  | n10 hax hA1 hA2 =>
    simp only [minkStep, hax, if_false] at h
    simp only [nommStep, hax, if_false]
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
    simp only [nommStep, stopTag_zero, Bool.false_eq_true, if_false]
    exact ev_tbind (fun _ h1 => IH hA1 hP h1) (fun _ _ _ h1 => ev_tbind (fun _ h2 => IH hA2 hP h2)
      (fun _ _ _ h3 => by cases h3; exact Ev.const _) h1) h
  | mean hA1 hA2 =>
    have hst : stopTag Tag.mean = true := by decide
    simp only [minkStep, hst, if_true] at h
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
    simp only [nommStep]
    rfl
  | fold hv =>
    cases mink_det_zero (hv x gul hP) h0
    exact ⟨0, fun _ _ => rfl⟩
  | six0 hb hA2 =>
    simp only [minkStep] at h
    show Ev (fun m => nommC lib gul code cp (m + 1) t x _) r
    rcases tbind_eq_some h with ⟨v, hv, h1⟩ | ⟨hv, hnz⟩
    · cases mink_det_zero (hb x gul hP) hv
      obtain ⟨m0, e⟩ := IH hA2 hP h1
      exact ⟨m0, fun m hm => e (m + 1) (by omega)⟩
    · exact absurd (mink_det_zero (hb x gul hP) hv) (hnz _)
  | six1 hb hA2 =>
    simp only [minkStep] at h
    show Ev (fun m => nommC lib gul code cp (m + 1) t x _) r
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
      show tbind (nommC lib gul code cp (k + 1) t x (Nomm.cons p r')) _ = _
      have e1' : nommC lib gul code cp k t x p = some (Tone.zero y) := e1 k (by omega)
      have e3' : nommC lib gul code cp k t x r' = some (Tone.zero x) := e3 k (by omega)
      rw [nommC_cons, e1', tbind_zero, e3', tbind_zero, tbind_zero]
      exact e2 (k + 1) (by omega)
    · obtain ⟨m1, e1⟩ := IH hA1 hP hb
      refine ⟨m1 + 1, fun m hm => ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      show tbind (nommC lib gul code cp (k + 1) t x (Nomm.cons p r')) _ = _
      have e1' : nommC lib gul code cp k t x p = some r := e1 k (by omega)
      rw [nommC_cons, e1', tbind_nonzero' hnz, tbind_nonzero' hnz]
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
      show tbind (nommC lib gul code cp (k + 1) t x (Nomm.n1 _)) _ = _
      rw [nommC_n1, tbind_zero]
      exact e2 (k + 1) (by omega)
    · exact absurd (mink_det_zero hby hb') (hnz _)
  | bareLit hb hd =>
    obtain rfl := hd x hP
    refine ⟨n + 2, fun m hm => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp only [nommStep]
    rw [nommC_n1, tbind_zero, nommC_n1, tbind_zero]
    exact askNCap_bare hb (minkF_le lib gul (by omega) _ _ _ _ h0)

/-! ## Over `nommA` -/

/-- **The capped answers**: a direct call is `nommC` of the callee at the fuel handed, an indirect one is
`askNCap`; the frame of `%mean` is the reference's. -/
def CallAns.cap (code : Bell → Option Nomm) (gul : Noun) (c : Nat) : CallAns where
  ask := fun n t s b => (code b).bind fun nb => nommC libT gul code c n t s nb
  askN := askNCap libT gul c

/-- **`nommC` is the reference over the capped answers**, at every fuel. -/
theorem nommA_cap (code : Bell → Option Nomm) (gul : Noun) (c : Nat) :
    ∀ n, nommA libT gul (CallAns.cap code gul c) n = nommC libT gul code c n
  | 0 => rfl
  | n + 1 => by
    show nommStepA libT gul (fun t s b => (code b).bind fun nb => nommC libT gul code c n t s nb)
      (nommA libT gul (CallAns.cap code gul c) n) (askNCap libT gul c n) (fun _ _ trap => (Tag.mean, trap)) =
        nommStep libT gul code (nommC libT gul code c n) (askNCap libT gul c n)
    rw [nommA_cap code gul c n]
    exact nommStepA_self libT gul code _ _

theorem askNCap_succ (lib : Lib) (gul : Noun) (c n : Nat) (t : Trace) (s f : Noun) :
    OptLe (askNCap lib gul c n t s f) (askNCap lib gul c (n + 1) t s f) := by
  intro r h
  have h' : (if isBare f = true then minkF lib gul n t s f else minkF lib gul (min n c) t s f) = some r := h
  show (if isBare f = true then minkF lib gul (n + 1) t s f else minkF lib gul (min (n + 1) c) t s f) = some r
  split
  · rename_i hb; rw [if_pos hb] at h'; exact minkF_le lib gul (Nat.le_succ n) _ _ _ _ h'
  · rename_i hb; rw [if_neg hb] at h'
    exact minkF_le lib gul (Nat.le_min.2 ⟨Nat.le_trans (Nat.min_le_left _ _) (Nat.le_succ n), Nat.min_le_right _ _⟩)
      _ _ _ _ h'

theorem nommC_succ_le (lib : Lib) (gul : Noun) (code : Bell → Option Nomm) (c : Nat) :
    ∀ (n : Nat) (t : Trace) (s : Noun) (nm : Nomm),
      OptLe (nommC lib gul code c n t s nm) (nommC lib gul code c (n + 1) t s nm)
  | 0, _, _, _ => fun _ h => by cases h
  | n + 1, t, s, nm => nommStep_mono lib gul code (fun t s nm => nommC_succ_le lib gul code c n t s nm)
      (fun t s f => askNCap_succ lib gul c n t s f) t s nm

/-- The capped answers grow with the fuel. -/
theorem CallAns.cap_mono (code : Bell → Option Nomm) (gul : Noun) (c : Nat) : (CallAns.cap code gul c).Mono where
  ask := fun n t x b r h => by
    have h' : (code b).bind (fun nb => nommC libT gul code c n t x nb) = some r := h
    show (code b).bind (fun nb => nommC libT gul code c (n + 1) t x nb) = some r
    cases hb : code b with
    | none => rw [hb] at h'; cases h'
    | some nb => rw [hb] at h'; exact nommC_succ_le libT gul code c n t x nb r h'
  askN := fun n t u f => askNCap_succ libT gul c n t u f

/-- **The sub-run fact over `nommA`**: where `+mink` returns on the formula of an annotated nomm with the fuel
`n ≤ c + 1`, the reference over the answers capped at `c` returns the same at some fuel. -/
theorem nommA_fwd_cap {code : Bell → Option Nomm} (hc : CodeOK libT code) {gul : Noun} {c n : Nat}
    {P : Noun → Prop} {f : Noun} {nm : Nomm} {t : Trace} {x : Noun} {r : Tone} (hn : n ≤ c + 1)
    (hA : Annot libT code P f nm) (hP : P x) (h : minkF libT gul n t x f = some r) :
    ∃ m, nommA libT gul (CallAns.cap code gul c) m t x nm = some r := by
  obtain ⟨m, hm⟩ := (nomm_fwd_cap libT gul code hc c n P f nm t x r hn hA hP h).exists
  exact ⟨m, by rw [nommA_cap]; exact hm⟩

#print axioms nomm_fwd_cap
#print axioms nommA_cap
#print axioms CallAns.cap_mono
#print axioms nommA_fwd_cap

end SkaModel
end Formalization
