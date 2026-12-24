import lemmas.Run.OracleAt
import lemmas.Run.NommAFacts
import lemmas.Run.Model.Ska.FolLoop
import lemmas.Ska.NommAgree
import lemmas.Ska.MinkTrace

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # The reference over answers (`nommA`): what the walk of (RUN) takes of it

Beside `nommA_ref` (`Run/NommAFacts.lean`: at the answers of the reference `nommA` IS `nommF`):

* `KindEq`, `nommA_callFree`, `nommA_fol`: on a nomm that holds no call the reference over answers and the
  reference return outcomes of the same kind (the same product, the same block, two crashes), whatever the
  answers, the frames of `%mean` and the traces.  A formula part that `+safe-fol-fol` passes holds no call: (FOL)
  is read at such a nomm.
* `nommA_prod`: where the products of the answers are products of the reference (`OracleAtA.prod`, `.prodN`), the
  answers do not read the content of mean frames (`.tr`, `.mkTr`) and the frame of `%mean` is a mean frame
  (`.frm`), a product of `nommA` is a product of `nommF` with some fuel: an annotation (`Fits`) that speaks of the
  products of the reference speaks of the products of `nommA`.

Track BWD (Fable 5.2), 2026-12-22.  No premise. -/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck

variable {σ : Type} {gul : Noun}

instance : Inhabited CallAns := ⟨{ ask := fun _ _ _ _ => none, askN := fun _ _ _ _ => none }⟩

/-! ## 2. A nomm with no call -/

/-- No call in the nomm: no `%2`, direct or indirect. -/
def callFree : Nomm → Bool
  | Nomm.cons p q => callFree p && callFree q
  | Nomm.n0 _ => true
  | Nomm.n1 _ => true
  | Nomm.n2 _ _ _ => false
  | Nomm.n3 p => callFree p
  | Nomm.n4 p => callFree p
  | Nomm.n5 p q => callFree p && callFree q
  | Nomm.n6 p q r => callFree p && callFree q && callFree r
  | Nomm.n7 p q => callFree p && callFree q
  | Nomm.n10 _ v q => callFree v && callFree q
  | Nomm.n11s _ q _ => callFree q
  | Nomm.n11d _ h q _ => callFree h && callFree q
  | Nomm.n12 p q => callFree p && callFree q
  | Nomm.mean p _ q _ _ => callFree p && callFree q

/-- Two outcomes of the same kind: the same product, the same block, or two crashes. -/
def KindEq : Option Tone → Option Tone → Prop
  | none, none => True
  | some (Tone.zero v), some (Tone.zero v') => v = v'
  | some (Tone.one v), some (Tone.one v') => v = v'
  | some (Tone.two _), some (Tone.two _) => True
  | _, _ => False

theorem KindEq.refl_zero (v : Noun) : KindEq (some (Tone.zero v)) (some (Tone.zero v)) := rfl

theorem KindEq.tbind {a b : Option Tone} {k k' : Noun → Option Tone} (h : KindEq a b)
    (hk : ∀ v, KindEq (k v) (k' v)) : KindEq (tbind a k) (tbind b k') := by
  cases a with
  | none => cases b with
    | none => exact h
    | some tb => cases tb <;> exact h.elim
  | some ta =>
    cases b with
    | none => cases ta <;> exact h.elim
    | some tb =>
      cases ta <;> cases tb <;> first | exact h.elim | (cases h; exact hk _) | exact h

/-- One level over answers and one level of the reference return outcomes of the same kind on a nomm with no
call, where the recursions do on its parts, in any two traces. -/
theorem nommStepA_callFree (lib : Lib) (gul : Noun) (code : Bell → Option Nomm)
    (ask : Trace → Noun → Bell → Option Tone) {go go' : Trace → Noun → Nomm → Option Tone}
    (mk mk' : Trace → Noun → Noun → Option Tone) (frm : Bell → Option Noun → Noun → Frame)
    (hg : ∀ nm, callFree nm = true → ∀ t t' s, KindEq (go t s nm) (go' t' s nm)) :
    ∀ (nm : Nomm), callFree nm = true → ∀ t t' s,
      KindEq (nommStepA lib gul ask go mk frm t s nm) (nommStep lib gul code go' mk' t' s nm) := by
  intro nm h t t' s
  cases nm with
  | cons p q =>
    simp only [callFree, Bool.and_eq_true] at h
    exact KindEq.tbind (hg p h.1 _ _ _) fun _ => KindEq.tbind (hg q h.2 _ _ _) fun _ => rfl
  | n0 ax =>
    simp only [nommStepA, nommStep]
    cases slot? ax s <;> first | exact True.intro | exact rfl
  | n1 _ => exact rfl
  | n2 _ _ _ => simp [callFree] at h
  | n3 p =>
    simp only [callFree] at h
    exact KindEq.tbind (hg p h _ _ _) fun _ => rfl
  | n4 p =>
    simp only [callFree] at h
    refine KindEq.tbind (hg p h _ _ _) fun x => ?_
    cases x <;> first | exact True.intro | exact rfl
  | n5 p q =>
    simp only [callFree, Bool.and_eq_true] at h
    exact KindEq.tbind (hg p h.1 _ _ _) fun _ => KindEq.tbind (hg q h.2 _ _ _) fun _ => rfl
  | n6 p q r =>
    simp only [callFree, Bool.and_eq_true] at h
    refine KindEq.tbind (hg p h.1.1 _ _ _) fun x => ?_
    match x with
    | Noun.atom 0 => exact hg q h.1.2 _ _ _
    | Noun.atom 1 => exact hg r h.2 _ _ _
    | Noun.atom (n + 2) => exact True.intro
    | Noun.cell _ _ => exact True.intro
  | n7 p q =>
    simp only [callFree, Bool.and_eq_true] at h
    exact KindEq.tbind (hg p h.1 _ _ _) fun _ => hg q h.2 _ _ _
  | n10 a v q =>
    simp only [callFree, Bool.and_eq_true] at h
    simp only [nommStepA, nommStep]
    split
    · first | exact True.intro | exact rfl
    · refine KindEq.tbind (hg q h.2 _ _ _) fun x => KindEq.tbind (hg v h.1 _ _ _) fun y => ?_
      cases edit? a y x <;> first | exact True.intro | exact rfl
  | n11s _ q _ =>
    simp only [callFree] at h
    exact KindEq.tbind (hg q h _ _ _) fun _ => rfl
  | n11d _ c q _ =>
    simp only [callFree, Bool.and_eq_true] at h
    exact KindEq.tbind (hg c h.1 _ _ _) fun _ => KindEq.tbind (hg q h.2 _ _ _) fun _ => rfl
  | n12 p q =>
    simp only [callFree, Bool.and_eq_true] at h
    refine KindEq.tbind (hg p h.1 _ _ _) fun x => KindEq.tbind (hg q h.2 _ _ _) fun y => ?_
    split
    · first | exact True.intro | exact rfl
    · cases lib.slam gul (C x y) with
      | none => first | exact True.intro | exact rfl
      | some res =>
        show KindEq ((scryDecode res).bind _) ((scryDecode res).bind _)
        cases scryDecode res with
        | none => first | exact True.intro | exact rfl
        | some d => cases d <;> first | exact True.intro | exact rfl
  | mean p _ q _ _ =>
    simp only [callFree, Bool.and_eq_true] at h
    exact KindEq.tbind (hg p h.1 _ _ _) fun _ => KindEq.tbind (hg q h.2 _ _ _) fun _ => rfl

/-- **On a nomm with no call the reference over answers and the reference return outcomes of the same kind**,
whatever the answers, the frames and the traces. -/
theorem nommA_callFree (code : Bell → Option Nomm) (gul : Noun) (ans : CallAns) :
    ∀ (n : Nat) (nm : Nomm), callFree nm = true → ∀ t t' s,
      KindEq (nommA libT gul ans n t s nm) (nommF libT gul code n t' s nm)
  | 0, _, _, _, _, _ => trivial
  | n + 1, nm, h, t, t', s =>
    nommStepA_callFree libT gul code (ans.ask n) (ans.askN n) (minkF libT gul n) ans.frm
      (fun nm' h' t1 t2 s' => nommA_callFree code gul ans n nm' h' t1 t2 s') nm h t t' s

theorem safeNomm_callFree : ∀ (nm : Nomm), safeNomm nm = true → callFree nm = true := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro h; simp only [safeNomm, Bool.and_eq_true] at h
    simp only [callFree, ihp h.1, ihq h.2, Bool.and_self]
  | n1 _ => intro _; rfl
  | n11s tag q f ih =>
    intro h; simp only [safeNomm, Bool.and_eq_true] at h
    simp only [callFree, ih h.2]
  | n11d tag c q f ihc ihq =>
    intro h; simp only [safeNomm, Bool.and_eq_true] at h
    simp only [callFree, ihc h.1.2, ihq h.2, Bool.and_self]
  | mean p b q f k ihp ihq =>
    intro h; simp only [safeNomm, Bool.and_eq_true] at h
    simp only [callFree, ihp h.1, ihq h.2, Bool.and_self]
  | n0 _ => intro h; simp [safeNomm] at h
  | n2 _ _ _ => intro h; simp [safeNomm] at h
  | n3 _ => intro h; simp [safeNomm] at h
  | n4 _ => intro h; simp [safeNomm] at h
  | n5 _ _ => intro h; simp [safeNomm] at h
  | n6 _ _ _ => intro h; simp [safeNomm] at h
  | n7 _ _ => intro h; simp [safeNomm] at h
  | n10 _ _ _ => intro h; simp [safeNomm] at h
  | n12 _ _ => intro h; simp [safeNomm] at h

theorem safeFolFol_callFree : ∀ (nm : Nomm), safeFolFol nm = true → callFree nm = true := by
  intro nm
  induction nm with
  | n0 _ => intro _; rfl
  | cons p q ihp ihq =>
    intro h; simp only [safeFolFol, Bool.and_eq_true] at h
    simp only [callFree, ihp h.1, ihq h.2, Bool.and_self]
  | n1 _ => intro _; rfl
  | n11s tag q f ih =>
    intro h; simp only [safeFolFol, Bool.and_eq_true] at h
    simp only [callFree, ih h.2]
  | n11d tag c q f _ ihq =>
    intro h; simp only [safeFolFol, Bool.and_eq_true] at h
    simp only [callFree, safeNomm_callFree c h.1.2, ihq h.2, Bool.and_self]
  | mean p b q f k _ ihq =>
    intro h; simp only [safeFolFol, Bool.and_eq_true] at h
    simp only [callFree, safeNomm_callFree p h.1, ihq h.2, Bool.and_self]
  | n2 _ _ _ => intro h; simp [safeFolFol] at h
  | n3 _ => intro h; simp [safeFolFol] at h
  | n4 _ => intro h; simp [safeFolFol] at h
  | n5 _ _ => intro h; simp [safeFolFol] at h
  | n6 _ _ _ => intro h; simp [safeFolFol] at h
  | n7 _ _ => intro h; simp [safeFolFol] at h
  | n10 _ _ _ => intro h; simp [safeFolFol] at h
  | n12 _ _ => intro h; simp [safeFolFol] at h

/-- **(FOL) is read at the reference**: where every outcome of the reference on a formula part that
`+safe-fol-fol` passes is a product, so is every outcome of the reference over answers. -/
theorem nommA_fol (code : Bell → Option Nomm) (ans : CallAns) {q : Nomm} (hsf : safeFolFol q = true) {n : Nat}
    {t : Trace} {s : Noun} {r : Tone} (hv : nommA libT gul ans n t s q = some r)
    (hfol : ∀ m t r, nommF libT gul code m t s q = some r → ∃ g, r = Tone.zero g) : ∃ g, r = Tone.zero g := by
  have hk := nommA_callFree code gul ans n q (safeFolFol_callFree q hsf) t t s
  rw [hv] at hk
  cases hF : nommF libT gul code n t s q with
  | none => rw [hF] at hk; cases r <;> exact hk.elim
  | some r' =>
    obtain ⟨g, rfl⟩ := hfol n t r' hF
    rw [hF] at hk
    cases r with
    | zero v => exact ⟨v, rfl⟩
    | one v => exact hk.elim
    | two v => exact hk.elim

/-- Two traces that are the same up to the content of mean frames. -/
def BlurEq (t t' : Trace) : Prop := t.map blurT = t'.map blurT

theorem BlurEq.cons {f f' : Frame} {t t' : Trace} (hf : blurT f = blurT f') (h : BlurEq t t') :
    BlurEq (f :: t) (f' :: t') := by
  show (f :: t).map blurT = (f' :: t').map blurT
  rw [List.map_cons, List.map_cons, hf, h]

theorem BlurEq.ite {c : Prop} [Decidable c] {f : Frame} {t t' : Trace} (h : BlurEq t t') :
    BlurEq (if c then f :: t else t) (if c then f :: t' else t') := by
  split
  · exact BlurEq.cons rfl h
  · exact h

/-! ## 3. A product over answers is a product of the reference -/

theorem tbind_zero {o : Option Tone} {k : Noun → Option Tone} {v : Noun} (h : tbind o k = some (Tone.zero v)) :
    ∃ a, o = some (Tone.zero a) ∧ k a = some (Tone.zero v) := by
  cases o with
  | none => simp [tbind] at h
  | some w =>
    cases w with
    | zero a => exact ⟨a, rfl, h⟩
    | one x => simp [tbind] at h
    | two x => simp [tbind] at h

/-- One level: where the products of the recursion and of the answers are, from some fuel on, products of the
reference, so is the product of the level. -/
theorem nommStepA_prod (code : Bell → Option Nomm) {ask : Trace → Noun → Bell → Option Tone}
    {go : Trace → Noun → Nomm → Option Tone} {mk : Trace → Noun → Noun → Option Tone}
    {frm : Bell → Option Noun → Noun → Frame}
    (ha : ∀ t t' x b v, BlurEq t t' → ask t x b = some (Tone.zero v) →
      ∃ nb m, code b = some nb ∧ nommF libT gul code m t' x nb = some (Tone.zero v))
    (hg : ∀ t t' s nm v, BlurEq t t' → go t s nm = some (Tone.zero v) →
      ∃ M, ∀ k, M ≤ k → nommF libT gul code k t' s nm = some (Tone.zero v))
    (hm : ∀ t t' u f v, BlurEq t t' → mk t u f = some (Tone.zero v) →
      ∃ m, minkF libT gul m t' u f = some (Tone.zero v))
    (hfrm : ∀ b k trap, blurT (frm b k trap) = blurT (Tag.mean, trap))
    (t t' : Trace) (hR : BlurEq t t') (s : Noun) (nm : Nomm) (v : Noun)
    (h : nommStepA libT gul ask go mk frm t s nm = some (Tone.zero v)) :
    ∃ M, ∀ k, M ≤ k → nommF libT gul code (k + 1) t' s nm = some (Tone.zero v) := by
  cases nm with
  | cons p q =>
    simp only [nommStepA] at h
    obtain ⟨a, ha', h⟩ := tbind_zero h
    obtain ⟨b, hb', h⟩ := tbind_zero h
    obtain ⟨M1, h1⟩ := hg _ _ _ _ _ hR ha'
    obtain ⟨M2, h2⟩ := hg _ _ _ _ _ hR hb'
    refine ⟨max M1 M2, fun k hk => ?_⟩
    simp only [nommF, nommStep, h1 k (by omega), h2 k (by omega), tbind]
    exact h
  | n0 ax =>
    refine ⟨0, fun k _ => ?_⟩
    simp only [nommStepA] at h
    simp only [nommF, nommStep]
    cases hs : slot? ax s with
    | none => rw [hs] at h; cases h
    | some p => rw [hs] at h; exact h
  | n1 c => exact ⟨0, fun k _ => h⟩
  | n2 p q i =>
    cases i with
    | none =>
      simp only [nommStepA] at h
      obtain ⟨a, ha', h⟩ := tbind_zero h
      obtain ⟨b, hb', h⟩ := tbind_zero h
      obtain ⟨M1, h1⟩ := hg _ _ _ _ _ hR ha'
      obtain ⟨M2, h2⟩ := hg _ _ _ _ _ hR hb'
      obtain ⟨m3, h3⟩ := hm _ _ _ _ _ hR h
      refine ⟨max (max M1 M2) m3, fun k hk => ?_⟩
      simp only [nommF, nommStep, h1 k (by omega), h2 k (by omega), tbind]
      exact minkF_le libT gul (by omega) _ _ _ _ h3
    | some bk =>
      obtain ⟨bl, key⟩ := bk
      simp only [nommStepA] at h
      obtain ⟨a, ha', h⟩ := tbind_zero h
      obtain ⟨b, hb', h⟩ := tbind_zero h
      obtain ⟨M1, h1⟩ := hg _ _ _ _ _ hR ha'
      obtain ⟨M2, h2⟩ := hg _ _ _ _ _ hR hb'
      obtain ⟨nb, m3, hcb, h3⟩ := ha _ _ _ _ _ hR h
      refine ⟨max (max M1 M2) m3, fun k hk => ?_⟩
      simp only [nommF, nommStep, h1 k (by omega), h2 k (by omega), tbind, hcb, Option.bind]
      exact nommF_le libT gul code (by omega) _ _ _ _ h3
  | n3 p =>
    simp only [nommStepA] at h
    obtain ⟨a, ha', h⟩ := tbind_zero h
    obtain ⟨M1, h1⟩ := hg _ _ _ _ _ hR ha'
    refine ⟨M1, fun k hk => ?_⟩
    simp only [nommF, nommStep, h1 k (by omega), tbind]
    exact h
  | n4 p =>
    simp only [nommStepA] at h
    obtain ⟨a, ha', h⟩ := tbind_zero h
    obtain ⟨M1, h1⟩ := hg _ _ _ _ _ hR ha'
    refine ⟨M1, fun k hk => ?_⟩
    simp only [nommF, nommStep, h1 k (by omega), tbind]
    cases a with
    | atom n => exact h
    | cell x y => cases h
  | n5 p q =>
    simp only [nommStepA] at h
    obtain ⟨a, ha', h⟩ := tbind_zero h
    obtain ⟨b, hb', h⟩ := tbind_zero h
    obtain ⟨M1, h1⟩ := hg _ _ _ _ _ hR ha'
    obtain ⟨M2, h2⟩ := hg _ _ _ _ _ hR hb'
    refine ⟨max M1 M2, fun k hk => ?_⟩
    simp only [nommF, nommStep, h1 k (by omega), h2 k (by omega), tbind]
    exact h
  | n6 p q r =>
    simp only [nommStepA] at h
    obtain ⟨a, ha', h⟩ := tbind_zero h
    obtain ⟨M1, h1⟩ := hg _ _ _ _ _ hR ha'
    split at h
    · obtain ⟨M2, h2⟩ := hg _ _ _ _ _ hR h
      refine ⟨max M1 M2, fun k hk => ?_⟩
      simp only [nommF, nommStep, h1 k (by omega), tbind]
      exact h2 k (by omega)
    · obtain ⟨M2, h2⟩ := hg _ _ _ _ _ hR h
      refine ⟨max M1 M2, fun k hk => ?_⟩
      simp only [nommF, nommStep, h1 k (by omega), tbind]
      exact h2 k (by omega)
    · cases h
  | n7 p q =>
    simp only [nommStepA] at h
    obtain ⟨a, ha', h⟩ := tbind_zero h
    obtain ⟨M1, h1⟩ := hg _ _ _ _ _ hR ha'
    obtain ⟨M2, h2⟩ := hg _ _ _ _ _ hR h
    refine ⟨max M1 M2, fun k hk => ?_⟩
    simp only [nommF, nommStep, h1 k (by omega), tbind]
    exact h2 k (by omega)
  | n10 ax c q =>
    simp only [nommStepA] at h
    by_cases h0 : ax = 0
    · rw [if_pos h0] at h; cases h
    · rw [if_neg h0] at h
      obtain ⟨a, ha', h⟩ := tbind_zero h
      obtain ⟨b, hb', h⟩ := tbind_zero h
      obtain ⟨M1, h1⟩ := hg _ _ _ _ _ hR ha'
      obtain ⟨M2, h2⟩ := hg _ _ _ _ _ hR hb'
      refine ⟨max M1 M2, fun k hk => ?_⟩
      simp only [nommF, nommStep, if_neg h0, h1 k (by omega), h2 k (by omega), tbind]
      cases hE : edit? ax b a with
      | none => rw [hE] at h; cases h
      | some r => rw [hE] at h; exact h
  | n11s tag q f =>
    simp only [nommStepA] at h
    obtain ⟨a, ha', h⟩ := tbind_zero h
    obtain ⟨M1, h1⟩ := hg _ _ _ _ _ hR ha'
    refine ⟨M1, fun k hk => ?_⟩
    simp only [nommF, nommStep, h1 k (by omega), tbind]
    exact h
  | n11d tag c q f =>
    simp only [nommStepA] at h
    obtain ⟨a, ha', h⟩ := tbind_zero h
    obtain ⟨b, hb', h⟩ := tbind_zero h
    obtain ⟨M1, h1⟩ := hg _ _ _ _ _ hR ha'
    obtain ⟨M2, h2⟩ := hg _ _ _ _ _ (BlurEq.ite hR) hb'
    refine ⟨max M1 M2, fun k hk => ?_⟩
    simp only [nommF, nommStep, h1 k (by omega), h2 k (by omega), tbind]
    exact h
  | n12 p q =>
    simp only [nommStepA] at h
    obtain ⟨a, ha', h⟩ := tbind_zero h
    obtain ⟨b, hb', h⟩ := tbind_zero h
    obtain ⟨M1, h1⟩ := hg _ _ _ _ _ hR ha'
    obtain ⟨M2, h2⟩ := hg _ _ _ _ _ hR hb'
    refine ⟨max M1 M2, fun k hk => ?_⟩
    simp only [nommF, nommStep, h1 k (by omega), h2 k (by omega), tbind]
    by_cases hg0 : gul = A 0
    · rw [if_pos hg0] at h; cases h
    · rw [if_neg hg0] at h
      obtain ⟨res, hsl, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.1 h
      simp only [if_neg hg0, hsl, hd, Option.bind_some]
      cases d with
      | block => cases h
      | hunk => cases h
      | val x => exact h
  | mean p bl q f kk =>
    simp only [nommStepA] at h
    obtain ⟨a, ha', h⟩ := tbind_zero h
    obtain ⟨b, hb', h⟩ := tbind_zero h
    obtain ⟨M1, h1⟩ := hg _ _ _ _ _ hR ha'
    obtain ⟨M2, h2⟩ := hg _ _ _ _ _ (BlurEq.cons (hfrm _ _ _) hR) hb'
    refine ⟨max M1 M2, fun k hk => ?_⟩
    simp only [nommF, nommStep, h1 k (by omega), h2 k (by omega), tbind]
    exact h

/-- **Where the products of the answers are products of the reference, so are the products of the reference
over the answers**, from some fuel on. -/
theorem nommA_prod_ev (code : Bell → Option Nomm) {ans : CallAns}
    (ha : ∀ m t t' x b v, BlurEq t t' → ans.ask m t x b = some (Tone.zero v) →
      ∃ nb m', code b = some nb ∧ nommF libT gul code m' t' x nb = some (Tone.zero v))
    (hm : ∀ m t t' u f v, BlurEq t t' → ans.askN m t u f = some (Tone.zero v) →
      ∃ m', minkF libT gul m' t' u f = some (Tone.zero v))
    (hfrm : ∀ b k trap, blurT (ans.frm b k trap) = blurT (Tag.mean, trap)) :
    ∀ (m : Nat) (t t' : Trace) (s : Noun) (nm : Nomm) (v : Noun), BlurEq t t' →
      nommA libT gul ans m t s nm = some (Tone.zero v) →
      ∃ M, ∀ k, M ≤ k → nommF libT gul code k t' s nm = some (Tone.zero v)
  | 0, _, _, _, _, _, _, h => by cases h
  | m + 1, t, t', s, nm, v, hR, h => by
    obtain ⟨M, hM⟩ := nommStepA_prod code (ha m) (fun t t' s nm v hR h => nommA_prod_ev code ha hm hfrm m t t' s nm v hR h)
      (hm m) hfrm t t' hR s nm v h
    refine ⟨M + 1, fun k hk => ?_⟩
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact hM k' (by omega)

/-- (F2) **a product of the reference over answers is a product of the reference** (the fields `prod`, `prodN`,
`tr`, `mkTr`, `frm` of the oracle of the answers). -/
theorem nommA_prod {O : Oracle σ} {ans : CallAns} {code : Bell → Option Nomm} {env : CallEnv} {n k : Nat}
    (h : OracleAtA O ans gul code env n k) {m : Nat} {t : Trace} {s : Noun} {nm : Nomm} {v : Noun}
    (hv : nommA libT gul ans m t s nm = some (Tone.zero v)) :
    ∃ m', nommF libT gul code m' t s nm = some (Tone.zero v) := by
  obtain ⟨M, hM⟩ := nommA_prod_ev code (ans := ans) (gul := gul)
    (fun m t t' x b v hR ha => by
      have hb := h.tr m b x t t' hR
      rw [ha] at hb
      have ha' : ans.ask m t' x b = some (Tone.zero v) := by
        cases hx : ans.ask m t' x b with
        | none => rw [hx] at hb; cases hb
        | some r => rw [hx] at hb; cases r <;> first | exact hb.symm | cases hb
      exact h.prod m t' x b v ha')
    (fun m t t' u f v _ hmk => by
      rw [h.mkTr] at hmk
      obtain ⟨r0, hr0, hr1⟩ := Option.map_eq_some_iff.1 hmk
      have : r0 = Tone.zero v := by
        cases r0 with
        | zero a => exact hr1
        | one a => cases hr1
        | two a => cases hr1
      subst this
      obtain ⟨m', hm'⟩ := h.prodN m u f v hr0
      exact ⟨m', by rw [minkF_trace, hm']; rfl⟩)
    h.frm m t t s nm v rfl hv
  exact ⟨M, hM M (Nat.le_refl M)⟩

#print axioms nommA_fol
#print axioms nommA_prod

end Formalization.SkaModel.RunSpec
