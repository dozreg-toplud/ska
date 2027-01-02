import proofs.Sound.Compile.FinAnnotS
import proofs.Sound.Analysis.FolLoopRel
import proofs.Sound.Analysis.KnowSound

/-! `AnnotS` and `CodeOKS` are those of `proofs/Sound/Compile/FinAnnotS.lean`.  The return of the formula part at a
direct call is stated for EVERY memo key. -/

/-!
# What `+safe-fol-fol` says of the formula part of a direct call

* **`annot_sff_returns`**: a formula whose nomm passes `+safe-fol-fol` returns on every subject of `P` on which `P`
  determines it (`SffOn`), by the cases of `+safe-fol-fol`: `[%0 a]` needs the axis present in every subject of `P`
  (`AxisIn`), `%1` nothing, a cons both parts, a hint its body.  The clue of a dynamic hint and the trap of `%mean`
  pass `+safe-nomm`, which needs nothing (`sffOn_of_safeNomm`).  A crash `[%0 0]` is determined on no inhabited `P`.

At a direct call the product sock of the formula part is `&` with the formula, and `want` covers the provenance of
that product, so the formula part returns on every noun the run reaches.
-/

namespace Formalization
namespace SkaModel
namespace QRet

open Nock Bake

/-! ## A `+safe-fol-fol` formula returns where its reads are present -/

/-- The axis `a` is present in every subject of `P`. -/
def AxisIn (P : Noun → Prop) (a : Nat) : Prop := ∀ x, P x → ∃ v, slot? a x = some v

/-- `P` determines the crash points of a `+safe-fol-fol` nomm: each `[%0 a]`
it reads, outside clues, has its axis in every subject. -/
def SffOn (P : Noun → Prop) : Nomm → Prop
  | Nomm.n0 a => AxisIn P a
  | Nomm.cons p q => SffOn P p ∧ SffOn P q
  | Nomm.n1 _ => True
  | Nomm.n11s _ q _ => SffOn P q
  | Nomm.n11d _ _ q _ => SffOn P q
  | Nomm.mean _ _ q _ _ => SffOn P q
  | Nomm.n2 _ _ _ => False
  | Nomm.n3 _ => False
  | Nomm.n4 _ => False
  | Nomm.n5 _ _ => False
  | Nomm.n6 _ _ _ => False
  | Nomm.n7 _ _ => False
  | Nomm.n10 _ _ _ => False
  | Nomm.n12 _ _ => False

theorem sffOn_of_safeNomm {P : Noun → Prop} : ∀ {q : Nomm}, safeNomm q = true → SffOn P q
  | Nomm.cons p q, h => by
    simp only [safeNomm, Bool.and_eq_true] at h
    exact ⟨sffOn_of_safeNomm h.1, sffOn_of_safeNomm h.2⟩
  | Nomm.n1 _, _ => trivial
  | Nomm.n11s _ q _, h => by
    simp only [safeNomm, Bool.and_eq_true] at h; exact sffOn_of_safeNomm (q := q) h.2
  | Nomm.n11d _ _ q _, h => by
    simp only [safeNomm, Bool.and_eq_true] at h; exact sffOn_of_safeNomm (q := q) h.2
  | Nomm.mean _ _ q _ _, h => by
    simp only [safeNomm, Bool.and_eq_true] at h; exact sffOn_of_safeNomm (q := q) h.2
  | Nomm.n0 _, h | Nomm.n2 _ _ _, h | Nomm.n3 _, h | Nomm.n4 _, h | Nomm.n5 _ _, h
  | Nomm.n6 _ _ _, h | Nomm.n7 _ _, h | Nomm.n10 _ _ _, h | Nomm.n12 _ _, h => by
    simp [safeNomm] at h

theorem safeFolFol_of_safeNomm : ∀ {q : Nomm}, safeNomm q = true → safeFolFol q = true
  | Nomm.cons p q, h => by
    simp only [safeNomm, Bool.and_eq_true] at h
    simp only [safeFolFol, safeFolFol_of_safeNomm h.1, safeFolFol_of_safeNomm h.2, Bool.and_self]
  | Nomm.n1 _, _ => rfl
  | Nomm.n11s _ q _, h => by
    simp only [safeNomm, Bool.and_eq_true] at h
    simp only [safeFolFol, h.1, safeFolFol_of_safeNomm (q := q) h.2, Bool.and_self]
  | Nomm.n11d _ _ q _, h => by
    simp only [safeNomm, Bool.and_eq_true] at h
    simp only [safeFolFol, h.1.1, h.1.2, safeFolFol_of_safeNomm (q := q) h.2, Bool.and_self]
  | Nomm.mean _ _ q _ _, h => by
    simp only [safeNomm, Bool.and_eq_true] at h
    simp only [safeFolFol, h.1, safeFolFol_of_safeNomm (q := q) h.2, Bool.and_self]
  | Nomm.n0 _, h | Nomm.n2 _ _ _, h | Nomm.n3 _, h | Nomm.n4 _, h | Nomm.n5 _ _, h
  | Nomm.n6 _ _ _, h | Nomm.n7 _ _, h | Nomm.n10 _ _ _, h | Nomm.n12 _ _, h => by
    simp [safeNomm] at h

/-- **A `+safe-fol-fol` formula returns on every subject that determines
it**, by the cases of `+safe-fol-fol` (and the forms `Annot` gives them:
a folded literal, a `%6` whose test is constant, a `%memo` hint, a hint
whose tag is a cell). -/
theorem annot_sff_returns {lib : Lib} {code : Bell → Option Nomm} {P : Noun → Prop} {f : Noun}
    {q : Nomm} (h : Annot lib code P f q) :
    safeFolFol q = true → SffOn P q → ∀ x gul, P x → ∃ g, Mink lib gul [] x f (Tone.zero g) := by
  induction h with
  | cons _ _ i1 i2 =>
    intro hs ho x gul hx
    simp only [safeFolFol, Bool.and_eq_true] at hs
    obtain ⟨g1, m1⟩ := i1 hs.1 ho.1 x gul hx
    obtain ⟨g2, m2⟩ := i2 hs.2 ho.2 x gul hx
    exact ⟨_, mink_mk_cons m1 m2⟩
  | n0 => intro _ ho x gul hx; obtain ⟨v, hv⟩ := ho x hx; exact ⟨v, mink_mk_n0 hv⟩
  | n1 => intro _ _ x gul _; exact ⟨_, mink_mk_n1 x _⟩
  | indirect => intro hs; simp [safeFolFol] at hs
  | direct => intro hs; simp [safeFolFol] at hs
  | foldKeep => intro hs; simp [safeFolFol] at hs
  | inline => intro hs; simp [safeFolFol] at hs
  | n3 => intro hs; simp [safeFolFol] at hs
  | n4 => intro hs; simp [safeFolFol] at hs
  | n5 => intro hs; simp [safeFolFol] at hs
  | n6 => intro hs; simp [safeFolFol] at hs
  | n7 => intro hs; simp [safeFolFol] at hs
  | n8 => intro hs; simp [safeFolFol] at hs
  | n9 => intro hs; simp [safeFolFol] at hs
  | n10 => intro hs; simp [safeFolFol] at hs
  | n11s _ i =>
    intro hs ho x gul hx
    simp only [safeFolFol, Bool.and_eq_true] at hs
    obtain ⟨g, m⟩ := i hs.2 ho x gul hx
    exact ⟨g, mink_mk_n11s _ m⟩
  | n11d _ _ i1 i2 =>
    intro hs ho x gul hx
    simp only [safeFolFol, Bool.and_eq_true] at hs
    obtain ⟨c, mc⟩ := i1 (safeFolFol_of_safeNomm hs.1.2) (sffOn_of_safeNomm hs.1.2) x gul hx
    obtain ⟨g, mg⟩ := i2 hs.2 ho x gul hx
    exact ⟨g, mink_mk_n11d _ mc mg⟩
  | n11c _ _ i1 i2 =>
    intro hs ho x gul hx
    simp only [safeFolFol, Bool.and_eq_true] at hs
    obtain ⟨c, mc⟩ := i1 (safeFolFol_of_safeNomm hs.1.2) (sffOn_of_safeNomm hs.1.2) x gul hx
    obtain ⟨g, mg⟩ := i2 hs.2 ho x gul hx
    exact ⟨g, mink_ctag_iff.mpr (mink_mk_n11d _ mc mg)⟩
  | mean _ _ _ _ _ _hfc i1 i2 =>
    intro hs ho x gul hx
    simp only [safeFolFol, Bool.and_eq_true] at hs
    obtain ⟨c, mc⟩ := i1 (safeFolFol_of_safeNomm hs.1) (sffOn_of_safeNomm hs.1) x gul hx
    obtain ⟨g, mg⟩ := i2 hs.2 ho x gul hx
    exact ⟨g, mink_mk_n11d _ mc mg⟩
  | n12 => intro hs; simp [safeFolFol] at hs
  | bare => intro hs; simp [safeFolFol] at hs
  | memo hh _ _hfs i =>
    intro hs ho x gul hx
    obtain ⟨g, m⟩ := i hs ho x gul hx
    obtain ⟨c, mc⟩ := hh x gul hx
    exact ⟨g, mink_mk_n11d _ mc (mink_self_call.mp m)⟩
  | crash =>
    intro _ ho x _ hx
    obtain ⟨v, hv⟩ := ho x hx
    simp [slot?, axisPath, axisPathFuel] at hv
  | fold hf => intro _ _ x gul hx; exact ⟨_, hf x gul hx⟩
  | six0 hb _ _hfs i =>
    intro hs ho x gul hx
    obtain ⟨g, m⟩ := i hs ho x gul hx
    exact ⟨g, mink_mk_six0 (hb x gul hx) m⟩
  | six1 hb _ _hfs i =>
    intro hs ho x gul hx
    obtain ⟨g, m⟩ := i hs ho x gul hx
    exact ⟨g, mink_mk_six1 (hb x gul hx) m⟩
  | n8g => intro hs; simp [safeFolFol] at hs
  | n8l => intro hs; simp [safeFolFol] at hs
  | bareLit => intro hs; simp [safeFolFol] at hs

end QRet
end SkaModel
end Formalization
