import lemmas.Ska.NommSem
import lemmas.Run.Model.Ska.FolLoop

/-!
# `AnnotS` and `CodeOKS`: (Q-RET) (track FIN; moved here from `FinInline.lean` in run fourteen, the same text)

`AnnotS` is `Annot` with one more fact at a direct call `[%2 p q [c k]]` whose formula part `q` is
`+safe-fol-fol`: the formula part RETURNS on every subject of the call, under every scry gate.  `CodeOKS` is the
table invariant with it.  (INLINE) takes it (`FinInline.lean`); it is a THEOREM of the states that the pokes of the
scan reach (`FinQRetInv.lean`, the port of the old tree's `lemmas/Ska/AnnotS*.lean`).

This file imports nothing of the compile side, so that the analysis side (`FinQRet*.lean`) can read it.
-/

namespace Formalization.SkaModel.RunSpec
namespace Drv

open Nock Formalization.SkaModel

/-- **`Annot` with the return of the formula part at a direct call** whose formula part is `+safe-fol-fol`
(what `+inlined` may drop, and what the code of a direct call does not run).  Every other
constructor is `Annot`'s. -/
inductive AnnotS (lib : Lib) (code : Bell → Option Nomm) : (Noun → Prop) → Noun → Nomm → Prop where
  | cons {P a1 a2 b p q} : AnnotS lib code P (C a1 a2) p → AnnotS lib code P b q →
      AnnotS lib code P (C (C a1 a2) b) (Nomm.cons p q)
  | n0 {P axis} : AnnotS lib code P (slot axis) (Nomm.n0 axis)
  | n1 {P k} : AnnotS lib code P (quote k) (Nomm.n1 k)
  | indirect {P b c p q} : AnnotS lib code P b p → AnnotS lib code P c q →
      AnnotS lib code P (n3 (A 2) b c) (Nomm.n2 p q none)
  | direct {P b c p q bl k nb} : AnnotS lib code P b p → AnnotS lib code P c q →
      code bl = some nb →
      (∀ x gul y, P x → Mink lib gul [] x b (Tone.zero y) → SkaModel.Fits bl.less y) →
      (∀ x gul g, P x → Mink lib gul [] x c (Tone.zero g) → g = bl.fol) →
      (safeFolFol q = true → ∀ x gul, P x → ∃ g, Mink lib gul [] x c (Tone.zero g)) →
      AnnotS lib code P (n3 (A 2) b c) (Nomm.n2 p q (some (bl, k)))
  | inline {P b c g p q} : AnnotS lib code P b p →
      (∀ x gul, P x → Mink lib gul [] x c (Tone.zero g)) →
      AnnotS lib code (Img lib P b) g q →
      FuelSame lib P c →
      AnnotS lib code P (n3 (A 2) b c) (Nomm.n7 p q)
  | n3 {P b p} : AnnotS lib code P b p → AnnotS lib code P (n2 (A 3) b) (Nomm.n3 p)
  | n4 {P b p} : AnnotS lib code P b p → AnnotS lib code P (n2 (A 4) b) (Nomm.n4 p)
  | n5 {P b c p q} : AnnotS lib code P b p → AnnotS lib code P c q →
      AnnotS lib code P (n3 (A 5) b c) (Nomm.n5 p q)
  | n6 {P b c d p q r} : AnnotS lib code P b p → AnnotS lib code P c q → AnnotS lib code P d r →
      AnnotS lib code P (n4 (A 6) b c d) (Nomm.n6 p q r)
  | n7 {P b c p q} : AnnotS lib code P b p → AnnotS lib code (Img lib P b) c q →
      AnnotS lib code P (n3 (A 7) b c) (Nomm.n7 p q)
  | n8 {P b c p q} : AnnotS lib code P b p → AnnotS lib code (Img8 lib P b) c q →
      AnnotS lib code P (n3 (A 8) b c) (Nomm.n7 (Nomm.cons p (Nomm.n0 1)) q)
  | n9 {P axis c q r} : AnnotS lib code P c q →
      AnnotS lib code (Img lib P c) (n3 (A 2) (slot 1) (slot axis)) r →
      AnnotS lib code P (n3 (A 9) (A axis) c) (Nomm.n7 q r)
  | n10 {P axis v t p q} : axis ≠ 0 → AnnotS lib code P v p → AnnotS lib code P t q →
      AnnotS lib code P (n3 (A 10) (n2 (A axis) v) t) (Nomm.n10 axis p q)
  | n11s {P tag q f} : AnnotS lib code P f q →
      AnnotS lib code P (n3 (A 11) (A tag) f) (Nomm.n11s tag q f)
  | n11d {P tag h f p q} : AnnotS lib code P h p → AnnotS lib code P f q →
      AnnotS lib code P (n3 (A 11) (C (A tag) h) f) (Nomm.n11d tag p q f)
  | n11c {P x y h f p q} : AnnotS lib code P h p → AnnotS lib code P f q →
      AnnotS lib code P (n3 (A 11) (C (C x y) h) f) (Nomm.n11d 0 p q f)
  | mean {P h f p q b k} : AnnotS lib code P h p → AnnotS lib code P f q → (∃ nb, code b = some nb) →
      (∀ x gul y, P x → Mink lib gul [] x h (Tone.zero y) → Fits b.less y) →
      (∀ x gul y, P x → Mink lib gul [] x h (Tone.zero y) → ∃ t, y = C b.fol t) →
      (∃ a c, b.fol = C a c) →
      AnnotS lib code P (n3 (A 11) (C (A Tag.mean) h) f) (Nomm.mean p b q f k)
  | n12 {P b c p q} : AnnotS lib code P b p → AnnotS lib code P c q →
      AnnotS lib code P (n3 (A 12) b c) (Nomm.n12 p q)
  | bare {P f} : isBare f = true → AnnotS lib code P f (Nomm.n2 (Nomm.n0 1) (Nomm.n1 f) none)
  | memo {P h f nm} : (∀ x gul, P x → ∃ c, Mink lib gul [] x h (Tone.zero c)) →
      AnnotS lib code P (n3 (A 2) (slot 1) (quote f)) nm →
      FuelSame lib P h →
      AnnotS lib code P (n3 (A 11) (C (A Tag.memo) h) f) nm
  | crash {P f} : CrashesAtOnce lib f → FuelSame lib P f → AnnotS lib code P f (Nomm.n0 0)
  | fold {P f v} : (∀ x gul, P x → Mink lib gul [] x f (Tone.zero v)) → FuelSame lib P f →
      AnnotS lib code P f (Nomm.n1 v)
  | six0 {P b c d q} : (∀ x gul, P x → Mink lib gul [] x b (Tone.zero (A 0))) → AnnotS lib code P c q →
      FuelSame lib P b →
      AnnotS lib code P (n4 (A 6) b c d) q
  | six1 {P b c d r} : (∀ x gul, P x → Mink lib gul [] x b (Tone.zero (A 1))) → AnnotS lib code P d r →
      FuelSame lib P b →
      AnnotS lib code P (n4 (A 6) b c d) r
  | n8g {P b c p r q} : AnnotS lib code P b p → AnnotS lib code P (slot 1) r →
      AnnotS lib code (Img8 lib P b) c q →
      AnnotS lib code P (n3 (A 8) b c) (Nomm.n7 (Nomm.cons p r) q)
  | n8l {P b c y d q} : (∀ x gul, P x → Mink lib gul [] x b (Tone.zero y) ∧ x = d) →
      AnnotS lib code (Img8 lib P b) c q →
      AnnotS lib code P (n3 (A 8) b c) (Nomm.n7 (Nomm.n1 (C y d)) q)
  | bareLit {P f d} : isBare f = true → (∀ x, P x → x = d) →
      AnnotS lib code P f (Nomm.n2 (Nomm.n1 d) (Nomm.n1 f) none)

/-- The table invariant with `AnnotS`. -/
def CodeOKS (lib : Lib) (code : Bell → Option Nomm) : Prop :=
  ∀ bl nb, code bl = some nb → AnnotS lib code (SkaModel.Fits bl.less) bl.fol nb

/-- `AnnotS` forgets to `Annot`. -/
theorem AnnotS.toAnnot {lib : Lib} {code : Bell → Option Nomm} {P f nm}
    (h : AnnotS lib code P f nm) : Annot lib code P f nm := by
  induction h with
  | cons _ _ i1 i2 => exact Annot.cons i1 i2
  | n0 => exact Annot.n0
  | n1 => exact Annot.n1
  | indirect _ _ i1 i2 => exact Annot.indirect i1 i2
  | direct _ _ hc hy hg _ i1 i2 => exact Annot.direct i1 i2 hc hy hg
  | inline _ ht _ hf i1 i2 => exact Annot.inline i1 ht i2 hf
  | n3 _ i => exact Annot.n3 i
  | n4 _ i => exact Annot.n4 i
  | n5 _ _ i1 i2 => exact Annot.n5 i1 i2
  | n6 _ _ _ i1 i2 i3 => exact Annot.n6 i1 i2 i3
  | n7 _ _ i1 i2 => exact Annot.n7 i1 i2
  | n8 _ _ i1 i2 => exact Annot.n8 i1 i2
  | n9 _ _ i1 i2 => exact Annot.n9 i1 i2
  | n10 ha _ _ i1 i2 => exact Annot.n10 ha i1 i2
  | n11s _ i => exact Annot.n11s i
  | n11d _ _ i1 i2 => exact Annot.n11d i1 i2
  | n11c _ _ i1 i2 => exact Annot.n11c i1 i2
  | mean _ _ hb hl hc hfc i1 i2 => exact Annot.mean i1 i2 hb hl hc hfc
  | n12 _ _ i1 i2 => exact Annot.n12 i1 i2
  | bare hb => exact Annot.bare hb
  | memo hh _ hf i => exact Annot.memo hh i hf
  | crash hc hfs => exact Annot.crash hc hfs
  | fold hf hs => exact Annot.fold hf hs
  | six0 hb _ hf i => exact Annot.six0 hb i hf
  | six1 hb _ hf i => exact Annot.six1 hb i hf
  | n8g _ _ _ i1 i2 i3 => exact Annot.n8g i1 i2 i3
  | n8l hb _ i => exact Annot.n8l hb i
  | bareLit hb hd => exact Annot.bareLit hb hd

theorem CodeOKS.toCodeOK {lib : Lib} {code : Bell → Option Nomm} (h : CodeOKS lib code) :
    CodeOK lib code := fun bl nb hb => (h bl nb hb).toAnnot

end Drv
end Formalization.SkaModel.RunSpec
