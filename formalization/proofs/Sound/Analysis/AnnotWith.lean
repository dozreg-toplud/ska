import proofs.Sound.Analysis.FolLoopFacts

/-!
# `AnnotWith R`: `Annot` with one more fact at a direct call

`Annot` (`proofs/Model/Ska/NommSem.lean`) says that a nomm stands for a formula on a set of subjects.  Two places of the
proof need one more fact about the formula part `q` of a direct call `[%2 p q [c k a]]`, and each needs another one:
`AnnotS` (`FinAnnotS.lean`) that a droppable formula part returns, `AnnotK` (`FinQRetBase.lean`) what the analysis
establishes of it.  `AnnotWith R` is `Annot` with the fact `R P c q` there, for the subjects `P` and the formula `c` that
`q` stands for.  Every other constructor is `Annot`'s.

* `AnnotWith.toAnnot` forgets the fact, `AnnotWith.ofAnnot` adds one that always holds.
* `AnnotWith.map` is the weakening law: fewer subjects, a table with more bells, another fact.
-/

namespace Formalization
namespace SkaModel

open Nock

inductive AnnotWith (R : (Noun → Prop) → Noun → Nomm → Prop) (lib : Lib) (code : Bell → Option Nomm) : (Noun → Prop) → Noun → Nomm → Prop where
  | cons {P a1 a2 b p q} : AnnotWith R lib code P (C a1 a2) p → AnnotWith R lib code P b q →
      AnnotWith R lib code P (C (C a1 a2) b) (Nomm.cons p q)
  | n0 {P axis} : AnnotWith R lib code P (slot axis) (Nomm.n0 axis)
  | n1 {P k} : AnnotWith R lib code P (quote k) (Nomm.n1 k)
  | indirect {P b c p q} : AnnotWith R lib code P b p → AnnotWith R lib code P c q →
      AnnotWith R lib code P (n3 (A 2) b c) (Nomm.n2 p q none)
  | direct {P b c p q bl k} {a : SiteK} {nb} : AnnotWith R lib code P b p → AnnotWith R lib code P c q →
      code bl = some nb →
      (∀ x gul y, P x → Mink lib gul [] x b (Tone.zero y) → Fits bl.less y) →
      (∀ x gul g, P x → Mink lib gul [] x c (Tone.zero g) → g = bl.fol) →
      (∀ x gul y, P x → Mink lib gul [] x b (Tone.zero y) → SiteFits lib bl.fol a y) →
      R P c q →
      AnnotWith R lib code P (n3 (A 2) b c) (Nomm.n2 p q (some (bl, k, a)))
  | inline {P b c g p q} : AnnotWith R lib code P b p →
      (∀ x gul, P x → Mink lib gul [] x c (Tone.zero g)) →
      AnnotWith R lib code (Img lib P b) g q →
      FuelSame lib P c →
      AnnotWith R lib code P (n3 (A 2) b c) (Nomm.n7 p q)
  | foldKeep {P b c g p q v} : AnnotWith R lib code P b p → AnnotWith R lib code P c q →
      (∀ x gul y, P x → Mink lib gul [] x c (Tone.zero y) → y = g) →
      (∀ y gul, Img lib P b y → Mink lib gul [] y g (Tone.zero v)) →
      FuelSame lib (Img lib P b) g →
      AnnotWith R lib code P (n3 (A 2) b c) (Nomm.n7 (Nomm.cons p q) (Nomm.n1 v))
  | n3 {P b p} : AnnotWith R lib code P b p → AnnotWith R lib code P (n2 (A 3) b) (Nomm.n3 p)
  | n4 {P b p} : AnnotWith R lib code P b p → AnnotWith R lib code P (n2 (A 4) b) (Nomm.n4 p)
  | n5 {P b c p q} : AnnotWith R lib code P b p → AnnotWith R lib code P c q →
      AnnotWith R lib code P (n3 (A 5) b c) (Nomm.n5 p q)
  | n6 {P b c d p q r} : AnnotWith R lib code P b p → AnnotWith R lib code P c q → AnnotWith R lib code P d r →
      AnnotWith R lib code P (n4 (A 6) b c d) (Nomm.n6 p q r)
  | n7 {P b c p q} : AnnotWith R lib code P b p → AnnotWith R lib code (Img lib P b) c q →
      AnnotWith R lib code P (n3 (A 7) b c) (Nomm.n7 p q)
  | n8 {P b c p q} : AnnotWith R lib code P b p → AnnotWith R lib code (Img8 lib P b) c q →
      AnnotWith R lib code P (n3 (A 8) b c) (Nomm.n7 (Nomm.cons p (Nomm.n0 1)) q)
  | n9 {P axis c q r} : AnnotWith R lib code P c q →
      AnnotWith R lib code (Img lib P c) (n3 (A 2) (slot 1) (slot axis)) r →
      AnnotWith R lib code P (n3 (A 9) (A axis) c) (Nomm.n7 q r)
  | n10 {P axis v t p q} : axis ≠ 0 → AnnotWith R lib code P v p → AnnotWith R lib code P t q →
      AnnotWith R lib code P (n3 (A 10) (n2 (A axis) v) t) (Nomm.n10 axis p q)
  | n11s {P tag q f} : AnnotWith R lib code P f q →
      AnnotWith R lib code P (n3 (A 11) (A tag) f) (Nomm.n11s tag q f)
  | n11d {P tag h f p q} : AnnotWith R lib code P h p → AnnotWith R lib code P f q →
      AnnotWith R lib code P (n3 (A 11) (C (A tag) h) f) (Nomm.n11d tag p q f)
  | n11c {P x y h f p q} : AnnotWith R lib code P h p → AnnotWith R lib code P f q →
      AnnotWith R lib code P (n3 (A 11) (C (C x y) h) f) (Nomm.n11d 0 p q f)
  | mean {P h f p q b k} : AnnotWith R lib code P h p → AnnotWith R lib code P f q → (∃ nb, code b = some nb) →
      (∀ x gul y, P x → Mink lib gul [] x h (Tone.zero y) → Fits b.less y) →
      (∀ x gul y, P x → Mink lib gul [] x h (Tone.zero y) → ∃ t, y = C b.fol t) →
      (∃ a c, b.fol = C a c) →
      AnnotWith R lib code P (n3 (A 11) (C (A Tag.mean) h) f) (Nomm.mean p b q f k)
  | n12 {P b c p q} : AnnotWith R lib code P b p → AnnotWith R lib code P c q →
      AnnotWith R lib code P (n3 (A 12) b c) (Nomm.n12 p q)
  | bare {P f} : isBare f = true → AnnotWith R lib code P f (Nomm.n2 (Nomm.n0 1) (Nomm.n1 f) none)
  | memo {P h f nm} : (∀ x gul, P x → ∃ c, Mink lib gul [] x h (Tone.zero c)) →
      AnnotWith R lib code P (n3 (A 2) (slot 1) (quote f)) nm →
      FuelSame lib P h →
      AnnotWith R lib code P (n3 (A 11) (C (A Tag.memo) h) f) nm
  | crash {P f} : CrashesAtOnce lib f → FuelSame lib P f → AnnotWith R lib code P f (Nomm.n0 0)
  | fold {P f v} : (∀ x gul, P x → Mink lib gul [] x f (Tone.zero v)) → FuelSame lib P f →
      AnnotWith R lib code P f (Nomm.n1 v)
  | six0 {P b c d q} : (∀ x gul, P x → Mink lib gul [] x b (Tone.zero (A 0))) → AnnotWith R lib code P c q →
      FuelSame lib P b →
      AnnotWith R lib code P (n4 (A 6) b c d) q
  | six1 {P b c d r} : (∀ x gul, P x → Mink lib gul [] x b (Tone.zero (A 1))) → AnnotWith R lib code P d r →
      FuelSame lib P b →
      AnnotWith R lib code P (n4 (A 6) b c d) r
  | n8g {P b c p r q} : AnnotWith R lib code P b p → AnnotWith R lib code P (slot 1) r →
      AnnotWith R lib code (Img8 lib P b) c q →
      AnnotWith R lib code P (n3 (A 8) b c) (Nomm.n7 (Nomm.cons p r) q)
  | n8l {P b c y d q} : (∀ x gul, P x → Mink lib gul [] x b (Tone.zero y) ∧ x = d) →
      AnnotWith R lib code (Img8 lib P b) c q →
      AnnotWith R lib code P (n3 (A 8) b c) (Nomm.n7 (Nomm.n1 (C y d)) q)
  | bareLit {P f d} : isBare f = true → (∀ x, P x → x = d) →
      AnnotWith R lib code P f (Nomm.n2 (Nomm.n1 d) (Nomm.n1 f) none)


theorem AnnotWith.toAnnot {R : (Noun → Prop) → Noun → Nomm → Prop} {lib : Lib} {code : Bell → Option Nomm} {P f nm}
    (h : AnnotWith R lib code P f nm) : Annot lib code P f nm := by
  induction h with
  | cons _ _ i1 i2 => exact Annot.cons i1 i2
  | n0 => exact Annot.n0
  | n1 => exact Annot.n1
  | indirect _ _ i1 i2 => exact Annot.indirect i1 i2
  | direct _ _ hc hy hg hka _ i1 i2 => exact Annot.direct i1 i2 hc hy hg hka
  | foldKeep _ _ hg hv hfs i1 i2 => exact Annot.foldKeep i1 i2 hg hv hfs
  | inline _ ht _ hfs i1 i2 => exact Annot.inline i1 ht i2 hfs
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
  | memo hh _ hfs i => exact Annot.memo hh i hfs
  | crash hc hfs => exact Annot.crash hc hfs
  | fold hf hfs => exact Annot.fold hf hfs
  | six0 hb _ hfs i => exact Annot.six0 hb i hfs
  | six1 hb _ hfs i => exact Annot.six1 hb i hfs
  | n8g _ _ _ i1 i2 i3 => exact Annot.n8g i1 i2 i3
  | n8l hb _ i => exact Annot.n8l hb i
  | bareLit hb hd => exact Annot.bareLit hb hd


theorem AnnotWith.ofAnnot {R : (Noun → Prop) → Noun → Nomm → Prop} {lib : Lib} {code : Bell → Option Nomm} {P f nm}
    (hR : ∀ P c q, R P c q) (h : Annot lib code P f nm) : AnnotWith R lib code P f nm := by
  induction h with
  | cons _ _ i1 i2 => exact AnnotWith.cons i1 i2
  | n0 => exact AnnotWith.n0
  | n1 => exact AnnotWith.n1
  | indirect _ _ i1 i2 => exact AnnotWith.indirect i1 i2
  | direct _ _ hc hy hg hka i1 i2 => exact AnnotWith.direct i1 i2 hc hy hg hka (hR _ _ _)
  | foldKeep _ _ hg hv hfs i1 i2 => exact AnnotWith.foldKeep i1 i2 hg hv hfs
  | inline _ ht _ hfs i1 i2 => exact AnnotWith.inline i1 ht i2 hfs
  | n3 _ i => exact AnnotWith.n3 i
  | n4 _ i => exact AnnotWith.n4 i
  | n5 _ _ i1 i2 => exact AnnotWith.n5 i1 i2
  | n6 _ _ _ i1 i2 i3 => exact AnnotWith.n6 i1 i2 i3
  | n7 _ _ i1 i2 => exact AnnotWith.n7 i1 i2
  | n8 _ _ i1 i2 => exact AnnotWith.n8 i1 i2
  | n9 _ _ i1 i2 => exact AnnotWith.n9 i1 i2
  | n10 ha _ _ i1 i2 => exact AnnotWith.n10 ha i1 i2
  | n11s _ i => exact AnnotWith.n11s i
  | n11d _ _ i1 i2 => exact AnnotWith.n11d i1 i2
  | n11c _ _ i1 i2 => exact AnnotWith.n11c i1 i2
  | mean _ _ hb hl hc hfc i1 i2 => exact AnnotWith.mean i1 i2 hb hl hc hfc
  | n12 _ _ i1 i2 => exact AnnotWith.n12 i1 i2
  | bare hb => exact AnnotWith.bare hb
  | memo hh _ hfs i => exact AnnotWith.memo hh i hfs
  | crash hc hfs => exact AnnotWith.crash hc hfs
  | fold hf hfs => exact AnnotWith.fold hf hfs
  | six0 hb _ hfs i => exact AnnotWith.six0 hb i hfs
  | six1 hb _ hfs i => exact AnnotWith.six1 hb i hfs
  | n8g _ _ _ i1 i2 i3 => exact AnnotWith.n8g i1 i2 i3
  | n8l hb _ i => exact AnnotWith.n8l hb i
  | bareLit hb hd => exact AnnotWith.bareLit hb hd


/-- **The one weakening law**: fewer subjects, a table with more bells, and another premise at a direct call. -/
theorem AnnotWith.map {R R' : (Noun → Prop) → Noun → Nomm → Prop} {lib : Lib} {code code' : Bell → Option Nomm}
    (hcc : ∀ b nb, code b = some nb → ∃ nb', code' b = some nb')
    (hR : ∀ {P Q : Noun → Prop} {c : Noun} {q : Nomm}, (∀ x, Q x → P x) → Annot lib code P c q → R P c q → R' Q c q) :
    ∀ {P f n}, AnnotWith R lib code P f n → ∀ {Q : Noun → Prop}, (∀ x, Q x → P x) → AnnotWith R' lib code' Q f n := by
  intro P f n h
  induction h with
  | cons _ _ ih1 ih2 => intro Q hQ; exact AnnotWith.cons (ih1 hQ) (ih2 hQ)
  | n0 => intro Q _; exact AnnotWith.n0
  | n1 => intro Q _; exact AnnotWith.n1
  | indirect _ _ ih1 ih2 => intro Q hQ; exact AnnotWith.indirect (ih1 hQ) (ih2 hQ)
  | direct _ hA2 hc hy hg hka hd ih1 ih2 =>
    intro Q hQ
    obtain ⟨nb', hc⟩ := hcc _ _ hc
    exact AnnotWith.direct (ih1 hQ) (ih2 hQ) hc (fun x gul y hx => hy x gul y (hQ x hx))
      (fun x gul g hx => hg x gul g (hQ x hx)) (fun x gul y hx => hka x gul y (hQ x hx))
      (hR hQ hA2.toAnnot hd)
  | foldKeep _ _ hg hv hfs ih1 ih2 =>
    intro Q hQ
    exact AnnotWith.foldKeep (ih1 hQ) (ih2 hQ) (fun x gul y hx => hg x gul y (hQ x hx))
      (fun y gul hy => hv y gul (Img_mono hQ y hy)) (hfs.mono (Img_mono hQ))
  | inline _ htot _ hfs ih1 ih2 =>
    intro Q hQ
    exact AnnotWith.inline (ih1 hQ) (fun x gul hx => htot x gul (hQ x hx)) (ih2 (Img_mono hQ)) (hfs.mono hQ)
  | n3 _ ih => intro Q hQ; exact AnnotWith.n3 (ih hQ)
  | n4 _ ih => intro Q hQ; exact AnnotWith.n4 (ih hQ)
  | n5 _ _ ih1 ih2 => intro Q hQ; exact AnnotWith.n5 (ih1 hQ) (ih2 hQ)
  | n6 _ _ _ ih1 ih2 ih3 => intro Q hQ; exact AnnotWith.n6 (ih1 hQ) (ih2 hQ) (ih3 hQ)
  | n7 _ _ ih1 ih2 => intro Q hQ; exact AnnotWith.n7 (ih1 hQ) (ih2 (Img_mono hQ))
  | n8 _ _ ih1 ih2 => intro Q hQ; exact AnnotWith.n8 (ih1 hQ) (ih2 (Img8_mono hQ))
  | n9 _ _ ih1 ih2 => intro Q hQ; exact AnnotWith.n9 (ih1 hQ) (ih2 (Img_mono hQ))
  | n10 hax _ _ ih1 ih2 => intro Q hQ; exact AnnotWith.n10 hax (ih1 hQ) (ih2 hQ)
  | n11s _ ih => intro Q hQ; exact AnnotWith.n11s (ih hQ)
  | n11d _ _ ih1 ih2 => intro Q hQ; exact AnnotWith.n11d (ih1 hQ) (ih2 hQ)
  | n11c _ _ ih1 ih2 => intro Q hQ; exact AnnotWith.n11c (ih1 hQ) (ih2 hQ)
  | mean _ _ hb hl hc hfc ih1 ih2 =>
    intro Q hQ
    obtain ⟨nb, hb⟩ := hb
    exact AnnotWith.mean (ih1 hQ) (ih2 hQ) (hcc _ _ hb) (fun x gul y hx => hl x gul y (hQ x hx))
      (fun x gul y hx => hc x gul y (hQ x hx)) hfc
  | n12 _ _ ih1 ih2 => intro Q hQ; exact AnnotWith.n12 (ih1 hQ) (ih2 hQ)
  | bare hb => intro Q _; exact AnnotWith.bare hb
  | memo hh _ hfs ih =>
    intro Q hQ
    exact AnnotWith.memo (fun x gul hx => hh x gul (hQ x hx)) (ih hQ) (hfs.mono hQ)
  | crash hc hfs => intro Q hQ; exact AnnotWith.crash hc (hfs.mono hQ)
  | fold hv hfs => intro Q hQ; exact AnnotWith.fold (fun x gul hx => hv x gul (hQ x hx)) (hfs.mono hQ)
  | six0 hb _ hfs ih => intro Q hQ; exact AnnotWith.six0 (fun x gul hx => hb x gul (hQ x hx)) (ih hQ) (hfs.mono hQ)
  | six1 hb _ hfs ih => intro Q hQ; exact AnnotWith.six1 (fun x gul hx => hb x gul (hQ x hx)) (ih hQ) (hfs.mono hQ)
  | n8g _ _ _ ih1 ih2 ih3 => intro Q hQ; exact AnnotWith.n8g (ih1 hQ) (ih2 hQ) (ih3 (Img8_mono hQ))
  | n8l hb _ ih => intro Q hQ; exact AnnotWith.n8l (fun x gul hx => hb x gul (hQ x hx)) (ih (Img8_mono hQ))
  | bareLit hb hd => intro Q hQ; exact AnnotWith.bareLit hb (fun x hx => hd x (hQ x hx))

end SkaModel
end Formalization
