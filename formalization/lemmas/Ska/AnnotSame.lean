import lemmas.Ska.NommAgree

/-!
# Two annotations of one formula are computed alike by the reference (track BWD, run four; for (INLINE))

The driver compiles the INLINED nomm of a bell (`T.inl b`), while the code table holds another nomm of the same
bell (`T.code b`), and the fall of a pessimized shape calls the bell by subject, so the reference then runs the
nomm of the code table.  Both nomms are annotations of the formula of the bell at its sock (`CodeOK` for the code
table, (INLINE) for the inlined one: `InlAnnot`, `lemmas/Fin/FinShapeTop.lean`).  That is all that is needed:
by `nomm_agree` each returns exactly the tones `+mink` of the formula returns, so they return the same tones, on
every subject the annotation is for, at every trace, at every scry gate and every library.  No induction, and no
structural relation between the two nomms.

* `annot_same`: for `Annot lib code P f nm₁` and `Annot lib code P f nm₂`, `P x`: the reference with fuel returns
  `r` on `nm₁` at some fuel iff it returns `r` on `nm₂` at some fuel.
* `annot_same_some`: the form "returns at all".
* `inl_same`, `inl_same_some`: at a bell, for the nomm of the code table and any annotation of the formula of the
  bell at its sock; the form the pessimized shape reads (forward: FIN's `fin_of_cls_pes`; backward: the clause
  `soft` of `OracleBwd`, `finBwdXL_of_open_pes`).
-/

namespace Formalization
namespace SkaModel

open Nock

/-- **Two annotations of one formula return the same tones.** -/
theorem annot_same (lib : Lib) (gul : Noun) (code : Bell → Option Nomm) (hc : CodeOK lib code)
    {P : Noun → Prop} {f : Noun} {nm₁ nm₂ : Nomm} (h₁ : Annot lib code P f nm₁) (h₂ : Annot lib code P f nm₂)
    {x : Noun} (hP : P x) (t : Trace) (r : Tone) :
    (∃ m, nommF lib gul code m t x nm₁ = some r) ↔ ∃ m, nommF lib gul code m t x nm₂ = some r :=
  (nomm_agree lib gul code hc h₁ hP t r).symm.trans (nomm_agree lib gul code hc h₂ hP t r)

/-- The same, "the reference returns". -/
theorem annot_same_some (lib : Lib) (gul : Noun) (code : Bell → Option Nomm) (hc : CodeOK lib code)
    {P : Noun → Prop} {f : Noun} {nm₁ nm₂ : Nomm} (h₁ : Annot lib code P f nm₁) (h₂ : Annot lib code P f nm₂)
    {x : Noun} (hP : P x) (t : Trace) :
    (∃ m, (nommF lib gul code m t x nm₁).isSome = true) ↔ ∃ m, (nommF lib gul code m t x nm₂).isSome = true := by
  constructor
  · rintro ⟨m, hm⟩
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hm
    obtain ⟨m', hm'⟩ := (annot_same lib gul code hc h₁ h₂ hP t r).mp ⟨m, hr⟩
    exact ⟨m', by rw [hm']; rfl⟩
  · rintro ⟨m, hm⟩
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hm
    obtain ⟨m', hm'⟩ := (annot_same lib gul code hc h₁ h₂ hP t r).mpr ⟨m, hr⟩
    exact ⟨m', by rw [hm']; rfl⟩

/-- **(INLINE) at a bell**: the nomm of the code table and an annotation of the formula of the bell at its sock
(the inlined nomm) return the same tones on every subject that fits the sock. -/
theorem inl_same (lib : Lib) (gul : Noun) {code : Bell → Option Nomm} (hc : CodeOK lib code) {b : Bell}
    {nmc nm : Nomm} (hcb : code b = some nmc) (hin : Annot lib code (Fits b.less) b.fol nm) {x : Noun}
    (hx : Fits b.less x) (t : Trace) (r : Tone) :
    (∃ m, nommF lib gul code m t x nmc = some r) ↔ ∃ m, nommF lib gul code m t x nm = some r :=
  annot_same lib gul code hc (hc b nmc hcb) hin hx t r

/-- The same, "the reference returns". -/
theorem inl_same_some (lib : Lib) (gul : Noun) {code : Bell → Option Nomm} (hc : CodeOK lib code) {b : Bell}
    {nmc nm : Nomm} (hcb : code b = some nmc) (hin : Annot lib code (Fits b.less) b.fol nm) {x : Noun}
    (hx : Fits b.less x) (t : Trace) :
    (∃ m, (nommF lib gul code m t x nmc).isSome = true) ↔ ∃ m, (nommF lib gul code m t x nm).isSome = true :=
  annot_same_some lib gul code hc (hc b nmc hcb) hin hx t

end SkaModel
end Formalization

#print axioms Formalization.SkaModel.annot_same
#print axioms Formalization.SkaModel.inl_same
#print axioms Formalization.SkaModel.inl_same_some
