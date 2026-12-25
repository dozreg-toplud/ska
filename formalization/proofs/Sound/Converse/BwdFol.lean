import proofs.Sound.Converse.BwdRet
import proofs.Model.Ska.FolLoop

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # (BWD), part fifteen: the formula part of a direct call that the code does not run

Five sites of the compiler read `+safe-fol-fol` and, when it answers `&`, do not run the formula part `q` of a
direct call `[%2 p q info]`.  Since the Hoon round the test is `[%0 @]  !=(0 p.nomm)`: a fetch at a nonzero axis, a
constant, a cons of two accepted parts, a safe hint or a `%mean` over one.  This file says what such a part does in
the reference: `safeNomm_noCall`, a safe nomm holds no call.

That every subject of a direct call HAS the axes (the analysis knows the product of the formula part whole) is
not here: it is the clause of `AnnotS.direct` that is proved of the analysis (`CodeOKS`,
`proofs/Sound/Compile/FinAnnotS.lean`, `FinQRet*.lean`; `QRet.annot_sff_returns` says it of the formula, under `Annot`). -/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp

/-- A nomm that `+safe-nomm` accepts holds no call. -/
theorem safeNomm_noCall : ∀ (nm : Nomm), safeNomm nm = true → noCall nm = true := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro h; simp only [safeNomm, Bool.and_eq_true] at h
    simp only [noCall, ihp h.1, ihq h.2, Bool.and_self]
  | n1 _ => intro _; rfl
  | n11s tag q f ih =>
    intro h; simp only [safeNomm, Bool.and_eq_true] at h
    simp only [noCall, ih h.2]
  | n11d tag c q f ihc ihq =>
    intro h; simp only [safeNomm, Bool.and_eq_true] at h
    simp only [noCall, ihc h.1.2, ihq h.2, Bool.and_self]
  | mean p b q f k ihp ihq =>
    intro h; simp only [safeNomm, Bool.and_eq_true] at h
    simp only [noCall, ihp h.1, ihq h.2, Bool.and_self]
  | n0 _ => intro h; simp [safeNomm] at h
  | n2 _ _ _ => intro h; simp [safeNomm] at h
  | n3 _ => intro h; simp [safeNomm] at h
  | n4 _ => intro h; simp [safeNomm] at h
  | n5 _ _ => intro h; simp [safeNomm] at h
  | n6 _ _ _ => intro h; simp [safeNomm] at h
  | n7 _ _ => intro h; simp [safeNomm] at h
  | n10 _ _ _ => intro h; simp [safeNomm] at h
  | n12 _ _ => intro h; simp [safeNomm] at h

end Formalization.SkaModel.RunSpec
