import proofs.Sound.Compile.FinQRetDet

/-! In this file `AnnotS` and `CodeOKS` are those of `proofs/Sound/Compile/FinAnnotS.lean`, the namespace is `QRet`,
and the return of the formula part at a direct call is stated for every memo key (the analysis gives it for
every key). -/

/-!
# `AnnotK` and `RGoodK`: the shared definitions of the files `FinQRet*` (track Q, README Gaps 27)

`AnnotK` is `Annot` with, at a direct call whose memo key is `~`, `DetK` of
the formula part's nomm on the call's subjects: what the
analysis knows of the formula part.  It gives `Annot` (`AnnotK.toAnnot`).
That the bake turns it into `AnnotS` is in `FinQRetKnow.lean`.

`RGoodK` is what the analysis adds to `RGood` (`FolLoopRel.lean`) for it:
the nomm satisfies `AnnotK` on the nouns reached; if the product sock is `&`
and `W` covers its provenance, the nomm satisfies `DetK` there; a safe result
(`saf`) satisfies `DetK` everywhere (it reads nothing); and on a subject that
is not `%void`, a `%void` product comes with `KC` (a void product comes only
from a call).

Also here: `KC.not_safe` (`KC` fails `+safe-nomm` and `+safe-fol-fol`),
`detK_empty`, `AnnotK.mono`, `AnnotK.mono_code`.
-/

namespace Formalization
namespace SkaModel
namespace QRet

open Nock

/-- **`Annot` with `DetK` of the formula part at a direct call.** -/
abbrev AnnotK (lib : Lib) (code : Bell → Option Nomm) : (Noun → Prop) → Noun → Nomm → Prop :=
  AnnotWith (fun P _ q => DetK P q) lib code

namespace AnnotK
export Formalization.SkaModel.AnnotWith (cons n0 n1 indirect direct inline n3 n4 n5 n6 n7 n8 n9 n10 n11s
  n11d n11c mean n12 bare memo crash fold six0 six1 n8g n8l bareLit)
end AnnotK

theorem AnnotK.toAnnot {lib : Lib} {code : Bell → Option Nomm} {P f nm}
    (h : AnnotK lib code P f nm) : Annot lib code P f nm := AnnotWith.toAnnot h

/-- `AnnotK` holds on fewer subjects. -/
theorem AnnotK.mono {lib : Lib} {code : Bell → Option Nomm} {P f n} (h : AnnotK lib code P f n) {Q : Noun → Prop}
    (hQ : ∀ x, Q x → P x) : AnnotK lib code Q f n :=
  AnnotWith.map (R' := fun P _ q => DetK P q) (fun _ nb hb => ⟨nb, hb⟩) (fun hQ _ hd => DetK.mono hQ _ hd) h hQ

/-- `AnnotK` needs of the code table only that the bells it calls have a nomm. -/
theorem AnnotK.mono_code {lib : Lib} {code code' : Bell → Option Nomm}
    (hcc : ∀ bl nb, code bl = some nb → ∃ nb', code' bl = some nb')
    {P : Noun → Prop} {f : Noun} {n : Nomm} (h : AnnotK lib code P f n) : AnnotK lib code' P f n :=
  AnnotWith.map (R' := fun P _ q => DetK P q) hcc (fun hQ _ hd => DetK.mono hQ _ hd) h (fun _ hx => hx)

/-- The table invariant with `AnnotK`. -/
def CodeOKK (lib : Lib) (code : Bell → Option Nomm) : Prop :=
  ∀ bl nb, code bl = some nb → AnnotK lib code (Fits bl.less) bl.fol nb

/-! ## `KC` and `DetK` -/

/-- **A nomm that keeps a call fails `+safe-nomm` and `+safe-fol-fol`.** -/
theorem KC.not_safe : ∀ {n : Nomm}, KC n → safeNomm n = false ∧ safeFolFol n = false
  | Nomm.n0 a, h => by
    have h0 : a = 0 := h
    subst h0
    exact ⟨rfl, by simp [safeFolFol]⟩
  | Nomm.n1 _, h => h.elim
  | Nomm.n2 _ _ _, _ | Nomm.n3 _, _ | Nomm.n4 _, _ | Nomm.n5 _ _, _ | Nomm.n6 _ _ _, _
  | Nomm.n7 _ _, _ | Nomm.n10 _ _ _, _ | Nomm.n12 _ _, _ => ⟨rfl, rfl⟩
  | Nomm.cons p q, h => by
    rcases h with h | h
    · have := KC.not_safe h; simp [safeNomm, safeFolFol, this.1, this.2]
    · have := KC.not_safe h; simp [safeNomm, safeFolFol, this.1, this.2]
  | Nomm.n11s _ q _, h => by
    have := KC.not_safe (n := q) h; simp [safeNomm, safeFolFol, this.1, this.2]
  | Nomm.n11d _ p q _, h => by
    rcases h with h | h
    · have := KC.not_safe h; simp [safeNomm, safeFolFol, this.1]
    · have := KC.not_safe h; simp [safeNomm, safeFolFol, this.1, this.2]
  | Nomm.mean p _ q _ _, h => by
    rcases h with h | h
    · have := KC.not_safe h; simp [safeNomm, safeFolFol, this.1]
    · have := KC.not_safe h; simp [safeNomm, safeFolFol, this.1, this.2]

/-- **`DetK` holds of every nomm on a set with no subject.** -/
theorem detK_empty {P : Noun → Prop} (hP : ∀ x, ¬ P x) : ∀ n : Nomm, DetK P n
  | Nomm.n0 _ => fun x hx => (hP x hx).elim
  | Nomm.n1 _ => trivial
  | Nomm.cons p q => ⟨detK_empty hP p, detK_empty hP q⟩
  | Nomm.n11s _ q _ => detK_empty hP q
  | Nomm.n11d _ _ q _ => detK_empty hP q
  | Nomm.mean _ _ q _ _ => detK_empty hP q
  | Nomm.n6 _ q r => ⟨Or.inl (detK_empty hP q), Or.inl (detK_empty hP r)⟩
  | Nomm.n2 _ _ _ | Nomm.n3 _ | Nomm.n4 _ | Nomm.n5 _ _ | Nomm.n7 _ _ | Nomm.n10 _ _ _
  | Nomm.n12 _ _ => trivial

/-! ## What the analysis adds to `RGood` -/

/-- **What the analysis adds to `RGood`**, of a result `out`
of `fol-loop` on `fol` and `sub`. -/
structure RGoodK (lib : Lib) (code : Bell → Option Nomm) (bus : Sock) (W : Cape) (fol : Noun)
    (sub : Anno) (out : FolOut) : Prop where
  annot : AnnotK lib code (RSub bus W sub) fol out.nomm
  detK : ∀ d, out.prod.sock = Sock.mk Cape.yes d →
    (∀ q, (distribute Cape.yes out.prod.src).Has q → W.Has q) → DetK (RSub bus W sub) out.nomm
  safK : out.saf = true → ∀ P, DetK P out.nomm
  kc : sub.sock ≠ Sock.void → out.prod.sock = Sock.void → KC out.nomm

/-- Every result of the recursion whose `want` `W` covers is `RGoodK`. -/
def GoRGoodK (lib : Lib) (code : Bell → Option Nomm) (bus : Sock) (W : Cape) (go : FolGo) : Prop :=
  ∀ fol sub mk bc df gen out gen', go fol sub mk bc df gen = some (out, gen') → WCov W gen' →
    RGoodK lib code bus W fol sub out

/-- No noun is reached from a `%void` subject. -/
theorem rsub_void {bus : Sock} {W : Cape} {sub : Anno} (h : sub.sock = Sock.void) :
    ∀ x, ¬ RSub bus W sub x := fun _ ⟨_, hz⟩ => hz.prov.nonvoid h

end QRet
end SkaModel
end Formalization
