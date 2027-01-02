import proofs.Sound.Analysis.NommSem
import proofs.Sound.Analysis.AnnotWith
import proofs.Model.Ska.FolLoop

/-!
# `AnnotS` and `CodeOKS`: (Q-RET)

`AnnotS` is `Annot` with one more fact at a direct call `[%2 p q [c k a]]` whose formula part `q` is `+safe-fol-fol`:
the formula part RETURNS on every subject of the call, under every scry gate.  `CodeOKS` is the table invariant with
it.  (INLINE) takes it (`FinInline.lean`); it is a THEOREM of the states that the pokes of the scan reach
(`FinQRetInv.lean`).

This file imports nothing of the compile side, so that the analysis side (`FinQRet*.lean`) can read it.
-/

namespace Formalization.SkaModel.RunSpec
namespace Drv

open Nock Formalization.SkaModel

/-- The formula part `q` of a direct call, for the formula `c` on the subjects `P`: if `q` is `+safe-fol-fol` (what
`+inlined` may drop, and what the code of a direct call does not run), `c` returns. -/
def RetS (lib : Lib) (P : Noun → Prop) (c : Noun) (q : Nomm) : Prop :=
  safeFolFol q = true → ∀ x gul, P x → ∃ g, Mink lib gul [] x c (Tone.zero g)

/-- **`Annot` with the return of the formula part at a direct call.** -/
abbrev AnnotS (lib : Lib) (code : Bell → Option Nomm) : (Noun → Prop) → Noun → Nomm → Prop :=
  AnnotWith (RetS lib) lib code

namespace AnnotS
export Formalization.SkaModel.AnnotWith (cons n0 n1 indirect direct inline foldKeep n3 n4 n5 n6 n7 n8 n9 n10 n11s
  n11d n11c mean n12 bare memo crash fold six0 six1 n8g n8l bareLit)
end AnnotS

/-- The table invariant with `AnnotS`. -/
def CodeOKS (lib : Lib) (code : Bell → Option Nomm) : Prop :=
  ∀ bl nb, code bl = some nb → AnnotS lib code (SkaModel.Fits bl.less) bl.fol nb

/-- `AnnotS` forgets to `Annot`. -/
theorem AnnotS.toAnnot {lib : Lib} {code : Bell → Option Nomm} {P f nm}
    (h : AnnotS lib code P f nm) : Annot lib code P f nm := AnnotWith.toAnnot h

/-- `AnnotS` holds on fewer subjects. -/
theorem AnnotS.mono {lib : Lib} {code : Bell → Option Nomm} {P f n} (h : AnnotS lib code P f n) {Q : Noun → Prop}
    (hQ : ∀ x, Q x → P x) : AnnotS lib code Q f n :=
  AnnotWith.map (fun _ nb hb => ⟨nb, hb⟩) (fun hQ _ hr hs x gul hx => hr hs x gul (hQ x hx)) h hQ

/-- `AnnotS` needs of the code table only that the bells it calls have a nomm. -/
theorem AnnotS.mono_code {lib : Lib} {code code' : Bell → Option Nomm}
    (hcc : ∀ bl nb, code bl = some nb → ∃ nb', code' bl = some nb')
    {P : Noun → Prop} {f : Noun} {n : Nomm} (h : AnnotS lib code P f n) : AnnotS lib code' P f n :=
  AnnotWith.map hcc (fun hQ _ hr hs x gul hx => hr hs x gul (hQ x hx)) h (fun _ hx => hx)

theorem CodeOKS.toCodeOK {lib : Lib} {code : Bell → Option Nomm} (h : CodeOKS lib code) :
    CodeOK lib code := fun bl nb hb => (h bl nb hb).toAnnot

end Drv
end Formalization.SkaModel.RunSpec
