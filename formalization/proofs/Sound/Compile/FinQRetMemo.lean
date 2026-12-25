import proofs.Sound.Compile.FinQRetBase
import proofs.Sound.Analysis.MemoPoke

/-! In this file `AnnotS` and `CodeOKS` are those of `proofs/Sound/Compile/FinAnnotS.lean`, the namespace is `QRet`,
and the return of the formula part at a direct call is stated for every memo key (the analysis gives it for
every key). -/

/-!
# The memo strand with `AnnotK`

The `annot` strand of `MemoPoke.lean` with `AnnotK` in place of `Annot`; the
other strands (`LessRel`, `ProdRel`, `MemoEntryOK`) are those of that file.

What the analysis gives of a run (`folTopR_annotK`, `FinQRetFol.lean`) is
taken here as the hypothesis `FolTopK lib`, which that theorem discharges.

* `annotK_of_graphM`: every entry of the final graph of a poke satisfies
  `AnnotK` on its code requirement, given that the memo's entries do (a hit
  keeps the memo entry's code requirement and nomm, `patchDatum` changes only
  the product);
* `memoFinal_annotK` (the entry `+memo-final-entry`
  makes, for every table that has the bells of the poke's table);
-/

namespace Formalization
namespace SkaModel

open Nock QRet

/-- **What the analysis gives of a run, with `AnnotK`**: the statement of
`folTopR_annotK`, as a hypothesis of this file. -/
def FolTopK (lib : Lib) : Prop :=
  ∀ (P : Sock → Noun → TabEntry → Prop) (code : Bell → Option Nomm),
    (∀ tab, TabIn P tab → RTab lib code tab) → ∀ n bus fol out gen', WellFormed bus →
      FolTopR P n bus fol out gen' → AnnotK lib code (Fits (Ca.app gen'.want bus)) fol out.nomm

section Graph

variable {lib : Lib} {code : Bell → Option Nomm} {Mem G : Entry → Prop}

/-- **Every entry of the graph satisfies `AnnotK`** on its code requirement,
given that the memo's entries do. -/
theorem annotK_of_graphM (hK : FolTopK lib) (hG : ConvergedGraphM lib code Mem G) (hhas : CodeHas code G)
    (hwf : ∀ e, G e → WellFormed e.more)
    (hmemK : ∀ m, Mem m → AnnotK lib code (Fits m.d.less) m.fol m.d.nomm) {e : Entry} (he : G e) :
    AnnotK lib code (Fits e.d.less) e.fol e.d.nomm := by
  have hL := lessRel_of_graphM hG
  have hP := prodRel_of_graphM hG hwf
  rcases hG e he with hr | hh
  · obtain ⟨P, hPA, n, out, gen', _, _, h, hn, ⟨w, hl⟩, _⟩ := hr
    rw [hn, hl]
    exact (hK P code (fun tab ht => rtab_of_answers hL hP hhas (fun s f a h => hPA _ _ _ (ht s f a h)))
      n _ _ _ _ (hwf e he) h).mono (fun x hx => fits_app_uni (hwf e he) hx)
  · obtain ⟨m, hmM, _, _, _, hf, hd⟩ := hh
    rw [hd, hf]
    exact hmemK m hmM

end Graph

/-! ## Across pokes -/

/-- **The entry of `+memo-final-entry` satisfies `AnnotK`** for every code
table that has the bells of this poke's code table. -/
theorem memoFinal_annotK {lib : Lib} {code code' : Bell → Option Nomm} {Mem G : Entry → Prop}
    (hK : FolTopK lib) (hG : ConvergedGraphM lib code Mem G) (hhas : CodeHas code G)
    (hwf : ∀ e, G e → WellFormed e.more ∧ WellFormed e.d.prod)
    (hmemK : ∀ m, Mem m → AnnotK lib code (Fits m.d.less) m.fol m.d.nomm) {e : Entry} (he : G e)
    (hcc : ∀ bl nb, code bl = some nb → ∃ nb', code' bl = some nb') :
    AnnotK lib code' (Fits (memoFinal e).d.less) (memoFinal e).fol (memoFinal e).d.nomm :=
  (annotK_of_graphM hK hG hhas (fun e he => (hwf e he).1) hmemK he).mono_code hcc

end SkaModel
end Formalization
