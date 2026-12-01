import lemmas.Glue.RefSideR
import lemmas.Compiler.TreapRing

/-!
# The ring leaves are theorems (track R2)

**`ringLeaves`**: `RingLeaves S lib D sn Tr` (`RefSideR.lean`) at any `D`, `sn`, `Tr`.  How each
field is discharged (and the two former fields of `GateRestH`, `UnaryGate8.lean`):

| field | theorem | from |
|---|---|---|
| `eraseU` | `Comp.ringsU keysCongr_treap env nm`, first part | `runLCMR_rings`, `kerf_sim`, `ringStraight` |
| `eraseF` | `Comp.ringsF keysCongr_treap env nm ord cape bake`, first part | `runLCR_rings`, `preF_sim`, `ringStraight` |
| `uniR`, hint-free `m = &` | `ringsU`, second part (`StraightOk env.rings`) | the same |
| `uniR`, hinted `m = &` | `Comp.ringsH keysCongr_treap env snd nm`, third part (`StraightOk none`) | `runLCHR_rings` |
| `uniR`, `m = |` | `ringsF`, second part | |
| `uni0`, `m = &` | `ringsH`, third part (`finishLUCH env.noRing`) | |
| `uni0`, `m = |` | `ringsF`, third part (`finishLFC env.noRing`) | |
| `GateRestH.erase` | `ringsH`, first part | |
| `GateRestH.uniform` | `ringsH`, second and third parts | |

All rest on `keysCongr_treap` (`Compiler/TreapRing.lean`): the treap lists the labels of two block
maps with the same labels in the same order, so the two `+to-straight` folds number the registers
alike.  No hypothesis on `D`, the table or the state is used.

The soft model's twin (`softR D` against `softR (noRingD D)`, `Comp.ringsS`) is `softR_rings` in
`Glue/RingSoftR.lean`.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Ana Bake PokeM Compiler Pill Hoon

/-- A straight whose blocks have the rings of one `rg` has uniform rings. -/
theorem ringUniform_of_ok {rg : Bell → Option Ring} {s : Straight (TreapMap mugF)} (h : Comp.StraightOk rg s) :
    RingUniform s := ⟨rg, h⟩

/-- **The ring leaves**, all four fields, at any `D`. -/
theorem ringLeaves (S : Type) [Comp.HoonSet S] (lib : Lib) (D : CompData FinMap (TreapMap mugF) Noun Noun)
    (sn : LongB FinMap → SndT) (Tr : LongB FinMap → Noun → Noun → Prop) : RingLeaves S lib D sn Tr where
  eraseU := fun long jets hot b nm _ _ _ _ => (Comp.ringsU keysCongr_treap _ nm).1
  eraseF := fun long jets hot b nb nm cape data _ _ _ _ _ => (Comp.ringsF keysCongr_treap _ nm _ cape _).1
  uniR := by
    intro long jets hot b m s _ _ hr
    cases m with
    | true =>
      simp only [refDHR, if_true] at hr
      obtain ⟨nm, hnm, hr⟩ := Option.bind_eq_some_iff.mp hr
      by_cases hh : nm.noHint = true
      · rw [if_pos hh] at hr
        exact ringUniform_of_ok ((Comp.ringsU keysCongr_treap _ nm).2.1 s hr)
      · rw [if_neg hh] at hr
        exact ringUniform_of_ok ((Comp.ringsH keysCongr_treap _ _ nm).2.2 s hr)
    | false =>
      simp only [refDHR, Bool.false_eq_true, if_false] at hr
      obtain ⟨less, fol⟩ := b
      cases less with
      | mk cape data =>
        simp only at hr
        obtain ⟨nb, hnb, hr⟩ := Option.bind_eq_some_iff.mp hr
        obtain ⟨nm, hnm, hr⟩ := Option.bind_eq_some_iff.mp hr
        exact ringUniform_of_ok ((Comp.ringsF keysCongr_treap _ nm _ cape _).2.1 s hr)
      | _ => cases hr
  uni0 := by
    intro long jets hot b m s _ _ hr
    cases m with
    | true =>
      simp only [refDH, if_true, noRingD] at hr
      obtain ⟨nm, hnm, hr⟩ := Option.bind_eq_some_iff.mp hr
      exact ringUniform_of_ok ((Comp.ringsH keysCongr_treap _ _ nm).2.2 s hr)
    | false =>
      simp only [refDH, refD, Bool.false_eq_true, if_false, noRingD] at hr
      obtain ⟨less, fol⟩ := b
      cases less with
      | mk cape data =>
        simp only at hr
        obtain ⟨nb, hnb, hr⟩ := Option.bind_eq_some_iff.mp hr
        obtain ⟨nm, hnm, hr⟩ := Option.bind_eq_some_iff.mp hr
        exact ringUniform_of_ok ((Comp.ringsF keysCongr_treap _ nm _ cape _).2.2 s hr)
      | _ => cases hr

end Glue
end SkaModel
end Formalization
