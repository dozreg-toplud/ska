import lemmas.Glue.RefSoft
import lemmas.Compiler.TreapRing

/-!
# The soft reference up to rings (track R2)

**`softR_rings`**: at any `D`, the soft model `softR D` (`RefSoft.lean`: `finishLFCS2` at `D.env`,
which holds the rings) and the soft model at `noRingD D` both fail, or give straights that are
`RingRel` (the same need, argument count and blocks up to the ring ops), the first with the rings
of `D.env` on every call op and end, the second with none (`Comp.ringsS keysCongr_treap
tapMap_treap`, `Ska/CompRingSoft.lean`).  This is the soft model's `RingEraseF` with the
uniformity `OptRing` reads: what `SoftLeaves.jets` and the soft members of `CompLeaves16.scc`
(LEDGER 10) ask of the soft code when a ring changes.

`softR_uniform`: the soft reference has uniform rings.  Both at every finish since track V3 (the
pessimized one, `+coerce-soft`, by `Comp.finPes_rings`).
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Ana Bake PokeM Compiler Pill Hoon AnnotSF

/-- **The soft model at `D` and at `noRingD D` agree up to rings**, each with the rings of its
environment, at every finish (track V3: the pessimized finish `+coerce-soft` too, whose jump to the
bell's own subject version has the bell's ring of `D.env`). -/
theorem softR_rings (D : CompData FinMap (TreapMap mugF) Noun Noun) (long : LongB FinMap) (jets hot : Noun)
    (b : Bell) (m : Bool) :
    Comp.RingsRel (D.env long jets hot b false).rings (fun _ => Option.none) (softR D long jets hot b m)
      (softR (noRingD D) long jets hot b m) := by
  cases m with
  | true => exact Comp.ringsRel_none _ _
  | false =>
    simp only [softR, Bool.false_eq_true, if_false, noRingD]
    obtain ⟨less, fol⟩ := b
    cases less with
    | mk cape data =>
      simp only
      cases realOf long.code ⟨Sock.mk cape data, fol⟩ with
      | none => exact Comp.ringsRel_none _ _
      | some nb =>
        simp only [Option.bind_some]
        cases D.inl long jets hot ⟨Sock.mk cape data, fol⟩ with
        | none => exact Comp.ringsRel_none _ _
        | some nm =>
          simp only [Option.bind_some]
          exact Comp.ringsS keysCongr_treap tapMap_treap _ _ nm _ cape _ _
    | _ => exact Comp.ringsRel_none _ _

/-- **The soft reference has uniform rings.** -/
theorem softR_uniform (D : CompData FinMap (TreapMap mugF) Noun Noun) (long : LongB FinMap) (jets hot : Noun)
    (b : Bell) (m : Bool) (s : Straight (TreapMap mugF))
    (h : softR D long jets hot b m = some s) : RingUniform s :=
  ringUniform_of_ok ((softR_rings D long jets hot b m).2.1 s h)

end Glue
end SkaModel
end Formalization

open Formalization SkaModel Glue in
#check @Glue.softR_rings
open Formalization SkaModel Glue in
#check @Glue.softR_uniform
