import lemmas.Run.Model.Ska.RunShape
import lemmas.Run.Model.Ska.CompLazyRun
import lemmas.Link.Mold.Lazy

/-!
# `+laze-want` and `+lazy-want`: the gates of their `+roll` (helper k10)

Both arms (Hoon 7892, 7901) push `acc` (`+look-ord` of the sure need) and roll the entries with the gate
`|=  [e acc=_acc]  (uni-need-ord acc (look-ord ..))`.  The models `lazeWantEnts`, `wantEnts` are the recursion
over the list; here the gate's model of each (`lazeWantStep`, `lazyWantStep`) and the fold of it as `foldlM`
(`lazeWantEnts_eq`, `wantEnts_eq`), the form of `roll_l2`.
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp

variable {S : Type} [HoonSet S]

/-- The gate of `+laze-want`'s roll: `(uni-need-ord acc (look-ord sure.e))`. -/
def lazeWantStep (acc : NeedOrd) (e : LazeEnt S) : Option NeedOrd :=
  (lookOrd e.sure.ned e.sure.lok).map (uniOrd acc)

theorem lazeWantEnts_eq : ∀ (ents : List (LazeEnt S)) (acc : NeedOrd),
    lazeWantEnts ents acc = ents.foldlM (fun s p => lazeWantStep s p) acc
  | [], _ => rfl
  | e :: rest, acc => by
    simp only [lazeWantEnts, List.foldlM_cons, lazeWantStep]
    cases lookOrd e.sure.ned e.sure.lok with
    | none => rfl
    | some w => exact lazeWantEnts_eq rest (uniOrd acc w)

/-- `+laze-want` with its roll as `foldlM` of the gate. -/
theorem lazeWant_eq (laz : Laze S) :
    lazeWant laz = (lookOrd laz.sure.ned laz.sure.lok).bind fun acc => laz.ents.foldlM (fun s p => lazeWantStep s p) acc := by
  unfold lazeWant
  simp only [lazeWantEnts_eq]

/-- The gate of `+lazy-want`'s roll: `(uni-need-ord acc (look-ord (need-to-ordered ned.sure.e) lok.sure.e))`. -/
def lazyWantStep (acc : NeedOrd) (e : LazyEnt S) : Option NeedOrd :=
  (lookOrd (needToOrd e.sure.ned) e.sure.lok).map (uniOrd acc)

theorem wantEnts_eq : ∀ (ents : List (LazyEnt S)) (acc : NeedOrd),
    wantEnts ents acc = ents.foldlM (fun s p => lazyWantStep s p) acc
  | [], _ => rfl
  | e :: rest, acc => by
    simp only [wantEnts, List.foldlM_cons, lazyWantStep]
    cases lookOrd (needToOrd e.sure.ned) e.sure.lok with
    | none => rfl
    | some w => exact wantEnts_eq rest (uniOrd acc w)

/-- `+lazy-want` with its roll as `foldlM` of the gate. -/
theorem lazyWant_eq (laz : Lazy S) :
    lazyWant laz = (lookOrd (needToOrd laz.sure.ned) laz.sure.lok).bind fun acc =>
      laz.ents.foldlM (fun s p => lazyWantStep s p) acc := by
  unfold lazyWant
  simp only [wantEnts_eq]

end Link
end Formalization

#print axioms Formalization.Link.lazeWant_eq
#print axioms Formalization.Link.lazyWant_eq
