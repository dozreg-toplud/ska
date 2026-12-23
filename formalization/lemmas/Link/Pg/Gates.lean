import lemmas.Run.Model.Ska.RunShape
import lemmas.Link.Mold.Lazy

/-!
# The gates that the compiler hands to `+turn`, as model functions of their own (track PG)

A gate handed to `+turn` that is a bell of its own in the pill (it is not inlined in the bell of `+turn`) gets a
`trap` entry in `tools/linkgen/spec-pg.txt` (`rec=False`) and a theorem of its own; the entry names a MODEL
FUNCTION of the gate.  The models of the arms write such a gate as a `fun` inside `List.mapM` / `List.map`: here
each is a definition with the text of that `fun`, and the arm's model is restated over it (`X_eq`, by `rfl`), the
form in which the arm's script meets the fold (`open='rw [X_eq]; ..'` of the arm's entry).
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp

variable {S : Type} [HoonSet S]

/-- The gate of the `+turn` of `+laze-split` (Hoon line 4694): the two pieces of one entry, each unless it asks
for nothing; `none` is the crash of `+laze-split-sure` (a look 0). -/
def lazeSplitEnt (e : LazeEnt S) : Option (List (LazeEnt S) × List (LazeEnt S)) :=
  (lazeSplitSure e.sure).map fun (eh, et) => (lazeEntIf e.o e.way eh, lazeEntIf e.o e.way et)

/-- `+laze-split` over its gate. -/
theorem lazeSplit_eq (laz : Laze S) :
    lazeSplit laz = (lazeSplitSure laz.sure).bind fun (h, t) =>
      if laz.ents.isEmpty then some (⟨h, []⟩, ⟨t, []⟩) else
      (laz.ents.mapM lazeSplitEnt).map fun halves =>
        (⟨h, (halves.map Prod.fst).flatten⟩, ⟨t, (halves.map Prod.snd).flatten⟩) := rfl

#print axioms lazeSplit_eq

/-! ## A `+roll` that counts

The gate `|=  [x=item acc=@]  ?.  (test x)  acc  +(acc)` handed to `+roll`: the fold of the gate's model is the
count that a model writes with `filter` and `length`.  The form is the one `roll_l2` asks (`hr`): an arm's entry
takes it by a `pre` line (`+recursive-call`). -/

theorem countFold_l2 {α : Type} (q : α → Prop) [DecidablePred q] (L : List α) (n : Nat) :
    L.foldlM (fun (acc : Nat) (x : α) => some (if q x then acc + 1 else acc)) n
      = some (n + (L.filter (fun x => decide (q x))).length) := by
  induction L generalizing n with
  | nil => rfl
  | cons x L ih =>
    have h1 : (x :: L).foldlM (fun (acc : Nat) (x : α) => some (if q x then acc + 1 else acc)) n
        = L.foldlM (fun (acc : Nat) (x : α) => some (if q x then acc + 1 else acc)) (if q x then n + 1 else n) := rfl
    rw [h1, ih]
    by_cases h : q x <;> simp [h, List.filter_cons] <;> omega

theorem countFold0_l2 {α : Type} (q : α → Prop) [DecidablePred q] (L : List α) :
    L.foldlM (fun (acc : Nat) (x : α) => some (if q x then acc + 1 else acc)) 0
      = some (L.filter (fun x => decide (q x))).length :=
  (countFold_l2 q L 0).trans (by rw [Nat.zero_add])

#print axioms countFold0_l2

end Link
end Formalization
