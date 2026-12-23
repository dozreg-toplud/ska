import lemmas.Link.Mold.Lazy

/-!
# The mold `goal` (track PG, run three; the kit `S/pil/MOLD-KIT.md`)

    +$  goal
      $%  [%pick z=jmp o=jmp]
          [%done ~]
          [%next laz=need-lazy then=jmp]
      ==

(Hoon `desk/lib/nock-compilation.hoon:2931`).  The model's type is `CGoalL S` (`lemmas/Run/Model/Ska/CompLazyRun.lean`),
at the look sets `LS` in a generated table.  The encoder is not recursive: an entry names the three equations at the
constructors, never the definition.  At `%next` the noun is the noun of the mold `next` (`nextNoun`): `goalNoun_goal`.
First reader: the arm `+simple-next` of the `|^` core inside the trap of `+run`.
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp

/-- `%pick`. -/
def Tag.pick : Nat := 0x6b636970

/-- `%done`. -/
def Tag.done : Nat := 0x656e6f64

variable {S : Type} [HoonSet S]

/-- The noun of a `goal`. -/
def goalNoun : CGoalL S → Noun
  | CGoalL.pick z o => C (A Tag.pick) (C z.toNoun o.toNoun)
  | CGoalL.done => C (A Tag.done) (A 0)
  | CGoalL.next laz th => C (A Tag.next) (C (lazyNoun laz) th.toNoun)

theorem goalNoun_pick (z o : Jmp) : goalNoun (CGoalL.pick z o : CGoalL S) = C (A Tag.pick) (C z.toNoun o.toNoun) := rfl

theorem goalNoun_done : goalNoun (CGoalL.done : CGoalL S) = C (A Tag.done) (A 0) := rfl

theorem goalNoun_next (laz : Lazy S) (th : Jmp) :
    goalNoun (CGoalL.next laz th) = C (A Tag.next) (C (lazyNoun laz) th.toNoun) := rfl

/-- Every `goal` is a cell. -/
theorem goalNoun_wut (g : CGoalL S) : wut (goalNoun g) = A 0 := by cases g <;> rfl

theorem goalNoun_ne_atom (g : CGoalL S) (a : Nat) : goalNoun g ≠ A a := by
  cases g <;> simp [goalNoun]

theorem atom_ne_goalNoun (g : CGoalL S) (a : Nat) : A a ≠ goalNoun g := fun h => goalNoun_ne_atom g a h.symm

/-- The goal of a `next` (the model's `NextL.goal`) has the noun of the `next`. -/
theorem goalNoun_goal (n : NextL S) : goalNoun n.goal = nextNoun n := rfl

end Link
end Formalization

#print axioms Formalization.Link.goalNoun_wut
#print axioms Formalization.Link.goalNoun_ne_atom
#print axioms Formalization.Link.goalNoun_goal
