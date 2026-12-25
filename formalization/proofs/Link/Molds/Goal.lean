import proofs.Link.Molds.Lazy

/-!
# The mold `goal`

    +$  goal
      $%  [%pick z=jmp o=jmp]
          [%done ~]
          [%next laz=need-lazy then=jmp]
      ==

(Hoon `desk/lib/nock-compilation.hoon:3017`).  The model's type is `CGoalL S` (`proofs/Model/Ska/CompLazyRun.lean`),
at the look sets `LS` in a generated table.  The encoder is not recursive: an entry names the three equations at the
constructors, never the definition.  At `%next` the noun is the noun of the mold `next` (`nextNoun`): `goalNoun_next`.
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

end Link
end Formalization
