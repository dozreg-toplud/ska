import lemmas.Run.Model.Ska.CompModel

/-!
# Pieces of the model named for the link (track PIL)

The model writes a `%+  roll` of the door as a `foldl` whose accumulator is the action itself, with the gate as
a `fun` inside.  The link of the roll's gate is a theorem of its own (the gate is a bell of its own in the pill),
so the gate's model gets a name here, and the arm's model is restated as `foldlM` of it on value and state:
the form `roll_l2` (`lemmas/Link/StdLib.lean`) asks for.  One definition and one equation per arm that rolls;
nothing of the model is changed.
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp

variable {Map : Type → Type} [HoonMap Map] {S : Type} [HoonSet S]

/-- **A fold of actions is `foldlM` on value and state**: `foldl` with the action as the accumulator, each step
a bind into `f x`. -/
theorem foldl_cm {α β : Type} (step : CM Map β → α → CM Map β) (f : α → β → CM Map β)
    (hstep : ∀ acc x, step acc x = acc >>= f x) (L : List α) : ∀ (m : CM Map β) (g : Gen Map),
    (L.foldl step m) g = (m g).bind fun s => L.foldlM (fun s x => f x s.1 s.2) s := by
  induction L with
  | nil => intro m g; cases h : m g <;> simp [h]
  | cons x L ih =>
    intro m g
    rw [List.foldl_cons, ih, hstep]
    cases h : m g with
    | none => simp [bind, StateT.bind, h]
    | some s => simp [bind, StateT.bind, h]

/-- The gate of the roll of `+sure-require-look` (Hoon line 7520), after `=.  gen  gen-init`. -/
def lookStep (axe : Nat) (ned : Need) (lop : List Pole) : CM Map (Need × List Pole) :=
  if axe = 1 then pure (ned, lop) else
  if axe = 0 then fun _ => Option.none else
  lookPath ned axe lop

/-- `+sure-require-look` is the fold of its gate over the looks. -/
theorem sureRequireLook_eq (sur : Sure S) (g : Gen Map) :
    sureRequireLook sur g
      = (looks sur.lok).foldlM (fun s axe => lookStep axe s.1.1 s.1.2 s.2) ((sur.ned, []), g) := by
  unfold sureRequireLook
  exact foldl_cm _ (fun axe p => lookStep axe p.1 p.2) (fun acc x => rfl) (looks sur.lok) (pure (sur.ned, [])) g

#print axioms foldl_cm
#print axioms sureRequireLook_eq

end Link
end Formalization
