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

/-! ## A fold with an `Option` as its accumulator (a pure gate that may crash)

The model writes a `%+  roll` / `~(rep by ..)` over a pure gate as `foldl` with the accumulator an `Option` and the
step a bind.  The links of the folds (`roll_l2`, the `rep` theorems of `lemmas/Link/Lib/Rep.lean`) ask for `foldlM`
of the gate's model: `foldl_bind`.  Per arm: the gate's model by its name (the gate is a bell of its own), and the
arm's fold restated. -/

/-- A fold whose step binds an `Option` accumulator is `foldlM`. -/
theorem foldl_bind {α σ : Type} (f : α → σ → Option σ) (L : List α) : ∀ (acc : Option σ),
    L.foldl (fun acc x => acc.bind (f x)) acc = acc.bind fun s => L.foldlM (fun s x => f x s) s := by
  induction L with
  | nil => intro acc; cases acc <;> rfl
  | cons x L ih =>
    intro acc
    rw [List.foldl_cons, ih]
    cases acc <;> simp [List.foldlM_cons]

/-- The gate of the roll of `+split-sure` (Hoon line 6556). -/
def splitStep (axe : Nat) (h t : S) : Option (S × S) :=
  if axe = 0 then Option.none
  else if axe = 1 ∨ axe = 2 ∨ axe = 3 then some (h, t)
  else if cap axe = 2 then some (HoonSet.put h (mas axe), t)
  else some (h, HoonSet.put t (mas axe))

/-- The fold of `+split-sure` over the looks is `foldlM` of its gate. -/
theorem splitLok_eq (lok : S) :
    splitLok lok = (looks lok).foldlM (fun s axe => splitStep axe s.1 s.2) (HoonSet.empty, HoonSet.empty) := by
  unfold splitLok
  exact foldl_bind (fun axe (s : S × S) => splitStep axe s.1 s.2) (looks lok) (some (HoonSet.empty, HoonSet.empty))

#print axioms foldl_cm
#print axioms foldl_bind
#print axioms splitLok_eq
#print axioms sureRequireLook_eq

end Link
end Formalization
