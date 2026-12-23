import lemmas.Link.L2Base
import lemmas.Link.Mold.PoleList
import lemmas.Run.Model.Ska.CompTop
import lemmas.Link.L2Fold

/-!
# `+kern-need`: the twin with the Hoon's recursion (helper k6)

The trap of `+kern-need` (Hoon `desk/lib/nock-compilation.hoon`, `++  kern-need`) meets a pair by a fresh
register and a call of ITSELF on `[%both r-ned ned]`; the model `kernLoop` (`lemmas/Run/Model/Ska/CompTop.lean`)
goes on with `kernBoth` and its parts directly.  `kernLoopH` has the Hoon's recursion (by a weight in which a pair
weighs one more than a `%both` of the same parts), and `kernLoop_eq : kernLoop = kernLoopH`.  The script of the
trap is by the induction of `kernLoopH`; the gate reads the model `kernLoop` through `kernLoop_eq`.
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp Compiler

variable {Map : Type → Type} [HoonMap Map]

/-- The weight of a need for the recursion of `+kern-need`: a pair weighs one more than the `%both` it becomes. -/
def kernWt : Need → Nat
  | Need.none => 0
  | Need.this _ => 0
  | Need.pair p q => kernWt p + kernWt q + 2
  | Need.both _ h t => kernWt h + kernWt t + 1
  | Need.lax _ _ h t => kernWt h + kernWt t + 1

/-- The loop of `+kern-need` with the Hoon's recursion: a pair is a `%both` on a fresh register, met by the loop. -/
def kernLoopH : Nat → Need → List Pole → CM Map (List Pole)
  | _, Need.none, ops => pure ops
  | r, Need.this d, ops => if r = d then crashM else pure (Pole.mov r d :: ops)
  | r, Need.pair p q, ops => do
      let rn ← re
      kernLoopH r (Need.both rn p q) ops
  | r, Need.both d h t, ops => kernBoth r d (fun x a => kernLoopH x h a) (fun x a => kernLoopH x t a) ops
  | r, Need.lax g d h t, ops => if r = d then crashM else pure (laxWholeOps r g d h t ++ ops)
termination_by _ ned _ => kernWt ned
decreasing_by all_goals simp only [kernWt]; omega

theorem kernLoop_eqH : ∀ (ned : Need) (r : Nat) (ops : List Pole),
    (kernLoop r ned ops : CM Map (List Pole)) = kernLoopH r ned ops
  | Need.none, r, ops => by rw [kernLoop, kernLoopH]
  | Need.this d, r, ops => by rw [kernLoop, kernLoopH]
  | Need.pair p q, r, ops => by
      rw [kernLoop, kernLoopH]
      congr 1; funext rn
      rw [kernLoopH]
      have hp : (fun x a => (kernLoop x p a : CM Map (List Pole))) = fun x a => kernLoopH x p a :=
        funext fun x => funext fun a => kernLoop_eqH p x a
      have hq : (fun x a => (kernLoop x q a : CM Map (List Pole))) = fun x a => kernLoopH x q a :=
        funext fun x => funext fun a => kernLoop_eqH q x a
      rw [hp, hq]
  | Need.both d h t, r, ops => by
      rw [kernLoop, kernLoopH]
      have hh : (fun x a => (kernLoop x h a : CM Map (List Pole))) = fun x a => kernLoopH x h a :=
        funext fun x => funext fun a => kernLoop_eqH h x a
      have ht : (fun x a => (kernLoop x t a : CM Map (List Pole))) = fun x a => kernLoopH x t a :=
        funext fun x => funext fun a => kernLoop_eqH t x a
      rw [hh, ht]
  | Need.lax g d h t, r, ops => by rw [kernLoop, kernLoopH]

/-- The model's loop of `+kern-need` is the twin. -/
theorem kernLoop_eq : (kernLoop : Nat → Need → List Pole → CM Map (List Pole)) = kernLoopH :=
  funext fun r => funext fun ned => funext fun ops => kernLoop_eqH ned r ops

/-- (helper k11) **The twin keeps the mode of `gen`**: what the script of the trap needs between the two calls of
the `%both` case (the second call is on the `gen` that the first returned). -/
theorem keepsDrop_kernLoopH_all : ∀ (r : Nat) (ned : Need) (ops : List Pole),
    KeepsDrop (kernLoopH r ned ops : CM Map (List Pole))
  | _, Need.none, ops => by rw [kernLoopH]; infer_instance
  | r, Need.this d, ops => by rw [kernLoopH]; split <;> infer_instance
  | r, Need.pair p q, ops => by
      rw [kernLoopH]
      have hb := fun rn => keepsDrop_kernLoopH_all r (Need.both rn p q) ops
      exact keepsDrop_bind' inferInstance hb
  | r, Need.both d h t, ops => by
      rw [kernLoopH]
      have hh := fun x a => keepsDrop_kernLoopH_all x h a
      have ht := fun x a => keepsDrop_kernLoopH_all x t a
      unfold kernBoth
      dsimp only
      keeps_drop
  | r, Need.lax g d h t, ops => by rw [kernLoopH]; split <;> infer_instance
termination_by _ ned _ => kernWt ned
decreasing_by all_goals simp only [kernWt]; omega

instance keepsDrop_kernLoopH (r : Nat) (ned : Need) (ops : List Pole) :
    KeepsDrop (kernLoopH r ned ops : CM Map (List Pole)) :=
  keepsDrop_kernLoopH_all r ned ops

end Link
end Formalization

#print axioms Formalization.Link.kernLoop_eq
#print axioms Formalization.Link.keepsDrop_kernLoopH_all
