import lemmas.Run.Model.Ska.RunShape
import lemmas.Link.ModelAux
import lemmas.Link.Mold.Lazy

/-!
# `+laze-into-sure` (Hoon 4744) in the Hoon's recursion (helper k10)

Three bells besides the gate: the gate of the `+roll` over the looks (`/^0/$`, `intoLokStep`), the trap down the
axis with the stack `tack` (`/^1/$`) and the gate of the `+roll` over `tack` at its end (`/^1/$/^0/$`,
`tackStep`).  The model's trap `intoGo` walks a `%lax` as the cell of its parts in the same step; the Hoon's
trap takes a step of its own for it (`$(ned [h.ned t.ned])`, the axis unchanged): the twin `intoGoH` has that
step, `intoGo_eq` says they are one function.  `intoLokS_eq`: the roll as `foldlM` of the gate.
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp Compiler

variable {S : Type} [HoonSet S]

/-- The gate of the `+roll` over `tack`: `?:  h  (cons-need acc n)  (cons-need n acc)`. -/
def tackStep (e : Bool × NeedOrd) (acc : NeedOrd) : NeedOrd := if e.1 then consOrd acc e.2 else consOrd e.2 acc

/-- `1` on a `%lax` need, `0` on the others: the extra step of the Hoon's trap. -/
def laxW : NeedOrd → Nat
  | NeedOrd.lax _ _ => 1
  | _ => 0

/-- **The trap of `+laze-into-sure`** as the Hoon recurses.  The flag `h` of the Hoon (`?=(%2 (cap axe))`) is a
branch on `cap axe = 2` above the switch on the need, so each branch pushes a literal `&` or `|`. -/
def intoGoH (axe : Nat) (ned : NeedOrd) (tack : List (Bool × NeedOrd)) : Option (NeedOrd × NeedOrd) :=
  if axe = 1 then some (ned, tack.foldl (fun s p => tackStep p s) NeedOrd.none)
  else if axe = 0 then Option.none
  else if cap axe = 2 then
    match ned with
    | NeedOrd.none => intoGoH (mas axe) ned ((true, ned) :: tack)
    | NeedOrd.this => intoGoH (mas axe) ned ((true, ned) :: tack)
    | NeedOrd.pair p q => intoGoH (mas axe) p ((true, q) :: tack)
    | NeedOrd.both l r => intoGoH (mas axe) (lazeMust l) ((true, lazeMust r) :: tack)
    | NeedOrd.lax p q => intoGoH axe (NeedOrd.pair p q) tack
  else
    match ned with
    | NeedOrd.none => intoGoH (mas axe) ned ((false, ned) :: tack)
    | NeedOrd.this => intoGoH (mas axe) ned ((false, ned) :: tack)
    | NeedOrd.pair p q => intoGoH (mas axe) q ((false, p) :: tack)
    | NeedOrd.both l r => intoGoH (mas axe) (lazeMust r) ((false, lazeMust l) :: tack)
    | NeedOrd.lax p q => intoGoH axe (NeedOrd.pair p q) tack
termination_by (axe, laxW ned)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; exact mas_lt axe (by omega))
    | (apply Prod.Lex.right; simp [laxW])

theorem intoGo_eq : ∀ (axe : Nat) (ned : NeedOrd) (tack : List (Bool × NeedOrd)),
    intoGo axe ned tack = intoGoH axe ned tack := by
  intro axe
  induction axe using Nat.strongRecOn with
  | _ axe ih =>
  intro ned tack
  by_cases h1 : axe = 1
  · subst h1
    rw [intoGo.eq_def, intoGoH.eq_def]
    simp [tackStep]
  · by_cases h0 : axe = 0
    · subst h0
      rw [intoGo.eq_def, intoGoH.eq_def]
      simp
    · have e := ih (mas axe) (mas_lt axe (by omega))
      by_cases hc : cap axe = 2
      · cases ned with
        | lax p q =>
          rw [intoGo.eq_def, intoGoH.eq_def]
          simp only [h1, h0, hc, ↓reduceIte]
          rw [intoGoH.eq_def axe (NeedOrd.pair p q)]
          simp [h1, h0, hc, e]
        | _ =>
          rw [intoGo.eq_def, intoGoH.eq_def]
          simp [h1, h0, hc, e]
      · cases ned with
        | lax p q =>
          rw [intoGo.eq_def, intoGoH.eq_def]
          simp only [h1, h0, hc, ↓reduceIte]
          rw [intoGoH.eq_def axe (NeedOrd.pair p q)]
          simp [h1, h0, hc, e]
        | _ =>
          rw [intoGo.eq_def, intoGoH.eq_def]
          simp [h1, h0, hc, e]

/-- The gate of the `+roll` over the looks: the look `a` given to the donor below `axe`, kept by the recipient
elsewhere, dropped at `axe` itself. -/
def intoLokStep (axe a : Nat) (s : S × S) : Option (S × S) :=
  (gep axe a).map fun rest => match rest with
    | Option.none => (s.1, HoonSet.put s.2 a)
    | some u => if u = 1 then (s.1, s.2) else (HoonSet.put s.1 u, s.2)

theorem intoLokS_eq (axe : Nat) (lok : S) :
    intoLokS axe lok = ((looks lok).foldlM (fun s a => intoLokStep axe a s) (HoonSet.empty, HoonSet.empty)).map
      fun (d, r) => (d, if axe = 1 then r else HoonSet.put r axe) := by
  unfold intoLokS
  exact congrArg (fun o => Option.map (fun (x : S × S) => (x.1, if axe = 1 then x.2 else HoonSet.put x.2 axe)) o)
    (foldl_bind (fun a (s : S × S) => intoLokStep axe a s) (looks lok) (some (HoonSet.empty, HoonSet.empty)))

end Link
end Formalization

#print axioms Formalization.Link.intoGo_eq
#print axioms Formalization.Link.intoLokS_eq
