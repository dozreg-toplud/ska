import proofs.Link.Support.SecondFactBase
import proofs.Model.Ska.Types
import proofs.Sound.Interpreter.Types
import proofs.Link.Library.Higher

/-!
# The mold `jmp`

`+$  jmp  [args=(list (unit @uvre)) there=@uwoo]` (Hoon `desk/lib/nock-compilation.hoon:3009`).  The model's type is
the structure `Jmp` (`proofs/Model/Ska/Types.lean`) with the encoder `Jmp.toNoun` (`proofs/Sound/Interpreter/Types.lean`).  The
encoder is not recursive: the entry of `proofs/generated/tools/linkgen/molds.txt` names `Jmp.toNoun_mk`, not the definition.
-/

namespace Formalization
namespace Link

open Nock SkaModel

/-- The encoder at the constructor. -/
theorem Jmp.toNoun_mk (a : List (Option Nat)) (t : Nat) :
    (Jmp.mk a t).toNoun = C (listNoun (unitNoun A) a) (A t) := rfl

theorem Jmp.toNoun_ne_atom (j : Jmp) (k : Nat) : j.toNoun ≠ A k := by
  cases j; simp [Jmp.toNoun]

theorem Jmp.atom_ne_toNoun (j : Jmp) (k : Nat) : A k ≠ j.toNoun := fun h => Jmp.toNoun_ne_atom j k h.symm

/-- The encoder of a list of units of atoms is injective. -/
theorem listUnit_inj : ∀ {a b : List (Option Nat)},
    listNoun (unitNoun A) a = listNoun (unitNoun A) b → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [listNoun] at h
  | _ :: _, [], h => by simp [listNoun] at h
  | x :: xs, y :: ys, h => by
    simp only [listNoun, Noun.cell.injEq] at h
    have hx : x = y := by
      cases x <;> cases y <;> simp_all [unitNoun]
    rw [hx, listUnit_inj h.2]

/-- The encoder of `jmp` is injective: `=(a b)` on the nouns is `a = b`. -/
@[simp] theorem Jmp.toNoun_inj_iff {a b : Jmp} : a.toNoun = b.toNoun ↔ a = b := by
  constructor
  · intro h
    cases a; cases b
    simp only [Jmp.toNoun, Noun.cell.injEq, Noun.atom.injEq] at h
    rw [listUnit_inj h.1, h.2]
  · rintro rfl; rfl

/-- `=(~ l)` on an encoded list (`args.j` of a jump, `par` and `body` of a block): only the empty list is `~`. -/
theorem listNoun_nil_link {α : Type} (f : α → Noun) (l : List α) : (A 0 = listNoun f l) = (l = []) := by
  cases l <;> simp [listNoun]

/-- `(murn l same)` on an encoded list of units of atoms (`+jmp-regs`): the gate `+same` is `[[0 6] ~ ..]`, read
off the nomm; the product is the list of the values. -/
theorem murnSame_link (lib : Lib) (l : List (Option Nat)) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C Pill.murn.battery (C (C (listNoun (unitNoun A) l)
      (C (C (A 0) (A 6)) (C (A 0) Pill.layer2))) Pill.layer2)) Pill.murn.battery
      = some (Tone.zero (listNoun A (l.filterMap id))) := by
  refine murn_link lib (unitNoun A) A id rfl (fun x _ gul tr => ?_) gul tr
  exact minkR_of_nock lib gul tr (by simp [nock_exec])

end Link
end Formalization
