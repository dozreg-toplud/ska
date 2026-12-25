import proofs.Total.ScanArmRet
import proofs.Total.RegFastTyped
import proofs.Link.State.PokeArm
import proofs.Link.State.Jug
import proofs.Link.Hoon.Basic

/-!
# The registrations after the analysis of a poke: `new.regs` is a list of triples

The tail of `+ska-poke` reads `new.regs` twice (Hoon 1986, 2007):

    (turn new.regs |=([p=path s=sock *] [p s]))        ::  push 10, `new-cores`
    (flop new.regs)                                     ::  the product

The gate of the `turn` crashes on an element that is no `[p [s c]]`, and `+flop` crashes on a noun that does not
end in `~`.  The model reads the noun of `new` with total functions (`Jug.newPairs`, `Total.flopN`).  The two agree
because `new` of the typed registrations is a list of triples `[pax tem clue]`:

* `NewTri`: a noun that is a list of triples; `newTri_new`: the noun of a typed `new` is one;
* `newTri_list`, `flopN_list`, `newPairs_list`: what `NewTri` gives the Nock: the noun is `listN l`, `flopN` of it
  is `listN l.reverse`, and the pairs of `newPairs` are those the gate of the `turn` reads.

Nothing here reads any Nock.
-/

namespace Formalization
namespace Compiler
namespace AnaR

set_option autoImplicit false

open Nock Hoon SkaModel SkaModel.Ana SkaModel.Bake SkaModel.PokeM SkaModel.Total SkaModel.Top SkaModel.Jug SkaModel.Frame
open Formalization.SkaModel.Comp (LibAt)
open Formalization.SkaModel.Glue (libP)

/-- The library of the section is the pill's, in this file only (as in `proofs/Link/State/FastCrash.lean`). -/
local instance libAtRR : LibAt libP := ⟨⟩

/-- A list of triples `[pax [tem clue]]`. -/
def NewTri : Noun → Prop
  | Noun.atom a => a = 0
  | Noun.cell (Noun.cell _ (Noun.cell _ _)) t => NewTri t
  | Noun.cell _ _ => False

theorem newTri_cons (pax tem clue t : Noun) : NewTri (C (C pax (C tem clue)) t) ↔ NewTri t := by
  simp only [NewTri]

theorem newTri_nil : NewTri (A 0) := by
  simp only [NewTri]

/-- **The noun of `new.regs` is a list of triples**, by the type of `new`. -/
theorem newTri_new : ∀ l : List (Pax × Tem × Noun), NewTri (listNoun newNoun l)
  | [] => newTri_nil
  | _ :: l => (newTri_cons _ _ _ _).mpr (newTri_new l)

/-! ## What a list of triples gives the Nock -/

/-- The elements of a list of triples. -/
def triList : Noun → List Noun
  | Noun.cell x t => x :: triList t
  | Noun.atom _ => []

/-- The pair `[p s]` that the gate of the `turn` of `new-cores` reads of an element; a crash on another noun. -/
def triPair : Noun → Option Noun
  | Noun.cell p (Noun.cell s _) => some (C p s)
  | _ => none

theorem newTri_list : ∀ (n : Noun), NewTri n → n = listN (triList n)
  | Noun.atom a, h => by
    simp only [NewTri] at h
    subst h
    rfl
  | Noun.cell (Noun.cell p (Noun.cell s c)) t, h => by
    simp only [NewTri] at h
    have ih := newTri_list t h
    show C (C p (C s c)) t = C (C p (C s c)) (listN (triList t))
    rw [← ih]
  | Noun.cell (Noun.atom _) _, h => by simp only [NewTri] at h
  | Noun.cell (Noun.cell _ (Noun.atom _)) _, h => by simp only [NewTri] at h

theorem flopN_append : ∀ (l : List Noun) (acc : List Noun), flopN (listN l) (listN acc) = listN (l.reverse ++ acc)
  | [], acc => rfl
  | x :: l, acc => by
    show flopN (listN l) (listN (x :: acc)) = _
    rw [flopN_append l (x :: acc)]
    simp

/-- `(flop new.regs)` of the model on a list of triples is the reversed list. -/
theorem flopN_list (n : Noun) (h : NewTri n) : flopN n (A 0) = listN (triList n).reverse := by
  have e := flopN_append (triList n) []
  rw [← newTri_list n h] at e
  simpa using e

/-- The pairs the model reads of a list of triples are those of the gate of the `turn`. -/
theorem newPairs_list : ∀ (n : Noun), NewTri n →
    (triList n).mapM triPair = some ((newPairs n).map fun p => C p.1 p.2)
  | Noun.atom a, _ => rfl
  | Noun.cell (Noun.cell p (Noun.cell s c)) t, h => by
    simp only [NewTri] at h
    have ih := newPairs_list t h
    simp only [triList, newPairs, List.mapM_cons, triPair, ih, List.map_cons]
    rfl
  | Noun.cell (Noun.atom _) _, h => by simp only [NewTri] at h
  | Noun.cell (Noun.cell _ (Noun.atom _)) _, h => by simp only [NewTri] at h

end AnaR
end Compiler
end Formalization
