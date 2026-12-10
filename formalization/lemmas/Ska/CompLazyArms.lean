import lemmas.Ska.CompLazy
import lemmas.Ska.CompSem
import lemmas.Run.Model.Ska.CompLazyArms

/-!
# The arms of `+comp` that walk forks and bonds

Each arm of `desk/lib/nock-compilation.hoon` that reads or rebuilds the forks
and bonds of a `need-lazy`, over `Lazy`, with the arm's name, its case
order and its order of allocations.  The recursion of the Hoon through the
lists of forks and bonds (`turn`, `roll`, `levy`, `murn`, `spin`,
`spin-split`) is a mutual recursion over the lists here, in the same order.

Each arm has a lemma `*_ofSure`: on a fork-free need it is the arm of
`CompModel.lean`.

The soft map.  `+soft-less` drops the bonds at blocks of `soft.gen`, which
only the compilation of direct calls fills.  `Gen` has no `soft`; the arm
takes the membership test as a parameter `soft`, and `run` hands it
`noSoft`, the test of the empty map.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

namespace Lazy

/-! ## Tests and sizes -/



theorem lazyPrune_ofSure (s : Sure S) : lazyPrune (ofSure s) = ofSure s := rfl


theorem noneEquivalentL_ofSure (s : Sure S) : noneEquivalentL (ofSure s) = noneEquivalent s := by
  simp [ofSure, noneEquivalentL, noneForks, noneBonds, noneEquivalent]





/-- A fork-free need is not big. -/
theorem lazyBig_ofSure (s : Sure S) : lazyBig (ofSure s) = false := by
  simp [lazyBig, lazySize, ofSure, lazySizeGo, sizeForks, sizeBonds, lazyMax]



mutual
theorem softLess_noSoft : ∀ (l : Lazy S), softLess noSoft l = l
  | mk s f b => by
    unfold softLess
    split
    · rfl
    · rw [softForks_noSoft f, softBonds_noSoft b]

theorem softForks_noSoft : ∀ (f : List ((Nat × Lazy S) × (Nat × Lazy S))), softForks noSoft f = f
  | [] => rfl
  | ((oy, y), (on, n)) :: rest => by
    simp only [softForks]; rw [softLess_noSoft y, softLess_noSoft n, softForks_noSoft rest]

theorem softBonds_noSoft : ∀ (b : List (Nat × Lazy S)), softBonds noSoft b = b
  | [] => rfl
  | (o, l) :: rest => by
    simp only [softBonds, noSoft, Bool.false_eq_true, if_false]
    rw [softLess_noSoft l, softBonds_noSoft rest]
end


theorem pastFork_pure (cod : Bell → Option Bool) (laz : Lazy S) {nom : Nomm} (h : nom.pure = true) :
    pastFork cod laz nom = some laz := by
  simp [pastFork, hinted_pure cod nom h]

/-! ## `+walk-lazy` -/


theorem walkLazy_ofSure (f : Nat → Sure S → CM Map Unit) (o : Nat) (s : Sure S) :
    (walkLazy f o (ofSure s) : CM Map Unit) = (do f o s; pure ()) := by
  simp [walkLazy, ofSure]

/-! ## `+from` -/


theorem fromL_ofSure (axe : Nat) (s : Sure S) : fromL axe (ofSure s) = («from» axe s).map ofSure := by
  simp [fromL, ofSure, «from»]

/-! ## `+split` and `+into` -/



theorem splitLoop_ofSure (s : Sure S) (o : Nat) :
    (splitLoop (ofSure s) o : CM Map (Lazy S × Lazy S)) =
      (do let (h, t) ← splitSure s o; pure (ofSure h, ofSure t)) := by
  simp [splitLoop, ofSure]


theorem intoLoopL_ofSure (axe : Nat) (s : Sure S) (o : Nat) :
    (intoLoopL axe (ofSure s) o : CM Map (Lazy S × Lazy S)) =
      (do let (d, r) ← intoSure axe s o; pure (ofSure d, ofSure r)) := by
  simp [intoLoopL, ofSure]

/-! ## `+copy-lazy` -/




theorem copyLazyL_ofSure (o : Nat) (s1 s2 : Sure S) :
    (copyLazyL o (ofSure s1) (ofSure s2) : CM Map (Lazy S)) = (copyLazy o s1 s2 >>= fun s => pure (ofSure s)) := by
  simp [copyLazyL, ofSure, copyLazy]

end Lazy


end Comp
end SkaModel
end Formalization
