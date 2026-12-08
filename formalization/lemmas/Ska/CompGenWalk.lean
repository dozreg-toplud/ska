import lemmas.Ska.CompLazyArms

/-!
# One walk for `+split` and `+into` (track B21)

`splitLoop` and `intoLoopL` (`CompLazyArms.lean`) are the same walk over the
forks and bonds of a `need-lazy`, with `+split-sure` and `+into-sure` at
every entry.  `walkLoop sp` is that walk over any step `sp` on a sure need at
a block, mutual with `walkLoopForks` and `walkLoopBonds`.

* `splitLoop_walk` (mutual with `splitForks_walk`, `splitBonds_walk`):
  `splitLoop = walkLoop splitSure`.
* `intoLoopL_walk` (mutual with `intoForks_walk`, `intoBonds_walk`):
  `intoLoopL a = walkLoop (intoSure a)`.

The spec of the walk per label is `walkLoop_okD` (`CompGenConsD.lean`).
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

namespace Lazy

mutual
/-- **The walk of `+split` and `+into`**: the step `sp` on the sure need at
block `o`, each fork's and bond's need walked at its own block, the two
results pruned. -/
def walkLoop (sp : Sure S → Nat → CM Map (Sure S × Sure S)) : Lazy S → Nat → CM Map (Lazy S × Lazy S)
  | mk s f b, o => do
    let (sh, st) ← sp s o
    if f.isEmpty && b.isEmpty then pure (ofSure sh, ofSure st) else do
    let (fh, ft) ← walkLoopForks sp f
    let (bh, bt) ← walkLoopBonds sp b
    pure (lazyPrune (mk sh fh bh), lazyPrune (mk st ft bt))

/-- Its `spin-split` over the forks. -/
def walkLoopForks (sp : Sure S → Nat → CM Map (Sure S × Sure S)) :
    List (ForkE S) → CM Map (List (ForkE S) × List (ForkE S))
  | [] => pure ([], [])
  | ((oy, y), (on, n)) :: rest => do
    let (yh, yt) ← walkLoop sp y oy
    let (nh, nt) ← walkLoop sp n on
    let (rh, rt) ← walkLoopForks sp rest
    pure (((oy, yh), (on, nh)) :: rh, ((oy, yt), (on, nt)) :: rt)

/-- Its `spin-split` over the bonds. -/
def walkLoopBonds (sp : Sure S → Nat → CM Map (Sure S × Sure S)) :
    List (Nat × Lazy S) → CM Map (List (Nat × Lazy S) × List (Nat × Lazy S))
  | [] => pure ([], [])
  | (o, l) :: rest => do
    let (lh, lt) ← walkLoop sp l o
    let (rh, rt) ← walkLoopBonds sp rest
    pure ((o, lh) :: rh, (o, lt) :: rt)
end

mutual
/-- **`splitLoop` is the walk of `+split-sure`.** -/
theorem splitLoop_walk : ∀ (l : Lazy S) (o : Nat), (splitLoop l o : CM Map (Lazy S × Lazy S)) = walkLoop splitSure l o
  | mk s f b, o => by rw [splitLoop, walkLoop, splitForks_walk f, splitBonds_walk b]

theorem splitForks_walk : ∀ (f : List (ForkE S)),
    (splitForks f : CM Map (List (ForkE S) × List (ForkE S))) = walkLoopForks splitSure f
  | [] => by rw [splitForks, walkLoopForks]
  | ((oy, y), (on, n)) :: rest => by
    rw [splitForks, walkLoopForks, splitLoop_walk y oy, splitLoop_walk n on, splitForks_walk rest]

theorem splitBonds_walk : ∀ (b : List (Nat × Lazy S)),
    (splitBonds b : CM Map (List (Nat × Lazy S) × List (Nat × Lazy S))) = walkLoopBonds splitSure b
  | [] => by rw [splitBonds, walkLoopBonds]
  | (o, l) :: rest => by rw [splitBonds, walkLoopBonds, splitLoop_walk l o, splitBonds_walk rest]
end

mutual
/-- **`intoLoopL a` is the walk of `+into-sure a`.** -/
theorem intoLoopL_walk (axe : Nat) : ∀ (l : Lazy S) (o : Nat),
    (intoLoopL axe l o : CM Map (Lazy S × Lazy S)) = walkLoop (intoSure axe) l o
  | mk s f b, o => by rw [intoLoopL, walkLoop, intoForks_walk axe f, intoBonds_walk axe b]

theorem intoForks_walk (axe : Nat) : ∀ (f : List (ForkE S)),
    (intoForks axe f : CM Map (List (ForkE S) × List (ForkE S))) = walkLoopForks (intoSure axe) f
  | [] => by rw [intoForks, walkLoopForks]
  | ((oy, y), (on, n)) :: rest => by
    rw [intoForks, walkLoopForks, intoLoopL_walk axe y oy, intoLoopL_walk axe n on, intoForks_walk axe rest]

theorem intoBonds_walk (axe : Nat) : ∀ (b : List (Nat × Lazy S)),
    (intoBonds axe b : CM Map (List (Nat × Lazy S) × List (Nat × Lazy S))) = walkLoopBonds (intoSure axe) b
  | [] => by rw [intoBonds, walkLoopBonds]
  | (o, l) :: rest => by rw [intoBonds, walkLoopBonds, intoLoopL_walk axe l o, intoBonds_walk axe rest]
end

end Lazy

#check @Lazy.walkLoop
#check @Lazy.splitLoop_walk
#check @Lazy.intoLoopL_walk

end Comp
end SkaModel
end Formalization
