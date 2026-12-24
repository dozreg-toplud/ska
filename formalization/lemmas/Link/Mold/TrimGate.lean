import lemmas.Link.Mold.TrimTrace
import lemmas.Link.Mold.TrimBells

/-!
# Facts for the link of the gate of `+trim-trace-hints` (track TRM, run two)

The gate (`s5/trim-trace-hints/$`) is linked on the twin `trimGuardT` itself (`lemmas/Link/ModelEq/TrimT.lean`), so
its theorem is in the text of the premise `h_tri` of `lemmas/Link/Gate/OptNock.lean`.  Here is what its entry of
`tools/linkgen/spec-trm.txt` names:

* `trimGuardT_C`: the twin with the walk and the bracket check in the shapes their links are stated on (`walkC` of
  `TrimTrace.lean`, track OPB's `nestedC` of `TrimBells.lean`);
* `openedT_rep`: `opened` as the fold that the link of `+rep:by` reads (`repByK_l2`), with `openedStepT_get` (the
  gate of that `+rep:by` at a label of the map is the gate at its block);
* `stkInit_l2`: the `+put:by` of `0w0` and `~` into the bunt of `stk`.
-/

namespace Formalization
namespace Link

open Nock SkaModel Hoon Compiler Pill SkaModel.Comp SkaModel.Opt SkaModel.Ana

/-- **The twin in the shapes of the links**: the walk as `walkC`, the bracket check as `nestedC`. -/
theorem trimGuardT_C (bl : BlM) (topo : List Nat) (rev : RevM) :
    trimGuardT bl topo rev = (walkC bl rev topo HoonMap.empty Treap.empty).map fun uns =>
      if nestedC uns (openedT bl) bl topo (HoonMap.put HoonMap.empty 0 []) = true then trimRunT bl uns (openedT bl)
      else bl := by
  unfold trimGuardT
  rw [walkC_eq]
  simp only [nestedC_eq]

/-- The fold of `opened` over a list of labels, as the link of `+rep:by` reads it. -/
theorem openedStep_fold (bl : BlM) : ∀ (L : List Nat) (a : KSet),
    L.foldlM (fun s k => (fun (k : Nat) (s : KSet) => some (openedStepT bl k s)) k s) a
      = some (L.foldl (fun acc o => openedStepT bl o acc) a)
  | [], _ => rfl
  | k :: L, a => openedStep_fold bl L (openedStepT bl k a)

/-- **`opened` as the fold of `+rep:by`.** -/
theorem openedT_rep (bl : BlM) :
    (HoonMapKeys.keys bl).foldlM (fun s k => (fun (k : Nat) (s : KSet) => some (openedStepT bl k s)) k s)
      Treap.empty = some (openedT bl) :=
  openedStep_fold bl _ _

/-- The gate of the `+rep:by` at a label of the map is the gate at its block. -/
theorem openedStepT_get {bl : BlM} {k : Nat} {v : Blob} (h : HoonMap.get bl k = some v) (s : KSet) :
    openedStepT bl k s = openedBlkT v s := by
  simp [openedStepT, h]

/-- **`(~(put by *(map @uwoo (list (unit key)))) 0w0 ~)`**: the start of `stk`. -/
theorem stkInit_l2 (lib : Lib) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C by.put.battery (C (C (A 0) (A 0)) (C by.battery (C (A 0) layer2)))) by.put.battery
      = some (Tone.zero (HoonMap.toNoun (listNoun (unitNoun tkeyNoun))
          (HoonMap.put (HoonMap.empty : KStk) 0 []))) := by
  have h := putBy_l2 lib (listNoun (unitNoun tkeyNoun)) (HoonMap.empty : KStk) 0 [] gul tr
  rw [HoonMap.toNoun_empty] at h
  exact h

/-- The noun of the empty set of keys: the bunt of `unsafe`, of `opened`. -/
theorem kset_empty : Treap.setNoun (Treap.empty : KSet) = A 0 := by
  have h : Treap.toNoun (M := FinMap) (fun (_ : Unit) => A 0) (Treap.empty : KSet) = A 0 := fm_toNoun_empty _
  have e : Treap.setNoun (Treap.empty : KSet)
      = FinMap.unMap (Treap.toNoun (M := FinMap) (fun (_ : Unit) => A 0) (Treap.empty : KSet)) := rfl
  rw [e, h]
  rfl

end Link
end Formalization

#print axioms Formalization.Link.trimGuardT_C
#print axioms Formalization.Link.openedT_rep
#print axioms Formalization.Link.openedStepT_get
#print axioms Formalization.Link.stkInit_l2
#print axioms Formalization.Link.kset_empty
