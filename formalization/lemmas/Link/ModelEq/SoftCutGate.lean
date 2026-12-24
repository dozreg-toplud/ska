import lemmas.Link.ModelEq.SoftCuts
import lemmas.Run.Model.Ska.CollapseSpecSoft
import lemmas.Compiler.TreapKey
import lemmas.Link.MoldsGen

/-!
# The gate of `+soft-cut` at the classes of the pill link (track L2M)

`+soft-cut` (Hoon line 5735) is a gate of the door of `+comp`:

```
++  soft-cut
  |=  $:  [src=@uvre ned=need at=@ pre=@]
          sur=need-ordered
          k=sock
          got=(map [@uvre @] @uvre)
          chk=(set [@uvre @])
      ==
  =/  org=@uvre  ?~(e=(~(get by cond.gen) src) src def.u.e)
  =/  x=@  1
  |-  ^-  [[ops tops got chk] _gen]
```

The twin of its loop is `softCutT` (`SoftCut.lean`), on any treap and any key instance.  This file fixes what the
entry of the arm in the spec table reads, so that a caller's premise and the entry are the same statement:

* `SoftGotL`, `SoftChkL`: `got` and `chk` on `FinMap` at the key type `Nat × Nat`;
* `softGotN`, `softChkN`: their nouns, the keys by `pairKey` (`[org axis]`); `softTopN`: the noun of a try
  `[q=@ r=@uvre ned=need]`; `softCutN`: the noun of the gate's product without `gen`;
* `softCutG`: the gate in `CM` (`org` from `cond.gen`, then the loop at `x = 1`), and `softCutS`: the same on `GenSf`
  (`liftS`), the model of the entry;
* `softCutsL`: the loop of `+soft-emit` (`softCutsT`) at the same classes; `softCutsL_cons`: one round of it is the
  gate; `softCutsL_eq`: from the empty tables it is the model's `softCutsM`.

No instance of `TKey (Nat × Nat)` is declared: the definitions name `pairKey`.
-/

set_option autoImplicit false

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp SkaModel.Ana Hoon Compiler

/-- `got` of `+soft-cut`: the parts fetched so far, by register and axis. -/
abbrev SoftGotL := FinMap (Nat × Nat) Nat

/-- `chk` of `+soft-cut`: the cells checked so far, by register and axis. -/
abbrev SoftChkL := FinMap (Nat × Nat) Unit

/-- The noun of `got`, the keys `[org axis]`. -/
noncomputable def softGotN (m : SoftGotL) : Noun := @Treap.toNoun FinMap _ (Nat × Nat) Nat pairKey A m

/-- The noun of `chk`. -/
noncomputable def softChkN (s : SoftChkL) : Noun := @Treap.setNoun FinMap _ (Nat × Nat) pairKey s

/-- The noun of a try `[q=@ r=@uvre ned=need]`. -/
noncomputable def softTopN (t : Nat × Nat × Need) : Noun := C (A t.1) (C (A t.2.1) (needNoun t.2.2))

/-- The product of the gate without `gen`: `[ops tops got chk]`. -/
noncomputable def softCutN (r : List Pole × List (Nat × Nat × Need) × SoftGotL × SoftChkL) : Noun :=
  C (listNoun Pole.toNoun r.1) (C (listNoun softTopN r.2.1) (C (softGotN r.2.2.1) (softChkN r.2.2.2)))

/-- **The gate of `+soft-cut`** in `CM`: `org` from `cond.gen`, then the loop from the axis 1. -/
noncomputable def softCutG (sur : NeedOrd) (k : Sock) (src : Nat) (ned : Need) (node pre : Nat)
    (got : SoftGotL) (chk : SoftChkL) :
    CM (TreapMap mugF) (List Pole × List (Nat × Nat × Need) × SoftGotL × SoftChkL) := do
  let g ← get
  let org := match HoonMap.get g.cond src with
    | Option.none => src
    | some e => e.1
  letI : TKey (Nat × Nat) := pairKey
  softCutT (Map := TreapMap mugF) (M := FinMap) sur k org src ned 1 node pre got chk

/-- **The gate of `+soft-cut`** on `GenSf`: the model of the arm's entry. -/
noncomputable def softCutS (sur : NeedOrd) (k : Sock) (src : Nat) (ned : Need) (node pre : Nat)
    (got : SoftGotL) (chk : SoftChkL) :
    CMS (TreapMap mugF) (List Pole × List (Nat × Nat × Need) × SoftGotL × SoftChkL) :=
  liftS (softCutG sur k src ned node pre got chk)

/-- The loop of `+soft-emit` over the requests at the classes of the link. -/
noncomputable def softCutsL (axs : TreapMap mugF Nat) (sur : NeedOrd) (k : Sock)
    (reqs : List (Nat × Need × Nat × Nat)) (got : SoftGotL) (chk : SoftChkL)
    (acc : List Pole × List (Nat × Nat × Need)) :
    CM (TreapMap mugF) (List Pole × List (Nat × Nat × Need)) :=
  letI : TKey (Nat × Nat) := pairKey
  softCutsT (Map := TreapMap mugF) (M := FinMap) axs sur k reqs got chk acc

theorem softCutsL_nil (axs : TreapMap mugF Nat) (sur : NeedOrd) (k : Sock) (got : SoftGotL) (chk : SoftChkL)
    (a : List Pole × List (Nat × Nat × Need)) :
    softCutsL axs sur k [] got chk a = pure a := by
  rfl

/-- One round of the loop of `+soft-emit` over the requests is the gate of `+soft-cut`. -/
theorem softCutsL_cons (axs : TreapMap mugF Nat) (sur : NeedOrd) (k : Sock) (src : Nat) (ned : Need)
    (node pre : Nat) (rest : List (Nat × Need × Nat × Nat)) (got : SoftGotL) (chk : SoftChkL)
    (acc : List Pole × List (Nat × Nat × Need)) :
    softCutsL axs sur k ((src, ned, node, pre) :: rest) got chk acc
      = match softFitsT axs node pre ned 1 with
        | some true => do
          let (o, t, got, chk) ← softCutG sur k src ned node pre got chk
          softCutsL axs sur k rest got chk (acc.1 ++ o, acc.2 ++ t)
        | _ => crashM := by
  unfold softCutsL softCutG
  letI : TKey (Nat × Nat) := pairKey
  conv => lhs; rw [softCutsT.eq_def]
  dsimp only
  cases softFitsT axs node pre ned 1 with
  | none => rfl
  | some b => cases b <;> rfl

/-- **The loop at the link's classes, from the empty tables, IS the model's loop** (`softCutsM` of `softEmit`):
`softCutsT_eq` read at `FinMap` and `pairKey`. -/
theorem softCutsL_eq {axs : TreapMap mugF Nat} {axsL : List (Nat × Nat)} (ha : MapOf axs axsL) (sur : NeedOrd)
    (k : Sock) (reqs : List (Nat × Need × Nat × Nat)) (acc : List Pole × List (Nat × Nat × Need)) :
    softCutsL axs sur k reqs Treap.empty Treap.empty acc = softCutsM axsL sur k reqs [] [] acc :=
  letI : TKey (Nat × Nat) := pairKey
  softCutsT_eq ha sur k reqs acc

end Link
end Formalization

#print axioms Formalization.Link.softCutsL_nil
#print axioms Formalization.Link.softCutsL_cons
#print axioms Formalization.Link.softCutsL_eq
