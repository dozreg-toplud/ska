import lemmas.Link.ModelEq.SoftCutGate
import lemmas.Link.Lib.All
import lemmas.Hoon.Axis
import lemmas.Link.L2Fold

/-!
# `+soft-cut`: what the entries of the arm read (helper k29)

* `gotGet`, `gotPut`, `chkHas`, `chkPut`: the four uses of the two tables at a key `[org axis]`, with the library
  links at the nouns `softGotN`, `softChkN` (`getByT_l2`, `putByT_l2`, `hasInT_l2`, `putInT_l2` at `pairKey`);
* `needTag`: the head of the noun of a need, so that the tests `?=(%none -.h)` are read without opening `h`;
* `softCutL`: the loop with the steps of the Hoon, one recursion for the two shapes of a cell.  At the axis 0 of `x`,
  where the Hoon's `+peg` crashes, it crashes; the loop never comes there: `softCutL_eq` (`x ≠ 0`) and `softCutG_eq`,
  the gate of track L2M's `SoftCutGate.lean` as `softCutL` from the axis 1.
-/

set_option autoImplicit false

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp SkaModel.Ana Hoon Compiler Pill

/-- `(~(get by got) [org x])`. -/
noncomputable def gotGet (m : SoftGotL) (o x : Nat) : Option Nat :=
  letI : TKey (Nat × Nat) := pairKey
  Treap.get m (o, x)

/-- `(~(put by got) [org x] r)`. -/
noncomputable def gotPut (m : SoftGotL) (o x r : Nat) : SoftGotL :=
  letI : TKey (Nat × Nat) := pairKey
  Treap.put m (o, x) r

/-- `(~(has in chk) [org x])`. -/
noncomputable def chkHas (s : SoftChkL) (o x : Nat) : Bool :=
  letI : TKey (Nat × Nat) := pairKey
  Treap.has s (o, x)

/-- `(~(put in chk) [org x])`. -/
noncomputable def chkPut (s : SoftChkL) (o x : Nat) : SoftChkL :=
  letI : TKey (Nat × Nat) := pairKey
  Treap.ins s (o, x)

theorem gotGet_l2 (lib : Lib) (m : SoftGotL) (o x : Nat) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C by.get.battery (C (C (A o) (A x)) (C by.battery (C (softGotN m) layer2)))) by.get.battery
      = some (Tone.zero (unitNoun A (gotGet m o x))) :=
  letI : TKey (Nat × Nat) := pairKey
  getByT_l2 lib A m (o, x) gul tr

theorem gotPut_l2 (lib : Lib) (m : SoftGotL) (o x r : Nat) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C by.put.battery (C (C (C (A o) (A x)) (A r)) (C by.battery (C (softGotN m) layer2))))
      by.put.battery = some (Tone.zero (softGotN (gotPut m o x r))) :=
  letI : TKey (Nat × Nat) := pairKey
  putByT_l2 lib A m (o, x) r gul tr

theorem chkHas_l2 (lib : Lib) (s : SoftChkL) (o x : Nat) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C «in».has.battery (C (C (A o) (A x)) (C «in».battery (C (softChkN s) layer2)))) «in».has.battery
      = some (Tone.zero (flag (chkHas s o x))) :=
  letI : TKey (Nat × Nat) := pairKey
  hasInT_l2 lib s (o, x) gul tr

theorem chkPut_l2 (lib : Lib) (s : SoftChkL) (o x : Nat) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C «in».put.battery (C (C (A o) (A x)) (C «in».battery (C (softChkN s) layer2)))) «in».put.battery
      = some (Tone.zero (softChkN (chkPut s o x))) :=
  letI : TKey (Nat × Nat) := pairKey
  putInT_l2 lib s (o, x) gul tr

/-- The head of the noun of a need. -/
def needTag : Need → Noun
  | Need.none => A Tag.none
  | Need.this _ => A Tag.this
  | Need.pair p _ => needNoun p
  | Need.both _ _ _ => A Tag.both
  | Need.lax _ _ _ _ => A Tag.lax

theorem needNoun_head (n : Need) : slot? 2 (needNoun n) = some (needTag n) := by
  cases n <;> simp [needNoun, needTag, nock_exec]

theorem none_eq_needTag (n : Need) : (A 1701736302 = needTag n) = (n = Need.none) := by
  cases n with
  | pair p q => simp only [needTag, reduceCtorEq, eq_iff_iff, iff_false]; exact atom_ne_needNoun p _
  | _ => simp [needTag, Tag.none, Tag.this, Tag.both, Tag.lax]

/-- The node is handed on whole, or taken apart with a try (Hoon: `?&  !=(0 at)  =(1 pre)  !(sure-at at sur k)`). -/
def cutHand (node pre : Nat) (sur : NeedOrd) (k : Sock) : Option Bool :=
  if node = 0 then some false else
  if pre = 1 then (sureAt node sur k).map (!·) else some false

/-- **The loop of `+soft-cut`** with the steps of the Hoon. -/
noncomputable def softCutL (sur : NeedOrd) (k : Sock) (org : Nat) :
    Nat → Need → Nat → Nat → Nat → SoftGotL → SoftChkL →
      CM (TreapMap mugF) (List Pole × List (Nat × Nat × Need) × SoftGotL × SoftChkL)
  | _, Need.none, _, _, _, got, chk => pure ([], [], got, chk)
  | _, Need.lax _ _ _ _, _, _, _, _, _ => crashM
  | src, Need.this r, _, node, pre, got, chk =>
    if node ≠ 0 ∧ pre = 1 then pure ([], [(node, src, Need.this r)], got, chk)
    else pure (if src = r then [] else [Pole.mov src r], [], got, chk)
  | src, Need.pair h t, x, node, pre, got, chk =>
    if x = 0 then crashM else
    match cutHand node pre sur k with
    | Option.none => crashM
    | some true => pure ([], [(node, src, Need.pair h t)], got, chk)
    | some false =>
      match softHalves node pre with
      | Option.none => crashM
      | some p => do
        let rh ← (match gotGet got org (pegF x 2) with | some u => pure u | Option.none => re : CM (TreapMap mugF) Nat)
        let rt ← (match gotGet got org (pegF x 3) with | some u => pure u | Option.none => re : CM (TreapMap mugF) Nat)
        let g1 := if h = Need.none then got else gotPut got org (pegF x 2) rh
        let g2 := if t = Need.none then g1 else gotPut g1 org (pegF x 3) rt
        let a ← softCutL sur k org rh h (pegF x 2) p.1.1 p.1.2 g2 (chkPut chk org x)
        let b ← softCutL sur k org rt t (pegF x 3) p.2.1 p.2.2 a.2.2.1 a.2.2.2
        pure ((if chkHas chk org x then [] else [Pole.cel src]) ++
          ((if h = Need.none ∨ (gotGet got org (pegF x 2)).isSome then [] else [Pole.hed src rh]) ++ (a.1 ++
          ((if t = Need.none ∨ (gotGet got org (pegF x 3)).isSome then [] else [Pole.tal src rt]) ++ b.1))),
          a.2.1 ++ b.2.1, b.2.2.1, b.2.2.2)
  | src, Need.both r h t, x, node, pre, got, chk =>
    if x = 0 then crashM else
    match cutHand node pre sur k with
    | Option.none => crashM
    | some true => pure ([], [(node, src, Need.both r h t)], got, chk)
    | some false =>
      match softHalves node pre with
      | Option.none => crashM
      | some p => do
        let rh ← (match gotGet got org (pegF x 2) with | some u => pure u | Option.none => re : CM (TreapMap mugF) Nat)
        let rt ← (match gotGet got org (pegF x 3) with | some u => pure u | Option.none => re : CM (TreapMap mugF) Nat)
        let g1 := if h = Need.none then got else gotPut got org (pegF x 2) rh
        let g2 := if t = Need.none then g1 else gotPut g1 org (pegF x 3) rt
        let a ← softCutL sur k org rh h (pegF x 2) p.1.1 p.1.2 g2 (chkPut chk org x)
        let b ← softCutL sur k org rt t (pegF x 3) p.2.1 p.2.2 a.2.2.1 a.2.2.2
        pure ((if src = r then [] else [Pole.mov src r]) ++ ((if chkHas chk org x then [] else [Pole.cel src]) ++
          ((if h = Need.none ∨ (gotGet got org (pegF x 2)).isSome then [] else [Pole.hed src rh]) ++ (a.1 ++
          ((if t = Need.none ∨ (gotGet got org (pegF x 3)).isSome then [] else [Pole.tal src rt]) ++ b.1)))),
          a.2.1 ++ b.2.1, b.2.2.1, b.2.2.2)

private theorem peg2 {x : Nat} (hx : x ≠ 0) : pegF x 2 ≠ 0 := by
  have := pegF_pos x (by omega) 2 (by omega); omega
private theorem peg3 {x : Nat} (hx : x ≠ 0) : pegF x 3 ≠ 0 := by
  have := pegF_pos x (by omega) 3 (by omega); omega

/-- **The loop with the Hoon's steps is the twin** `softCutT` where the axis is not 0. -/
theorem softCutL_eq (sur : NeedOrd) (k : Sock) (org : Nat) (ned : Need) :
    ∀ (src x node pre : Nat) (got : SoftGotL) (chk : SoftChkL), x ≠ 0 →
      softCutL sur k org src ned x node pre got chk
        = letI : TKey (Nat × Nat) := pairKey; softCutT (Map := TreapMap mugF) (M := FinMap) sur k org src ned x node pre got chk := by
  letI : TKey (Nat × Nat) := pairKey
  induction ned with
  | none => intro src x node pre got chk hx; rw [softCutL, softCutT]
  | lax g r p q _ _ => intro src x node pre got chk hx; rw [softCutL, softCutT]
  | this r => intro src x node pre got chk hx; rw [softCutL, softCutT]
  | pair h t ihh iht =>
    intro src x node pre got chk hx
    rw [softCutL, softCutT]
    simp only [hx, ↓reduceIte, ihh _ _ _ _ _ _ (peg2 hx), iht _ _ _ _ _ _ (peg3 hx), cutHand, gotGet, gotPut,
      chkHas, chkPut, Treap.has, Treap.ins, List.append_assoc]
    by_cases h0 : node = 0
    · subst h0
      by_cases hh : h = Need.none <;> by_cases ht : t = Need.none <;> cases hs : softHalves 0 pre <;>
        (simp [hh, ht]; try rfl)
    · by_cases h1 : pre = 1
      · subst h1
        cases hq : sureAt node sur k with
        | none => simp [h0]
        | some b =>
          cases b <;> by_cases hh : h = Need.none <;> by_cases ht : t = Need.none <;>
            cases hs : softHalves node 1 <;> (simp [h0, hh, ht]; try rfl)
      · by_cases hh : h = Need.none <;> by_cases ht : t = Need.none <;> cases hs : softHalves node pre <;>
          (simp [h0, h1, hh, ht]; try rfl)
  | both r h t ihh iht =>
    intro src x node pre got chk hx
    rw [softCutL, softCutT]
    simp only [hx, ↓reduceIte, ihh _ _ _ _ _ _ (peg2 hx), iht _ _ _ _ _ _ (peg3 hx), cutHand, gotGet, gotPut,
      chkHas, chkPut, Treap.has, Treap.ins, List.append_assoc]
    by_cases h0 : node = 0
    · subst h0
      by_cases hh : h = Need.none <;> by_cases ht : t = Need.none <;> cases hs : softHalves 0 pre <;>
        (simp [hh, ht]; try rfl)
    · by_cases h1 : pre = 1
      · subst h1
        cases hq : sureAt node sur k with
        | none => simp [h0]
        | some b =>
          cases b <;> by_cases hh : h = Need.none <;> by_cases ht : t = Need.none <;>
            cases hs : softHalves node 1 <;> (simp [h0, hh, ht]; try rfl)
      · by_cases hh : h = Need.none <;> by_cases ht : t = Need.none <;> cases hs : softHalves node pre <;>
          (simp [h0, h1, hh, ht]; try rfl)

/-- **The gate** (track L2M's `softCutG`): `org` from `cond.gen`, then the loop from the axis 1. -/
theorem softCutG_eq (sur : NeedOrd) (k : Sock) (src : Nat) (ned : Need) (node pre : Nat) (got : SoftGotL)
    (chk : SoftChkL) (g : Gen (TreapMap mugF)) :
    softCutG sur k src ned node pre got chk g
      = softCutL sur k (match HoonMap.get g.cond src with | Option.none => src | some e => e.1) src ned 1 node pre
          got chk g := by
  rw [softCutL_eq _ _ _ _ _ _ _ _ _ _ (by decide)]
  rfl

/-- The mode of `gen` through the loop. -/
instance keepsDrop_softCutL (sur : NeedOrd) (k : Sock) (org src : Nat) (ned : Need) (x node pre : Nat)
    (got : SoftGotL) (chk : SoftChkL) : KeepsDrop (softCutL sur k org src ned x node pre got chk) := by
  fun_induction softCutL sur k org src ned x node pre got chk <;> keeps_drop

end Link
end Formalization

#print axioms Formalization.Link.gotGet_l2
#print axioms Formalization.Link.gotPut_l2
#print axioms Formalization.Link.chkHas_l2
#print axioms Formalization.Link.chkPut_l2
#print axioms Formalization.Link.softCutL_eq
#print axioms Formalization.Link.softCutG_eq
