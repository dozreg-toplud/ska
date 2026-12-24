import lemmas.Link.ModelEq.SoftCutGate
import lemmas.Link.Lib.All
import lemmas.Hoon.Axis
import lemmas.Link.L2Fold

/-!
# `+soft-cut`: what the entries of the arm read (helper k29)

* `gotGet`, `gotPut`, `chkHas`, `chkPut`: the four uses of the two tables at a key `[org axis]`, with the library
  links at the nouns `softGotN`, `softChkN` (`getByT_l2`, `putByT_l2`, `hasInT_l2`, `putInT_l2` at `pairKey`);
* `needTag`: the head of the noun of a need, so that the tests `?=(%none -.h)` are read without opening `h`;
* `cutWay`, `regOf`: the tests of the loop at a cell and the two registers, with their cases;
* `softCutL`: the loop with the steps of the Hoon.  At the axis 0 of `x`,
  where the Hoon's `+peg` crashes, it crashes; the loop never comes there: `softCutL_eq` (`x ≠ 0`) and `softCutG_eq`,
  the gate of track L2M's `SoftCutGate.lean` as `softCutL` from the axis 1;
* `cutAt`, `dropAt`: a run in parts.  The entry proves the end of the loop's run once for any halves and registers, and
  the front of each branch up to it (one run through all the tests is 50 goals and more than 8 GB).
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

/-- What the loop does at a cell: the node is handed on whole or taken apart with a try (`hand`, Hoon: `?&  !=(0 at)
=(1 pre)  !(sure-at at sur k)`), or the cell is fetched, with the node and the way of the two halves (`go`). -/
inductive CutWay where
  | hand
  | go (n1 p1 n2 p2 : Nat)

/-- The test of the loop at a cell, and the halves. -/
def cutWay (node pre : Nat) (sur : NeedOrd) (k : Sock) : Option CutWay :=
  if node = 0 then some (CutWay.go 0 1 0 1) else
  if pre = 1 then
    match sureAt node sur k with
    | Option.none => Option.none
    | some false => some CutWay.hand
    | some true => some (CutWay.go (pegF node 2) 1 (pegF node 3) 1)
  else if pre = 0 then Option.none else
  if cap pre = 2 then some (CutWay.go node (mas pre) 0 1) else some (CutWay.go 0 1 node (mas pre))

theorem cutWay_hand {node pre : Nat} {sur : NeedOrd} {k : Sock} (h : cutWay node pre sur k = some CutWay.hand) :
    node ≠ 0 ∧ 0 ≠ node ∧ pre = 1 ∧ sureAt node sur k = some false := by
  unfold cutWay at h
  split at h <;> try simp at h
  split at h
  · split at h <;> simp at h
    exact ⟨by assumption, by omega, by assumption, by assumption⟩
  · (repeat' split at h) <;> simp at h

theorem cutWay_go {node pre n1 p1 n2 p2 : Nat} {sur : NeedOrd} {k : Sock}
    (h : cutWay node pre sur k = some (CutWay.go n1 p1 n2 p2)) :
    (node = 0 ∧ n1 = 0 ∧ p1 = 1 ∧ n2 = 0 ∧ p2 = 1) ∨
    (node ≠ 0 ∧ 0 ≠ node ∧ pre = 1 ∧ sureAt node sur k = some true ∧ n1 = pegF node 2 ∧ p1 = 1 ∧ n2 = pegF node 3 ∧
      p2 = 1) ∨
    (node ≠ 0 ∧ 0 ≠ node ∧ pre ≠ 1 ∧ 1 ≠ pre ∧ 2 ≤ pre ∧ cap pre = 2 ∧ n1 = node ∧ p1 = mas pre ∧ n2 = 0 ∧ p2 = 1) ∨
    (node ≠ 0 ∧ 0 ≠ node ∧ pre ≠ 1 ∧ 1 ≠ pre ∧ 2 ≤ pre ∧ cap pre = 3 ∧ n1 = 0 ∧ p1 = 1 ∧ n2 = node ∧
      p2 = mas pre) := by
  unfold cutWay at h
  split at h
  · simp at h; omega
  · split at h
    · split at h <;> simp at h
      refine Or.inr (Or.inl ⟨by assumption, by omega, by assumption, by assumption, ?_⟩); omega
    · split at h
      · simp at h
      · have h2 : 2 ≤ pre := by omega
        split at h <;> simp at h
        · refine Or.inr (Or.inr (Or.inl ⟨by assumption, by omega, by assumption, by omega, h2, by assumption, ?_⟩)); omega
        · refine Or.inr (Or.inr (Or.inr ⟨by assumption, by omega, by assumption, by omega, h2,
            (Compiler.cap_cases pre h2).resolve_left (by assumption), ?_⟩)); omega

/-- A register that was fetched before, or a fresh one. -/
def regOf : Option Nat → CM (TreapMap mugF) Nat
  | some u => pure u
  | Option.none => re

theorem regOf_eq (o : Option Nat) :
    regOf o = (match o with | some u => pure u | Option.none => re : CM (TreapMap mugF) Nat) := by cases o <;> rfl

theorem regOf_some {o : Option Nat} {g g' : Gen (TreapMap mugF)} {r : Nat} (h : regOf o g = some (r, g')) :
    (o = some r ∧ g = g') ∨ (o = Option.none ∧ r = g.re ∧ g' = { g with re := g.re + 1 }) := by
  cases o with
  | none =>
    simp only [regOf, re, Option.some.injEq, Prod.mk.injEq] at h
    exact Or.inr ⟨rfl, h.1.symm, h.2.symm⟩
  | some u =>
    simp only [regOf, pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
    exact Or.inl ⟨by rw [h.1], h.2⟩

instance keepsDrop_regOf (o : Option Nat) : KeepsDrop (regOf o) := by
  cases o <;> (unfold regOf; keeps_drop)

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
    match cutWay node pre sur k with
    | Option.none => crashM
    | some CutWay.hand => pure ([], [(node, src, Need.pair h t)], got, chk)
    | some (CutWay.go n1 p1 n2 p2) => do
      let rh ← regOf (gotGet got org (pegF x 2))
      let rt ← regOf (gotGet got org (pegF x 3))
      let g1 := if h = Need.none then got else gotPut got org (pegF x 2) rh
      let g2 := if t = Need.none then g1 else gotPut g1 org (pegF x 3) rt
      let (oa, ta, ga, ca) ← softCutL sur k org rh h (pegF x 2) n1 p1 g2 (chkPut chk org x)
      let (ob, tb, gb, cb) ← softCutL sur k org rt t (pegF x 3) n2 p2 ga ca
      pure (((if chkHas chk org x then [] else [Pole.cel src]) ++
        ((if h = Need.none ∨ (gotGet got org (pegF x 2)).isSome then [] else [Pole.hed src rh]) ++ (oa ++
        ((if t = Need.none ∨ (gotGet got org (pegF x 3)).isSome then [] else [Pole.tal src rt]) ++ ob)))),
        ta ++ tb, gb, cb)
  | src, Need.both r h t, x, node, pre, got, chk =>
    if x = 0 then crashM else
    match cutWay node pre sur k with
    | Option.none => crashM
    | some CutWay.hand => pure ([], [(node, src, Need.both r h t)], got, chk)
    | some (CutWay.go n1 p1 n2 p2) => do
      let rh ← regOf (gotGet got org (pegF x 2))
      let rt ← regOf (gotGet got org (pegF x 3))
      let g1 := if h = Need.none then got else gotPut got org (pegF x 2) rh
      let g2 := if t = Need.none then g1 else gotPut g1 org (pegF x 3) rt
      let (oa, ta, ga, ca) ← softCutL sur k org rh h (pegF x 2) n1 p1 g2 (chkPut chk org x)
      let (ob, tb, gb, cb) ← softCutL sur k org rt t (pegF x 3) n2 p2 ga ca
      pure ((if src = r then [] else [Pole.mov src r]) ++ ((if chkHas chk org x then [] else [Pole.cel src]) ++
        ((if h = Need.none ∨ (gotGet got org (pegF x 2)).isSome then [] else [Pole.hed src rh]) ++ (oa ++
        ((if t = Need.none ∨ (gotGet got org (pegF x 3)).isSome then [] else [Pole.tal src rt]) ++ ob)))),
        ta ++ tb, gb, cb)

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
    simp only [hx, ↓reduceIte, ihh _ _ _ _ _ _ (peg2 hx), iht _ _ _ _ _ _ (peg3 hx), cutWay, softHalves, regOf_eq, gotGet, gotPut,
      chkHas, chkPut, Treap.has, Treap.ins, List.append_assoc]
    by_cases h0 : node = 0
    · subst h0
      by_cases hh : h = Need.none <;> by_cases ht : t = Need.none <;> (simp [hh, ht]; try rfl)
    · by_cases h1 : pre = 1
      · subst h1
        cases hq : sureAt node sur k with
        | none => simp [h0]
        | some b => cases b <;> by_cases hh : h = Need.none <;> by_cases ht : t = Need.none <;>
            (simp [h0, hh, ht]; try rfl)
      · by_cases h2 : pre = 0
        · simp [h0, h2]
        · by_cases hc : cap pre = 2 <;> by_cases hh : h = Need.none <;> by_cases ht : t = Need.none <;>
            (simp [h0, h1, h2, hc, hh, ht]; try rfl)
  | both r h t ihh iht =>
    intro src x node pre got chk hx
    rw [softCutL, softCutT]
    simp only [hx, ↓reduceIte, ihh _ _ _ _ _ _ (peg2 hx), iht _ _ _ _ _ _ (peg3 hx), cutWay, softHalves, regOf_eq, gotGet, gotPut,
      chkHas, chkPut, Treap.has, Treap.ins, List.append_assoc]
    by_cases h0 : node = 0
    · subst h0
      by_cases hh : h = Need.none <;> by_cases ht : t = Need.none <;> (simp [hh, ht]; try rfl)
    · by_cases h1 : pre = 1
      · subst h1
        cases hq : sureAt node sur k with
        | none => simp [h0]
        | some b => cases b <;> by_cases hh : h = Need.none <;> by_cases ht : t = Need.none <;>
            (simp [h0, hh, ht]; try rfl)
      · by_cases h2 : pre = 0
        · simp [h0, h2]
        · by_cases hc : cap pre = 2 <;> by_cases hh : h = Need.none <;> by_cases ht : t = Need.none <;>
            (simp [h0, h1, h2, hc, hh, ht]; try rfl)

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

/-- `+peg` at an axis and 2, or 3, as facts whose one premise is in the context (`simp [*]` closes it). -/
theorem peg2_l2 (lib : Lib) (a : Nat) (gul : Noun) (tr : Trace) (ha : ¬ a = 0) :
    minkR lib gul tr (C peg.battery (C (C (A a) (A 2)) layer1)) peg.battery = some (Tone.zero (A (pegF a 2))) :=
  peg_l2 lib a 2 gul tr (by omega) (by omega)

theorem peg3_l2 (lib : Lib) (a : Nat) (gul : Noun) (tr : Trace) (ha : ¬ a = 0) :
    minkR lib gul tr (C peg.battery (C (C (A a) (A 3)) layer1)) peg.battery = some (Tone.zero (A (pegF a 3))) :=
  peg_l2 lib a 3 gul tr (by omega) (by omega)

/-- `+weld` of the ops where the run has written a literal list out: `~` in front, one fetch in front, one fetch at
the head of the second list. -/
theorem weld_nilP (lib : Lib) (l : List Pole) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C weld.battery (C (C (A 0) (listNoun Pole.toNoun l)) layer2)) weld.battery
      = some (Tone.zero (listNoun Pole.toNoun l)) := weld_l2 lib Pole.toNoun [] l _ gul tr

theorem weld_hedP (lib : Lib) (s r : Nat) (l : List Pole) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C weld.battery (C (C (C (C (A 6579560) (C (A s) (A r))) (A 0)) (listNoun Pole.toNoun l)) layer2))
      weld.battery = some (Tone.zero (listNoun Pole.toNoun (Pole.hed s r :: l))) :=
  weld_l2 lib Pole.toNoun [Pole.hed s r] l _ gul tr

theorem weld_talP (lib : Lib) (s r : Nat) (l : List Pole) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C weld.battery (C (C (C (C (A 7102836) (C (A s) (A r))) (A 0)) (listNoun Pole.toNoun l)) layer2))
      weld.battery = some (Tone.zero (listNoun Pole.toNoun (Pole.tal s r :: l))) :=
  weld_l2 lib Pole.toNoun [Pole.tal s r] l _ gul tr

theorem weld_Phed (lib : Lib) (a : List Pole) (s r : Nat) (l : List Pole) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C weld.battery (C (C (listNoun Pole.toNoun a) (C (C (A 6579560) (C (A s) (A r)))
      (listNoun Pole.toNoun l))) layer2)) weld.battery
      = some (Tone.zero (listNoun Pole.toNoun (a ++ Pole.hed s r :: l))) :=
  weld_l2 lib Pole.toNoun a (Pole.hed s r :: l) _ gul tr

theorem weld_Ptal (lib : Lib) (a : List Pole) (s r : Nat) (l : List Pole) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C weld.battery (C (C (listNoun Pole.toNoun a) (C (C (A 7102836) (C (A s) (A r)))
      (listNoun Pole.toNoun l))) layer2)) weld.battery
      = some (Tone.zero (listNoun Pole.toNoun (a ++ Pole.tal s r :: l))) :=
  weld_l2 lib Pole.toNoun a (Pole.tal s r :: l) _ gul tr

/-- The Nock analysis `N` with the part after its first `n` steps replaced by `K`: a step is a push (`n7`), or a test
whose third branch goes on (`n6`). -/
def cutAt : Nat → Nomm → Nomm → Nomm
  | 0, _, K => K
  | n + 1, Nomm.n7 a b, K => Nomm.n7 a (cutAt n b K)
  | n + 1, Nomm.n6 c a b, K => Nomm.n6 c a (cutAt n b K)
  | _ + 1, N, _ => N

/-- The part after the first `n` steps. -/
def dropAt : Nat → Nomm → Nomm
  | 0, N => N
  | n + 1, Nomm.n7 _ b => dropAt n b
  | n + 1, Nomm.n6 _ _ b => dropAt n b
  | _ + 1, N => N

/-- A run may be done in parts: the front with ANY end, then the end from the subject that the front leaves. -/
theorem cutAt_dropAt : ∀ (n : Nat) (N : Nomm), cutAt n N (dropAt n N) = N := by
  intro n
  induction n with
  | zero => intro N; rfl
  | succ n ih => intro N; cases N <;> simp [cutAt, dropAt, ih]

open Lean Meta Elab Tactic in
/-- The annotations (`mdata`) of the hypotheses are dropped: `l2_rec` does not see an induction hypothesis that has
one between its binders (note 20 of S/l2k/NOTES-2026-12-24.md; helper k27's `dropMdata` does it by `simp`). -/
elab "l2_no_mdata" : tactic => withMainContext do
  let mut g ← getMainGoal
  let mut n := 0
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    let t' ← Core.transform t (pre := fun e => pure (if e.isMData then .visit e.consumeMData else .continue))
    if t' != t || (t.find? (·.isMData)).isSome then
      g ← g.replaceLocalDeclDefEq d.fvarId t'
      n := n + 1
  if n == 0 then throwError "l2_no_mdata: no hypothesis has an annotation"
  replaceMainGoal [g]

end Link
end Formalization

#print axioms Formalization.Link.gotGet_l2
#print axioms Formalization.Link.gotPut_l2
#print axioms Formalization.Link.chkHas_l2
#print axioms Formalization.Link.chkPut_l2
#print axioms Formalization.Link.softCutL_eq
#print axioms Formalization.Link.softCutG_eq
