import proofs.Link.Restated.SoftTab
import proofs.Model.Ska.SccLoopSoftTry
import proofs.Sound.Analysis.Analysis

/-!
# `+soft-cut` with its two tables as a map and a set

```hoon
++  soft-cut
  |=  $:  [src=@uvre ned=need at=@ pre=@]
          sur=need-ordered
          k=sock
          got=(map [@uvre @] @uvre)
          chk=(set [@uvre @])
      ==
```

The model `softCutM` (`proofs/Model/Ska/SccLoopSoftTry.lean`) keeps `got` and `chk` as association lists
(`SoftGot`, `SoftChk`).  The keys are pairs, so the tree's map of atom keys (`HoonMap`) does not fit; the restated function
`softCutT` is on the key-polymorphic treap of the tree (the class `Treap` of `proofs/Sound/Analysis/Analysis.lean`, whose
instance is `FinMap`), at the key type `Nat × Nat`: `got : M (Nat × Nat) Nat`, `chk : M (Nat × Nat) Unit` (a set is
a map to `Unit`, encoder `Treap.setNoun`).  It takes the instance `TKey (Nat × Nat)` (the noun of a key, `[r x]`)
as an argument, and the theorem does not depend on which it is (the link takes `pairKey`,
`proofs/Link/Run/SoftCut.lean`).

`softCutT_rel`: from related tables (`TblOf`, `SetOf`: the treap answers every key as the list does; NOTHING is
asked of the lists) the restated function and the model crash together or return the same ops, the same parts, the same state
and related tables.  The model is not changed.
-/

set_option linter.unusedVariables false

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp SkaModel.Ana

variable {Map : Type → Type} [HoonMap Map]
variable {M : Type → Type → Type} [Treap M] [TKey (Nat × Nat)]

/-- The treap `m` holds what the association list `l` holds. -/
def TblOf {ν : Type} (m : M (Nat × Nat) ν) (l : List ((Nat × Nat) × ν)) : Prop :=
  ∀ k, Treap.get m k = l.lookup k

/-- The set `s` (a treap to `Unit`) holds the members of the list `l`. -/
def SetOf (s : M (Nat × Nat) Unit) (l : List (Nat × Nat)) : Prop :=
  ∀ k, (Treap.get s k).isSome = l.contains k

theorem TblOf.put {ν : Type} {m : M (Nat × Nat) ν} {l : List ((Nat × Nat) × ν)} (h : TblOf m l)
    (k : Nat × Nat) (v : ν) : TblOf (Treap.put m k v) ((k, v) :: l) := by
  intro k'
  rw [Treap.get_put, List.lookup_cons]
  by_cases hk : k' = k
  · simp [hk]
  · have : (k' == k) = false := by simpa using hk
    simp [hk, this, h k']

theorem TblOf.ite {ν : Type} {m : M (Nat × Nat) ν} {l : List ((Nat × Nat) × ν)} (h : TblOf m l) (c : Bool)
    (k : Nat × Nat) (v : ν) :
    TblOf (if c then Treap.put m k v else m) (if c then (k, v) :: l else l) := by
  cases c
  · simpa using h
  · simpa using h.put k v

theorem SetOf.put {s : M (Nat × Nat) Unit} {l : List (Nat × Nat)} (h : SetOf s l) (k : Nat × Nat) :
    SetOf (Treap.put s k ()) (k :: l) := by
  intro k'
  rw [Treap.get_put, List.contains_cons]
  by_cases hk : k' = k
  · simp [hk]
  · have : (k' == k) = false := by simpa using hk
    simp [hk, this, h k']

/-- Two computations of the compiler's monad: from every state both crash, or both return, with the same new
state and related values. -/
def CRel {α β : Type} (R : α → β → Prop) (a : CM Map α) (b : CM Map β) : Prop :=
  ∀ g, OptRel (fun x y => R x.1 y.1 ∧ x.2 = y.2) (a g) (b g)

theorem CRel.pure {α β : Type} {R : α → β → Prop} {a : α} {b : β} (h : R a b) :
    CRel (Map := Map) R (pure a) (pure b) := by
  intro g; exact ⟨h, rfl⟩

theorem CRel.crash {α β : Type} {R : α → β → Prop} : CRel (Map := Map) R crashM crashM := by
  intro g; exact True.intro

theorem CRel.bind {α β γ δ : Type} {R : α → β → Prop} {Q : γ → δ → Prop} {a : CM Map α} {b : CM Map β}
    {f : α → CM Map γ} {f' : β → CM Map δ} (h : CRel R a b) (hf : ∀ x y, R x y → CRel Q (f x) (f' y)) :
    CRel Q (a >>= f) (b >>= f') := by
  intro s
  have h0 := h s
  show OptRel _ (StateT.bind a f s) (StateT.bind b f' s)
  unfold StateT.bind
  cases ha : a s with
  | none =>
    cases hb : b s with
    | none => simp [OptRel]
    | some y => rw [ha, hb] at h0; exact h0.elim
  | some x =>
    cases hb : b s with
    | none => rw [ha, hb] at h0; exact h0.elim
    | some y =>
      rw [ha, hb] at h0
      obtain ⟨x1, x2⟩ := x
      obtain ⟨y1, y2⟩ := y
      obtain ⟨hr, he⟩ := h0
      simp only at he
      subst he
      exact hf _ _ hr _

theorem CRel.bind_same {α γ δ : Type} {Q : γ → δ → Prop} (a : CM Map α)
    {f : α → CM Map γ} {f' : α → CM Map δ} (hf : ∀ x, CRel Q (f x) (f' x)) :
    CRel Q (a >>= f) (a >>= f') :=
  CRel.bind (R := fun x y => x = y) (fun g => by cases h : a g <;> simp [OptRel]) (fun x y e => e ▸ hf x)

/-- **`+soft-cut`**, the loop, with `got` a map and `chk` a set. -/
def softCutT (sur : NeedOrd) (k : Sock) (org : Nat) :
    Nat → Need → Nat → Nat → Nat → M (Nat × Nat) Nat → M (Nat × Nat) Unit →
      CM Map (List Pole × List (Nat × Nat × Need) × M (Nat × Nat) Nat × M (Nat × Nat) Unit)
  | _, Need.none, _, _, _, got, chk => pure ([], [], got, chk)
  | _, Need.lax _ _ _ _, _, _, _, _, _ => crashM
  | src, Need.this r, _, node, pre, got, chk =>
    if node ≠ 0 ∧ pre = 1 then pure ([], [(node, src, Need.this r)], got, chk)
    else pure (if src = r then [] else [Pole.mov src r], [], got, chk)
  | src, Need.pair h t, x, node, pre, got, chk =>
    let go : CM Map (List Pole × List (Nat × Nat × Need) × M (Nat × Nat) Nat × M (Nat × Nat) Unit) :=
      match softHalves node pre with
      | Option.none => crashM
      | some (ph, pt) => do
        let cel := if (Treap.get chk (org, x)).isSome then [] else [Pole.cel src]
        let chk := Treap.put chk (org, x) ()
        let gh := Treap.get got (org, Hoon.pegF x 2)
        let gt := Treap.get got (org, Hoon.pegF x 3)
        let rh ← (match gh with | some u => pure u | Option.none => re : CM Map Nat)
        let rt ← (match gt with | some u => pure u | Option.none => re : CM Map Nat)
        let useH := decide (h ≠ Need.none)
        let useT := decide (t ≠ Need.none)
        let got := if useH then Treap.put got (org, Hoon.pegF x 2) rh else got
        let got := if useT then Treap.put got (org, Hoon.pegF x 3) rt else got
        let (oa, ta, got, chk) ← softCutT sur k org rh h (Hoon.pegF x 2) ph.1 ph.2 got chk
        let (ob, tb, got, chk) ← softCutT sur k org rt t (Hoon.pegF x 3) pt.1 pt.2 got chk
        pure (cel ++ (if !useH || gh.isSome then [] else [Pole.hed src rh]) ++ oa ++
          (if !useT || gt.isSome then [] else [Pole.tal src rt]) ++ ob, ta ++ tb, got, chk)
    if node ≠ 0 ∧ pre = 1 then
      match sureAt node sur k with
      | Option.none => crashM
      | some false => pure ([], [(node, src, Need.pair h t)], got, chk)
      | some true => go
    else go
  | src, Need.both r h t, x, node, pre, got, chk =>
    let go : CM Map (List Pole × List (Nat × Nat × Need) × M (Nat × Nat) Nat × M (Nat × Nat) Unit) :=
      match softHalves node pre with
      | Option.none => crashM
      | some (ph, pt) => do
        let whole := if src = r then [] else [Pole.mov src r]
        let cel := if (Treap.get chk (org, x)).isSome then [] else [Pole.cel src]
        let chk := Treap.put chk (org, x) ()
        let gh := Treap.get got (org, Hoon.pegF x 2)
        let gt := Treap.get got (org, Hoon.pegF x 3)
        let rh ← (match gh with | some u => pure u | Option.none => re : CM Map Nat)
        let rt ← (match gt with | some u => pure u | Option.none => re : CM Map Nat)
        let useH := decide (h ≠ Need.none)
        let useT := decide (t ≠ Need.none)
        let got := if useH then Treap.put got (org, Hoon.pegF x 2) rh else got
        let got := if useT then Treap.put got (org, Hoon.pegF x 3) rt else got
        let (oa, ta, got, chk) ← softCutT sur k org rh h (Hoon.pegF x 2) ph.1 ph.2 got chk
        let (ob, tb, got, chk) ← softCutT sur k org rt t (Hoon.pegF x 3) pt.1 pt.2 got chk
        pure (whole ++ cel ++ (if !useH || gh.isSome then [] else [Pole.hed src rh]) ++ oa ++
          (if !useT || gt.isSome then [] else [Pole.tal src rt]) ++ ob, ta ++ tb, got, chk)
    if node ≠ 0 ∧ pre = 1 then
      match sureAt node sur k with
      | Option.none => crashM
      | some false => pure ([], [(node, src, Need.both r h t)], got, chk)
      | some true => go
    else go

/-- The results of `+soft-cut`: the same ops and parts, related tables. -/
def CutR (x : List Pole × List (Nat × Nat × Need) × M (Nat × Nat) Nat × M (Nat × Nat) Unit)
    (y : List Pole × List (Nat × Nat × Need) × SoftGot × SoftChk) : Prop :=
  x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ TblOf x.2.2.1 y.2.2.1 ∧ SetOf x.2.2.2 y.2.2.2

/-- The steps of the loop's body after the tests: the two registers, the two calls, the result. -/
local macro "cut_go" ihh:ident iht:ident hg:ident hc:ident : tactic => `(tactic| (
  refine CRel.bind_same _ fun rh => ?_
  refine CRel.bind_same _ fun rt => ?_
  refine CRel.bind ($ihh _ _ _ _ _ _ _ _ (TblOf.ite (TblOf.ite $hg _ _ _) _ _ _) (SetOf.put $hc _)) ?_
  rintro ⟨oa, ta, got1, chk1⟩ ⟨oa', ta', gotL1, chkL1⟩ ⟨e1, e2, hg1, hc1⟩
  simp only at e1 e2 hg1 hc1
  subst e1 e2
  refine CRel.bind ($iht _ _ _ _ _ _ _ _ hg1 hc1) ?_
  rintro ⟨ob, tb, got2, chk2⟩ ⟨ob', tb', gotL2, chkL2⟩ ⟨e3, e4, hg2, hc2⟩
  simp only at e3 e4 hg2 hc2
  subst e3 e4
  exact CRel.pure ⟨rfl, rfl, hg2, hc2⟩))

/-- **The restated function against the model**: from related tables, the same crash, the same ops, parts and state, and
related tables. -/
theorem softCutT_rel (sur : NeedOrd) (k : Sock) (org : Nat) (ned : Need) :
    ∀ (src x node pre : Nat) (got : M (Nat × Nat) Nat) (chk : M (Nat × Nat) Unit) (gotL : SoftGot)
      (chkL : SoftChk), TblOf got gotL → SetOf chk chkL →
      CRel (Map := Map) CutR (softCutT sur k org src ned x node pre got chk)
        (softCutM sur k org src ned x node pre gotL chkL) := by
  induction ned with
  | none => intro src x node pre got chk gotL chkL hg hc; rw [softCutT, softCutM]; exact CRel.pure ⟨rfl, rfl, hg, hc⟩
  | lax g r p q _ _ => intro src x node pre got chk gotL chkL hg hc; rw [softCutT, softCutM]; exact CRel.crash
  | this r =>
    intro src x node pre got chk gotL chkL hg hc
    rw [softCutT, softCutM]
    split <;> exact CRel.pure ⟨rfl, rfl, hg, hc⟩
  | pair h t ihh iht =>
    intro src x node pre got chk gotL chkL hg hc
    rw [softCutT, softCutM]
    simp only [hg _, hc _]
    cases softHalves node pre with
    | none =>
      by_cases hn : node ≠ 0 ∧ pre = 1
      · simp only [hn, and_self, ↓reduceIte, ne_eq, not_false_eq_true]
        cases sureAt node sur k with
        | none => exact CRel.crash
        | some b => cases b <;> first | exact CRel.crash | exact CRel.pure ⟨rfl, rfl, hg, hc⟩
      · simp only [hn, ↓reduceIte]; exact CRel.crash
    | some p =>
      obtain ⟨ph, pt⟩ := p
      by_cases hn : node ≠ 0 ∧ pre = 1
      · simp only [hn, and_self, ↓reduceIte, ne_eq, not_false_eq_true]
        cases sureAt node sur k with
        | none => exact CRel.crash
        | some b =>
          cases b
          · exact CRel.pure ⟨rfl, rfl, hg, hc⟩
          · cut_go ihh iht hg hc
      · simp only [hn, ↓reduceIte]
        cut_go ihh iht hg hc
  | both r h t ihh iht =>
    intro src x node pre got chk gotL chkL hg hc
    rw [softCutT, softCutM]
    simp only [hg _, hc _]
    cases softHalves node pre with
    | none =>
      by_cases hn : node ≠ 0 ∧ pre = 1
      · simp only [hn, and_self, ↓reduceIte, ne_eq, not_false_eq_true]
        cases sureAt node sur k with
        | none => exact CRel.crash
        | some b => cases b <;> first | exact CRel.crash | exact CRel.pure ⟨rfl, rfl, hg, hc⟩
      · simp only [hn, ↓reduceIte]; exact CRel.crash
    | some p =>
      obtain ⟨ph, pt⟩ := p
      by_cases hn : node ≠ 0 ∧ pre = 1
      · simp only [hn, and_self, ↓reduceIte, ne_eq, not_false_eq_true]
        cases sureAt node sur k with
        | none => exact CRel.crash
        | some b =>
          cases b
          · exact CRel.pure ⟨rfl, rfl, hg, hc⟩
          · cut_go ihh iht hg hc
      · simp only [hn, ↓reduceIte]
        cut_go ihh iht hg hc

/-- The noun of a key of `got` and `chk`, `[org axis]`: the instance that the restated function is to be read at.  It
is a definition, NOT a global instance (the tree has no instance of `TKey` at a pair; whoever states the link fixes
it); it shows that the class argument of `softCutT_rel` is inhabited. -/
def pairKey : TKey (Nat × Nat) :=
  ⟨fun p => C (A p.1) (A p.2), fun a b h => by cases a; cases b; cases h; rfl⟩

end Link
end Formalization
