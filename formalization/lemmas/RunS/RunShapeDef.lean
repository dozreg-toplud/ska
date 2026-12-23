import lemmas.RunS.RunBase

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # (ENT-SHAPE): the definition (track RN1, thirty-third run, Fable 5.2, 2026-12-21)

The shape of the need of an entry at a soft label against the need of its callee, and the rule that a step
which makes an entry at a soft label from another owes (`ShapeTr`).  The definitions are here, in front of the
classes of entries (`EntClass` of `RunNext.lean`), because the closure rules `relab` and `part` of a class take
`ShapeTr` since this run.  What follows from the shape is in `RunShapeStep.lean` (the halves) and in
`RunSoftShape.lean` (the strict cover of a request).

**(ENT-SHAPE)**: the part of the need at the prefix of the label is the callee's need at the node of the
label, or that need with its top decorated: a `%this r` where the callee needs nothing (what `+must` puts
there, or the half of a split register), a `%both r h t` where the callee has the pair `h t`.  Below a leaf of
the callee's need the callee needs nothing. -/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

/-- `b` is a part of `a` (the axis `b` is the axis `r` of `a` for some `r`).  (Its lemmas are in
`RunMedeSoft.lean`; here since the thirty-third run, in front of `RunHop.lean`, whose `OwnAll` speaks of the
shape of a recorded request.) -/
def under (a b : Nat) : Prop := ∃ r, 1 ≤ r ∧ b = Hoon.pegF a r

/-! ## The shape -/

/-- The need `e` is the need `n`, or `n` with its top decorated. -/
def RootR (n e : Need) : Prop :=
  e = n ∨ (n = Need.none ∧ ∃ r, e = Need.this r) ∨ ∃ h t r, n = Need.pair h t ∧ e = Need.both r h t

theorem RootR.refl (n : Need) : RootR n n := Or.inl rfl

/-- **The need `e` at the node `node` against the callee's need**, walked from the axis `a` where the callee's
need is `cn`: at the node `RootR`; below a leaf of the callee's need, `RootR` of `%none`. -/
def ShapeAt : Need → Nat → Nat → Need → Prop
  | Need.pair h t, a, node, e => (node = a ∧ RootR (Need.pair h t) e) ∨
      (node ≠ a ∧ ((under (2 * a) node ∧ ShapeAt h (2 * a) node e) ∨
        (under (2 * a + 1) node ∧ ShapeAt t (2 * a + 1) node e)))
  | Need.both r h t, a, node, e => (node = a ∧ RootR (Need.both r h t) e) ∨
      (node ≠ a ∧ ((under (2 * a) node ∧ ShapeAt h (2 * a) node e) ∨
        (under (2 * a + 1) node ∧ ShapeAt t (2 * a + 1) node e)))
  | Need.none, a, node, e => (node = a ∧ RootR Need.none e) ∨ (node ≠ a ∧ RootR Need.none e)
  | Need.this r, a, node, e => (node = a ∧ RootR (Need.this r) e) ∨ (node ≠ a ∧ RootR Need.none e)
  | Need.lax g r h t, a, node, e => (node = a ∧ RootR (Need.lax g r h t) e) ∨ (node ≠ a ∧ RootR Need.none e)

/-- **(ENT-SHAPE)** of a need `e` at the part (`node`, `pre`) of a callee whose need is `cn`: along the prefix
to the node, then `ShapeAt` from the axis 1.  It says nothing when the node is 0 (none of the callee's) and
when the prefix is 0.  Where the way along the prefix ends at a leaf of the need (`+soft-cut` hands on nothing
then) the callee needs nothing at the node: the halves of the leaf, when it is split down to the node, are a
`%this` or nothing.  Executed: harness H65, rows `uGEntShapeL`, `uNEntShapeL`, `s7ReqShapeL`. -/
def ShapeE (cn : Need) (node : Nat) : Need → Nat → Prop
  | Need.pair h t, pre => node = 0 ∨ pre = 0 ∨ (pre = 1 ∧ ShapeAt cn 1 node (Need.pair h t)) ∨
      (pre ≠ 1 ∧ ((cap pre = 2 ∧ ShapeE cn node h (mas pre)) ∨ (cap pre ≠ 2 ∧ ShapeE cn node t (mas pre))))
  | Need.both r h t, pre => node = 0 ∨ pre = 0 ∨ (pre = 1 ∧ ShapeAt cn 1 node (Need.both r h t)) ∨
      (pre ≠ 1 ∧ ((cap pre = 2 ∧ ShapeE cn node h (mas pre)) ∨ (cap pre ≠ 2 ∧ ShapeE cn node t (mas pre))))
  | Need.none, pre => node = 0 ∨ pre = 0 ∨ ShapeAt cn 1 node Need.none
  | Need.this r, pre => node = 0 ∨ pre = 0 ∨ (pre = 1 ∧ ShapeAt cn 1 node (Need.this r)) ∨
      (pre ≠ 1 ∧ ShapeAt cn 1 node Need.none)
  | Need.lax g r h t, pre => node = 0 ∨ pre = 0 ∨ (pre = 1 ∧ ShapeAt cn 1 node (Need.lax g r h t)) ∨
      (pre ≠ 1 ∧ ShapeAt cn 1 node Need.none)

theorem ShapeE.zero (cn : Need) (e : Need) (pre : Nat) : ShapeE cn 0 e pre := by
  cases e <;> (rw [ShapeE]; exact Or.inl rfl)

theorem ShapeE.pre0 (cn : Need) (node : Nat) (e : Need) : ShapeE cn node e 0 := by
  cases e <;> (rw [ShapeE]; exact Or.inr (Or.inl rfl))

/-! ## (REQ-SHAPE): the recorded requests -/

/-- **A recorded request of an open call is of (ENT-SHAPE) against the callee's need, at its node and prefix,
and holds no `%lax`; its prefix is not 0** (the third conjunct, (REQ-PRE), since run 43, 2026-12-23).  From it
the strict cover of the request (`shape_reqCov` of `RunSoftShape.lean`).  Executed: harness H64, row
`s7ReqShape`; the prefix: harness H83, row `sReqPre`.  The fourth conjunct, (REQ-FITS), since run 43 too:
`+soft-fits` accepts the request against the axes of the callee's need (`RetPre.fits`; the finish track's
`RetGap`, which had it as a field, is gone); executed: row `s7Fits1` (H57 and later). -/
def ReqSh (c : SoftCall) (x : Nat × Need × Nat × Nat) : Prop :=
  ShapeE c.ned x.2.2.1 x.2.1 x.2.2.2 ∧ noLax x.2.1 = true ∧ x.2.2.2 ≠ 0 ∧
    ∀ axs, softAxes c.ned 1 [] = some axs → softFits axs x.2.2.1 x.2.2.2 x.2.1 1 = some true

theorem ReqSh.ned {c c' : SoftCall} {x : Nat × Need × Nat × Nat} (h : ReqSh c x) (e : c.ned = c'.ned) :
    ReqSh c' x := by
  unfold ReqSh at h ⊢; rw [← e]; exact h

/-- **(REQ-SHAPE)**: every recorded request of every open call is of the shape. -/
def ReqShAll (s : GenSf TM) : Prop :=
  ∀ o c, HoonMap.get s.soft o = some c → ∀ x ∈ c.req, ReqSh c x

theorem ReqShAll.same {s s' : GenSf TM} (h : ReqShAll s) (hso : s'.soft = s.soft) : ReqShAll s' :=
  fun o c hc => h o c (by rw [← hso]; exact hc)

/-! ## Decorated tops -/

theorem RootR.trans {a b c : Need} (h1 : RootR a b) (h2 : RootR b c) : RootR a c := by
  rcases h1 with rfl | ⟨rfl, r, rfl⟩ | ⟨h, t, r, rfl, rfl⟩
  · exact h2
  · rcases h2 with rfl | ⟨e, _⟩ | ⟨h, t, r', e, _⟩
    · exact Or.inr (Or.inl ⟨rfl, r, rfl⟩)
    · cases e
    · cases e
  · rcases h2 with rfl | ⟨e, _⟩ | ⟨h', t', r', e, _⟩
    · exact Or.inr (Or.inr ⟨h, t, r, rfl, rfl⟩)
    · cases e
    · cases e

theorem ShapeAt.self (n : Need) (a : Nat) : ShapeAt n a a n := by
  cases n <;> (rw [ShapeAt]; exact Or.inl ⟨rfl, RootR.refl _⟩)

/-- A need with its top decorated is of the shape too. -/
theorem ShapeAt.root : ∀ (cn : Need) (a node : Nat) (e e' : Need), ShapeAt cn a node e → RootR e e' →
    ShapeAt cn a node e'
  | Need.pair h t, a, node, e, e', hs, hr => by
    rw [ShapeAt] at hs ⊢
    rcases hs with ⟨h1, h2⟩ | ⟨hne, ⟨hu, h1⟩ | ⟨hu, h1⟩⟩
    · exact Or.inl ⟨h1, h2.trans hr⟩
    · exact Or.inr ⟨hne, Or.inl ⟨hu, ShapeAt.root h _ _ _ _ h1 hr⟩⟩
    · exact Or.inr ⟨hne, Or.inr ⟨hu, ShapeAt.root t _ _ _ _ h1 hr⟩⟩
  | Need.both r h t, a, node, e, e', hs, hr => by
    rw [ShapeAt] at hs ⊢
    rcases hs with ⟨h1, h2⟩ | ⟨hne, ⟨hu, h1⟩ | ⟨hu, h1⟩⟩
    · exact Or.inl ⟨h1, h2.trans hr⟩
    · exact Or.inr ⟨hne, Or.inl ⟨hu, ShapeAt.root h _ _ _ _ h1 hr⟩⟩
    · exact Or.inr ⟨hne, Or.inr ⟨hu, ShapeAt.root t _ _ _ _ h1 hr⟩⟩
  | Need.none, a, node, e, e', hs, hr => by
    rw [ShapeAt] at hs ⊢
    rcases hs with ⟨h1, h2⟩ | ⟨hne, h2⟩
    · exact Or.inl ⟨h1, h2.trans hr⟩
    · exact Or.inr ⟨hne, h2.trans hr⟩
  | Need.this r, a, node, e, e', hs, hr => by
    rw [ShapeAt] at hs ⊢
    rcases hs with ⟨h1, h2⟩ | ⟨hne, h2⟩
    · exact Or.inl ⟨h1, h2.trans hr⟩
    · exact Or.inr ⟨hne, h2.trans hr⟩
  | Need.lax g r h t, a, node, e, e', hs, hr => by
    rw [ShapeAt] at hs ⊢
    rcases hs with ⟨h1, h2⟩ | ⟨hne, h2⟩
    · exact Or.inl ⟨h1, h2.trans hr⟩
    · exact Or.inr ⟨hne, h2.trans hr⟩

theorem ShapeE.of_at {cn : Need} {node : Nat} {e : Need} (hs : ShapeAt cn 1 node e) : ShapeE cn node e 1 := by
  cases e with
  | pair h t => rw [ShapeE]; exact Or.inr (Or.inr (Or.inl ⟨rfl, hs⟩))
  | both r h t => rw [ShapeE]; exact Or.inr (Or.inr (Or.inl ⟨rfl, hs⟩))
  | none => rw [ShapeE]; exact Or.inr (Or.inr hs)
  | this r => rw [ShapeE]; exact Or.inr (Or.inr (Or.inl ⟨rfl, hs⟩))
  | lax g r h t => rw [ShapeE]; exact Or.inr (Or.inr (Or.inl ⟨rfl, hs⟩))

/-- Where the callee needs nothing at the node, a `%this` or nothing is of the shape at every prefix. -/
theorem ShapeE.leaf {cn : Need} {node : Nat} {e0 : Need} (hs : ShapeAt cn 1 node Need.none)
    (hr : RootR Need.none e0) (pre : Nat) : ShapeE cn node e0 pre := by
  rcases hr with rfl | ⟨_, r, rfl⟩ | ⟨_, _, _, e1, _⟩
  · rw [ShapeE]; exact Or.inr (Or.inr hs)
  · rw [ShapeE]
    by_cases h1 : pre = 1
    · exact Or.inr (Or.inr (Or.inl ⟨h1, ShapeAt.root _ _ _ _ _ hs (Or.inr (Or.inl ⟨rfl, r, rfl⟩))⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h1, hs⟩))
  · cases e1

/-- **A need of (ENT-SHAPE) with its top decorated is of (ENT-SHAPE)** (`+must`, `+sure-require-look` at the
top). -/
theorem ShapeE.root {cn : Need} {node : Nat} {e e' : Need} {pre : Nat} (hs : ShapeE cn node e pre)
    (hr : RootR e e') : ShapeE cn node e' pre := by
  rcases hr with rfl | ⟨rfl, r, rfl⟩ | ⟨h, t, r, rfl, rfl⟩
  · exact hs
  · rw [ShapeE] at hs
    rcases hs with h0 | h0 | hs
    · rw [ShapeE]; exact Or.inl h0
    · rw [ShapeE]; exact Or.inr (Or.inl h0)
    · exact ShapeE.leaf hs (Or.inr (Or.inl ⟨rfl, r, rfl⟩)) pre
  · rw [ShapeE] at hs
    rw [ShapeE]
    rcases hs with h0 | h0 | ⟨h1, hs⟩ | hs
    · exact Or.inl h0
    · exact Or.inr (Or.inl h0)
    · exact Or.inr (Or.inr (Or.inl ⟨h1, ShapeAt.root _ _ _ _ _ hs (Or.inr (Or.inr ⟨h, t, r, rfl, rfl⟩))⟩))
    · exact Or.inr (Or.inr (Or.inr hs))

/-- **What a step that makes an entry at a soft label from another owes**: the entry with the need `n'` at the
label whose part is `p'`, made from the entry with the need `n` at the label whose part is `p`, is of
(ENT-SHAPE) against every callee's need that the old one is of (ENT-SHAPE) against. -/
def ShapeTr (p : SoftPart) (n : Need) (p' : SoftPart) (n' : Need) : Prop :=
  ∀ cn, ShapeE cn p.node n p.pre → ShapeE cn p'.node n' p'.pre

theorem ShapeTr.refl (p : SoftPart) (n : Need) : ShapeTr p n p n := fun _ h => h

end Formalization.SkaModel.RunSpec
