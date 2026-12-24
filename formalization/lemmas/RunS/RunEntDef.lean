import lemmas.RunS.RunShapeDef

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-!
# The clauses of an entry at a soft label: definitions (track RN1, Fable 5.2, thirty-third run, 2026-12-21)

The definitions only, on `RunShapeDef.lean` alone, so that the class of entries (`EntClass0` of `RunNext.lean`)
can name them when the clauses go into the class: `RegAt` (a register of the part of the callee's need at a
node), `RegsE` ((ENT-REG)), `PathE` ((ENT-PATH) with (ENT-OFF)), `EntR` (the three clauses together, with
(ENT-SHAPE)) and the transfer `EntTr`.  Their theory is in `RunBondPos.lean` and `RunBondEnt.lean`.
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

/-- **The register `y` is a register of the part of the callee's need at the node** (its top included), walked
from the axis `a`. -/
def RegAt : Need → Nat → Nat → Nat → Prop
  | Need.pair h t, a, node, y => (node = a ∧ y ∈ flattenNeed (Need.pair h t)) ∨
      (node ≠ a ∧ ((under (2 * a) node ∧ RegAt h (2 * a) node y) ∨
        (under (2 * a + 1) node ∧ RegAt t (2 * a + 1) node y)))
  | Need.both r h t, a, node, y => (node = a ∧ y ∈ flattenNeed (Need.both r h t)) ∨
      (node ≠ a ∧ ((under (2 * a) node ∧ RegAt h (2 * a) node y) ∨
        (under (2 * a + 1) node ∧ RegAt t (2 * a + 1) node y)))
  | Need.this r, a, node, y => node = a ∧ y = r
  | Need.none, _, _, _ => False
  | Need.lax g r h t, a, node, y => node = a ∧ y ∈ flattenNeed (Need.lax g r h t)

/-- The registers of a need below its own register. -/
def innerRegs : Need → List Nat
  | Need.pair p q => flattenNeed p ++ flattenNeed q
  | Need.both _ h t => flattenNeed h ++ flattenNeed t
  | Need.lax _ _ h t => flattenNeed h ++ flattenNeed t
  | _ => []

/-- **The register `x` stands strictly below the top of the part of the callee's need at the node `node`**,
walked from the axis `a` where the callee's need is `cn` (the walk of `ShapeAt`). -/
def BelowAt : Need → Nat → Nat → Nat → Prop
  | Need.pair h t, a, node, x => (node = a ∧ x ∈ innerRegs (Need.pair h t)) ∨
      (node ≠ a ∧ ((under (2 * a) node ∧ BelowAt h (2 * a) node x) ∨
        (under (2 * a + 1) node ∧ BelowAt t (2 * a + 1) node x)))
  | Need.both r h t, a, node, x => (node = a ∧ x ∈ innerRegs (Need.both r h t)) ∨
      (node ≠ a ∧ ((under (2 * a) node ∧ BelowAt h (2 * a) node x) ∨
        (under (2 * a + 1) node ∧ BelowAt t (2 * a + 1) node x)))
  | Need.none, _, _, _ => False
  | Need.this _, _, _, _ => False
  | Need.lax g r h t, a, node, x => node = a ∧ x ∈ innerRegs (Need.lax g r h t)

/-- **(ENT-REG)**, the one clause of the registers of an entry at a soft label against the callee's need that
the gates use: every register of the entry's need is a register of the part of the callee's need at the node of
the label, or no register of the callee's need.  (At a node 0 the first is impossible.)  A CANDIDATE clause of
the class: from (ENT-SHAPE) and (ENT-DECOR) at the prefix 1 (`ShapeAt.regsE`); at another prefix it is
(ENT-OFF) on top.  Rows: `uGEntDecor`, `uGEntOff`, `uGEntZero` and the `uN` ones (H66, H67). -/
def RegsE (cn : Need) (node : Nat) (e : Need) : Prop :=
  ∀ y ∈ flattenNeed e, RegAt cn 1 node y ∨ y ∉ flattenNeed cn

/-- **(ENT-PATH) with (ENT-OFF)**: `PathE cn e pre`.  Along a prefix that is not 1 the need of the entry is
pairs whose half beside the way has no register of the callee's need `cn`; nothing or a `%this` whose register
is none of the callee's may end the way.  (The rows `uGEntPath` / `uNEntPath` of H67 say more: the half beside
the way is `%none`.  At a prefix 0, which no row is known to meet, both halves are asked to be free.) -/
def PathE (cn : Need) : Need → Nat → Prop
  | Need.pair a b, pre => pre = 1 ∨
      (pre = 0 ∧ (∀ y ∈ flattenNeed a, y ∉ flattenNeed cn) ∧ ∀ y ∈ flattenNeed b, y ∉ flattenNeed cn) ∨
      (pre ≠ 0 ∧ pre ≠ 1 ∧
        ((cap pre = 2 ∧ (∀ y ∈ flattenNeed b, y ∉ flattenNeed cn) ∧ PathE cn a (mas pre)) ∨
         (cap pre ≠ 2 ∧ (∀ y ∈ flattenNeed a, y ∉ flattenNeed cn) ∧ PathE cn b (mas pre))))
  | Need.none, _ => True
  | Need.this r, pre => pre = 1 ∨ r ∉ flattenNeed cn
  | Need.both _ _ _, pre => pre = 1
  | Need.lax _ _ _ _, pre => pre = 1

/-- **The clauses of an entry at a soft label against the need of its callee**: (ENT-SHAPE), which the class of
the round has (`ShapeQ`), (ENT-REG) and (ENT-PATH) with (ENT-OFF), which are rows of the harness. -/
structure EntR (cn : Need) (node : Nat) (e : Need) (pre : Nat) : Prop where
  shape : ShapeE cn node e pre
  regs : RegsE cn node e
  path : PathE cn e pre

/-- A step from an entry with the need `n` at the label `p` to an entry with the need `n'` at the label `p'`
keeps the three clauses, against every callee's need whose registers are below `N`. -/
def EntTr (N : Nat) (p : SoftPart) (n : Need) (p' : SoftPart) (n' : Need) : Prop :=
  ∀ cn, (∀ r ∈ flattenNeed cn, r < N) → EntR cn p.node n p.pre → EntR cn p'.node n' p'.pre

theorem EntTr.mono {N N' : Nat} {p p' : SoftPart} {n n' : Need} (h : N ≤ N') (hT : EntTr N' p n p' n') :
    EntTr N p n p' n' := fun cn hcn hE => hT cn (fun r hr => Nat.lt_of_lt_of_le (hcn r hr) h) hE

theorem PathE.one (cn e : Need) : PathE cn e 1 := by
  cases e <;> simp [PathE]

/-- A register of a need is a register of its part at its own node. -/
theorem RegAt.self (n : Need) (a y : Nat) (hy : y ∈ flattenNeed n) : RegAt n a a y := by
  cases n with
  | pair h t => rw [RegAt]; exact Or.inl ⟨rfl, hy⟩
  | both r h t => rw [RegAt]; exact Or.inl ⟨rfl, hy⟩
  | this r =>
    rw [RegAt]
    exact ⟨rfl, by simpa [flattenNeed] using hy⟩
  | none => simp [flattenNeed] at hy
  | lax g r h t => rw [RegAt]; exact ⟨rfl, hy⟩

/-- **The born entry meets the three clauses**: the callee's need itself, at the node 1 and the prefix 1. -/
theorem EntR.born (cn : Need) : EntR cn 1 cn 1 :=
  ⟨ShapeE.of_at (ShapeAt.self cn 1), fun y hy => Or.inl (RegAt.self cn 1 y hy), PathE.one cn cn⟩

/-- At a prefix 0 (ENT-PATH) with (ENT-OFF) says that no register of the entry is a register of the callee's
need. -/
theorem PathE.zero_off {cn e : Need} (hP : PathE cn e 0) : ∀ y ∈ flattenNeed e, y ∉ flattenNeed cn := by
  cases e with
  | pair a b =>
    rw [PathE] at hP
    rcases hP with h | ⟨_, ha, hb⟩ | ⟨h, _⟩
    · omega
    · intro y hy
      rcases List.mem_append.1 (show y ∈ flattenNeed a ++ flattenNeed b from hy) with h | h
      · exact ha y h
      · exact hb y h
    · exact absurd rfl h
  | none => intro y hy; simp [flattenNeed] at hy
  | this r =>
    rw [PathE] at hP
    rcases hP with h | h
    · omega
    · intro y hy
      have hyr : y = r := by simpa [flattenNeed] using hy
      subst hyr; exact h
  | both r h t => rw [PathE] at hP; omega
  | lax g r h t => rw [PathE] at hP; omega

end Formalization.SkaModel.RunSpec
