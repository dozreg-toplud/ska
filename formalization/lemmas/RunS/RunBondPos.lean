import lemmas.RunS.RunSoftShape

/-!
# (BOND-POS): fact (F) of the recorded requests, by position in the callee's need (track RN1, Fable 5.2,
thirty-third run, 2026-12-21)

Fact (F) of a recorded request (`ReqFree` of `RunSoftTries.lean`, the field `rfree` of `S1Rest`) says that no op
of the body of the block of the bond names a register of the need of a try of the request.  It speaks of the cut
of the request.  This file states the same by POSITION in the callee's need, which is what the gates of a soft
call can keep, and proves that (F) follows:

* `BelowAt cn a node x`: the register `x` stands strictly below the top of the part of the callee's need `cn`
  at the node `node` (the walk of `ShapeAt`, from the axis `a`);
* `ShapeAt.belowAt`, `shape_triesAt`: a register of the need of a try of a need of (ENT-SHAPE) at a node stands
  strictly below the top of the callee's need at that node, and the node is not 0;
* **(BOND-POS)**, `BondPos s`: no op of the body of the block of the bond of an open call names a register that
  stands strictly below the top of the callee's need at the node of a recorded request of the call, or at the
  node of a soft label of the call (a node 0 is no part of the callee's subject and is left out);
* **`reqFree_of_bondPos`**: (BOND-POS) and (REQ-SHAPE) give (F) of every recorded request.

(BOND-POS) is NOT proved of `+run` here: it is a candidate clause, EXECUTED as the rows `s7BondPosR` (the nodes
of the recorded requests) and `s7BondPosL` (the nodes of the soft labels) of the harness H66
(`relink/h66/mkh66.py`); the counts are in section 4.89 of the report.  The clause over the labels is what an
induction over the gates needs: a request is recorded at the node of a label that is retired (or under it), so
the half over the requests alone is not kept by a step.  Why it is kept, read and not proved: a gate puts into
the bond only ops that name the register at the top of an entry at a label of the call and the registers at the
tops of its halves (`con` of a split), or the registers of the known leaves of the entry (`imm` of `+mede`);
by (ENT-SHAPE) each is the register at the top of the callee's need at a node at or under the node of the label,
or no register of the callee's need at all (row `uGEntDecor` / `uNEntDecor` of H66); the callee's need names no
register twice (`CallShape.nodup`), and the nodes of the other labels and of the recorded requests are apart
from the node of the label ((NODES), (LAB-REQ) of `ReqN`).
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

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

/-- A register strictly below the top of a need that is a need with its top decorated is strictly below the
top of that need. -/
theorem RootR.innerR {n e : Need} (h : RootR n e) : ∀ x ∈ innerRegs e, x ∈ innerRegs n := by
  rcases h with rfl | ⟨_, r, rfl⟩ | ⟨h, t, r, rfl, rfl⟩
  · exact fun x hx => hx
  · intro x hx; cases hx
  · intro x hx; exact hx

/-- A register strictly below the top of a need of (ENT-SHAPE) at a node stands strictly below the top of the
callee's need at the node. -/
theorem ShapeAt.belowAt : ∀ (cn : Need) (a node : Nat) (e : Need), ShapeAt cn a node e →
    ∀ x ∈ innerRegs e, BelowAt cn a node x
  | Need.pair h t, a, node, e, hs, x, hx => by
    rw [ShapeAt] at hs; rw [BelowAt]
    rcases hs with ⟨ha, hr⟩ | ⟨ha, ⟨hu, h1⟩ | ⟨hu, h1⟩⟩
    · exact Or.inl ⟨ha, hr.innerR x hx⟩
    · exact Or.inr ⟨ha, Or.inl ⟨hu, ShapeAt.belowAt h _ _ _ h1 x hx⟩⟩
    · exact Or.inr ⟨ha, Or.inr ⟨hu, ShapeAt.belowAt t _ _ _ h1 x hx⟩⟩
  | Need.both r h t, a, node, e, hs, x, hx => by
    rw [ShapeAt] at hs; rw [BelowAt]
    rcases hs with ⟨ha, hr⟩ | ⟨ha, ⟨hu, h1⟩ | ⟨hu, h1⟩⟩
    · exact Or.inl ⟨ha, hr.innerR x hx⟩
    · exact Or.inr ⟨ha, Or.inl ⟨hu, ShapeAt.belowAt h _ _ _ h1 x hx⟩⟩
    · exact Or.inr ⟨ha, Or.inr ⟨hu, ShapeAt.belowAt t _ _ _ h1 x hx⟩⟩
  | Need.none, a, node, e, hs, x, hx => by
    rw [ShapeAt] at hs
    rcases hs with ⟨_, hr⟩ | ⟨_, hr⟩ <;> cases hr.innerR x hx
  | Need.this r, a, node, e, hs, x, hx => by
    rw [ShapeAt] at hs
    rcases hs with ⟨_, hr⟩ | ⟨_, hr⟩ <;> cases hr.innerR x hx
  | Need.lax g r h t, a, node, e, hs, x, hx => by
    rw [ShapeAt] at hs; rw [BelowAt]
    rcases hs with ⟨ha, hr⟩ | ⟨_, hr⟩
    · exact ⟨ha, hr.innerR x hx⟩
    · cases hr.innerR x hx

/-- **Every register of the need of a try of a need of (ENT-SHAPE) stands strictly below the top of the
callee's need at the node, and the node is not 0** (`shape_tries` by position). -/
theorem shape_triesAt (sur : NeedOrd) (k : Sock) (cn : Need) (node : Nat) :
    ∀ (e : Need) (pre : Nat), ShapeE cn node e pre →
    ∀ x ∈ triesRegs (cutTops sur k e node pre), node ≠ 0 ∧ BelowAt cn 1 node x
  | Need.none, pre, _, x, hx => by rw [cutTops] at hx; cases hx
  | Need.lax _ _ _ _, pre, _, x, hx => by rw [cutTops] at hx; cases hx
  | Need.this r, pre, _, x, hx => by
    by_cases h1 : pre = 1
    · subst h1; rw [triesRegs_this] at hx; cases hx
    · rw [cutTops, if_neg (fun hc => h1 hc.2)] at hx; cases hx
  | Need.pair h t, pre, hs, x, hx => by
    by_cases hn : node = 0
    · subst hn; rw [cutTops_zero] at hx; cases hx
    rw [ShapeE] at hs
    rcases hs with rfl | rfl | ⟨rfl, hs⟩ | ⟨h1, hs⟩
    · exact absurd rfl hn
    · rw [cutTops, if_neg (fun hc => by cases hc.2.1), cutTops_pre sur k h t hn (by omega), if_pos rfl] at hx
      cases hx
    · exact ⟨hn, ShapeAt.belowAt cn 1 node _ hs x (tries_inner sur k _ _ x hx)⟩
    · rw [cutTops, if_neg (fun hc => h1 hc.2.1), cutTops_pre sur k h t hn h1] at hx
      by_cases h0 : pre = 0
      · rw [if_pos h0] at hx; cases hx
      · rw [if_neg h0] at hx
        rcases hs with ⟨hc, hs⟩ | ⟨hc, hs⟩
        · rw [if_pos hc] at hx; exact shape_triesAt sur k cn node h (mas pre) hs x hx
        · rw [if_neg hc] at hx; exact shape_triesAt sur k cn node t (mas pre) hs x hx
  | Need.both r h t, pre, hs, x, hx => by
    by_cases hn : node = 0
    · subst hn; rw [cutTops_zero] at hx; cases hx
    rw [ShapeE] at hs
    rcases hs with rfl | rfl | ⟨rfl, hs⟩ | ⟨h1, hs⟩
    · exact absurd rfl hn
    · rw [cutTops, if_neg (fun hc => by cases hc.2.1), cutTops_pre sur k h t hn (by omega), if_pos rfl] at hx
      cases hx
    · exact ⟨hn, ShapeAt.belowAt cn 1 node _ hs x (tries_inner sur k _ _ x hx)⟩
    · rw [cutTops, if_neg (fun hc => h1 hc.2.1), cutTops_pre sur k h t hn h1] at hx
      by_cases h0 : pre = 0
      · rw [if_pos h0] at hx; cases hx
      · rw [if_neg h0] at hx
        rcases hs with ⟨hc, hs⟩ | ⟨hc, hs⟩
        · rw [if_pos hc] at hx; exact shape_triesAt sur k cn node h (mas pre) hs x hx
        · rw [if_neg hc] at hx; exact shape_triesAt sur k cn node t (mas pre) hs x hx

/-- **(BOND-POS)**: no op of the body of the block of the bond of an open call names a register that stands
strictly below the top of the callee's need at the node of a recorded request of the call (first half), or at
the node of a soft label of the call (second half).  A node 0 is no part of the callee's subject and is left
out.  A CANDIDATE clause: executed (harness H66, rows `s7BondPosR`, `s7BondPosL`), not proved of `+run`. -/
def BondPos (s : GenSf TM) : Prop :=
  ∀ o c, HoonMap.get s.soft o = some c → ∀ bO, HoonMap.get s.g.blocks o = some bO →
    ∀ op ∈ bO.body, ∀ y ∈ Opt.poleRegs op,
      (∀ q ∈ c.req, q.2.2.1 ≠ 0 → ¬ BelowAt c.ned 1 q.2.2.1 y) ∧
      ∀ l p, HoonMap.get s.sofp l = some p → p.o = o → p.node ≠ 0 → ¬ BelowAt c.ned 1 p.node y

/-- **Fact (F) of every recorded request from (BOND-POS) and (REQ-SHAPE)**: the field `rfree` of `S1Rest`
(`lemmas/Fin/FinAdapt.lean`) at a state of (BOND-POS). -/
theorem reqFree_of_bondPos {s : GenSf TM} (hB : BondPos s) (hS : ReqShAll s) :
    ∀ o e, HoonMap.get s.soft o = some e → ∀ q ∈ e.req, ReqFree s o e q := by
  intro o e he q hq bO hbO op hop x hx hxt
  have h := shape_triesAt e.sur e.b.less e.ned q.2.2.1 q.2.1 q.2.2.2 (hS o e he q hq).1 x hxt
  exact (hB o e he bO hbO op hop x hx).1 q hq h.1 h.2

end Formalization.SkaModel.RunSpec
