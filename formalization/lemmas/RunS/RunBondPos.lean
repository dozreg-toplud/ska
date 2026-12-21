import lemmas.RunS.RunSoftShape
import lemmas.RunS.RunEntStep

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
Since the thirty-fourth run the pure theory that was written here (`BelowAt`, `TopAt`, `RegAt` and their algebra,
`EntR.split`, `softSplit_entR`, `softInto_entR`) is in `RunEntStep.lean`, upstream of the gate specs, and the clauses
`EntR` are in the class of entries (`EntQ` of `RunNext.lean`; `run_entR` of `RunSoftShape.lean`).
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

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
out.  Since the thirty-fourth run it reads the block in the OPEN code (`unpM`, the proxies read through), which
is what the frames of the law and the gate of `+lerf` speak of; a register of the callee's need is no proxy
(`CallShape.nprox`), so the raw block has the same fact (`BondPos.raw`).  Executed on the raw blocks: harness
H66, rows `s7BondPosR`, `s7BondPosL`. -/
def BondPos (s : GenSf TM) : Prop :=
  ∀ o c, HoonMap.get s.soft o = some c → ∀ bO, HoonMap.get (unpM s.g) o = some bO →
    ∀ op ∈ bO.body, ∀ y ∈ Opt.poleRegs op,
      (∀ q ∈ c.req, q.2.2.1 ≠ 0 → ¬ BelowAt c.ned 1 q.2.2.1 y) ∧
      ∀ l p, HoonMap.get s.sofp l = some p → p.o = o → p.node ≠ 0 → ¬ BelowAt c.ned 1 p.node y

/-- A state with no soft call open has (BOND-POS). -/
theorem BondPos.none {s : GenSf TM} (h : SoftNone s) : BondPos s :=
  fun o c hc => by rw [h o] at hc; cases hc

theorem under_one_all : ∀ n, 1 ≤ n → under 1 n := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro hn
    by_cases e : n = 1
    · subst e; exact under_refl 1
    · exact (under_iff (Nat.le_refl 1) n).2 (Or.inr ⟨by omega, ih (n / 2) (by omega) (by omega)⟩)

/-- **What a step owes to (BOND-POS)** (the frame that the gates of a soft call are to pay; used by no law
yet).  A step keeps (BOND-POS) when (1) every open call behind it is the open call at the same block before it,
with the same callee's need, and each of its recorded requests is an old one or is at a node at or under the
node of an old soft label of the call (`Sub`); (2) every soft label behind it names the call of an old soft
label, at a node at or under the node of that label; (3) the body of the block of the bond of every open call
is the old body with ops in front, and each of these ops names only registers that stand strictly below the top
at no node of a recorded request and of a soft label of the call in the state behind. -/
theorem BondPos.step {s s' : GenSf TM} (h : BondPos s)
    (hso : ∀ o c', HoonMap.get s'.soft o = some c' → ∃ c, HoonMap.get s.soft o = some c ∧ c'.ned = c.ned ∧
      ∀ q ∈ c'.req, q ∈ c.req ∨ ∃ l p, HoonMap.get s.sofp l = some p ∧ p.o = o ∧ Sub p.node q.2.2.1)
    (hsp : ∀ l' p', HoonMap.get s'.sofp l' = some p' → ∃ l p, HoonMap.get s.sofp l = some p ∧ p'.o = p.o ∧
      Sub p.node p'.node)
    (hbl : ∀ o c', HoonMap.get s'.soft o = some c' → ∀ b', HoonMap.get (unpM s'.g) o = some b' →
      ∃ b K, HoonMap.get (unpM s.g) o = some b ∧ b'.body = K ++ b.body ∧
        ∀ op ∈ K, ∀ y ∈ Opt.poleRegs op,
          (∀ q ∈ c'.req, q.2.2.1 ≠ 0 → ¬ BelowAt c'.ned 1 q.2.2.1 y) ∧
          ∀ l p, HoonMap.get s'.sofp l = some p → p.o = o → p.node ≠ 0 → ¬ BelowAt c'.ned 1 p.node y) :
    BondPos s' := by
  intro o c' hc' b' hb' op hop y hy
  obtain ⟨c, hc, hned, hreq⟩ := hso o c' hc'
  obtain ⟨b, K, hb, hbody, hK⟩ := hbl o c' hc' b' hb'
  rw [hbody] at hop
  rcases List.mem_append.1 hop with hop | hop
  · exact hK op hop y hy
  · have h0 := h o c hc b hb op hop y hy
    have up : ∀ (l : Nat) (p : SoftPart) (m : Nat), HoonMap.get s.sofp l = some p → p.o = o → Sub p.node m →
        m ≠ 0 → ¬ BelowAt c.ned 1 m y := by
      intro l p m hp hpo hsub hm hbel
      rcases hsub with e | ⟨hp0, hu⟩
      · exact hm e
      · exact h0.2 l p hp hpo hp0
          (BelowAt.up c.ned 1 p.node m y (Nat.le_refl 1) (under_one_all _ (by omega)) hu hbel)
    refine ⟨fun q hq hq0 hbel => ?_, fun l' p' hp' ho' hn0 hbel => ?_⟩
    · rw [hned] at hbel
      rcases hreq q hq with hq' | ⟨l, p, hp, hpo, hsub⟩
      · exact h0.1 q hq' hq0 hbel
      · exact up l p _ hp hpo hsub hq0 hbel
    · rw [hned] at hbel
      obtain ⟨l, p, hp, hpo, hsub⟩ := hsp l' p' hp'
      exact up l p _ hp (by rw [← hpo]; exact ho') hsub hn0 hbel


/-- **`BondPos.step` from the raw blocks**: the same frame, with the block of the bond read in `blocks.gen`.
The proxies below the old `re-gen` are the same, and no register of the ops put in front is a proxy behind. -/
theorem BondPos.stepRaw {s s' : GenSf TM} (h : BondPos s) (hok : StOK s)
    (hcd : ∀ k, k < s.g.re → HoonMap.get s'.g.cond k = HoonMap.get s.g.cond k)
    (hso : ∀ o c', HoonMap.get s'.soft o = some c' → ∃ c, HoonMap.get s.soft o = some c ∧ c'.ned = c.ned ∧
      ∀ q ∈ c'.req, q ∈ c.req ∨ ∃ l p, HoonMap.get s.sofp l = some p ∧ p.o = o ∧ Sub p.node q.2.2.1)
    (hsp : ∀ l' p', HoonMap.get s'.sofp l' = some p' → ∃ l p, HoonMap.get s.sofp l = some p ∧ p'.o = p.o ∧
      Sub p.node p'.node)
    (hbl : ∀ o c', HoonMap.get s'.soft o = some c' → ∀ b', HoonMap.get s'.g.blocks o = some b' →
      ∃ b K, HoonMap.get s.g.blocks o = some b ∧ b'.body = K ++ b.body ∧
        ∀ op ∈ K, ∀ y ∈ Opt.poleRegs op, HoonMap.get s'.g.cond y = Option.none ∧
          (∀ q ∈ c'.req, q.2.2.1 ≠ 0 → ¬ BelowAt c'.ned 1 q.2.2.1 y) ∧
          ∀ l p, HoonMap.get s'.sofp l = some p → p.o = o → p.node ≠ 0 → ¬ BelowAt c'.ned 1 p.node y) :
    BondPos s' := by
  refine h.step hso hsp (fun o c' hc' bu' hbu' => ?_)
  rw [get_unpM] at hbu'
  obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.1 hbu'
  obtain ⟨b, K, hb, hbody, hK⟩ := hbl o c' hc' b' hb'
  refine ⟨renBlob (unproxy s.g.cond) b, K, by rw [get_unpM, hb]; rfl, ?_, fun op hop y hy => (hK op hop y hy).2⟩
  show b'.body.map (renPole (unproxy s'.g.cond)) = K ++ b.body.map (renPole (unproxy s.g.cond))
  rw [hbody, List.map_append]
  congr 1
  · refine (List.map_congr_left fun op hop => ?_).trans (List.map_id K)
    exact renPole_id _ op (fun y hy => unproxy_fix (hK op hop y hy).1)
  · refine List.map_congr_left fun op hop => renPole_congr _ _ op (fun y hy => ?_)
    have hy' : y < s.g.re := hok.uses o b hb y
      (List.mem_append_left _ (List.mem_flatMap.2 ⟨op, hop, hy⟩))
    unfold unproxy; rw [hcd y hy']

/-- **(BOND-POS) of the raw blocks**: a register strictly below a top of the callee's need is no proxy, so an op
of the raw block that names it names it in the open code. -/
theorem BondPos.raw {s : GenSf TM} (hB : BondPos s) (hok : StOK s) :
    ∀ o c, HoonMap.get s.soft o = some c → ∀ bO, HoonMap.get s.g.blocks o = some bO →
      ∀ op ∈ bO.body, ∀ y ∈ Opt.poleRegs op,
        (∀ q ∈ c.req, q.2.2.1 ≠ 0 → ¬ BelowAt c.ned 1 q.2.2.1 y) ∧
        ∀ l p, HoonMap.get s.sofp l = some p → p.o = o → p.node ≠ 0 → ¬ BelowAt c.ned 1 p.node y := by
  intro o c hc bO hbO op hop y hy
  have hfix : ∀ n, BelowAt c.ned 1 n y → unproxy s.g.cond y = y := fun n hbel =>
    unproxy_fix ((hok.dom.shape o c hc).nprox y (inner_sub c.ned y (BelowAt.inner c.ned 1 n y hbel)))
  have hU := hB o c hc (renBlob (unproxy s.g.cond) bO) (by rw [get_unpM, hbO]; rfl)
    (renPole (unproxy s.g.cond) op) (List.mem_map_of_mem hop)
  refine ⟨fun q hq hq0 hbel => ?_, fun l p hl hpo hp0 hbel => ?_⟩
  · exact (hU y (by rw [poleRegs_renPole]; exact List.mem_map.2 ⟨y, hy, hfix _ hbel⟩)).1 q hq hq0 hbel
  · exact (hU y (by rw [poleRegs_renPole]; exact List.mem_map.2 ⟨y, hy, hfix _ hbel⟩)).2 l p hl hpo hp0 hbel

/-- **Fact (F) of every recorded request from (BOND-POS) and (REQ-SHAPE)**: the field `rfree` of `S1Rest`
(`lemmas/Fin/FinAdapt.lean`) at a state of (BOND-POS). -/
theorem reqFree_of_bondPos {s : GenSf TM} (hB : BondPos s) (hok : StOK s) (hS : ReqShAll s) :
    ∀ o e, HoonMap.get s.soft o = some e → ∀ q ∈ e.req, ReqFree s o e q := by
  intro o e he q hq bO hbO op hop x hx hxt
  have h := shape_triesAt e.sur e.b.less e.ned q.2.2.1 q.2.1 q.2.2.2 (hS o e he q hq).1 x hxt
  exact (hB.raw hok o e he bO hbO op hop x hx).1 q hq h.1 h.2

end Formalization.SkaModel.RunSpec
