import proofs.Sound.Optimizer.OptTrimSim
import proofs.Sound.Optimizer.OptTrimBr
import proofs.Sound.Optimizer.OptAliasStatic
import proofs.Sound.Optimizer.OptAliasSSAOnce
import proofs.Sound.Optimizer.OptAliasPlain
import proofs.Sound.Optimizer.OptAliasPlainDriver

/-!
# A decision of the bracket up to a set of keys

`TrimBrE E bl K` (`proofs/Sound/Optimizer/OptTrim.lean`) asks for a stack of open frames at every reachable block.  Here the
stacks are COMPUTED along `topo`, and the computation is shown sound:

* `brJmps`: the stack behind a body handed to every jump target: a target that has a stack must have this one, a
  target that has none gets it.
* `brCheckGo`, **`brCheck E bl topo`**: the blocks in the order of `topo`, the stack of block `0` empty; a block
  that has no stack when its turn comes is not reached and is skipped.
* **`brCheck_sound : TopoOK bl topo → brCheck E bl topo = true → ∃ K, TrimBrE E bl K`**.

What it is for: the trim step keeps the code under `∃ K, TrimBrE (keptW ..) bl K`, the bracket up to the keys the pass itself keeps.  No static invariant of the blocks that
`+alias` keeps gives that bracket, so the bracket has to be DECIDED where it
is used: as a row on recorded code, or by the pass itself (a change of the compiler that is not made here; this
file models no Hoon).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Opt

open Nock

variable {Map : Type → Type} [HoonMap Map] [MapKeys Map]

/-- The stacks found so far: none at a block not reached yet. -/
abbrev Stk := Nat → Option (List (Option TKey))

/-- The stack `g` behind a body, handed to the targets of its jumps. -/
def brJmps (g : List (Option TKey)) : List Jmp → Stk → Option Stk
  | [], stk => some stk
  | j :: js, stk =>
    match stk j.there with
    | some h => if h = g then brJmps g js stk else none
    | none => brJmps g js (updA stk j.there (some g))

/-- The blocks of `topo` in order. -/
def brCheckGo (E : TKey → Bool) (bl : Map Blob) : List Nat → Stk → Bool
  | [], _ => true
  | o :: topo, stk =>
    match stk o with
    | none => brCheckGo E bl topo stk
    | some g =>
      match HoonMap.get bl o with
      | none => false
      | some b =>
        match brBody g (b.body.map (eraseOp E)) with
        | none => false
        | some g' =>
          match brJmps g' (getJmps b.fin) stk with
          | none => false
          | some stk' => brCheckGo E bl topo stk'

/-- **The decision**: the stack of block `0` is empty. -/
def brCheck (E : TKey → Bool) (bl : Map Blob) (topo : List Nat) : Bool :=
  brCheckGo E bl topo (updA (fun _ => none) 0 (some []))

/-- What `brJmps` returns: every target has the stack, a stack that was there stays, and nothing changes away
from the targets. -/
theorem brJmps_spec {g : List (Option TKey)} : ∀ (js : List Jmp) (stk stk' : Stk), brJmps g js stk = some stk' →
    (∀ j ∈ js, stk' j.there = some g) ∧ (∀ x h, stk x = some h → stk' x = some h) ∧
      (∀ x, (∀ j ∈ js, j.there ≠ x) → stk' x = stk x)
  | [], stk, stk', h => by
    simp only [brJmps, Option.some.injEq] at h
    subst h
    exact ⟨fun _ hj => absurd hj List.not_mem_nil, fun _ _ h => h, fun _ _ => rfl⟩
  | j :: js, stk, stk', h => by
    simp only [brJmps] at h
    cases hs : stk j.there with
    | some h0 =>
      rw [hs] at h
      simp only at h
      by_cases e : h0 = g
      · rw [ite_eq_left e] at h
        subst e
        obtain ⟨a, b, c⟩ := brJmps_spec js stk stk' h
        refine ⟨fun j' hj' => ?_, b, fun x hx => c x (fun j' hj' => hx j' (List.mem_cons_of_mem _ hj'))⟩
        rcases List.mem_cons.mp hj' with rfl | hj'
        · exact b _ _ hs
        · exact a j' hj'
      · rw [ite_eq_right e] at h
        cases h
    | none =>
      rw [hs] at h
      simp only at h
      obtain ⟨a, b, c⟩ := brJmps_spec js _ stk' h
      refine ⟨fun j' hj' => ?_, fun x h1 hx => ?_, fun x hx => ?_⟩
      · rcases List.mem_cons.mp hj' with rfl | hj'
        · exact b _ g (by simp [updA])
        · exact a j' hj'
      · apply b
        by_cases e : x = j.there
        · subst e; rw [hs] at hx; cases hx
        · simp only [updA, ite_eq_right e]; exact hx
      · rw [c x (fun j' hj' => hx j' (List.mem_cons_of_mem _ hj'))]
        have e : x ≠ j.there := fun e => hx j List.mem_cons_self e.symm
        simp only [updA, ite_eq_right e]

/-- The invariant of the walk of the check: the blocks done so far (`pre`) that have a stack are bracketed at the
stacks found so far. -/
def ChkInv (E : TKey → Bool) (bl : Map Blob) (pre : List Nat) (stk : Stk) : Prop :=
  stk 0 = some [] ∧ ∀ q ∈ pre, ∀ b g, HoonMap.get bl q = some b → stk q = some g →
    ∃ g', brBody g (b.body.map (eraseOp E)) = some g' ∧ ∀ j ∈ getJmps b.fin, stk j.there = some g'

/-- A jump of a block of `topo` goes to a block behind it: not to the blocks up to it. -/
theorem fwd_notMem {bl : Map Blob} {pre rest : List Nat} {o : Nat} (ht : TopoOK bl (pre ++ o :: rest)) {b : Blob}
    {j : Jmp} (hb : HoonMap.get bl o = some b) (hj : j ∈ getJmps b.fin) : j.there ∉ pre ++ [o] := by
  have hnd : (pre ++ o :: rest).Nodup := ht.1
  have hop : o ∉ pre := fun h' => (List.nodup_append.mp hnd).2.2 o h' o List.mem_cons_self rfl
  have hlt := (awi_fwd ht (List.mem_append_right _ List.mem_cons_self) hb hj).2
  rw [idxOf_pre hop] at hlt
  intro hm
  rcases List.mem_append.mp hm with hm | hm
  · have h1 : (pre ++ o :: rest).idxOf j.there < pre.length := by
      rw [List.idxOf_append, ite_eq_left hm]; exact List.idxOf_lt_length_of_mem hm
    omega
  · simp only [List.mem_singleton] at hm
    rw [hm, idxOf_pre hop] at hlt
    omega

/-- The walk of the check keeps `ChkInv` up to the whole of `topo`. -/
theorem brCheckGo_inv {E : TKey → Bool} {bl : Map Blob} {topo : List Nat} (ht : TopoOK bl topo) :
    ∀ (rest pre : List Nat) (stk : Stk), topo = pre ++ rest → ChkInv E bl pre stk →
      brCheckGo E bl rest stk = true → ∃ stk', ChkInv E bl topo stk'
  | [], pre, stk, he, hI, _ => ⟨stk, by rw [he, List.append_nil]; exact hI⟩
  | o :: rest, pre, stk, he, hI, h => by
    have he' : topo = (pre ++ [o]) ++ rest := by rw [he]; simp
    simp only [brCheckGo] at h
    cases hs : stk o with
    | none =>
      rw [hs] at h
      simp only at h
      refine brCheckGo_inv ht rest (pre ++ [o]) stk he' ⟨hI.1, fun q hq b g hb hg => ?_⟩ h
      rcases List.mem_append.mp hq with hq | hq
      · exact hI.2 q hq b g hb hg
      · simp only [List.mem_singleton] at hq
        subst hq
        rw [hs] at hg; cases hg
    | some g =>
      rw [hs] at h
      simp only at h
      cases hb : HoonMap.get bl o with
      | none => rw [hb] at h; simp at h
      | some b =>
        rw [hb] at h
        simp only at h
        cases hg : brBody g (b.body.map (eraseOp E)) with
        | none => rw [hg] at h; simp at h
        | some g' =>
          rw [hg] at h
          simp only at h
          cases hj : brJmps g' (getJmps b.fin) stk with
          | none => rw [hj] at h; simp at h
          | some stk' =>
            rw [hj] at h
            simp only at h
            obtain ⟨ja, jb, jc⟩ := brJmps_spec _ _ _ hj
            have hfw : ∀ j ∈ getJmps b.fin, j.there ∉ pre ++ [o] := fun j hj' =>
              fwd_notMem (he ▸ ht) hb hj'
            refine brCheckGo_inv ht rest (pre ++ [o]) stk' he' ⟨jb 0 [] hI.1, fun q hq b2 g2 hb2 hg2 => ?_⟩ h
            have hq' : stk' q = stk q := jc q (fun j hj' e => hfw j hj' (e ▸ hq))
            rw [hq'] at hg2
            rcases List.mem_append.mp hq with hq1 | hq1
            · obtain ⟨g3, h3, h4⟩ := hI.2 q hq1 b2 g2 hb2 hg2
              exact ⟨g3, h3, fun j hj' => jb _ _ (h4 j hj')⟩
            · simp only [List.mem_singleton] at hq1
              subst hq1
              rw [hb] at hb2; cases hb2
              rw [hs] at hg2; cases hg2
              exact ⟨g', hg, ja⟩

/-- **The decision is sound**: on a good `topo`, a check that passes gives the stacks of `TrimBrE`. -/
theorem brCheck_sound {E : TKey → Bool} {bl : Map Blob} {topo : List Nat} (ht : TopoOK bl topo)
    (h : brCheck E bl topo = true) : ∃ K, TrimBrE E bl K := by
  obtain ⟨stk, h0, hI⟩ := brCheckGo_inv ht topo [] _ rfl
    ⟨by simp [updA], fun q hq => absurd hq List.not_mem_nil⟩ h
  have hR : ∀ o, Reach bl o → ∃ g, stk o = some g := by
    intro o ho
    induction ho with
    | zero => exact ⟨[], h0⟩
    | @jump q b j hq hb hj ih =>
      obtain ⟨g, hg⟩ := ih
      obtain ⟨g', -, h2⟩ := hI q (ht.2.2.2.1 q hq) b g hb hg
      exact ⟨g', h2 j hj⟩
  refine ⟨fun o => (stk o).getD [], by simp [h0], fun o b ho hb => ?_⟩
  obtain ⟨g, hg⟩ := hR o ho
  obtain ⟨g', h1, h2⟩ := hI o (ht.2.2.2.1 o ho) b g hb hg
  refine ⟨g', by simp only [hg, Option.getD_some]; exact h1, fun j hj => by simp [h2 j hj]⟩

end Opt
end SkaModel
end Formalization
