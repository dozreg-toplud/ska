import lemmas.RunS.RunVwCopy

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The moves of one `+copy-need-make-ops` in front of a block that nothing jumps to (track W, run six, 2026-12-24)

`+lerf` (Hoon 4896; models `lerf`, `lerfS`) ends with `copyNeed nex.laz.sure.ned l []` and `addOps o ops`: the
moves of the merge of the goal's sure need with the one need `l` of the entries go in front of the hop block
`o`, which nothing jumps to.  `VwG.copyNeedFront` is the three view clauses of that step: the side before is the
registers of the two needs at `o`, the side behind the registers of the merged need at `o`; no entry.

It is stated over `GenSf` with any soft calls and labels (they are kept), from `CopyOut` (`copyNeed_sem`,
`RunCopyNeed.lean`), so that the model without soft labels and the model with them both read it.  The proof is
`FrontE` (`RunVwGate2.lean`) and `VwG.ofFront2`, as in `VwG.copy`.

`#print axioms` at the end.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxRecDepth 8000

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs)
open Lazy

set_option maxHeartbeats 800000 in
/-- **The moves of `+copy-need-make-ops` of the needs `a` and `b`, put in front of the block `o`** that no
block jumps to and that is no block of a bond: the registers of `a` and `b` (no proxies) are met at `o` out of
the registers of the merged need `n`. -/
theorem VwG.copyNeedFront {s s' : GenSf TM} {a b n : Need} {K : List Pole} {g4 : Gen TM} {o : Nat}
    (hok : StOK s) (C : CopyOut s.g g4 a b n K) (ha : addOps o K g4 = some ((), s'.g))
    (hso : s'.soft = s.soft) (hsp : s'.sofp = s.sofp)
    (hnc : ∀ x, x ∈ flattenNeed a ∨ x ∈ flattenNeed b → HoonMap.get s.g.cond x = none)
    (hnj : ∀ y b0, HoonMap.get s.g.blocks y = some b0 → o ∉ finTargets b0.fin)
    (hst : HoonMap.get s.soft o = none) :
    VwG s s' [] o (flattenNeed a ++ flattenNeed b) [] o (flattenNeed n) := by
  have hd4 : g4.drop = false := by rw [C.rest]; exact hok.nodrop
  have P := prep_addOps g4 s'.g o K hd4 ha
  have hb4 : g4.blocks = s.g.blocks := by rw [C.rest]
  have hc4 : g4.cond = s.g.cond := by rw [C.rest]
  have hc5 : s'.g.cond = s.g.cond := (congrArg Gen.cond P.rest).trans hc4
  have hblk : ∀ y, HoonMap.get s'.g.blocks y = (HoonMap.get s.g.blocks y).map fun b0 =>
      (⟨b0.par, (fun z => if z = o then K else []) y ++ b0.body, b0.fin⟩ : Blob) := fun y => by
    rw [P.blocks y, hb4]
  -- the registers named by the ops are no proxies
  have hnp : ∀ x, (x ∈ flattenNeed a ∨ x ∈ flattenNeed b ∨ (s.g.re ≤ x ∧ x < g4.re)) →
      unproxy s.g.cond x = x := by
    intro x hx
    rcases hx with h | h | h
    · exact unproxy_fix (hnc x (Or.inl h))
    · exact unproxy_fix (hnc x (Or.inr h))
    · exact unproxy_ge hok h.1
  have hF : FrontE [] [] o (flattenNeed a ++ flattenNeed b) (flattenNeed n) s s' := by
    refine ⟨hso, hsp, hc5, fun x hx => by rw [hblk, hx]; rfl, fun x b0 hb0 => ?_, fun e _ => Iff.rfl,
      fun r hr => ?_⟩
    · by_cases hx : x = o
      · refine ⟨K, by rw [hblk, hb0]; simp only [if_pos hx]; rfl, ?_, fun _ ρ hρ => C.cov ρ (List.mem_append.1 hρ),
          fun ρ hρ => ?_, fun d hd => ?_, fun ρ hρ => ?_⟩
        · -- (READ): a move out of a register of the merged need, or an immediate
          intro i op ρ hi hρ
          obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? hi)
          refine Or.inl (Or.inl ?_)
          have hL := C.lop p hp
          cases p with
          | mov sr d =>
            have hL' : sr ∈ flattenNeed n ∧ d ∈ flattenNeed a ++ flattenNeed b := hL
            have h1 : ρ ∈ aliasReads (Pole.mov (unproxy s.g.cond sr) (unproxy s.g.cond d)) := hρ
            rw [rdMov h1, hnp sr (C.regs sr hL'.1)]
            exact hL'.1
          | imm v d =>
            have h1 : ρ ∈ aliasReads (Pole.imm v (unproxy s.g.cond d)) := hρ
            rw [rdImm] at h1; cases h1
          | _ => exact False.elim hL
        · unfold EntsAt at hρ
          obtain ⟨e, he, _⟩ := hρ
          cases he
        · have hm := lop_dst C.lop d hd
          exact ⟨Or.inr (Or.inl ⟨hx, hm⟩),
            hnp d ((List.mem_append.1 hm).elim Or.inl (fun h => Or.inr (Or.inl h)))⟩
        · unfold EntsAt at hρ
          obtain ⟨e, he, _⟩ := hρ
          cases he
      · refine ⟨[], by rw [hblk, hb0]; simp only [if_neg hx]; rfl, RdOps.nil _, fun h => absurd h hx,
          fun ρ hρ => ?_, fun d hd => (by cases hd), fun ρ hρ => ?_⟩
        · unfold EntsAt at hρ
          obtain ⟨e, he, _⟩ := hρ
          cases he
        · unfold EntsAt at hρ
          obtain ⟨e, he, _⟩ := hρ
          cases he
    · rcases C.regs r hr with h | h | h
      · exact Or.inr (List.mem_append_left _ h)
      · exact Or.inr (List.mem_append_right _ h)
      · exact Or.inl h.1
  exact VwG.ofFront2 hF
    (fun k b0 hb0 => by
      cases hp : HoonMap.get s.sofp k with
      | none => rfl
      | some p => rw [(hok.soft.lab k p hp).2] at hb0; cases hb0)
    (StOK.vargs hok)
    (fun c e y hc hy => unproxy_lt hok (hok.soft.req c e hc y hy).1)
    (fun F _ c e y hc _ _ hg => by
      have e0 := gFrom_noJmp hnj hg rfl
      rw [e0, hst] at hc; cases hc)
    hnj hst hok.sofp

end Formalization.SkaModel.Total

#print axioms Formalization.SkaModel.Total.VwG.copyNeedFront
