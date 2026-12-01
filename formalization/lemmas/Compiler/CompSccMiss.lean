import lemmas.Compiler.CompSccOne
import lemmas.Compiler.PokeLinkDire

/-!
# `+compile-scc` crashes at a bell that is not a key of `code` (track P, README Gaps 23)

The analogue of `CompUnaryMiss.lean` for the n-ary compile, on the set `[b ~ ~]` that `+scc-of`
returns at a bell with no entry in `calls` (so at every bell that is no key of `code`):

* `inl_gate_nokey`: `+inlined` crashes where `inl.cache` and `code` both miss the bell (its
  `nomm:(~(got by code.long-ska) b)`, `got_gate_nil`);
* `mem_gate_inl_none`: the gate `member` crashes when `+inlined` does (on a bell whose `less` is
  an atom the `?>  ?=(^ less.b)` crashes before it);
* `csi_one_nokey`: `+compile-scc-in` on `[b ~ ~]` crashes where `nary.cache`, `calls`,
  `inl.cache` and `code` all miss `b` (`csi_to_final`, `csi_kids_nocalls`, `csi_final_one_none`);
* **`cscG_one_nokey`**: so does the gate `+compile-scc` (`cscG_iff`).
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Ana SkaModel.Bake SkaModel.Comp SkaModel.PokeM

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- **`+inlined` crashes at a miss of `inl.cache` and of `code`**: the miss branch reads
`nomm:(~(got by code.long-ska) b)`. -/
theorem inl_gate_nokey (B CODE LSR JH C1 C2 C3 INL SURE : Noun)
    (hinl : getF mugF B INL = some (A 0)) (hgot : getF mugF B CODE = some (A 0)) :
    nock (C inlBody (C (C B (C (C CODE LSR) (C JH (cacheN C1 C2 C3 INL SURE)))) compK)) inlBody = none := by
  have hL := compK_layer2
  have hg := get_gate (mug := mugF) layer2 ⟨someIn_layer2, gorIn_morIn_layer2.1⟩ B INL (A 0) hinl
  have hgt := got_gate_nil layer2 ⟨need.arm_at, someIn_layer2, gorIn_morIn_layer2.1⟩ B CODE hgot
  rw [inlBody_eq]
  conv => { lhs; arg 2; unfold inlBodyN }
  unfold cacheN at *
  generalize compK = KC at hL ⊢
  simp [nock_exec, hL, inlGet, inlMiss, inlInner, inlGot, inlHot, by.arm_at, by_arm, by.get.arm_at,
    get_arm, hg, by.got.arm_at, got_arm, hgt]

/-- **The gate `member` crashes when `+inlined` does**, at any mode's `%done` pass: on a bell
`[[c d] f]` it calls `+inlined` right after the door `comp`; on any other noun the
`?>  ?=(^ less.b)` (or the fragment of the sample) crashes. -/
theorem mem_gate_inl_none (B KEEP ML TOP CACHE DN KIDS ML0 CB SCC LONG JH CACHE0 : Noun)
    (hinl : nock (C inlBody (C (C B (C LONG (C JH CACHE))) compK)) inlBody = none) :
    nock (C memBody (C (memSam B (A 0x656e6f64) KEEP ML TOP CACHE) (memCtx DN KIDS ML0 CB SCC LONG JH CACHE0)))
        memBody = none := by
  have hia := inl_at
  have hca := cu_comp_at
  conv => { lhs; arg 2; unfold memBody }
  simp only [memSam, memCtx]
  generalize compK = KC at hia hca hinl ⊢
  rcases B with a | ⟨a | ⟨c, d⟩, f⟩
  · simp [nock_exec, memComp, memR1, memInl, memR2, hia, hca, cu_cg_slam, inlHint, eqCode_self]
  · simp [nock_exec, memComp, memR1, memInl, memR2, hia, hca, cu_cg_slam, inlHint, eqCode_self]
  · simp [nock_exec, memComp, memR1, memInl, memR2, hia, hca, cu_cg_slam, hinl, inlHint, eqCode_self]

/-- **`+compile-scc-in` on `[b ~ ~]` crashes at a bell that is no key**: `nary.cache` misses it
(the cache test fails), `calls` has no callee of it (`kids` is `[[b ~] ~ ~]`, `done` is `&`), so
`final` slams `member` once, whose `+inlined` misses `inl.cache` and crashes on `code`. -/
theorem csi_one_nokey (b CODE JETS CALLS JH NARY C2 C3 INL SURE : Noun)
    (hnary : getF mugF b NARY = some (A 0)) (hc : NoCalls b CALLS)
    (hinl : getF mugF b INL = some (A 0)) (hgot : getF mugF b CODE = some (A 0)) :
    nock (C csiBody (C (csiSam (setOne b) (C CODE (C JETS CALLS)) JH (cacheN NARY C2 C3 INL SURE)) compK)) csiBody
      = none := by
  have h := csi_to_final b (C CODE (C JETS CALLS)) JH NARY (C C2 (C C3 (C INL SURE))) (kidsOne b) hnary
    (csi_kids_nocalls b CODE JETS CALLS JH _ hc) (ju_has_kids b)
  unfold cacheN
  rw [h]
  exact csi_final_one_none _ _ _ _ _ _ _ _
    (mem_gate_inl_none _ _ _ _ _ _ _ _ _ _ _ _ _
      (inl_gate_nokey b CODE (C JETS CALLS) JH NARY C2 C3 INL SURE hinl hgot))

/-- **The gate `+compile-scc` on `[b ~ ~]` crashes at a bell that is no key** (`cscG_iff`). -/
theorem cscG_one_nokey (b CODE JETS CALLS JH NARY C2 C3 INL SURE : Noun)
    (hnary : getF mugF b NARY = some (A 0)) (hc : NoCalls b CALLS)
    (hinl : getF mugF b INL = some (A 0)) (hgot : getF mugF b CODE = some (A 0)) :
    cscG (cscSam (setOne b) CODE (C JETS CALLS) JH (cacheN NARY C2 C3 INL SURE)) = none := by
  cases e : cscG (cscSam (setOne b) CODE (C JETS CALLS) JH (cacheN NARY C2 C3 INL SURE)) with
  | none => rfl
  | some y =>
    rw [cscG_iff, csi_one_nokey b CODE JETS CALLS JH NARY C2 C3 INL SURE hnary hc hinl hgot] at e
    cases e

end Compiler
end Formalization
