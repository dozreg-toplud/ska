import lemmas.Compiler.CompUnaryEnd
import lemmas.Compiler.CompMonoLink
import lemmas.Compiler.PokeLinkRestNew

/-!
# `+compile-unary` crashes at a bell that is not a key of `code` (track P, README Gaps 23)

The trap of `+compile-unary` (`CompUnaryTrap.lean`) runs `+compile-scc-in`, the `=^` of its
product, `+comp`, the `=|` and `=.` of `gen`, then `(~(run comp gen) & nomm:(~(got by
code.long-ska) func) [%done ~] ~ ~)`: the sample of `+run` reads `+got:by` of `code` at
`func`, and `+got:by` crashes on a key the map does not hold (`got_gate_nil`).  Whatever
`+compile-scc-in` does (crash, an atom, which the `=^` cannot split, or a cell), the trap
crashes there.

* `cu_entry_miss`: the entry of the run crashes at a miss of `code`;
* `cu_trap_miss`: so does the trap, whatever `+compile-scc-in` returns;
* `cu_gate_miss`: so does the gate, through `road-pure` (`cu_rp_iff`);
* **`compileUnaryP_key`**: the pill's `+compile-unary` read back returns only at a key of the
  code table (the leaf `DireKey` of `Glue/PokeOtherFast.lean`, checked on the real compiler:
  `tools/hoon/direkey.hoon`).
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Ana SkaModel.Bake SkaModel.Comp SkaModel.PokeM

/-- **The entry of the run crashes at a miss of `code`**: the sample of `+run` holds
`nomm:(~(got by code.long-ska) func)`. -/
theorem cu_entry_miss (FUNC SCC CODE LSR JH CACHE NM CA : Noun) (hgot : getF mugF FUNC CODE = some (A 0)) :
    nock (C (genNoun (genEntry : Gen (TreapMap mugF)) (cuRest CA))
        (C (C comp.door (C cuBunt (cuCtx FUNC SCC CODE LSR JH NM)))
          (cuS4 FUNC SCC CODE LSR JH CACHE NM CA))) cuEntry = none := by
  have hgc : NeedIn layer2 ∧ SomeIn layer2 ∧ GorIn mugF layer2 :=
    ⟨need.arm_at, someIn_layer2, gorIn_morIn_layer2.1⟩
  have hg := got_gate_nil layer2 hgc FUNC CODE hgot
  have hL := compK_layer2
  have hr := comp_run_at
  conv => { lhs; arg 2; unfold cuEntry }
  generalize genNoun (genEntry : Gen (TreapMap mugF)) (cuRest CA) = GN
  unfold cuS4 cuSam
  generalize cuCtx FUNC SCC CODE LSR JH NM = CTX
  generalize comp.door = Dr at hr ⊢
  simp [nock_exec, cuRunCall, cuRunSam, cuGot, hL, by.arm_at, by_arm, by.got.arm_at, got_arm, hg, hr,
    crArm, crB, crBat]

/-- **The trap of `+compile-unary` crashes at a miss of `code`**, whatever `+compile-scc-in`
returns. -/
theorem cu_trap_miss (FUNC SCC CODE LSR JH CACHE : Noun) (hgot : getF mugF FUNC CODE = some (A 0)) :
    nock (cuTC (cuSam FUNC SCC CODE LSR JH CACHE)) cuTrap = none := by
  cases hcsi : nock (cuTC (cuSam FUNC SCC CODE LSR JH CACHE)) cuCsi with
  | none =>
    conv => { lhs; arg 2; unfold cuTrap }
    unfold cuTC at hcsi ⊢
    simp [nock_exec, hcsi]
  | some P =>
    cases P with
    | atom x =>
      conv => { lhs; arg 2; unfold cuTrap }
      unfold cuTC at hcsi ⊢
      simp [nock_exec, hcsi]
    | cell NM CA =>
      rw [cu_trap_entry FUNC SCC CODE LSR JH CACHE NM CA hcsi]
      exact cu_entry_miss FUNC SCC CODE LSR JH CACHE NM CA hgot

/-- **The gate of `+compile-unary` crashes at a miss of `code`** (through `road-pure`). -/
theorem cu_gate_miss (FUNC SCC CODE LSR JH CACHE : Noun) (hgot : getF mugF FUNC CODE = some (A 0)) :
    nock (C cuGB (C (cuSam FUNC SCC CODE LSR JH CACHE) compK)) cuGB = none := by
  rw [cu_gate_rp]
  cases e : nock (C rpBat (C (cuTC (cuSam FUNC SCC CODE LSR JH CACHE)) rpCtx)) rpBat with
  | none => rfl
  | some y =>
    have h := (cu_rp_iff _ y).1 e
    have hk : nock (cuTC (cuSam FUNC SCC CODE LSR JH CACHE)) rpK
        = nock (cuTC (cuSam FUNC SCC CODE LSR JH CACHE)) cuTrap := by
      unfold cuTC
      simp [rpK, nock_exec]
    rw [hk, cu_trap_miss FUNC SCC CODE LSR JH CACHE hgot] at h
    cases h

/-- **`+compile-unary` returns only at a key of `code`**: the pill's gate read back
(`compileUnaryP`) is `none` at a bell the code table does not hold. -/
theorem compileUnaryP_key (fl : Flags) (b : Bell) (sc : FinMap Bell Unit) (L : LongB FinMap) (j h : Noun)
    (c : Cache FinMap (TreapMap mugF) (Noun × Noun))
    (r : (Straight (TreapMap mugF) × FinMap Bell (Straight (TreapMap mugF))) × Cache FinMap (TreapMap mugF) (Noun × Noun))
    (hr : compileUnaryP fl b sc L j h c = some r) : ∃ e, FinMap.get L.code b = some e := by
  cases e : FinMap.get L.code b with
  | some x => exact ⟨x, rfl⟩
  | none =>
    exfalso
    have hg : getF mugF b.toNoun (codeNoun fl L.code) = some (A 0) := by
      have hc := codeNoun_getF fl L.code b
      rw [e] at hc
      exact hc
    unfold compileUnaryP at hr
    split at hr
    · rename_i hx
      obtain ⟨r0, hr0⟩ := hx
      unfold cuG at hr0
      rw [cu_gate_miss _ _ _ _ _ _ hg] at hr0
      cases hr0
    · cases hr

end Compiler
end Formalization
