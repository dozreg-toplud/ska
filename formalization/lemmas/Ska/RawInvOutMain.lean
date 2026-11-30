import lemmas.Ska.RawInvOut

/-!
# Raw `+comp` output: `OptIn` after `+to-straight`

README Gaps 14.  **`optIn_toStraight`**: when the blocks given to the
renaming path of `+to-straight` jump down (`Down`), define each register
once (`BlkNodup`, `Cross`), have no trace hint op (`NoTr`), pass no argument
that is a parameter of a block reachable from the target (`DownPar`), and
leave live at the entry only registers of the input need, which nothing
defines, the output meets `OptIn`.  The output's label `k` stands for the
raw label `labOf o k` (`0` for the entry `o`); output paths are raw paths
through the bypassed blocks (`rFrom_out`), and output liveness is raw
liveness of the renamed registers (`live_out`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp

variable {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

theorem renameBlocks_get {bs : Map Blob} {ren : Nat → Nat} {new : Map Blob} (h : renameBlocks bs ren = some new)
    {k : Nat} {b' : Blob} (hk : HoonMap.get new k = some b') :
    ∃ b, HoonMap.get bs k = some b ∧ keepBlock bs ren k b = some (some b') := by
  have F := renameFold_spec (bs := bs) (ren := ren) (HoonMapKeys.keys bs) [] HoonMap.empty new
    ⟨fun k hk => by simp at hk, fun k _ => HoonMap.get_empty k⟩ h
  cases hb : HoonMap.get bs k with
  | none =>
    have : k ∉ [] ++ HoonMapKeys.keys bs := fun hm => by
      have := (HoonMapKeys.mem_keys bs k).mp (by simpa using hm)
      rw [hb] at this; cases this
    rw [F.2 k this] at hk; cases hk
  | some b =>
    obtain ⟨kb, hkb, hget⟩ := F.1 k (by simpa using (HoonMapKeys.mem_keys bs k).mpr (by simp [hb])) b hb
    rw [hk] at hget; subst hget
    exact ⟨b, rfl, hkb⟩

/-- The raw label of an output label. -/
def labOf (o k : Nat) : Nat := if k = 0 then o else k

theorem labOf_pos {o k : Nat} (h : 1 ≤ k) : labOf o k = k := by simp [labOf]; omega

end Raw
end SkaModel
end Formalization
