import lemmas.Compiler.CompRunCases
import lemmas.Ska.CompCollapseThree

/-!
# The cons case of `+run`

`crKc` is `crcHead` (`crc_eq`, `Compiler/CompRunCases.lean`): the `=>` that
turns a `%done` goal into `[%next (lazy-from-reg r) ~ o]` (a fresh register
`r` and a block `[%don r]`), then the `?-` over the goal: `crcPick` for
`%pick` (a `[%bom ~]` block, `q` on `[%next *need-lazy ~ o]`, `+past`, `p` on
`[%next *need-lazy then]`, `+copy`) and, behind a `%toss` hint, `+split`
followed by `crcNTail` for `%next` (`crc_ntail`).  The `%done` branch of the
`?-` is never reached.

`crc_pick` links the branch `%pick`, `crc_next` the `+split` with its tail,
and `comp_run_cons` the whole case, for pure `p` and `q` with no `%6`, on a
fork-free goal with no look at `0`, given `CompRunAt` of `p` and `q` on every
fork-free `%next` goal with no look at `0`, and the side conditions on the
states the model reaches: the needs that `+split` returns have no look at
`0` (`hsp`), and the `+copy` meets `CrCopyOk` (`hcp`).
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false

variable {ctx : Noun}

/-- The block `[~ ~ %bom ~]`. -/
theorem crc_blob_bom : Blob.toNoun ⟨[], [], Termin.bom Option.none⟩
    = C (A 0) (C (A 0) (C (A 0x6d6f62) (A 0))) := by
  simp [Blob.toNoun, listNoun, Termin.toNoun, Tag.bom, unitNoun]

/-! ## The `%next` branch and the whole case -/

theorem crc_split_arm (d : Noun) : nock d comp.split.arm = some (C comp.split.battery
    (C (C (A 0x7478656e) (C (C (C (C (A 0x656e6f6e) (A 0)) (A 0)) (C (A 0) (A 0))) (C (A 0) (A 0)))) d)) := by
  nock_open comp.split.arm; simp only [nock_exec]

/-- The noun of every nomm is a cell. -/
theorem crc_nomm_cell (n : Nomm) : ∃ a b, n.toNoun = C a b := by
  cases n <;> exact ⟨_, _, rfl⟩

theorem cr_disp_cons (a b t mono goal region sup D : Noun) :
    nock (crSubj mono (C (C a b) t) goal region sup D) crDol
      = nock (crSubj mono (C (C a b) t) goal region sup D) crKc := by
  nock_open crDol
  simp [nock_exec, crSubj, crTc, crT]

/-- The block `[~ ~ %don r]`. -/
theorem crc_blob_don (r : Nat) : Blob.toNoun ⟨[], [], Termin.don r⟩
    = C (A 0) (C (A 0) (C (A 0x6e6f64) (A r))) := by
  simp [Blob.toNoun, listNoun, Termin.toNoun, Tag.don]

/-- **The `=>` of the cons case on `%done`**: a fresh register `r`, the
block `[%don r]` under a fresh label `o`, and the body runs on the goal
`[%next (lazy-from-reg r) ~ o]`, on which the `=>` keeps the subject. -/
theorem crc_done_step (h7 : slot? 7 ctx = some compK) (x : GenRest) (g : Gen (TreapMap mugF))
    (mono nn region sup : Noun) :
    nock (crSubj mono nn (CGoal.toL (CGoal.done : CGoal CSet)).toNoun region sup (compCore g x ctx)) crcHead
      = nock (crSubj mono nn (CGoal.toL (CGoal.next (lazyReg g.re) (jmp0 g.bo)) : CGoalL CSet).toNoun region sup
          (compCore (cfEmitG ⟨[], [], Termin.don g.re⟩ { g with re := g.re + 1 }) x ctx)) crcHead := by
  obtain ⟨hc, -, -⟩ := comp_ctx_pill ctx h7
  have h15 := cr_ctx15 h7
  have hre := comp_re' ctx x g
  have he := cf_emit (x := x) hc { g with re := g.re + 1 } ⟨[], [], Termin.don g.re⟩
  rw [crc_blob_don] at he
  simp only at he
  have hD1 := comp_re_at
  have hD2 := comp_emit_at
  have hDs := cr_split_at
  rw [cr_goal_reg]
  simp only [compCore] at hre ⊢
  generalize comp.door = Dr at hD1 hD2 hDs he hre ⊢
  nock_open crcHead
  conv => { rhs; arg 2; unfold crcHead }
  simp [nock_exec, crSubj, CGoal.toL, CGoalL.toNoun, hre, hD1, hD2, comp_emit_arm, he, h15, ct_lfr_at,
    ct_lfr_arm, ct_lfr_gate, hDs, crc_split_arm]

end Compiler
end Formalization
