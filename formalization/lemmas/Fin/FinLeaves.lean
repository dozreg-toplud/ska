import lemmas.Fin.FinCompose

/-! # What the states of a member compile are asked to hold (track FIN, 2026-12-17)

The piece laws of (FIN) take facts about two states of the compile that the invariant of the states (`StOK`,
`SoftDom`, `SoftInv`, `CallShape`) and the post of (RUN) (`Post`) do not give.  They are carried as the fields of TWO
structures and nowhere else, until the soft-call track gives them (R1, R2 as clauses of `StOK` or of the post; D1 to
D5 as a static post of `soft_done`).  Every field is a row of the harness with no false point (`fin/hf/full3.sum`,
7,768 nomms, 939,928 compiles over the test socks).  No field is to be added without a word of the coordinator.

`Post` at (`gen0`, the state after `+run`) already gives: `drop` is `|` (`StOK.nodrop`), no block has the label 0
(`frame` at 0, below `bo-gen` of `gen0`), `then.nex` is a block with no parameter, jumped to with no argument
(`th_blk`, `th_args`). -/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

/-- **What `+run` toward `%done` leaves** in the state `s1`, `o` the block of `then.nex`. -/
structure RunLeaves (s1 : GenSf TM) (o : Nat) : Prop where
  /-- R1 (row `lvRunTgtZero`): no terminator has the label 0 among its targets.  `+to-straight` moves the block `o`
  to the label 0, so a jump to 0 would enter the function again. -/
  tgt0 : ∀ k b, HoonMap.get s1.g.blocks k = some b → 0 ∉ finTargets b.fin
  /-- R2 (row `lvRunNoBack`): no terminator has `o` among its targets.  The loads of the baked registers and the
  deconsing code are put in front of the block `o` and must run once. -/
  noBack : ∀ k b, HoonMap.get s1.g.blocks k = some b → o ∉ finTargets b.fin

/-- **What `+coerce-lazy` and then `+soft-done` leave** in the blocks `g3`, `nedF` being `ned-final` and `o` the
block of `then.nex`. -/
structure DoneLeaves (g3 : Gen TM) (nedF : Need) (o : Nat) : Prop where
  /-- D1 (row `lvDoneDrop`) -/
  drop : g3.drop = false
  /-- D2 (row `lvDoneNoProxy`): no register of `ned-final` is a key of `cond.gen`. -/
  noProxy : ∀ r ∈ flattenNeed nedF, HoonMap.get g3.cond r = none
  /-- D3 (row `lvDoneNoBack`): no terminator has `o` among its targets. -/
  noBack : ∀ k b, HoonMap.get g3.blocks k = some b → o ∉ finTargets b.fin
  /-- D4 (rows `lvDoneZero`, `lvDoneTgtZero`): no block has the label 0, and no terminator has it among its
  targets. -/
  zero : HoonMap.get g3.blocks 0 = none
  tgt0 : ∀ k b, HoonMap.get g3.blocks k = some b → 0 ∉ finTargets b.fin
  /-- D5 (row `lvDonePar`): the block `o` is there and has no parameter. -/
  par : ∃ b, HoonMap.get g3.blocks o = some b ∧ b.par = []

/-- The two at the states of a compile. -/
def MemberSteps.runLeaves {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {b : Bell} {nm : Nomm} {pes : Option NeedOrd}
    {str : Straight TM} (S : MemberSteps env snd b nm pes str) : Prop := RunLeaves S.s1 S.nex.th.there

def MemberSteps.doneLeaves {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {b : Bell} {nm : Nomm} {pes : Option NeedOrd}
    {str : Straight TM} (S : MemberSteps env snd b nm pes str) : Prop := DoneLeaves S.g3 S.nedF S.nex.th.there

/-- `+collapse-shape` leaves no argument on the jump (`?>  =(~ args.then.nex)`, Hoon 6952): a fact of the compile
that returned, not a field. -/
theorem MemberSteps.th_args {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {b : Bell} {nm : Nomm}
    {pes : Option NeedOrd} {str : Straight TM} (S : MemberSteps env snd b nm pes str) : S.nex.th.args = [] := by
  have h := S.col
  unfold collapseShapeS at h
  split at h
  · cases h
  · rename_i hn
    exact Classical.not_not.mp hn

/-- **THE ADAPTER of `alloc_sem`** (`RunS/RunLaxOrd.lean`) at a compile: `+collapse-shape` changes `re-gen` only,
and the registers of `ned-final` are new (at or above `re-gen` of the state after `+run`), none is named twice,
and `ned-final` holds no pair of two `%none`s (`+need-ord-alloc-regs` crashes on one, Hoon 6743). -/
theorem MemberSteps.alloc {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {b : Bell} {nm : Nomm}
    {pes : Option NeedOrd} {str : Straight TM} (S : MemberSteps env snd b nm pes str) :
    S.g2 = { S.s1.g with re := S.g2.re } ∧ S.s1.g.re ≤ S.g2.re ∧ (flattenNeed S.nedF).Nodup ∧
    (∀ x ∈ flattenNeed S.nedF, S.s1.g.re ≤ x ∧ x < S.g2.re) ∧ NoPNN S.nedF := by
  have h := S.col
  unfold collapseShapeS at h
  split at h
  · cases h
  · cases hs : shapeColT S.nex.laz S.cape with
    | none => rw [hs] at h; cases h
    | some ord =>
      rw [hs] at h
      cases ha : needOrdAllocRegs ord S.s1.g with
      | none => simp [ha] at h
      | some x =>
        obtain ⟨l, g'⟩ := x
        simp [ha] at h
        obtain ⟨e1, e2⟩ := h
        have key := alloc_sem ord S.s1.g g' l ha
        rw [e1, e2] at key
        exact ⟨key.1, key.2.1, key.2.2.1, key.2.2.2.1, key.2.2.2.2.2⟩

end Formalization.SkaModel.RunSpec
