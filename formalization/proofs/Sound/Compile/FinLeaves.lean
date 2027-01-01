import proofs.Sound.Compile.FinCompose
import proofs.Sound.Run.RunSoftEmitFree0

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # What the states of a member compile are asked to hold

The piece laws of (FIN) take facts about two states of the compile that the invariant of the states (`StOK`,
`SoftDom`, `SoftInv`, `CallShape`) and the post of (RUN) (`Post`) do not give.  The tops take ONE of the two:
`S.runLeaves` (`RunLeaves` at the state after `+run`: R1, R2, R3; and D6 at the blocks behind `+soft-done`).
`DoneLeaves` (D1 to D6) is a theorem from it (`MemberSteps.doneLeaves_of`, `FinLeavesT.lean`).

`Post` at (`gen0`, the state after `+run`) already gives: `drop` is `|` (`StOK.nodrop`), no block has the label 0
(`frame` at 0, below `bo-gen` of `gen0`), `then.nex` is a block with no parameter, jumped to with no argument
(`th_blk`, `th_args`). -/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

/-- **What `+run` toward `%done` leaves** in the state `s1`, `o` the block of `then.nex`: the premises of the statics
of `+soft-done` (`softDone_noTarget`, `softDone_noBlock`, `softDone_par` of `proofs/Sound/Run/SoftBlocks.lean`) that
`Post` at (`gen0`, `s1`) does not give, moved from the state that `+soft-done` closes back to `s1`
(`MemberSteps.doneLeaves_of`, `FinLeavesT.lean`, makes `DoneLeaves` of them). -/
structure RunLeaves (s1 : GenSf TM) (o : Nat) : Prop where
  /-- R1: the label 0 is no jump target: no terminator has it among its
  targets, and no open soft call that is no tail call goes on at it.  `+to-straight` moves the block `o` to the
  label 0, so a jump to 0 would enter the function again. -/
  jmp0 : NoJmp s1 0
  /-- R2: `o` is no jump target.  The loads of the baked registers and the
  deconsing code are put in front of the block `o` and must run once. -/
  jmpO : NoJmp s1 o
  /-- R3: `plain` of EVERY open soft call of kind 0, with a request recorded or not, is the block of the call by subject
  that hops to `out`.  The clause `plain0` of `SOK` asks it of the calls with a request only, and `+coerce-lazy` gives
  a call its first request. -/
  plain0 : ∀ l e, HoonMap.get s1.soft l = some e → e.kin = 0 → HoonMap.get s1.g.blocks e.plain =
    some ⟨[], softCallOps e (flattenNeed e.ned), Termin.hop (Comp.jmp0 e.out)⟩

/-- **What `+coerce-lazy` and then `+soft-done` leave** in the blocks `g3`, `nedF` being `ned-final` and `o` the block
of `then.nex`.  A THEOREM from `RunLeaves` and D6 (`MemberSteps.doneLeaves`). -/
structure DoneLeaves (g3 : Gen TM) (nedF : Need) (o : Nat) : Prop where
  /-- D1 -/
  drop : g3.drop = false
  /-- D2: no register of `ned-final` is a key of `cond.gen`. -/
  noProxy : ∀ r ∈ flattenNeed nedF, HoonMap.get g3.cond r = none
  /-- D3: no terminator has `o` among its targets. -/
  noBack : ∀ k b, HoonMap.get g3.blocks k = some b → o ∉ finTargets b.fin
  /-- D4: no block has the label 0, and no terminator has it among its
  targets. -/
  zero : HoonMap.get g3.blocks 0 = none
  tgt0 : ∀ k b, HoonMap.get g3.blocks k = some b → 0 ∉ finTargets b.fin
  /-- D5: the block `o` is there and has no parameter. -/
  par : ∃ b, HoonMap.get g3.blocks o = some b ∧ b.par = []
  /-- The blocks behind
  `+soft-done`, as a state with no soft call open, keep the invariant of the states.  (SOFT) reads `lab` (no old
  block jumps into the labels that `+coerce-soft` emits), `defs`, `uses`, `cond` (the code names no register at or
  above `re-gen`), and the law of `+mono-try-call` (`mono_loop`) takes the whole. -/
  ok : StOK (GenSf.ofGen g3)

/-- The leaves of a compile: `RunLeaves` at the state after `+run`, and D6 at the blocks behind `+soft-done`. -/
def MemberSteps.runLeaves {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {b : Bell} {nm : Nomm} {pes : Option NeedOrd}
    {str : Straight TM} (S : MemberSteps env snd b nm pes str) : Prop :=
  RunLeaves S.s1 S.nex.th.there ∧ StOK (GenSf.ofGen S.g3)

def MemberSteps.doneLeaves {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {b : Bell} {nm : Nomm} {pes : Option NeedOrd}
    {str : Straight TM} (S : MemberSteps env snd b nm pes str) : Prop := DoneLeaves S.g3 S.nedF S.nex.th.there

/-- `+collapse-shape` leaves no argument on the jump (`?>  =(~ args.then.nex)`): a fact of the compile
that returned, not a field. -/
theorem MemberSteps.th_args {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {b : Bell} {nm : Nomm}
    {pes : Option NeedOrd} {str : Straight TM} (S : MemberSteps env snd b nm pes str) : S.nex.th.args = [] := by
  have h := S.col
  unfold collapseShapeS at h
  split at h
  · cases h
  · rename_i hn
    exact Classical.not_not.mp hn

/-- **THE ADAPTER of `alloc_sem`** (`proofs/Sound/Run/RunLaxOrd.lean`) at a compile: `+collapse-shape` changes
`re-gen` only, and the registers of `ned-final` are new (at or above `re-gen` of the state after `+run`), none is
named twice, and `ned-final` holds no pair of two `%none`s (`+need-ord-alloc-regs` crashes on one). -/
theorem MemberSteps.alloc {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {b : Bell} {nm : Nomm}
    {pes : Option NeedOrd} {str : Straight TM} (S : MemberSteps env snd b nm pes str) :
    S.g2 = { S.s1.g with re := S.g2.re } ∧ S.s1.g.re ≤ S.g2.re ∧ (flattenNeed S.nedF).Nodup ∧
    (∀ x ∈ flattenNeed S.nedF, S.s1.g.re ≤ x ∧ x < S.g2.re) ∧ NoPNN S.nedF := by
  have h := S.col
  unfold collapseShapeS at h
  split at h
  · cases h
  · cases hs : shapeColH S.nex.laz ⟨S.cape, S.hel⟩ S.fre with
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
