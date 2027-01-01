import proofs.Total.FinStraight
import proofs.Sound.Run.RetsEmitFinish

/-! # No end is a `%dox` of no registers: from the clause of products in parts

`+rewrite-fin` of `+to-straight` crashes on a `[%dox ~ n]` (`DoxLest`, `FinStraight.lean`).  The code emission never
writes one: `+done-next` writes as many registers as the shape `mine.gen` has parts.  That is a part of the clause of
products in parts (`RW.BlocksOK`: the end of every block fits the shape of the function), which the walk and every
step of `finish` keep (`proofs/Sound/Run/RetsEmit*.lean`).  So a statement that has the runs in hand has `DoxLest`
of the graph handed to `+to-straight`, with no new premise. -/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)

/-- **`DoxLest` from the clause of products in parts**: a `%dox` has as many registers as its shape. -/
theorem doxLest_of {P : RW.Par} {bl : TM Blob} (h : RW.BlocksOK P bl) : DoxLest bl := by
  intro k b hb n e
  have hf := (h.wf k b hb).2
  rw [RetsFit, e] at hf
  simp only [retsFin, List.length_nil, Bool.and_eq_true, beq_iff_eq] at hf
  have hs : ∀ r : Rets, 0 < r.size := fun r => by induction r <;> simp only [Rets.size] <;> omega
  have := hs n
  omega

/-- **The graph handed to the end of `finish`** (behind `+coerce-lazy`, `+soft-done` and the load of the baked
registers) keeps the clause of products in parts. -/
theorem finish_blocksOK {P : RW.Par} {mine : Rets} (hm : mine = P.s) {cape : Cape} {r : MemRes LS}
    {st s3 : GenSf TM} {g3 g4 : Gen TM} (hi : RW.InvS P st)
    (e3 : coerceLazyLS r.nedFinal cape r.o r.laz st = some ((), s3))
    (ed : softDone (softEmit mine) TreapMap.tap s3 = some g3)
    (e4 : addOps r.o (r.bak.2.map fun (x : Nat × Noun) => Pole.imm x.2 x.1) g3 = some ((), g4)) :
    RW.BlocksOK P g4.blocks := by
  have i3 := ((RW.ok_coerceLazyLS r.nedFinal trivial cape trivial r.o trivial r.laz (RW.OkTriv.triv _ _)).keep
    st _ s3 e3 hi).1
  have i3' := RW.softDone_rets hm (fun m o c h => (TreapMap.mem_tap m o c).1 h) i3 ed
  exact ((RW.ok_addOps r.o trivial (r.bak.2.map fun (x : Nat × Noun) => Pole.imm x.2 x.1)
    (fun p hp => by obtain ⟨x, -, rfl⟩ := List.mem_map.1 hp; rfl)).keep g3 _ g4 e4 i3').1

end Formalization.SkaModel.Total
