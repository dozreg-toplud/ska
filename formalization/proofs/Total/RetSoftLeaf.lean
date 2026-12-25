import proofs.Total.RetKern
import proofs.Total.RetLeaf

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # Totality of `+run` at mono `|`: `+soft-from` returns, and the case `[%0 ax]`

At mono `|` a need can have entries at SOFT LABELS (`sofp.gen`), and `[%0 ax]` goes through `+soft-from` (Hoon
5424) before `+from`: every soft entry is named anew.  Its crash sites are `(~(got by sofp.gen) o.e)` and the
assertion `?>  (soft-sane o.e sure.e)` (`softSaneGot`).  The first is guarded by the test before it.  The second
is a clause on the goal:

* (SOFT-SANE), `SoftSaneE s e`: when the label of the entry `e` names a part, no look of `e` is inside the node
  of that part (`softLook p e.sure.lok = some true`).

`+soft-from` retires the label of an entry and puts a fresh one, so the clause has to survive for the entries
still to come: a label below `bo-gen` that names a part afterwards named the same part before (`KeepsS.sofp`),
and every entry is at a label below `bo-gen` (`e.o < s.g.bo`).

-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Lazy

/-! ## The frame with `soft.gen` and `sofp.gen` -/

/-- `+emit` with `bo-gen`: it grows by one. -/
theorem emit_retB (b : Blob) (g : Gen TM) (hf : FinB g b) :
    Ret (emit b : CM TM Nat) g (fun o g' => KeepsR g g' ∧ o = g.bo ∧ Blk g' o ∧ g'.bo = g.bo + 1) := by
  refine ((emit_retR b g hf).of_law (Q := fun _ g' => g'.bo = g.bo + 1) fun o g' e => ?_).mono
    fun _ g' h => ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.2⟩
  have e' : some (g.bo, (if g.drop = true then { g with bo := g.bo + 1 }
      else { g with bo := g.bo + 1, blocks := HoonMap.put g.blocks g.bo b })) = some (o, g') := e
  cases e'
  split <;> rfl

/-! ## `+soft-from` -/

/-- (SOFT-SANE) of an entry: when its label names a part, no look of the entry is inside the node of the
part. -/
def SoftSaneE (s : GenSf TM) (e : LazyEnt LS) : Prop :=
  ∀ p, HoonMap.get s.sofp e.o = some p → softLook p e.sure.lok = some true ∧ (p.node = 0 ∨ p.pre ≠ 0)

/-- `+soft-name` returns: the label is `bo-gen`. -/
theorem softName_ret (p : SoftPart) (s : GenSf TM) :
    Ret (softName p : CMS TM Nat) s (fun n s' => n = s.g.bo ∧
      s' = { g := { s.g with bo := s.g.bo + 1 }, soft := s.soft, sofp := HoonMap.put s.sofp s.g.bo p }) :=
  ⟨_, _, rfl, rfl, rfl⟩

end Formalization.SkaModel.Total
