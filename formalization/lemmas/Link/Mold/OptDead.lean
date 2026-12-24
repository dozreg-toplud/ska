import lemmas.Link.ModelEq.DeadSet
import lemmas.Link.Mold.Op
import lemmas.Link.Mold.OptPut
import lemmas.Link.Lib.All
import lemmas.Ska.OptAliasLti
import lemmas.Link.State.Inj

/-!
# `+remove-dead-code`: its two traps and its gate, as the Nock answers (track OPB)

`+remove-dead-code` (Hoon 9234) is three bells: the gate, the trap over `rev-topo` and the trap over `old-body`.
The trap over `old-body` is `deadBodyT` of `lemmas/Link/ModelEq/DeadSet.lean` as it stands.  The trap over
`rev-topo` is `deadWalkC` here: the walk of the twin `removeDeadCodeT` written as a recursion with the block opened,
and with `+get-regs` AS THE NOCK ANSWERS at the terminator: the sample mold `$%(pole termin)` of `+get-regs` (Hoon
3133) has no case `%lti`, and at a noun with that tag the Nock returns `~` (helper k5's `finRegsH`,
`lemmas/Link/Mold/Op.lean`), where the model's `finRegs` answers the register and the arguments of the two edges.

So the link is stated on `removeDeadCodeC`, and **`removeDeadCodeC_eq`** gives the model `Opt.removeDeadCode` on
blocks of which none ends in `%lti` (`Opt.NoLti`, the invariant of the optimizer's input that `+bb-topo` and
`+rev-cfg` already need).  Without it the two differ: at `bl = {0 ↦ ⟨[], [Pole.imm (A 0) 5], Termin.lti n 5 z o⟩}`,
`revTopo = [0]` the model keeps the `%imm` (register 5 is read by the end), the Nock drops it.
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp SkaModel.Opt SkaModel.Ana Compiler

/-- The trap over `rev-topo`: `new` and `saw` are its variables, the block is opened where it is rebuilt. -/
noncomputable def deadWalkC (bl : TreapMap Hoon.mugF Blob) :
    List Nat → TreapMap Hoon.mugF Blob → FinMap Nat Unit → Option (TreapMap Hoon.mugF Blob)
  | [], new, _ => some new
  | o :: t, new, saw =>
    match HoonMap.get bl o with
    | none => none
    | some ⟨par, body, fin⟩ =>
      deadWalkC bl t
        (HoonMap.put new o ⟨par, (deadBodyT body.reverse [] ((finRegsH fin).foldl Treap.ins saw)).1, fin⟩)
        (deadBodyT body.reverse [] ((finRegsH fin).foldl Treap.ins saw)).2

/-- **`+remove-dead-code` as the Nock of the pill computes it.** -/
noncomputable def removeDeadCodeC (bl : TreapMap Hoon.mugF Blob) (revTopo : List Nat) :
    Option (TreapMap Hoon.mugF Blob) :=
  deadWalkC bl revTopo HoonMap.empty Treap.empty

/-- The trap is the fold of the twin's step, at the Nock's `+get-regs`. -/
theorem deadWalkC_fold (bl : TreapMap Hoon.mugF Blob) :
    ∀ (l : List Nat) (new : TreapMap Hoon.mugF Blob) (saw : FinMap Nat Unit),
      deadWalkC bl l new saw = (l.foldlM (deadStepT finRegsH bl) (new, saw)).map Prod.fst
  | [], _, _ => rfl
  | o :: t, new, saw => by
    rw [deadWalkC, List.foldlM_cons]
    unfold deadStepT
    cases HoonMap.get bl o with
    | none => rfl
    | some b =>
      obtain ⟨par, body, fin⟩ := b
      simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some]
      exact deadWalkC_fold bl t _ _

/-- Where no block ends in `%lti`, the step at the Nock's `+get-regs` is the step at the model's. -/
theorem deadStepH_eq {bl : TreapMap Hoon.mugF Blob} (h : Opt.NoLti bl) :
    deadStepT finRegsH bl = deadStepT finRegs bl := by
  funext acc o
  unfold deadStepT
  cases hb : HoonMap.get bl o with
  | none => rfl
  | some b => simp only [Option.map_some, finRegsH_eq b.fin (h o b hb)]

/-- The Nock's shape is the twin, on blocks with no `%lti`. -/
theorem removeDeadCodeC_T {bl : TreapMap Hoon.mugF Blob} (h : Opt.NoLti bl) (revTopo : List Nat) :
    removeDeadCodeC bl revTopo = removeDeadCodeT bl revTopo := by
  unfold removeDeadCodeC removeDeadCodeT
  rw [deadWalkC_fold, deadStepH_eq h]

/-- **`+remove-dead-code` of the Nock IS the model**, on blocks with no `%lti`. -/
theorem removeDeadCodeC_eq {bl : TreapMap Hoon.mugF Blob} (h : Opt.NoLti bl) (revTopo : List Nat) :
    removeDeadCodeC bl revTopo = removeDeadCode bl revTopo := by
  rw [removeDeadCodeC_T h, removeDeadCodeT_eq]

/-- The registers of an op and of a terminator, as `+get-regs` of the Nock answers on the sum. -/
theorem getRegsH_pole (p : Pole) : getRegsH (Sum.inl p) = poleRegs p := rfl
theorem getRegsH_fin (t : Termin) : getRegsH (Sum.inr t) = finRegsH t := rfl

/-! ## The arms of `in` at a set of registers

The links of track LIB (`lemmas/Link/Lib/TSet.lean`) are stated at any key type, with the key written `TKey.enc k`;
a run has `A k` there, and no rewrite sees through the instance.  Here they are at `Nat`. -/

/-- **`+gas:in`** on a set of atoms of the driver. -/
theorem gasRegs_l2 (lib : Lib) (s : FinMap Nat Unit) (l : List Nat) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C Pill.in.gas.battery (C (listNoun A l) (C Pill.in.battery (C (Treap.setNoun s) Pill.layer2))))
      Pill.in.gas.battery = some (Tone.zero (Treap.setNoun (l.foldl Treap.ins s))) :=
  gasInT_l2 lib s l gul tr

/-- **`+has:in`** on a set of atoms of the driver. -/
theorem hasRegs_l2 (lib : Lib) (s : FinMap Nat Unit) (k : Nat) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C Pill.in.has.battery (C (A k) (C Pill.in.battery (C (Treap.setNoun s) Pill.layer2))))
      Pill.in.has.battery = some (Tone.zero (flag (Treap.has s k))) :=
  hasInT_l2 lib s k gul tr

/-- **`+put:in`** on a set of atoms of the driver. -/
theorem putRegs_l2 (lib : Lib) (s : FinMap Nat Unit) (k : Nat) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C Pill.in.put.battery (C (A k) (C Pill.in.battery (C (Treap.setNoun s) Pill.layer2))))
      Pill.in.put.battery = some (Tone.zero (Treap.setNoun (Treap.ins s k))) :=
  putInT_l2 lib s k gul tr

/-- The bunt of a set, as the noun of the empty set of the driver. -/
theorem nil_eq_setN : A 0 = Treap.setNoun (Treap.empty : FinMap Nat Unit) := State.setNoun_empty.symm

/-- The bunt of the map of blocks. -/
theorem nil_eq_blocks : A 0 = HoonMap.toNoun Blob.toNoun (HoonMap.empty : TreapMap Hoon.mugF Blob) :=
  (HoonMap.toNoun_empty _).symm

end Link
end Formalization

#print axioms Formalization.Link.deadWalkC_fold
#print axioms Formalization.Link.removeDeadCodeC_eq
#print axioms Formalization.Link.gasRegs_l2
