import lemmas.RunS.SoftKeeps
import lemmas.Link.MoldsGen
import lemmas.Compiler.TreapList
import lemmas.Run.Model.Ska.CompRingCall

/-!
# `+soft-done`: the mode of `gen` through `+soft-emit` (track PG, run three)

The loop of `+soft-done` (Hoon 5414) calls `+soft-emit` on each entry of `soft.gen` with the `gen` the last call
returned; the run of the loop needs the mode of that `gen` (`drop = false`) to go on.  `softEmit_keeps`
(lemmas/RunS/SoftKeeps.lean) has it for the model; here it is the instance `KeepsDrop` that the tactic `l2_drops`
of the link scripts looks for.

Run six (2026-12-24): `+soft-emit` copies the ring `u.rin.s` of a soft call of kind `%call` or `%tail` as a noun and
the model writes `ringOfNoun` of it, so the link of `+soft-emit` holds only where that noun is the noun of a ring
(the clause of `SoftRing`, `lemmas/Link/Drv/SoftRingDef.lean`).  The loop of `+soft-done` takes the clause for every
entry of its list (`h_lis`): `ringL_head` and `ringL_tail` hand it to the call and to the rest of the list, and
`ringL_tap` gets it for the list `~(tap by soft.gen)` from the clause of the map.
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp Compiler

instance keepsDrop_softEmit (o : Nat) (s : SoftCall) :
    KeepsDrop (softEmit o s : CM (TreapMap Hoon.mugF) Unit) :=
  ⟨fun g r h => (SkaModel.RunSpec.softEmit_keeps (Map := TreapMap Hoon.mugF) o s g r.1 r.2 h).2⟩

#print axioms keepsDrop_softEmit

/-- The clause of the ring at the first entry of the list of `+soft-done`. -/
theorem ringL_head {o : Nat} {s : SoftCall} {rest : List (Nat × SoftCall)}
    (h : ∀ p ∈ (o, s) :: rest, p.2.kin = 2 ∨ ∀ u : Noun, p.2.rin = some u → (ringOfNoun u).toNoun = u) :
    s.kin = 2 ∨ ∀ u : Noun, s.rin = some u → (ringOfNoun u).toNoun = u :=
  h (o, s) List.mem_cons_self

/-- The clause of the ring at the rest of the list of `+soft-done`. -/
theorem ringL_tail {a : Nat × SoftCall} {rest : List (Nat × SoftCall)}
    (h : ∀ p ∈ a :: rest, p.2.kin = 2 ∨ ∀ u : Noun, p.2.rin = some u → (ringOfNoun u).toNoun = u) :
    ∀ p ∈ rest, p.2.kin = 2 ∨ ∀ u : Noun, p.2.rin = some u → (ringOfNoun u).toNoun = u :=
  fun p hp => h p (List.mem_cons_of_mem _ hp)

/-- The clause of the ring at every entry of `~(tap by soft)`, from the clause at every entry of the map (the body of
`SoftRing`). -/
theorem ringL_tap {soft : TreapMap Hoon.mugF SoftCall}
    (h : ∀ k c, HoonMap.get soft k = some c → c.kin = 2 ∨ ∀ u : Noun, c.rin = some u → (ringOfNoun u).toNoun = u) :
    ∀ p ∈ TreapMap.tap soft, p.2.kin = 2 ∨ ∀ u : Noun, p.2.rin = some u → (ringOfNoun u).toNoun = u :=
  fun p hp => h p.1 p.2 ((TreapMap.mem_tap soft p.1 p.2).mp hp)

#print axioms ringL_head
#print axioms ringL_tail
#print axioms ringL_tap

end Link
end Formalization
