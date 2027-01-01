import proofs.generated.Link.SoftDone.SecondFact
import proofs.generated.Link.SoftEmit.SecondFact

/-!
# `+soft-done` in the text (T4)

The link of the arm `+soft-done` on the model `softDone` of `proofs/Model/Ska/SccLoopSoftFin.lean`, at the
state of the soft form (`GenSf`).  It is the generated link of the arm (table `SoftDone`, on `softDoneL` and the plain
state) with `softDone` unfolded at the mode `%run`.

Hypotheses beyond the context of the door: `hrun` (the bell of the arm knows the mode `%run`: at `drop = true` the
model returns the state unchanged and the Nock of this bell is not the one that runs), `hl2` (the layer two in the
payload of the door, for `tap:by`), `hl1` (the layer one
in the payload, which the gate of `+soft-emit` reads), and `hctxE`: the context fact of the gate of `+soft-emit`
(table `SoftEmit`) on the same battery and payload, at every `gen` of the mode `%run` and every frame.  `hctxE` is a
context fact like `hctx`, stated on the other table because `fits` reads the store of its table: the caller gives both
by `prove_fits` at its door (`proofs/Link/Compile/MemSoftDone.lean`).

`softEmit_se` proves the link of `+soft-emit` that the fold asks for, from the gate
`Gen.SoftEmit.«s6/comp/$/soft-emit».link`.  The formula of the gate is the same noun in both tables (`sdFol2_eq`, by the kernel).
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp Compiler Gen.SoftDone

/-- The formula of the gate of `+soft-emit` is one noun in the two tables. -/
theorem sdFol2_eq : formula2 = Gen.SoftEmit.formula42 := by unfold formula2 Gen.SoftEmit.formula42; kernel_rfl

/-- **The link of `+soft-emit` in the form the entries of `+soft-done` take it** (their `h_se`), from the gate of
the table `SoftEmit`. -/
theorem softEmit_se (lib : Lib) {bat pay : Noun}
    (hctxE : ∀ (g' : Gen (TreapMap Hoon.mugF)) (fr' : Noun), g'.drop = false →
      fits Gen.SoftEmit.store Gen.SoftEmit.soft_emit_context (C bat (C (genNoun g' fr') pay)))
    (hl2 : slot? 262143 pay = some Pill.layer2) (hl1 : slot? 524287 pay = some Pill.layer1) (mine : Rets) :
    ∀ (g' : Gen (TreapMap Hoon.mugF)) (fr' : Noun) (o : Nat) (s : SoftCall)
        (r : Unit × Gen (TreapMap Hoon.mugF)), slot? 31 fr' = some mine.toNoun → g'.drop = false →
        softEmit mine o s g' = some r →
        ∀ (gul : Noun) (tr : Trace),
          minkR lib gul tr (C formula2 (C (C (A o) (softCallNoun s)) (C bat (C (genNoun g' fr') pay)))) formula2
            = some (Tone.zero (genNoun r.2 fr')) := by
  intro g' fr' o s r hm hd he gul tr
  rw [sdFol2_eq]
  exact Gen.SoftEmit.«s6/comp/$/soft-emit».link lib g' (hctxE g' fr' hd) o s hd mine hm hl2 hl1 r he gul tr

theorem softDone_text (lib : Lib) {bat pay cN sofs : Noun} (mine : Rets) (g : GenSf (TreapMap Hoon.mugF))
    (hctx : fits store soft_done_arm_context (C bat (C (genSfNoun g cN (C sofs mine.toNoun)) pay)))
    (hctxE : ∀ (g' : Gen (TreapMap Hoon.mugF)) (fr' : Noun), g'.drop = false →
      fits Gen.SoftEmit.store Gen.SoftEmit.soft_emit_context (C bat (C (genNoun g' fr') pay)))
    (hrun : g.g.drop = false) (hl2 : slot? 262143 pay = some Pill.layer2)
    (hl1 : slot? 524287 pay = some Pill.layer1) :
    ∀ g', softDone (softEmit mine) TreapMap.tap g = some g' → ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C bat (C (genSfNoun g cN (C sofs mine.toNoun)) pay)) formula1
        = some (Tone.zero (genNoun g' (softFrame g.soft g.sofp cN (C sofs mine.toNoun)))) := by
  intro g' h gul tr
  simp only [softDone, hrun, Bool.false_eq_true, ite_false, Option.map_eq_some_iff] at h
  obtain ⟨rs, h1, rfl⟩ := h
  exact «s6/comp/$/soft-done».link lib rfl mine (by simp [softFrame, nock_exec]) hl2 (softEmit_se lib hctxE hl2 hl1 mine) g.g rs hctx hrun h1 gul tr

end Link
end Formalization
