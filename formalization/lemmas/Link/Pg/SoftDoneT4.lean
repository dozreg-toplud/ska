import lemmas.Link.Gen.PgSd.L2
import lemmas.Link.Gen.SoftEmit.L2
import lemmas.Link.Drv.SoftRingDef

/-!
# `+soft-done` in the text of track DRV (T4) (track PG, run four)

`S/drv/r5/CALLEE-TEXTS.md`, (T4): the link of the arm `+soft-done` (Hoon 5414) on the model `softDone` of
`lemmas/Run/Model/Ska/SccLoopSoftFin.lean`, at the state of the soft form (`GenSf`).  It is the generated link of the
arm (table `PgSd`, on `softDoneL` and the plain state) with `softDone` unfolded at the mode `%run`.

Hypotheses beyond the context of the door: `hrun` (the bell of the arm knows the mode `%run`: at `drop = true` the
model returns the state unchanged and the Nock of this bell is not the one that runs), `hl2` (the layer two in the
payload of the door, for `tap:by`), `hsr` (run six: every soft call of `soft.gen` of kind `%call` or `%tail` has a
`rin` that is the noun of a ring, `SoftRing` of `lemmas/Link/Drv/SoftRingDef.lean`; (T4) `HT4P` has it), `hl1` (the
layer one in the payload, which the gate of `+soft-emit` reads), and `hctxE`: the context fact of the gate of
`+soft-emit` (table `SoftEmit`) on the same battery and payload, at every `gen` of the mode `%run` and every frame.
`hctxE` is a context fact like `hctx`, stated on the other table because `den` reads the store of its table: the
caller pays both by `den_fit` at its door (`lemmas/Link/Drv/MemT4.lean`).

NO NAMED PREMISE (run seven, 2026-12-24).  The link of `+soft-emit` was the premise `h_se` until run six; as first
written it was FALSE at a soft call of kind `%call` or `%tail` whose `rin` is not the noun of a ring (the Nock copies
`u.rin.s`, the model writes `ringOfNoun` of it), so run six gave it the clause of the ring, word for word the
hypothesis `h_ring` of helper k32's gate, and `hsr` pays the clause at every call.  Now `softEmit_se` proves that
text from the gate `Gen.SoftEmit.«s6/comp/$/soft-emit».l2` (helper k32's step `S/l2k/k32/HEmit.lean` on the committed
table); the formula of the gate is the same noun in both tables (`sdFol2_eq`, by the kernel).
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp Compiler Gen.PgSd

/-- The formula of the gate of `+soft-emit` is one noun in the two tables. -/
theorem sdFol2_eq : fol2 = Gen.SoftEmit.fol34 := by unfold fol2 Gen.SoftEmit.fol34; kernel_rfl

/-- **The link of `+soft-emit` in the form the entries of `+soft-done` take it** (their `h_se`), from the gate of
the table `SoftEmit`. -/
theorem softEmit_se (lib : Lib) {bat pay : Noun}
    (hctxE : ∀ (g' : Gen (TreapMap Hoon.mugF)) (fr' : Noun), g'.drop = false →
      den Gen.SoftEmit.st Gen.SoftEmit.soft_emit_ctxK (C bat (C (genNoun g' fr') pay)))
    (hl2 : slot? 262143 pay = some Pill.layer2) (hl1 : slot? 524287 pay = some Pill.layer1) :
    ∀ (g' : Gen (TreapMap Hoon.mugF)) (fr' : Noun) (o : Nat) (s : SoftCall)
        (r : Unit × Gen (TreapMap Hoon.mugF)), g'.drop = false →
        (s.kin = 2 ∨ ∀ u : Noun, s.rin = some u → (ringOfNoun u).toNoun = u) → softEmit o s g' = some r →
        ∀ (gul : Noun) (tr : Trace),
          minkR lib gul tr (C fol2 (C (C (A o) (softCallNoun s)) (C bat (C (genNoun g' fr') pay)))) fol2
            = some (Tone.zero (genNoun r.2 fr')) := by
  intro g' fr' o s r hd h_ring he gul tr
  rw [sdFol2_eq]
  exact Gen.SoftEmit.«s6/comp/$/soft-emit».l2 lib g' (hctxE g' fr' hd) o s hd hl2 hl1 h_ring r he gul tr

theorem softDone_T4 (lib : Lib) {bat pay cN sofs : Noun} (g : GenSf (TreapMap Hoon.mugF))
    (hctx : den st soft_done_arm_ctxK (C bat (C (genSfNoun g cN sofs) pay)))
    (hctxE : ∀ (g' : Gen (TreapMap Hoon.mugF)) (fr' : Noun), g'.drop = false →
      den Gen.SoftEmit.st Gen.SoftEmit.soft_emit_ctxK (C bat (C (genNoun g' fr') pay)))
    (hrun : g.g.drop = false) (hl2 : slot? 262143 pay = some Pill.layer2)
    (hl1 : slot? 524287 pay = some Pill.layer1) (hsr : SoftRing g) :
    ∀ g', softDone softEmit TreapMap.tap g = some g' → ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C bat (C (genSfNoun g cN sofs) pay)) fol1
        = some (Tone.zero (genNoun g' (softFrame g.soft g.sofp cN sofs))) := by
  intro g' h gul tr
  simp only [softDone, hrun, Bool.false_eq_true, if_false, Option.map_eq_some_iff] at h
  obtain ⟨rs, h1, rfl⟩ := h
  exact «s6/comp/$/soft-done».l2 lib rfl hl2 hsr (softEmit_se lib hctxE hl2 hl1) g.g rs hctx hrun h1 gul tr

#print axioms sdFol2_eq
#print axioms softEmit_se
#print axioms softDone_T4

end Link
end Formalization
