import lemmas.Link.Gen.PgSd.L2

/-!
# `+soft-done` in the text of track DRV (T4) (track PG, run four)

`S/drv/r5/CALLEE-TEXTS.md`, (T4): the link of the arm `+soft-done` (Hoon 5414) on the model `softDone` of
`lemmas/Run/Model/Ska/SccLoopSoftFin.lean`, at the state of the soft form (`GenSf`).  It is the generated link of the
arm (table `PgSd`, on `softDoneL` and the plain state) with `softDone` unfolded at the mode `%run`.

Hypotheses beyond the context of the door: `hrun` (the bell of the arm knows the mode `%run`: at `drop = true` the
model returns the state unchanged and the Nock of this bell is not the one that runs), `hl2` (the layer two in the
payload of the door, for `tap:by`), and the link of `+soft-emit` as the NAMED PREMISE `h_se` (not proved here).
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp Compiler Gen.PgSd

theorem softDone_T4 (lib : Lib) {bat pay cN sofs : Noun} (g : GenSf (TreapMap Hoon.mugF))
    (hctx : den st soft_done_arm_ctxK (C bat (C (genSfNoun g cN sofs) pay)))
    (hrun : g.g.drop = false) (hl2 : slot? 262143 pay = some Pill.layer2)
    (h_se : ∀ (g' : Gen (TreapMap Hoon.mugF)) (fr' : Noun) (o : Nat) (s : SoftCall)
        (r : Unit × Gen (TreapMap Hoon.mugF)), g'.drop = false → softEmit o s g' = some r →
        ∀ (gul : Noun) (tr : Trace),
          minkR lib gul tr (C fol2 (C (C (A o) (softCallNoun s)) (C bat (C (genNoun g' fr') pay)))) fol2
            = some (Tone.zero (genNoun r.2 fr'))) :
    ∀ g', softDone softEmit TreapMap.tap g = some g' → ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C bat (C (genSfNoun g cN sofs) pay)) fol1
        = some (Tone.zero (genNoun g' (softFrame g.soft g.sofp cN sofs))) := by
  intro g' h gul tr
  simp only [softDone, hrun, Bool.false_eq_true, if_false, Option.map_eq_some_iff] at h
  obtain ⟨rs, h1, rfl⟩ := h
  exact «s6/comp/$/soft-done».l2 lib rfl hl2 h_se g.g rs hctx hrun h1 gul tr

#print axioms softDone_T4

end Link
end Formalization
