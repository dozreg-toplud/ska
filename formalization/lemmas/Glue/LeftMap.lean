import lemmas.Glue.Linked17
import lemmas.Glue.OptRingUse
import lemmas.Ska.SccLoopRanked
import lemmas.Ska.ShapeDone
import lemmas.Ska.SccLoopSoftTry

/-!
# The map of the other four hypotheses of the top: theorems that close a leaf (track T7, 2026-12-07)

Track T7 mapped `OptRing ArP`, `ClassLeavesH CSet libP FM FN`, `CalleeNeedsAlloc (UnaryRun ArP)` and
`LinkedLeft F FM FN` (the hypotheses of `Glue.full17_linked` other than `hD`) down to their leaves
(`reports-2026-12-07/track-T7.md`, section 3).  This file holds the leaves the map found to be
theorems with no statement of their own yet.  Nothing here edits `Glue/Linked17.lean`.

* `optPill_of_inFrag` (moved into `Glue/Linked17.lean`, which drops the field): the field `optPill` of `LinkedLeft` from the field `inFrag` and the two
  totality fields `totalMono`, `totalNary` of the top's `hK : ClassLeavesH CSet libP FM FN`
  (K56 noted "NOT WIRED though proved: `hT.optPill` (from `refTotal_on`)"): the forms of the no-ring
  reference `ref0 (DOf tabOf)` are `finishLUCH` / `finishLFC` forms of class nomms
  (`refSideMOnH_refDH`), so they are in `OptTotal` (`refTotal_on`), where the pill's `+optimize`
  returns the model's `optimizeP` (`optP_optimizeP`).  So `LinkedLeft.optPill` is not a leaf of the
  top: it is `hK` and `inFrag`.
* `finishLFCS2_need_alloc` (aim 3, the first leaf of `CalleeNeedsAlloc`): the need of every straight
  of the n-ary soft finish at the bake `bakeNeed · less` is `Comp.OrdAlloc` (the two asserts of
  `+need-ord-alloc-regs`), at `pes = ~` with no premise (`finPes_need`, `bakeNeed_ord`,
  `ordAlloc_bakeNeedOrd`) and at a pessimized need `np` where `np` is.  Executed first:
  `checks/Ska/FinNeedAllocCheck.lean` (1,410 straights).  The needs `hA` asks are read from such
  straights (the cache's and the map `+compile-scc-in` returns), from the table, or from the model's
  final pass of a one-bell callee; this is the model half of the first two.
-/

set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Ana Bake PokeM Compiler Pill Hoon

/-- **The need of every straight of the n-ary soft finish is `OrdAlloc`** (track T7): at the bake
`bakeNeed · k`, at `pes = ~` it is `+bake-need-ord` of the allocated need's shape, and at a pessimized
finish it is the pessimized need. -/
theorem finishLFCS2_need_alloc {S : Type} [Comp.HoonSet S] {Map : Type → Type} [HoonMap Map] [Comp.HoonMapKeys Map]
    {env : Comp.CallEnv} {snd : Nomm → NeedOrd → Bool} {tapS : Map Comp.SoftCall → List (Nat × Comp.SoftCall)}
    {nm : Nomm} {ord : NeedOrd} {less : Cape} {k : Sock} {pes : Option (Bell × NeedOrd)} {s : Straight Map}
    (h : Comp.finishLFCS2 (S := S) env snd tapS nm ord less (fun n => Comp.bakeNeed n k) pes = some s)
    (hp : ∀ b np, pes = some (b, np) → Comp.OrdAlloc np) : Comp.OrdAlloc s.need := by
  unfold Comp.finishLFCS2 at h
  obtain ⟨⟨nex, g1⟩, -, h⟩ := Option.bind_eq_some_iff.1 h
  dsimp only at h
  by_cases ha : nex.th.args ≠ []
  · rw [if_pos ha] at h; cases h
  · rw [if_neg ha] at h
    obtain ⟨⟨nedF, g2⟩, -, h⟩ := Option.bind_eq_some_iff.1 h
    dsimp only at h
    obtain ⟨⟨u, g3⟩, -, h⟩ := Option.bind_eq_some_iff.1 h
    dsimp only at h
    obtain ⟨g3', -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨u2, g4⟩, -, h⟩ := Option.bind_eq_some_iff.1 h
    rw [Comp.finPes_need _ _ _ _ _ s h]
    cases pes with
    | none =>
      show Comp.OrdAlloc (Comp.needToOrd (Comp.bakeNeed nedF k).1)
      rw [Comp.bakeNeed_ord]
      exact SccLoop.ordAlloc_bakeNeedOrd _ _
    | some p => exact hp p.1 p.2 rfl

end Glue
end SkaModel
end Formalization

open Formalization SkaModel Glue in
#check @Glue.finishLFCS2_need_alloc
open Formalization SkaModel Glue in
#print axioms Glue.finishLFCS2_need_alloc
