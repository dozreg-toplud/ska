import lemmas.Glue.CalleeOf

/-!
# `hO`'s one use from the run facts (track L2 of 2026-12-09, glue)

The top's `hO : OptRing ArP` (the pill's `+optimize` on ANY two ring-uniform `RingSameN` straights)
is used at ONE place, `softR_moves` (`Glue/Instance17.lean`), under the two moves `softR_poke_moves`
(`FinTabOK.softStable`) and `softR_jets_moves` (`FinTabOK.softJets`), as
`hO x x' uniform uniform ringSameN : SameO Ar x x'` at the two soft forms the move pairs: `x` the
form at the source state, `x'` at the target, with equal ring-erased soft models.  Statement (R)
(`sameO_of_total`, `Glue/OptRingUse.lean`) gives that conclusion from `NoLti` and `OptTotal` of ONE
side.  At both uses of `finTabOK_of_left` the source is a state of `I17` (so of `Rd17 ArP`) where the
final pass pessimizes (`pes ≠ ~`), so the source's form is the reference's (`refS_pes`), and
`RefOptFacts` gives its `OptTotal` (`optTotal_refS`).

* `softR_noLti`: the soft model's straights have no `%lti` end (`finishLFCS2_noLti`).
* `sameO_softR`: the `SameO` of the pair `softR_moves` forms, from `OptTotal` of the first form
  (no hypothesis on the optimizer).
* `refS_of_softAt`: where the form is the soft model's (`SoftAt`), `refS` is `softR`.
* **`sameO_softR_tab`**: `softR_moves`' use of `hO` at `D := DOf tabOf`, at a source state of
  `Rd17 ArP` where the form is the soft model's, from `NaryRunFacts finT (Rd17 ArP)` alone.
-/

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Ana Bake PokeM Compiler Pill Hoon AnnotSF

/-- **The soft model's straights have no `%lti` end** (`finishLFCS2_noLti`). -/
theorem softR_noLti {D : CompData FinMap (TreapMap mugF) Noun Noun} {L : LongB FinMap} {j h : Noun} {b : Bell}
    {m : Bool} {x : Straight (TreapMap mugF)} (hs : softR D L j h b m = some x) : NoLti x.blocks := by
  unfold softR at hs
  split at hs
  · cases hs
  · split at hs
    · obtain ⟨_, -, hs⟩ := Option.bind_eq_some_iff.1 hs
      obtain ⟨nm, -, hs⟩ := Option.bind_eq_some_iff.1 hs
      exact noLti_of_opt (Comp.finishLFCS2_noLti hs)
    · cases hs

/-- **The `SameO` that `softR_moves` takes from `OptRing`, from the totality of ONE side**
(statement (R), `sameO_of_total`): two soft forms whose ring-erased soft models are equal are
`RingSameN` (`softR_rings`) with uniform rings (`softR_uniform`), and the first has no `%lti` end
(`softR_noLti`); so its `OptTotal` is all (R) needs. -/
theorem sameO_softR {Ar : ArmsP} (hop : Ar.optimize = optimizeP) {D : CompData FinMap (TreapMap mugF) Noun Noun}
    {L L' : LongB FinMap} {j h j' h' : Noun} {b : Bell} {x x' : Straight (TreapMap mugF)}
    (e0 : softR (noRingD D) L j h b false = softR (noRingD D) L' j' h' b false)
    (hs : softR D L j h b false = some x) (hs' : softR D L' j' h' b false = some x') (ht : OptTotal x) :
    SameO Ar x x' := by
  obtain ⟨s0, hs0, hsame⟩ := ringRel_some (softR_rings D L j h b false).1 hs
  rw [e0] at hs0
  obtain ⟨s1, hs1, hsame'⟩ := ringRel_some (softR_rings D L' j' h' b false).1 hs'
  rw [hs0] at hs1
  cases hs1
  exact ringSameN_symm (sameO_of_total hop (softR_uniform D L' j' h' b false x' hs')
    (softR_uniform D L j h b false x hs) (ringSameN_trans hsame' (ringSameN_symm hsame)) (softR_noLti hs) ht)

/-- **Where the form is the soft model's, the reference is the soft model** (`SoftAt`: `refR` does
not answer, or the final pass pessimizes, `refS_pes`). -/
theorem refS_of_softAt {D : CompData FinMap (TreapMap mugF) Noun Noun} {L : LongB FinMap} {j h : Noun} {b : Bell}
    {x : Straight (TreapMap mugF)} (hsa : SoftAt D L j h b) (hs : softR D L j h b false = some x) :
    refS D L j h b false = some x := by
  rcases hsa with h0 | hp
  · cases ep : D.pes L j h b with
    | none =>
      unfold refS
      rw [if_neg (fun hc => hc.2 ep), h0]
      exact hs
    | some np => exact (refS_pes (by rw [ep]; exact Option.some_ne_none np)).trans hs
  · exact (refS_pes hp).trans hs

/-- **`softR_moves`' USE OF `hO` AT THE TABLE, FROM THE RUN FACTS** (track L2 of 2026-12-09): at a
source state of `Rd17 ArP` where the form is the soft model's (`SoftAt`; at both uses of
`finTabOK_of_left` the source is an `I17` state with `pes ≠ ~`), the pair `softR_moves` forms is
`SameO` by `sameO_softR`, the source's `OptTotal` by `optTotal_refS` at `refOptFacts_rd17`. -/
theorem sameO_softR_tab (H : NaryRunFacts finT (Rd17 ArP)) {st : PSt} {b0 : Bell} (hw : Rd17 ArP st b0)
    {L' : LongB FinMap} {j' h' : Noun} {b : Bell} {x x' : Straight (TreapMap mugF)}
    (e0 : softR (noRingD (DOf tabOf)) st.long st.jets (A 0) b false =
      softR (noRingD (DOf tabOf)) L' j' h' b false)
    (hsa : SoftAt (DOf tabOf) st.long st.jets (A 0) b)
    (hs : softR (DOf tabOf) st.long st.jets (A 0) b false = some x)
    (hs' : softR (DOf tabOf) L' j' h' b false = some x') : SameO ArP x x' := by
  have hk : ∃ e, FinMap.get st.long.code b = some e := by
    obtain ⟨nb, hnb⟩ := softR_realOf hs
    cases e : Treap.get st.long.code b with
    | none => simp [realOf, e] at hnb
    | some v => exact ⟨v, e⟩
  exact sameO_softR rfl e0 hs hs' (optTotal_refS (refS_of_softAt hsa hs) (refOptFacts_rd17 H hw hk x))

/-- **An `I17` state is a state where the compile step runs, at every bell** (`Rd14`'s left
disjunct; `jets-hot = ~` by `PGood9.hot`): the sources of both moves are `Rd17 ArP` states. -/
theorem rd17_of_i17 {st : PSt} (hi : I17 st) (b : Bell) : Rd17 ArP st b :=
  ⟨⟨hi.1.2, Or.inl ⟨hi.1.1, hi.2.good8.good7.good6⟩⟩, hi.2.hot⟩

end Glue
end SkaModel
end Formalization

open Formalization SkaModel Glue in
#check @softR_noLti
open Formalization SkaModel Glue in
#check @sameO_softR
open Formalization SkaModel Glue in
#check @refS_of_softAt
open Formalization SkaModel Glue in
#check @sameO_softR_tab
open Formalization SkaModel Glue in
#check @rd17_of_i17
open Formalization SkaModel Glue in
#print axioms sameO_softR_tab
open Formalization SkaModel Glue in
#print axioms rd17_of_i17
