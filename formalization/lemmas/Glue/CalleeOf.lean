import lemmas.Glue.NaryFactsOf
import lemmas.Glue.LeftModel

/-!
# The field `callee` of `LinkedLeft` from the run facts (track L2 of 2026-12-09, glue)

`LinkedLeft.callee` (`Glue/Linked17Fin.lean`) is `callee_tab` (`Glue/LeftModel.lean`, tracks L5..L8:
NEEDNEW, REFANS and L1 theorems) at `RefOptFacts`, and `RefOptFacts` is `refOptFacts_of` at a state
of a class `W` where `NaryFacts finT W` holds.  The field's context gives such a state: `TrOf (Rd17
ArP)` is a state of `Rd17 ArP` with the field's `long`, `jets`, `hot`, and `hot = ~`.  Here it is
glued, at `W := Rd17 ArP`, with `NaryFacts finT (Rd17 ArP)` by `naryFacts_of` (`Glue/NaryFactsOf.lean`).

* `good6_of_rd17`: a state of `Rd17 ArP` has a `PGood6` state with its table (the reached state
  itself, or the state `good6_mid` gives after `+scc-of` at the mid state of `%full`).
* `codeInv_of_rd17`: so its table has the invariants `callee_tab` and `refOptFacts_of` ask
  (`CodeClosed`, `InfoCalls`, `TrapCalls`, `FlagsLoob`, `CodeAna`, `NoAx0`).
* `refOptFacts_rd17`: `RefOptFacts` at every key of the table of a `Rd17 ArP` state.
* **`calleeLeft_of`**: THE FIELD `callee`, word for word, from `NaryRunFacts finT (Rd17 ArP)`.
-/

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Ana Bake PokeM Compiler Pill Hoon AnnotSF

/-- **A state where the compile step runs has a `PGood6` state with its table**: a reached state
is `PGood6`; at the mid state of `%full` after `+ska-poke` from a reached state, `good6_mid` gives
`PGood6` of the state after `+scc-of` (`sccOfP_total`), whose table is the mid state's. -/
theorem good6_of_rd17 {st : PSt} {b : Bell} (h : Rd17 ArP st b) :
    ∃ st' : PSt, st'.long = st.long ∧ PGood6 OptTotal st' := by
  rcases h.1.2 with ⟨-, hg⟩ | ⟨st0, s0, f0, r, ⟨-, hg⟩, e1, rfl, rfl⟩
  · exact ⟨st, rfl, hg⟩
  · obtain ⟨q, hq⟩ := sccOfP_total r.1 r.2.1 st0.cache.sccs
    have e3 : ArP.sccOf r.1 r.2.1 st0.cache.sccs = some q := by rw [route17.sccOf]; exact hq
    exact ⟨{ st0 with long := r.2.1, jets := r.2.2.1, cache := { st0.cache with sccs := q.2 } }, rfl,
      good6_mid route17.skaPoke (skaKeeps_of_armP ArP route17.skaPoke jetsOfGood_P)
      (sccOfKeeps_of route17.sccOf) (sccOfIsK_of route17.sccOf) tarjanExists jetsOfCole6_P st0 s0 f0 hg r e1 q e3⟩

/-- **The invariants of the code table at a state where the compile step runs** (read off `PGood6`
as `fixOK_finT` reads them). -/
theorem codeInv_of_rd17 {st : PSt} {b : Bell} (h : Rd17 ArP st b) :
    CodeClosed st.long.code ∧ InfoCalls st.long.code ∧ TrapCalls st.long.code ∧
      FlagsLoob flagsOf st.long.code ∧ CodeAna (codeNoun flagsOf st.long.code) ∧
      ∀ b e, FinMap.get st.long.code b = some e → NoAx0 e.nomm := by
  obtain ⟨st', hl, hg6⟩ := good6_of_rd17 h
  have hg5 := hg6.good5
  obtain ⟨lib, hib⟩ := hg5.invB
  rw [← hl]
  exact ⟨hg5.good4.good3.good2.closed, hg5.good4.info, trapCalls_of_sites hg5.good4.sites, flagsLoob_good st' hg6,
    codeAna_of_good hg5, invB_noAx0 hib⟩

/-- **`RefOptFacts` at the table of a state where the compile step runs**, from the run facts
(track L2 of 2026-12-09): `refOptFacts_of` at `W := Rd17 ArP`, `NaryFacts finT (Rd17 ArP)` by
`naryFacts_of`, L1 by `finalStillT_tab`, the invariants by `codeInv_of_rd17`. -/
theorem refOptFacts_rd17 (H : NaryRunFacts finT (Rd17 ArP)) {st : PSt} {b0 : Bell} (hw : Rd17 ArP st b0) {c : Bell}
    (hk : ∃ e, FinMap.get st.long.code c = some e) (s : Straight (TreapMap mugF)) :
    RefOptFacts st.long st.jets (A 0) c s :=
  have ⟨hC, hI, hT, hFL, hana, hax⟩ := codeInv_of_rd17 hw
  refOptFacts_of (naryFacts_of H) hw hw.2 hC hI hT hFL hana hax hk (finalStillT_tab hC hI hT hFL hana hax c) s

/-- **THE FIELD `callee` OF `LinkedLeft`, WORD FOR WORD, FROM THE RUN FACTS** (track L2 of
2026-12-09): the state `TrOf (Rd17 ArP)` gives has `hot = ~` and the invariants of its table
(`codeInv_of_rd17`); `callee_tab` there, with `RefOptFacts` by `refOptFacts_rd17` at every form of
the reference (a key of the table: `softR_realOf` of `softR_of_refS`). -/
theorem calleeLeft_of (H : NaryRunFacts finT (Rd17 ArP)) :
    ∀ long jets hot b m, TabReach ArP long → InvB libP long → TrOf (Rd17 ArP) long jets hot →
      Comp.CalleeNeeds ((DOf tabOf).env long jets hot b m) (refN ArP (refS (DOf tabOf)) long jets hot) := by
  rintro _ _ _ b m - - ⟨st, b0, hw, rfl, rfl, rfl⟩
  obtain ⟨hC, hI, hT, hFL, hana, hax⟩ := codeInv_of_rd17 hw
  rw [hw.2]
  refine callee_tab hC hI hT hFL hana hax fun c s _ hs => refOptFacts_rd17 H hw ?_ s
  obtain ⟨nb, hnb⟩ := softR_realOf (softR_of_refS hs)
  cases e : Treap.get st.long.code c with
  | none => simp [realOf, e] at hnb
  | some v => exact ⟨v, e⟩

end Glue
end SkaModel
end Formalization

open Formalization SkaModel Glue in
#check @good6_of_rd17
open Formalization SkaModel Glue in
#check @codeInv_of_rd17
open Formalization SkaModel Glue in
#check @refOptFacts_rd17
open Formalization SkaModel Glue in
#check @calleeLeft_of
open Formalization SkaModel Glue in
#print axioms refOptFacts_rd17
open Formalization SkaModel Glue in
#print axioms calleeLeft_of
