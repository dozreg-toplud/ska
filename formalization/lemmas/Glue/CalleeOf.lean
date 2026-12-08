import lemmas.Glue.FinEnv

/-!
# The field `callee` of `LinkedLeft` from the run facts (track L2 of 2026-12-09, glue)

`LinkedLeft.callee` (`Glue/Linked17Fin.lean`) is `callee_tab` (`Glue/LeftModel.lean`, tracks L5..L8:
NEEDNEW, REFANS and L1 theorems) at `RefOptFacts`, and `RefOptFacts` is `refOptFacts_of` at a state
of a class `W` where `NaryFacts finT W` holds.  The field's context gives such a state: `TrOf (Rd17
ArP)` is a state of `Rd17 ArP` with the field's `long`, `jets`, `hot`, and `hot = ~`.  Here it is
glued, at `W := Rd17 ArP`, with `NaryFacts finT (Rd17 ArP)` by `naryFacts_finT` (`Glue/FinEnv.lean`:
`naryFacts_of` at the theorem `naryCtx_finT`).

* `codeInv_of_rd17` (`Glue/FinEnv.lean` since track L3): a state of `Rd17 ArP` has a table with the
  invariants `callee_tab` and `refOptFacts_of` ask (`CodeClosed`, `InfoCalls`, `TrapCalls`,
  `FlagsLoob`, `CodeAna`, `NoAx0`).
* `refOptFacts_rd17`: `RefOptFacts` at every key of the table of a `Rd17 ArP` state.
* **`calleeLeft_of`**: THE FIELD `callee`, word for word, from `NaryRunFacts finT (Rd17 ArP)`.
-/

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Ana Bake PokeM Compiler Pill Hoon AnnotSF

/-- **`RefOptFacts` at the table of a state where the compile step runs**, from the run facts
(track L2 of 2026-12-09): `refOptFacts_of` at `W := Rd17 ArP`, `NaryFacts finT (Rd17 ArP)` by
`naryFacts_finT`, L1 by `finalStillT_tab`, the invariants by `codeInv_of_rd17`. -/
theorem refOptFacts_rd17 (H : NaryRunFacts finT (Rd17 ArP)) {st : PSt} {b0 : Bell} (hw : Rd17 ArP st b0) {c : Bell}
    (hk : ∃ e, FinMap.get st.long.code c = some e) (s : Straight (TreapMap mugF)) :
    RefOptFacts st.long st.jets (A 0) c s :=
  have ⟨hC, hI, hT, hFL, hana, hax⟩ := codeInv_of_rd17 hw
  refOptFacts_of (naryFacts_finT H) hw hw.2 hC hI hT hFL hana hax hk (finalStillT_tab hC hI hT hFL hana hax c) s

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
#check @refOptFacts_rd17
open Formalization SkaModel Glue in
#check @calleeLeft_of
open Formalization SkaModel Glue in
#print axioms refOptFacts_rd17
open Formalization SkaModel Glue in
#print axioms calleeLeft_of
