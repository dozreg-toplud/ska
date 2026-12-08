import lemmas.Glue.TabFrame
import lemmas.Glue.ClassStatic
import lemmas.Glue.Answers17

/-!
# The CHOICE fields `rest` and `finRest` of `LinkedLeft` are theorems (track TOP1, 2026-12-09)

Track MAP1 (report `track-MAP1.md`, section 1.4 and section 3 item 1; probe
`scratch-2026-12-09/map1/RestCheck.lean`) found that the fields `rest` and `finRest` of `LinkedLeft`
(`Glue/Linked17Fin.lean`, the hypothesis `hL` of `full17_linked`) hold with no premise.  This file has
them as theorems, and `LinkedLeft` drops the two fields (a pure narrowing of the top).
* `SofChoice` (moved here from `Glue/Linked17Fin.lean`): the choice of the gate's `sof`;
* **`sofChoice_exists`**: at every state and `COLE` the table environment's own `sofTest` is a choice
  (`sofIsTest_envOf`, `rfl`); the former field `finRest` is this theorem at any premises;
* **`restAll_sofChoice`**: `RestAll (fun st _ => SofChoice st) W` at ANY `W` (the former field `rest`
  asked it at `W := UnaryRun ArP`): the choice by `sofIsTest_envOf`, and the leaf `callees` from
  `PGood6`'s `InvB` (`invB_noAx0`, `dirOk_hint`), `InfoCalls` and `CodeClosed` with `tabSt_some`,
  `tabNeed_some`.
-/

set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Ana Bake PokeM Compiler Pill Hoon AnnotSF FinMap Tarjan SccLoop

/-- **THE CHOICE of the gate's `sof`** (CHOICE; the type of the field `FinRest.sofIs`): at the state's
table and the noun `COLE` of `call.cole`, the test `sof` is the gate's (`sofIsTest_envOf`; `rfl` at
`sofTest`). -/
def SofChoice (st : PSt) (COLE : Noun) (sof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool) : Prop :=
  ∀ ms p q c nb, SofIsTest (envTab st.long COLE (A 0) sof) (codeNoun flagsOf st.long.code) ms p q c nb

/-- **THE CHOICE EXISTS AT EVERY STATE** (track TOP1, from MAP1's probe `map1_sofChoice`): the table
environment's own `sofTest` (`sofIsTest_envOf`, `rfl`).  The former field `finRest` of `LinkedLeft`
is this theorem at any premises. -/
theorem sofChoice_exists (st : PSt) (COLE : Noun) : ∃ sof, SofChoice st COLE sof :=
  ⟨_, fun ms p q c nb => sofIsTest_envOf (codeNoun flagsOf st.long.code) COLE (tabOf.need st.long (A 0))
    (tabOf.sure st.long (A 0)) ms p q c nb⟩

/-- **`RestAll` AT THE CHOICE, AT ANY `W`** (track TOP1, from MAP1's probe `map1_rest`; the former
field `rest` of `LinkedLeft`, at `W := UnaryRun ArP`): the choice by `sofIsTest_envOf`, and every
call key of the nomm (`keyBells`, or `hintKeyBells` at a hinted nomm) has a `need` in the table: it is
a bell of the closed code (`PGood6`'s `InfoCalls`, `CodeClosed`; at a hint-free nomm `dirOk_hint`
from `InvB`), so `tabSt_some` and `tabNeed_some` at its own SCC. -/
theorem restAll_sofChoice {W : PSt → Bell → Prop} : RestAll (fun st _ => SofChoice st) W := by
  intro st b e hw hg hh he COLE h190
  refine ⟨_, fun ms p q c nb => sofIsTest_envOf (codeNoun flagsOf st.long.code) COLE (tabOf.need st.long (A 0))
    (tabOf.sure st.long (A 0)) ms p q c nb, ?_⟩
  intro b' hb'
  have hg5 := hg.good5
  obtain ⟨lib, hI⟩ := hg5.invB
  have hk : b' ∈ hintKeyBells e.nomm := by
    cases hd : e.nomm.noHint with
    | true =>
      rw [hd] at hb'
      rw [(dirOk_hint _ (dirOk_of_noAx0 _ (invB_noAx0 hI b e he) hd)).2]
      exact hb'
    | false => rw [hd] at hb'; exact hb'
  have hinf : b' ∈ nommInfos e.nomm := hintBells_sub_infos _ b' (hintKeyBells_sub _ b' hk)
  obtain ⟨e', he'⟩ := (hg5.good4.good3.good2.closed b e he).2 b' hinf
  obtain ⟨s, hs⟩ := tabSt_some st.long b'
  exact tabNeed_some st.long (A 0) hs (mem_sccL.2 ⟨⟨e', he'⟩, Compiler.Reach.refl b', Compiler.Reach.refl b'⟩)

end Glue
end SkaModel
end Formalization

open Formalization SkaModel Glue in
#check @Glue.SofChoice
open Formalization SkaModel Glue in
#check @Glue.sofChoice_exists
open Formalization SkaModel Glue in
#check @Glue.restAll_sofChoice
open Formalization SkaModel Glue in
#print axioms Glue.sofChoice_exists
open Formalization SkaModel Glue in
#print axioms Glue.restAll_sofChoice
