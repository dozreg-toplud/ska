import lemmas.Glue.TabOf
import lemmas.Ska.SccLoopKeys

/-!
# The table's need at a bell whose loop answers (track K53; K52's M1, read)

K52's M1 asked: "the model's table has a need at every callee below a bell it answers at",
`(tabSrc cf L).below b c = true → tabSt cf L b ≠ none → ∃ nb, (tabOf cf).need L h c = some nb`.
AS STATED IT DOES NOT FOLLOW FROM THE DEFINITION OF THE TABLE MODEL: its premise "the table has a
state at `b`" gives nothing towards it, for the reason in the docstring of `TableLeaves.ans` (that
state says nothing of what `b`'s compiles read).  No counter-model is exhibited here: whether the
conclusion can fail is the question of the model's totality at `c`, below.

* `(tabOf cf).need L h c` is `(tabSt cf L c).bind (·.ml c)`: the entry of `map-local` at `c` in the
  final state of the loop ON THE SCC OF `c`.
* `tabSt cf L b` is `compileSccIn` on the SCC of `b` at the environment `envBelow`, which reads at a
  bell `c` below `(tabSt cf L c).bind (·.ml c)`, that is `none` where the table has no state at `c`.
  The loop's member compile is TOTAL: where the model's run does not answer (a callee with no need
  is one cause) `compRealS2` reads `[%none ~]`.  So the loop on `b` can end, and the table have a
  state at `b`, while the table has no state at a callee `c` below.  (At a `doneT` bell `b` the
  state exists ALWAYS: `tabOf_done`.)

THE WEAKEST PREMISE is at the CALLEE: the table has a state at `c` (and `c` is a member of its own
SCC: a key of the code table).  Then the need is a theorem, `tabNeed_some` below: every member has
an entry of `map-local` after `compileSccIn` (`compileSccIn_ml_some`, `tabOf_done`).  And "the
table has a state at `c`" is, by `tabOf_run_iff`, "the model's loop on the SCC of `c` answers at
some fuel": at a `doneT` callee ALWAYS (`tabNeed_done`: M1 is unconditional at a one-bell callee),
at a callee in a swept SCC a fact of kind M2 (the model's loop is `Ranked`: its totality), NOT a
fact about the compiler's state.  No invariant of `nary.cache` is needed for M1.
-/

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Ana Bake PokeM Compiler Pill Hoon AnnotSF SccLoop

/-- **M1 at a one-bell callee, with no premise**: at a bell alone in its SCC that does not call
itself the table always has a need (`tabOf_done`; it is the `need-new` of the model's `%done`
compile, or `[%none ~]` where that compile does not answer). -/
theorem tabNeed_done (cf : Nat) (L : LongB FinMap) (h : Noun) {c : Bell} (hd : doneT L c = true) :
    ∃ nb, (tabOf cf).need L h c = some nb :=
  ⟨_, (tabOf_done cf L h hd).2.2.1⟩

/-- **M1 from a state of the table AT THE CALLEE** (track K53): where the model's loop on the SCC
of `c` answers (`tabSt cf L c = some s`) and `c` is a member of its SCC (a key of the code table,
`mem_sccL`), the table has a need at `c`. -/
theorem tabNeed_some (cf : Nat) (L : LongB FinMap) (h : Noun) {c : Bell} {s : St Noun NeedOrd}
    (hs : tabSt cf L c = some s) (hc : c.toNoun ∈ sccL L c) : ∃ nb, (tabOf cf).need L h c = some nb := by
  cases hd : doneT L c with
  | true => exact tabNeed_done cf L h hd
  | false =>
    have hrun := hs
    rw [tabOf_run_iff, hd] at hrun
    have hml := compileSccIn_ml_some _ _ _ _ hrun c.toNoun hc
    obtain ⟨nb, hnb⟩ := Option.isSome_iff_exists.1 hml
    refine ⟨nb, ?_⟩
    show ((tabSt cf L c).bind fun x => x.ml c.toNoun) = some nb
    rw [hs]; exact hnb

#check @tabNeed_done
#check @tabNeed_some
#print axioms tabNeed_some

end Glue
end SkaModel
end Formalization
