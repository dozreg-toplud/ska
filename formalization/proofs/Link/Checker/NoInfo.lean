import Lean

/-!
# Elaboration without info trees

An info tree is Lean's record of every term a proof or a definition elaborates and of the goals before and after
every tactic step.  The editor shows it on hover and in the goal view; of a build from the command line nothing
reads it except the linter of unused variables.  For the generated files it is most of the memory: a generated
second-fact proof is one tactic block of several thousand steps over large goals, and a generated data definition
is one term of several thousand constructors.  The two forms below switch the recording off for what is inside
them, in a build from the command line only: in the editor (`Elab.inServer`) they do nothing.

Lean switches the recording on again for every command and for every task that elaborates a theorem's body, so a
switch for a whole file does not work; it has to stand inside the proof or the definition.
-/

namespace Formalization.Link

open Lean Elab Tactic in
/-- `link_no_info ( TACTICS )` runs the tactics, and in a build from the command line it runs them WITHOUT RECORDING
INFO TREES.  An info tree is Lean's record of every term a proof elaborates and of the goals before and after every
tactic step; the editor shows it on hover and in the goal view, and nothing else of a build reads it except the
linter of unused variables (which the generated files therefore switch off).  A generated second-fact proof is one
tactic block of several thousand steps over large goals, and its info trees are most of the memory of its file:
a case of the trap of `+run` (`RunTrap/SecondFact/s6_comp_run_0_nary_call_next_atom`) peaks at 1,771 MB with them and at 710 MB
without.  In the editor (`Elab.inServer`) the tactics run as usual, so a generated proof can still be stepped
through there.  The link scripts put the whole tactic proof of every generated theorem inside this.

One thing does change with the recording off: the record of a tactic step reads the goals that are not solved, and
that read also drops the solved goals from the list of goals.  A link tactic (`proofs/Link/Support`) that closes its goal by
assigning it (`link_kernel_rfl`) leaves it in the list, so a test "is a goal left" reads the list with `getUnsolvedGoals`,
never with `getGoals`. -/
elab "link_no_info " "(" t:tacticSeq ")" : tactic => do
  if Elab.inServer.get (← getOptions) then evalTactic t else withEnableInfoTree false (evalTactic t)

open Lean Elab Term in
/-- `link_no_info% TERM` elaborates the term, and in a build from the command line it does so WITHOUT RECORDING INFO
TREES.  The link scripts write the value of every generated data definition (the nouns and the tree of a table's
store, the rows of a table) inside this: `RunTrap/Store.lean` peaks at 0.8 GB with it and at 1.2 GB without. -/
elab "link_no_info% " t:term : term <= ty => do
  if Elab.inServer.get (← getOptions) then elabTermEnsuringType t ty
  else withEnableInfoTree false (elabTermEnsuringType t ty)

end Formalization.Link
