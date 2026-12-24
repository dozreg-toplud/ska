import lemmas.Link.MoldsGen

/-!
# The callee's context after a state edit, for a caller in the hg form (track PG, run three)

An entry in the hg form (helper k3's soft arms, the arms of the shape walk) is no arm of the door by its entry: its
context is a noun `ctx` with a hypothesis `hg : ctx = C bat (C STATE pay)`, `STATE` the noun of the model's state
(`genShNoun g soft sofp cache s`).  The model edits the state (`+laze-sect` takes two identifiers) and then calls a
pure arm on the door's core WITH THE NEW STATE.  The callee's link asks "the context fits what my bell knows".  In the
pill the bells of the shape walk know nearly all of `gen` (`re = 0`, `bo = 1`, the mode, the empty tables: the one
caller starts from the fresh `gen`), so the fact does not hold at any noun in the state's place; it holds at the
state with OTHER VALUES OF THE MODEL'S STATE, because an edit of the model's state changes only places of which the
callee's bell knows nothing, and every other place holds the very noun of the caller's own context.

* `den_edit p`: "this noun fits this knowledge", for the noun at the path `p` of the caller's context after an edit:
  nothing known (`trivial`); the same noun as at `p` in the caller's context (`den_from` with the caller's own
  fact, the comparison of the knowledges checked by the kernel where it stands); a cell, part by part.
* `den_door_edit`: `den_door` with `den_edit` at the state.
* `l2_fields h`: `h : ∀ (x : T) .., P x` with `T` a structure becomes `∀ fields .., P ⟨fields⟩`, so that the fact
  is a rewrite rule at any values of the fields (a pattern `x.idg` with `x` to be found matches nothing).
-/

namespace Formalization
namespace Link

open Nock SkaModel

theorem slotAtPath_here (x : Noun) : slotAtPath x [] = some x := by cases x <;> rfl

theorem slotAtPath_hd (h t : Noun) (p : List Bool) {r : Option Noun} (hr : slotAtPath h p = r) :
    slotAtPath (C h t) (false :: p) = r := hr

theorem slotAtPath_tl (h t : Noun) (p : List Bool) {r : Option Noun} (hr : slotAtPath t p = r) :
    slotAtPath (C h t) (true :: p) = r := hr

/-- `slotAtPath x p = some y` along the cells of `x`, the part at the end compared as it stands (`rfl` does not
serve: at the end of the path the definition of `slotAtPath` looks at the noun first, and a part such as `modeNoun
g.drop` or the noun of a map is no constructor). -/
syntax "slot_path" : tactic
macro_rules
  | `(tactic| slot_path) => `(tactic| first
      | exact slotAtPath_here _
      | (refine slotAtPath_hd _ _ _ ?_; slot_path)
      | (refine slotAtPath_tl _ _ _ ?_; slot_path))

/-- The noun at the path `p` of the caller's context, after an edit of the model's state, fits what the callee's
bell knows of that place. -/
syntax "den_edit " term:max : tactic
macro_rules
  | `(tactic| den_edit $p) => `(tactic| first
      | exact trivial
      | (refine den_from (mkStore_ok _) $p ‹den _ _ (C _ (C _ _))› ?_ ?_; (focus slot_path); l2_krfl)
      | (apply den_cellI; (den_edit ($p ++ [false])); (den_edit ($p ++ [true])))
      | (simp [den, modeNoun, *]; done)
      | fail "den_edit: a place the callee's bell knows was edited")

/-- The context of a gate that was built INSIDE A TRAP of the door (the gate of a `+roll` in a loop: its context is the
trap's subject, cells over the door's core): each cell's head fits what the gate's bell knows of it (`den_fit!`),
the door's core at the end by `den_door!`.  For the key `den` of a `fold` (tools/linkgen/l2gen.py, `fold_alt`). -/
syntax "den_over" : tactic
macro_rules
  | `(tactic| den_over) => `(tactic| first
      | den_door!
      | (apply den_cellI; den_fit!; den_over)
      | fail "den_over: the context is not cells that fit over the door's core")

/-- `den_door!` for a callee called after an edit of the state: the battery and the payload are the caller's, the
new state fits place by place (`den_edit`). -/
syntax "den_door_edit" : tactic
macro_rules
  | `(tactic| den_door_edit) => `(tactic| first
      | (refine den_door (mkStore_ok _) ‹den _ _ (C _ (C _ _))› ?_ ?_ ?_ ?_ <;> (first | l2_krfl | den_edit [true, false]))
      | fail "den_door_edit: the context is not the door's core with what the bell knows")

open Lean Elab Tactic Meta in
/-- `l2_fields h`: the first binder of `h : ∀ (x : T), P x`, `T` a structure, is replaced by the fields of `T`:
`h : ∀ f1 .. fn, P ⟨f1, .., fn⟩`. -/
elab "l2_fields " h:ident : tactic => withMainContext do
  let hE ← elabTerm h none
  let ty ← whnfR (← instantiateMVars (← inferType hE))
  let .forallE _ dom _ _ := ty | throwError "l2_fields: the hypothesis is no `∀`"
  let dom ← whnfR dom
  let .const sname us := dom.getAppFn | throwError "l2_fields: the type of the binder is no structure"
  unless isStructure (← getEnv) sname do throwError "l2_fields: {sname} is no structure"
  let ctor := getStructureCtor (← getEnv) sname
  let ctorE := mkAppN (mkConst ctor.name us) dom.getAppArgs
  let pf ← forallBoundedTelescope (← inferType ctorE) (some ctor.numFields) fun xs _ => do
    mkLambdaFVars xs (mkApp hE (mkAppN ctorE xs))
  let pfTy ← inferType pf
  let pfTy ← Core.betaReduce pfTy
  let goal ← getMainGoal
  let fv := (← getLCtx).findFromUserName? h.getId
  let goal ← goal.assert h.getId pfTy pf
  let (_, goal) ← goal.intro1P
  let goal ← match fv with
    | some d => (goal.tryClear d.fvarId)
    | none => pure goal
  replaceMainGoal [goal]

#print axioms slotAtPath_here
#print axioms slotAtPath_hd
#print axioms slotAtPath_tl

end Link
end Formalization
