import proofs.Link.Support.MoldsGen

/-!
# The callee's context after a state edit, for a caller in the hg form

An entry in the hg form (the soft arms of `spec-24.txt`, the arms of the shape walk) is no arm of the door by its entry: its
context is a noun `ctx` with a hypothesis `hg : ctx = C bat (C STATE pay)`, `STATE` the noun of the model's state
(`genShNoun g soft sofp cache s`).  The model edits the state (`+laze-sect` takes two identifiers) and then calls a
pure arm on the door's core WITH THE NEW STATE.  The callee's link asks "the context fits what my bell knows".  In the
pill the bells of the shape walk know nearly all of `gen` (`re = 0`, `bo = 1`, the mode, the empty tables: the one
caller starts from the fresh `gen`), so the fact does not hold at any noun in the state's place; it holds at the
state with OTHER VALUES OF THE MODEL'S STATE, because an edit of the model's state changes only places of which the
callee's bell knows nothing, and every other place holds the very noun of the caller's own context.

* `prove_fits_edit p`: "this noun fits this knowledge", for the noun at the path `p` of the caller's context after an edit:
  nothing known (`trivial`); the same noun as at `p` in the caller's context (`fits_from` with the caller's own
  fact, the comparison of the knowledges checked by the kernel where it stands); a cell, part by part.
* `prove_fits_door_edit`: `prove_fits_door` with `prove_fits_edit` at the state.
* `link_fields h`: `h : ∀ (x : T) .., P x` with `T` a structure becomes `∀ fields .., P ⟨fields⟩`, so that the fact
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
syntax "prove_fits_edit " term:max : tactic
macro_rules
  | `(tactic| prove_fits_edit $p) => `(tactic| first
      | exact trivial
      | (refine fits_from (mkStore_ok _) $p ‹fits _ _ (C _ (C _ _))› ?_ ?_; (focus slot_path); link_kernel_rfl)
      | (apply fits_cellI; (prove_fits_edit ($p ++ [false])); (prove_fits_edit ($p ++ [true])))
      | (simp [fits, modeNoun, *]; done)
      | fail "prove_fits_edit: a place the callee's bell knows was edited")

/-- The context of a gate that was built INSIDE A TRAP of the door (the gate of a `+roll` in a loop: its context is the
trap's subject, cells over the door's core): each cell's head fits what the gate's bell knows of it (`prove_fits!`),
the door's core at the end by `prove_fits_door!`.  For the key `fits` of a `fold` (proofs/generated/tools/linkgen/secondfact.py, `fold_alt`). -/
syntax "prove_fits_over" : tactic
macro_rules
  | `(tactic| prove_fits_over) => `(tactic| first
      | prove_fits_door!
      | (apply fits_cellI; prove_fits!; prove_fits_over)
      | fail "prove_fits_over: the context is not cells that fit over the door's core")

/-- `prove_fits_door!` for a callee called after an edit of the state: the battery and the payload are the caller's, the
new state fits place by place (`prove_fits_edit`). -/
syntax "prove_fits_door_edit" : tactic
macro_rules
  | `(tactic| prove_fits_door_edit) => `(tactic| first
      | (refine fits_door (mkStore_ok _) ‹fits _ _ (C _ (C _ _))› ?_ ?_ ?_ ?_ <;> (first | link_kernel_rfl | prove_fits_edit [true, false]))
      | fail "prove_fits_door_edit: the context is not the door's core with what the bell knows")

open Lean Elab Tactic Meta in
/-- `link_fields h`: the first binder of `h : ∀ (x : T), P x`, `T` a structure, is replaced by the fields of `T`:
`h : ∀ f1 .. fn, P ⟨f1, .., fn⟩`. -/
elab "link_fields " h:ident : tactic => withMainContext do
  let hE ← elabTerm h none
  let ty ← whnfR (← instantiateMVars (← inferType hE))
  let .forallE _ dom _ _ := ty | throwError "link_fields: the hypothesis is no `∀`"
  let dom ← whnfR dom
  let .const sname us := dom.getAppFn | throwError "link_fields: the type of the binder is no structure"
  unless isStructure (← getEnv) sname do throwError "link_fields: {sname} is no structure"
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

end Link
end Formalization
