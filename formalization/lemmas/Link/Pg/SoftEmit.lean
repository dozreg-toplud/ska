import lemmas.RunS.SoftKeeps
import lemmas.Link.MoldsGen
import lemmas.Link.Lib.All

/-!
# The callees of `+soft-emit`: the Lean side of their entries (track PG, run four)

* The mode of `gen` (`drop`) through the functions of the text of `+soft-emit` (Hoon 5439): the instances `KeepsDrop`
  that the tactic `l2_drops` of the link scripts looks for, from the theorems `KeepsCD` of
  `lemmas/RunS/SoftKeeps.lean` (no hypothesis on the state).  The generated instance (`keeps=True` of an entry,
  `unfold model; keeps_drop`) does not see through `monoTryCall` of `softTry` nor through the loops.
* `snoc_some_l2`: `+snoc` of a `(list (unit @uvre))` and a `[~ r]` written out, as the Nock of `+soft-try` (Hoon 5672,
  `(snoc (turn (flatten-need tem) some) `pre)`) leaves it: the item is the cell `[0 r]`, not the text `unitNoun A
  (some r)` that `snoc_l2` reads.  `listNoun_const_unit`: the list `(turn out |=(* ``zero))` of the same hop.
* `l2_gen_open` (a loop step of an entry, `alts`): a `gen` that a callee returned, of a known mode, taken apart
  into its fields.  A model that calls `re` inline after a callee builds `{ w with re := w.re + 1 }`: its later
  hypotheses hold the mode as `w.drop`, the run (rewritten by the fact of `l2_drops`) as `false`, and the link of
  the next callee finds no hypothesis for its state (`+soft-try`: `+emit` after two `re`).
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp Compiler Pill

open Lean Elab Tactic Meta in
/-- Every `gen` `w` of the context with a hypothesis `w.drop = false` (the facts of `l2_drops`) is taken apart into
its fields and the mode is substituted: no `w.drop` is left in a hypothesis.  Fails when there is no such `gen`. -/
elab "l2_gen_open" : tactic => withMainContext do
  let lctx ← getLCtx
  let mut ws : Array FVarId := #[]
  for d in lctx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if let some (_, lhs, rhs) := ty.eq? then
      if rhs.isConstOf ``Bool.false && lhs.isAppOf ``SkaModel.Comp.Gen.drop then
        let w := lhs.appArg!
        if w.isFVar && !ws.contains w.fvarId! then ws := ws.push w.fvarId!
  if ws.isEmpty then throwError "l2_gen_open: no gen of a known mode among the hypotheses"
  for w in ws do
    let goal ← getMainGoal
    let subgoals ← goal.cases w
    replaceMainGoal (subgoals.toList.map (·.mvarId))
  evalTactic (← `(tactic| ((try dsimp only at *) <;> (try subst_vars))))

variable {Map : Type → Type} [HoonMap Map]

instance keepsDrop_monoTryCall (ned : Need) (opt sub pes : Nat) :
    KeepsDrop (monoTryCall ned opt sub pes : CM Map Nat) :=
  ⟨fun g r h => (SkaModel.RunSpec.KeepsCD.monoTryCall ned opt sub pes g r.1 r.2 h).2⟩

instance keepsDrop_softTry (src : Nat) (ned : Need) (pre f nxt : Nat) :
    KeepsDrop (softTry src ned pre f nxt : CM Map Nat) :=
  ⟨fun g r h => (SkaModel.RunSpec.KeepsCD.softTry src ned pre f nxt g r.1 r.2 h).2⟩

instance keepsDrop_reN (n : Nat) : KeepsDrop (reN n : CM Map (List Nat)) :=
  ⟨fun g r h => (SkaModel.RunSpec.KeepsCD.reN n g r.1 r.2 h).2⟩

instance keepsDrop_softFlagLoop (f0 : Nat) (tops : List (Nat × Nat × Need)) (fla : List Nat) (nxt : Nat) :
    KeepsDrop (softFlagLoop f0 tops fla nxt : CM Map (Nat × Nat)) :=
  ⟨fun g r h => (SkaModel.RunSpec.KeepsCD.softFlagLoop f0 tops fla nxt g r.1 r.2 h).2⟩

instance keepsDrop_softFlag (s : SoftCall) (ops : List Pole) (tries : List (Nat × Nat × Need)) (ht lt : Jmp)
    (fail : Nat) : KeepsDrop (softFlag s ops tries ht lt fail : CM Map Nat) :=
  ⟨fun g r h => (SkaModel.RunSpec.KeepsCD.softFlag s ops tries ht lt fail g r.1 r.2 h).2⟩

/-- `+snoc` of a list of units and the unit `[~ b]` written as a cell. -/
theorem snoc_some_l2 (lib : Lib) (l : List (Option Nat)) (b : Nat) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C snoc.battery (C (C (listNoun (unitNoun A) l) (C (A 0) (A b))) layer2)) snoc.battery
      = some (Tone.zero (listNoun (unitNoun A) (l ++ [some b]))) :=
  snoc_l2 lib (unitNoun A) l (some b) gul tr

/-- A list whose noun is `~` is empty (the loop of `flag`, Hoon 5529: `?~(t.fla f0 i.t.fla)` after the split of the
test). -/
theorem listNoun_nil_of {α : Type} {f : α → Noun} {l : List α} (h : A 0 = listNoun f l) : l = [] := by
  cases l with
  | nil => rfl
  | cons x t => simp [listNoun] at h

/-- A list whose noun is not `~` has a head. -/
theorem listNoun_cons_of {α : Type} {f : α → Noun} {l : List α} (h : ¬ A 0 = listNoun f l) : ∃ p t, l = p :: t := by
  cases l with
  | nil => exact absurd rfl h
  | cons x t => exact ⟨x, t, rfl⟩

/-- The last loop of `+soft-emit` (Hoon 5625, the tries where no block of the bond reads a register they define):
each try goes on to the one before it. -/
def softTriesLoop (fail : Nat) : List (Nat × Nat × Need) → Nat → CM Map Nat
  | [], nxt => pure nxt
  | (_, r, n) :: tops, nxt => do
    let m ← monoTryCall n nxt r fail
    softTriesLoop fail tops m

/-- The loop is the fold of the model `softEmit`. -/
theorem softTriesLoop_eq (fail : Nat) : ∀ (tops : List (Nat × Nat × Need)) (nxt : Nat),
    (softTriesLoop fail tops nxt : CM Map Nat) = tops.foldlM (fun nxt (_, r, n) => monoTryCall n nxt r fail) nxt
  | [], _ => rfl
  | (_, r, n) :: tops, nxt => by
    rw [softTriesLoop, List.foldlM_cons]
    exact congrArg _ (funext fun m => softTriesLoop_eq fail tops m)

instance keepsDrop_softTriesLoop (fail : Nat) (tops : List (Nat × Nat × Need)) (nxt : Nat) :
    KeepsDrop (softTriesLoop fail tops nxt : CM Map Nat) := by
  induction tops generalizing nxt with
  | nil => unfold softTriesLoop; keeps_drop
  | cons t tops ih =>
    obtain ⟨q, r, n⟩ := t
    unfold softTriesLoop
    exact keepsDrop_bind' (keepsDrop_monoTryCall n nxt r fail) (fun m => ih m)

/-- `+snoc` of a `(list pole)` and an `[%imm n r]` written out (the gate `flag` of `+soft-emit`, Hoon 5534:
`(snoc ops [%imm 0 f0])`). -/
theorem snoc_imm_l2 (lib : Lib) (l : List Pole) (n : Noun) (r : Nat) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C snoc.battery (C (C (listNoun Pole.toNoun l) (C (A 7171433) (C n (A r)))) layer2)) snoc.battery
      = some (Tone.zero (listNoun Pole.toNoun (l ++ [Pole.imm n r]))) :=
  snoc_l2 lib Pole.toNoun l (Pole.imm n r) gul tr

/-- The list of one `[~ z]` per item is the encoder of `map (fun _ => some z)` (Hoon 5679, `(turn out |=(* ``zero))`). -/
theorem listNoun_const_unit (z : Nat) (l : List Nat) :
    listNoun (fun _ => C (A 0) (A z)) l = listNoun (unitNoun A) (l.map fun _ => some z) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [listNoun, List.map_cons, unitNoun, ih]

#print axioms listNoun_const_unit
#print axioms keepsDrop_softTry
#print axioms keepsDrop_softFlag
#print axioms snoc_some_l2
#print axioms snoc_imm_l2
#print axioms softTriesLoop_eq

end Link
end Formalization
