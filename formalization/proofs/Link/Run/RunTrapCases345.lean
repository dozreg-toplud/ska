import proofs.Link.Support.GrowFormSoft
import proofs.Link.Run.RunTrapHintsCons
import proofs.Model.Ska.CollapseSpecSoft

/-!
# Support facts for the cases `%3`, `%4`, `%5` of the trap of `+run`

The three cases call `+collapse-lazy-atom` where the goal is `%next` (model `collapseLazyAtomLS`, linked in the
modules of the walk; its mode instance `keepsDropS_collapseLazyAtomLS` is in proofs/Link/Support/GrowFormSoft.lean).  One fact about
that model, used by the case scripts of `proofs/generated/tools/linkgen/spec-01.txt`:

* `+collapse-lazy-atom` returns only at a jump with no arguments (its own `?>  =(~ args.then.nex)`, runs
  first): the test `th.args = []` that the cases `%4` and `%5` make after it (Hoon 4240, 4267) is settled where
  the callee returned.
* `re2_collapse_args`: the same fact in the form of the opened hypothesis of `%5`.
* `liftS_doneBlocks_bind`: the model's `doneBlocks` (the goal `%done` of `%3` and `%5`) as four binds.
* `keepsDrop_forl`: the mode instance of `+forl` (the goal `%next` of `%3` and `%5`).
* `link_grow_nested`: `link_grow_past` with the binds nested to the right at every step (`%5`).
* `link_drops_new`: the mode fact of a callee whose equation comes into the context after the opening (a loop step).
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp

variable {Map : Type → Type}

/-- `+collapse-lazy-atom` returns only at a jump with no arguments. -/
theorem collapseLazyAtomLS_args {S : Type} [HoonSet S] [HoonMap Map] {nex : NextL S} {s : GenSf Map}
    {r : Option (Nat × Nat) × GenSf Map} (h : collapseLazyAtomLS nex s = some r) : nex.th.args = [] := by
  apply Classical.byContradiction
  intro hne
  simp [collapseLazyAtomLS, hne] at h

/-- A bind whose front part is `+collapse-lazy-atom`, where the whole returned: the jump has no arguments.  In the
form the opened hypothesis of a case has (`unfold stepS at he`, the goal `%next`). -/
theorem collapseLazyAtomLS_bind_args {S β : Type} [HoonSet S] [HoonMap Map] {laz : Lazy S} {th : Jmp}
    {k : Option (Nat × Nat) → CMS Map β} {s : GenSf Map} {rs : β × GenSf Map}
    (h : (collapseLazyAtomLS (⟨laz, th⟩ : NextL S) >>= k) s = some rs) : th.args = [] := by
  rcases hm : collapseLazyAtomLS (⟨laz, th⟩ : NextL S) s with _ | r
  · simp [bind, StateT.bind, hm] at h
  · exact collapseLazyAtomLS_args hm

/-- `%5` at the goal `%next` (the hypothesis of the case, opened): two registers, then `+collapse-lazy-atom`, which
returned: the jump has no arguments (the test of Hoon 4267 is settled). -/
theorem re2_collapse_args {S β γ : Type} [HoonSet S] [HoonMap Map] {laz : Lazy S} {th : Jmp}
    {k1 : Nat → Nat → Option (Nat × Nat) → CMS Map γ} {k2 : Nat → Nat → γ → CMS Map β} {s : GenSf Map}
    {rs : β × GenSf Map}
    (h : (liftS re >>= fun rp => liftS re >>= fun rq =>
      (collapseLazyAtomLS (⟨laz, th⟩ : NextL S) >>= k1 rp rq) >>= k2 rp rq) s = some rs) : th.args = [] := by
  have h1 : ∀ (f : Nat → CMS Map β) (s : GenSf Map),
      (liftS re >>= f) s = f s.g.re ⟨{ s.g with re := s.g.re + 1 }, s.soft, s.sofp⟩ := fun _ _ => rfl
  simp only [h1, bind_assoc] at h
  exact collapseLazyAtomLS_bind_args h

/-- `liftS` over a bind (any map; the same fact at the treap map is `liftS_bind` of proofs/Sound/Run/RunEquiv.lean). -/
private theorem liftS_bindA {α β : Type} [HoonMap Map] (x : CM Map α) (f : α → CM Map β) :
    liftS (x >>= f) = (liftS x >>= fun a => liftS (f a) : CMS Map β) := by
  funext s
  simp only [liftS, bind, StateT.bind]
  cases x s.g <;> rfl

private theorem liftS_pureA {α : Type} [HoonMap Map] (a : α) : liftS (pure a : CM Map α) = (pure a : CMS Map α) := rfl

/-- **The two blocks of the goal `%done`** (the cases `%3` and `%5`, Hoon 4204 to 4207 and 4256 to 4259), as the four
steps the Hoon writes: two registers, two blocks.  A case rewrites its model by this, in the hypothesis and in the
goal, so that each step is a bind of its own (the composition takes one bind per callee). -/
theorem liftS_doneBlocks_bind {β : Type} [HoonMap Map] (k : Nat × Nat → CMS Map β) :
    (liftS (doneBlocks (Map := Map)) >>= k) =
      (liftS re >>= fun r0 => liftS re >>= fun r1 =>
        liftS (emit ⟨[], [Pole.imm (A 0) r0], Termin.don r0⟩) >>= fun o0 =>
        liftS (emit ⟨[], [Pole.imm (A 1) r1], Termin.don r1⟩) >>= fun o1 => k (o0, o1)) := by
  unfold doneBlocks
  simp only [liftS_bindA, liftS_pureA, bind_assoc, pure_bind]

/-- `+forl` keeps the mode of `gen` (`DK.ok_forl` of proofs/Sound/Run/DropDefs.lean in the form of the linking side, as the
instances of proofs/Link/Support/GrowFormSoft.lean): the link of the `+emit` that follows it in `%3` and `%5` asks `drop = false`
at the state `+forl` returned. -/
instance keepsDrop_forl [HoonMap Map] (r o : Nat) : KeepsDrop (forl r o : CM Map (Nat × Nat)) :=
  ⟨fun g x h => (Formalization.SkaModel.DK.ok_forl r
    (by first | exact trivial | exact Formalization.SkaModel.DK.OkTriv.triv _) o
    (by first | exact trivial | exact Formalization.SkaModel.DK.OkTriv.triv _)).keep g x.1 x.2 h⟩

open Lean Elab Tactic Meta in
/-- **The mode fact of a callee whose equation came into the context AFTER the opening.**  `link_drops` runs once, in
the opening, over the equations the model's hypothesis gives there.  In `%3` and `%5` the equation of `+forl` stands
under a `match` on the product of `+collapse-lazy-atom` and comes out only when the run has split that product: no
`drop = false` for the state `+forl` returned, and the `+emit` after it fails in its context.  This step states
`w.drop = g.drop` (by `drop_of`, as `link_drops`) for every equation `m g = some (x, w)` of a model on `gen` whose
returned state `w` is a variable with NO mode fact in the context, and rewrites it by the facts there.  It fails when
there is none, so it can stand in the loop (`alts`). -/
elab "link_drops_new" : tactic => withMainContext do
  let mut n := 0
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let goal ← getMainGoal
    let pf? ← goal.withContext do
      try
        let pf ← mkAppM ``Formalization.Link.drop_of #[d.toExpr]
        let ty ← instantiateMVars (← inferType pf)
        unless ty.isAppOfArity ``Eq 3 && (ty.getArg! 1).isAppOfArity ``Gen.drop 2 do return none
        let w ← whnfR (ty.getArg! 1).appArg!
        unless w.isFVar do return none
        for d2 in ← getLCtx do
          if d2.isImplementationDetail then continue
          let t2 ← instantiateMVars d2.type
          if t2.isAppOfArity ``Eq 3 && (t2.getArg! 1).isAppOfArity ``Gen.drop 2 then
            if (← whnfR (t2.getArg! 1).appArg!) == w then return none
        pure (some (pf, ty))
      catch _ => pure none
    if let some (pf, ty) := pf? then
      let goal ← goal.assert `hdrop ty pf
      let (_, goal) ← goal.intro1P
      replaceMainGoal [goal]
      let id := mkIdent `hdrop
      evalTactic (← `(tactic| ((try dsimp only at $id:ident) <;> (try simp only [*] at $id:ident))))
      n := n + 1
  if n == 0 then throwError "link_drops_new: every returned state of a model on gen has its mode fact"

/-- `link_grow_past` (proofs/Link/Run/RunTrapHintsCons.lean) with the binds of the model's text nested to the right before every step.
In `%5` the block of the comparison is made by a `match` on the goal whose branches are binds of their own (`+forl`,
then `+emit`), in front of the rest of the case: `(m >>= f) >>= rest`.  The `match` stands on the product of
`+collapse-lazy-atom`, so it reduces only when the composition has passed that callee; the nesting is done then. -/
syntax "link_grow_nested " "(" term ")" " (" tacticSeq ")" : tactic
macro_rules
  | `(tactic| link_grow_nested ($L) ($mono)) => `(tactic|
      ((try subst_vars); (try dsimp only); (try simp only [bind_assoc]);
       first
        | (refine armGrow_bind_at $L (by assumption) (by assumption) (by assumption) (by $mono) ?_;
           link_grow_nested ($L) ($mono))
        | (link_goal_front_past; refine armGrow_bind_past $L (by assumption) (by assumption) (by assumption) (by assumption) ?_;
           link_grow_nested ($L) ($mono))
        | (refine armGrow_bind_const $L (by first | assumption | (exact liftS_some (by assumption)) | rfl) (by assumption) ?_;
           link_grow_nested ($L) ($mono))
        | (refine armGrow_piece (by assumption) (by assumption) (by assumption) ?_)
        | (refine armGrow_const $L (by assumption) (by first | assumption | (exact liftS_some (by assumption)) | rfl) ?_)
        | (link_goal_match_soft; link_grow_nested ($L) ($mono))
        | (split <;> first | contradiction | (simp_all; done) | link_grow_nested ($L) ($mono))))

end Link
end Formalization
