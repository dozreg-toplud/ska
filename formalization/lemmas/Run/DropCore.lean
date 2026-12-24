import Lean
import lemmas.Run.NoSubWalk

/-! # The step form of "keeps the mode of `gen`" and its tactic (helper k24, 2026-12-24)

No definition in the call tree of the soft walk `runLCS2` writes the field `drop` (`mode.gen`).  The walk over
that call tree has the pattern of track NS (`lemmas/Run/NoSubCore.lean`), with two differences.  The invariant is
a relation of the two states (`drop` behind is `drop` before), so it has no parameter; and no value carries a
fact, so the predicate `Ok` says something of steps and of functions (a run handed over as an argument) only.

`Ok.ok foo` is proved once per definition `foo` (`DK.ok_foo`); the tactic `dk_run` walks the text of a
definition and uses the lemma of each callee.

The import of `NoSubWalk` is for the environment only: `split` and `fun_induction` add auxiliary constants of the
model's matches, and two files that add the same one cannot be imported together. -/

namespace Formalization.SkaModel.DK

open Nock Formalization.SkaModel Formalization.SkaModel.Comp

/-- The predicate carried through the walk, by the type. -/
class Ok (α : Type) where
  ok : α → Prop

/-- **The step form**: a step of a state monad over `Option` leaves the reading `π` of the state as it was. -/
structure Keeps {σ α : Type} (π : σ → Bool) (f : StateT σ Option α) : Prop where
  keep : ∀ s a s', f s = some (a, s') → π s' = π s

/-- A type that holds no step: everything is ok. -/
instance (priority := low) okAny {α : Type} : Ok α := ⟨fun _ => True⟩
instance okFun {α β : Type} [Ok α] [Ok β] : Ok (α → β) := ⟨fun f => ∀ a, Ok.ok a → Ok.ok (f a)⟩
instance okCM {Map : Type → Type} {α : Type} : Ok (StateT (Gen Map) Option α) := ⟨Keeps (fun g => g.drop)⟩
instance okCMS {Map : Type → Type} {α : Type} : Ok (StateT (GenSf Map) Option α) := ⟨Keeps (fun s => s.g.drop)⟩

/-- A type all of whose values are ok. -/
class OkTriv (α : Type) [Ok α] : Prop where
  triv : ∀ a : α, Ok.ok a

instance {α : Type} : @OkTriv α okAny := ⟨fun _ => trivial⟩
instance {α β : Type} [Ok α] [Ok β] [OkTriv β] : OkTriv (α → β) := ⟨fun _ _ _ => OkTriv.triv _⟩

/-! ## The combinators -/

section Comb

variable {σ α β γ : Type} {π : σ → Bool}

theorem Keeps.pure {a : α} : Keeps π (Pure.pure a : StateT σ Option α) :=
  ⟨fun s b s' e => by
    have e' : some (a, s) = some (b, s') := e
    cases e'; rfl⟩

/-- A crash. -/
theorem Keeps.none : Keeps π (fun _ => Option.none : StateT σ Option α) := ⟨fun _ _ _ e => nomatch e⟩

theorem Keeps.bind {f : StateT σ Option α} {k : α → StateT σ Option β}
    (hf : Keeps π f) (hk : ∀ a, Keeps π (k a)) : Keeps π (f >>= k) :=
  ⟨fun s b s' e => by
    have e' : (f s).bind (fun p => k p.1 p.2) = some (b, s') := e
    cases hfs : f s with
    | none => rw [hfs] at e'; exact nomatch e'
    | some p =>
      rw [hfs] at e'
      exact ((hk p.1).keep p.2 b s' e').trans (hf.keep s p.1 p.2 hfs)⟩

/-- An `Option` as a step: `fun s => x.map fun a => (a, s)`. -/
theorem Keeps.optMap {x : Option α} : Keeps π (fun s => x.map fun a => (a, s) : StateT σ Option α) :=
  ⟨fun s a s' e => by
    cases x with
    | none => exact nomatch e
    | some v =>
      have e' : some (v, s) = some (a, s') := e
      cases e'; rfl⟩

/-- A raw step that at each state is some step that keeps `π`. -/
theorem Keeps.of_point {f : StateT σ Option α} (h : ∀ s, ∃ m : StateT σ Option α, Keeps π m ∧ f s = m s) :
    Keeps π f :=
  ⟨fun s a s' e => by
    obtain ⟨m, hm, eq⟩ := h s
    exact hm.keep s a s' (eq ▸ e)⟩

/-! The lemmas under the names the tactic looks up (`ok_` and the last component of the head constant). -/

theorem ok_get : Keeps π (MonadState.get : StateT σ Option σ) :=
  ⟨fun s a s' e => by
    have e' : some (s, s) = some (a, s') := e
    cases e'; rfl⟩

theorem ok_map {f : α → β} {m : StateT σ Option α} (hm : Keeps π m) : Keeps π (f <$> m) :=
  Keeps.bind hm (fun _ => Keeps.pure)

theorem ok_foldl {f : StateT σ Option α → γ → StateT σ Option α} {init : StateT σ Option α}
    {l : List γ} (h0 : Keeps π init) (hs : ∀ acc x, Keeps π acc → Keeps π (f acc x)) :
    Keeps π (l.foldl f init) := by
  induction l generalizing init with
  | nil => exact h0
  | cons x l ih => exact ih (hs _ _ h0)

theorem ok_foldlM {f : α → γ → StateT σ Option α} {a : α} {l : List γ}
    (hs : ∀ a x, Keeps π (f a x)) : Keeps π (l.foldlM f a) := by
  induction l generalizing a with
  | nil => exact Keeps.pure
  | cons x l ih => rw [List.foldlM_cons]; exact Keeps.bind (hs _ _) (fun _ => ih)

end Comb

/-! ## The tactic -/

open Lean Meta Elab Tactic

/-- The lemma of a callee: `DK.ok_<last component of its name>`. -/
def lemmaName (c : Name) : Name :=
  match c with
  | .str _ s => `Formalization.SkaModel.DK ++ Name.mkSimple ("ok_" ++ s)
  | _ => .anonymous

/-- Run a tactic on one goal; the goals it leaves. -/
def runOn (g : MVarId) (stx : TacticM (TSyntax `tactic)) : TacticM (List MVarId) := do
  let s ← stx
  Lean.Elab.Tactic.run g (evalTactic s)

/-- Apply the first hypothesis that fits (an induction hypothesis, a run passed as an argument). -/
def applyHyp (g : MVarId) : TacticM (List MVarId) := g.withContext do
  for d in (← getLCtx).decls.toList.reverse.filterMap id do
    if d.isImplementationDetail then continue
    unless ← Meta.isProp d.type do continue
    let s ← saveState
    try
      return ← g.apply d.toExpr
    catch _ => s.restore
  throwError "dk_run: no hypothesis fits {← g.getType}"

/-- One step of `dk_run` on the goal `g`: the goals it leaves, or an error when it is stuck. -/
def dkStep (g : MVarId) : TacticM (List MVarId) := g.withContext do
  let t ← instantiateMVars (← g.getType)
  -- `Ok.ok` at a function or at a step is opened
  let opens := t.isAppOfArity ``Ok.ok 3 &&
    (let i := (t.getArg! 1).getAppFn; i.isConstOf ``okFun || i.isConstOf ``okCM || i.isConstOf ``okCMS)
  let t' ← if opens then withTransparency .instances (whnf t) else pure t
  if t'.isAppOfArity ``Keeps 4 then
    let g ← if t' == t then pure g else g.replaceTargetDefEq t'
    let m := (t'.appArg!).consumeMData.headBeta
    if m.isLet then
      let g' ← g.replaceTargetDefEq (mkApp t'.appFn! (m.letBody!.instantiate1 m.letValue!))
      return [g']
    if m.isAppOf ``Bind.bind then
      let k := m.appArg!
      let gs ← runOn g `(tactic| refine Keeps.bind ?_ ?_)
      match gs with
      | [g1, g2] =>
        let n := if k.isLambda then k.bindingName! else `x
        let n := if n.hasMacroScopes || n == `_ || n.isInternal then `x else n
        let (_, g2) ← g2.intro n
        return [g1, g2]
      | _ => throwError "dk_run: bind left {gs.length} goals"
    if m.isAppOf ``Pure.pure then return ← runOn g `(tactic| exact Keeps.pure)
    if m.isLambda then return ← runOn g `(tactic| first | exact Keeps.none | exact Keeps.optMap)
    if m.isAppOf ``ite || m.isAppOf ``dite || (← isMatcherApp m) then return ← runOn g `(tactic| split)
    match m.getAppFn with
    | .const c _ =>
      let lem := lemmaName c
      if (← getEnv).contains lem then
        runOn g `(tactic| apply $(mkIdent lem))
      else
        try applyHyp g
        catch _ => throwError "dk_run: no lemma {lem} and no hypothesis for {m}"
    | .fvar _ => applyHyp g
    | _ => throwError "dk_run: stuck at {m}"
  else
    try return ← runOn g `(tactic| first | exact OkTriv.triv _ | assumption | rfl)
    catch _ => pure ()
    if t'.isForall then
      let (_, g') ← g.intro (if t'.bindingName!.hasMacroScopes then `a else t'.bindingName!)
      return [g']
    throwError "dk_run: stuck at the goal {t}"

/-- The loop of `dk_run`: every goal is stepped until it is closed or stuck; the stuck goals are left. -/
def dkLoop (log : Bool) : TacticM Unit := do
  let mut todo := [← getMainGoal]
  let rest := (← getGoals).tail
  let mut stuck : Array MVarId := #[]
  let mut fuel := 20000
  while !todo.isEmpty && fuel > 0 do
    fuel := fuel - 1
    let g := todo.head!
    todo := todo.tail
    if ← g.isAssigned then continue
    let s ← saveState
    try
      let gs ← dkStep g
      todo := gs ++ todo
    catch e =>
      s.restore
      if log then logInfo m!"dk_run: {e.toMessageData}"
      stuck := stuck.push g
  setGoals (stuck.toList ++ todo ++ rest)

/-- **The generic tactic**: walk the text of a definition, leaving the goals it cannot close. -/
elab "dk_run" : tactic => dkLoop false

/-- `dk_run` that says why each goal it leaves is stuck. -/
elab "dk_run?" : tactic => dkLoop true

/-- The proof of `Ok.ok foo` for a definition that is not recursive: its arguments, its text, the walk. -/
macro "dk_def" f:ident : tactic => `(tactic| ((repeat intro _); unfold $f; dk_run))

/-- The same for a recursive definition: its arguments, its induction, the walk of each case. -/
macro "dk_rec" f:ident : tactic => `(tactic| ((repeat intro _); fun_induction $f <;> dk_run))

end Formalization.SkaModel.DK
