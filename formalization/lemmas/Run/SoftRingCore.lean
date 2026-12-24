import Lean
import lemmas.Run.DropWalk

/-! # The step form of "keeps the rings of the soft calls" and its tactic (track DRV, run nine, 2026-12-24)

An entry of `soft.gen` holds the ring `rin` of its callee as a raw noun.  The soft walk `runLCS2 env ..` writes a
new entry at four places only: three with `env.ring b` of the entry's own bell `b` (`keyBlockS`, twice `callLS`)
and one of kind 2 (the deferred `%mean`) with no ring.  Everything else that touches `soft.gen` copies an entry
(`softAsk`: a longer `req`; `softBond`: another key).  So the walk keeps

    SoftQ rg s := ∀ k c, HoonMap.get s.soft k = some c → c.kin = 2 ∨ c.rin = rg c.b

at `rg := env.ring`.

The walk over the call tree is the pattern of helper k24's Drop walk (`lemmas/Run/DropCore.lean`; the combinators
and the tactic are its text), with three differences.

* `Keeps I f` is the PRESERVATION of a predicate `I` of the state (the Drop walk has the equality of a Bool
  reading: `SoftQ` is not kept as an equivalence, a bad entry can be overwritten).
* The class `Ok` has the parameter `rg`, and the environment is ok when `env.ring = rg`: the three sites with
  `env.ring b` close by that equation.
* A step of `CM` is ok with nothing to prove (`okAny`): `liftS m` leaves `soft.gen` for every `m`.  So only the
  definitions of `CMS` have a lemma.

`Ok.ok rg foo` is proved once per definition `foo` (`SR.ok_foo`); the tactic `sr_run` walks the text of a
definition and uses the lemma of each callee.

The import of `DropWalk` (and under it `NoSubWalk`) is for the environment only: the three walks open the same
model definitions. -/

namespace Formalization.SkaModel.SR

open Nock Formalization.SkaModel Formalization.SkaModel.Comp

/-- **The invariant**: every entry of `soft.gen` is of kind 2 (a deferred `%mean`, whose ring nobody reads) or
holds the ring of its own bell in `rg`. -/
def SoftQ {Map : Type → Type} [HoonMap Map] (rg : Bell → Option Noun) (s : GenSf Map) : Prop :=
  ∀ k c, HoonMap.get s.soft k = some c → c.kin = 2 ∨ c.rin = rg c.b

/-- The predicate carried through the walk, by the type. -/
class Ok (α : Type) where
  ok : (Bell → Option Noun) → α → Prop

/-- **The step form**: a step of a state monad over `Option` keeps the predicate `I` of the state.  (A
structure, so that no tactic opens it by accident.) -/
structure Keeps {σ α : Type} (I : σ → Prop) (f : StateT σ Option α) : Prop where
  keep : ∀ s a s', f s = some (a, s') → I s → I s'

/-- A type that holds no step of `CMS` and no environment: everything is ok.  A step of `CM` is among them. -/
instance (priority := low) okAny {α : Type} : Ok α := ⟨fun _ _ => True⟩
instance okFun {α β : Type} [Ok α] [Ok β] : Ok (α → β) := ⟨fun rg f => ∀ a, Ok.ok rg a → Ok.ok rg (f a)⟩
instance okCMS {Map : Type → Type} [HoonMap Map] {α : Type} : Ok (StateT (GenSf Map) Option α) :=
  ⟨fun rg => Keeps (SoftQ rg)⟩
/-- The environment: its rings are `rg`. -/
instance okEnv : Ok CallEnv := ⟨fun rg env => env.ring = rg⟩

/-- A type all of whose values are ok. -/
class OkTriv (α : Type) [Ok α] : Prop where
  triv : ∀ (rg : Bell → Option Noun) (a : α), Ok.ok rg a

instance {α : Type} : @OkTriv α okAny := ⟨fun _ _ => trivial⟩
instance {α β : Type} [Ok α] [Ok β] [OkTriv β] : OkTriv (α → β) := ⟨fun _ _ _ _ => OkTriv.triv _ _⟩

/-! ## The combinators -/

section Comb

variable {σ α β γ : Type} {I : σ → Prop}

theorem Keeps.pure {a : α} : Keeps I (Pure.pure a : StateT σ Option α) :=
  ⟨fun s b s' e hi => by
    have e' : some (a, s) = some (b, s') := e
    cases e'; exact hi⟩

/-- A crash. -/
theorem Keeps.none : Keeps I (fun _ => Option.none : StateT σ Option α) := ⟨fun _ _ _ e => nomatch e⟩

theorem Keeps.bind {f : StateT σ Option α} {k : α → StateT σ Option β}
    (hf : Keeps I f) (hk : ∀ a, Keeps I (k a)) : Keeps I (f >>= k) :=
  ⟨fun s b s' e hi => by
    have e' : (f s).bind (fun p => k p.1 p.2) = some (b, s') := e
    cases hfs : f s with
    | none => rw [hfs] at e'; exact nomatch e'
    | some p =>
      rw [hfs] at e'
      exact (hk p.1).keep p.2 b s' e' (hf.keep s p.1 p.2 hfs hi)⟩

/-- An `Option` as a step: `fun s => x.map fun a => (a, s)`. -/
theorem Keeps.optMap {x : Option α} : Keeps I (fun s => x.map fun a => (a, s) : StateT σ Option α) :=
  ⟨fun s a s' e hi => by
    cases x with
    | none => exact nomatch e
    | some v =>
      have e' : some (v, s) = some (a, s') := e
      cases e'; exact hi⟩

/-- A raw step that at each state is some step that keeps `I`. -/
theorem Keeps.of_point {f : StateT σ Option α} (h : ∀ s, ∃ m : StateT σ Option α, Keeps I m ∧ f s = m s) :
    Keeps I f :=
  ⟨fun s a s' e hi => by
    obtain ⟨m, hm, eq⟩ := h s
    exact hm.keep s a s' (eq ▸ e) hi⟩

/-- A step that hands the state back as it was. -/
theorem Keeps.of_same {f : StateT σ Option α} (h : ∀ s a s', f s = some (a, s') → s' = s) : Keeps I f :=
  ⟨fun s a s' e hi => (h s a s' e) ▸ hi⟩

/-! The lemmas under the names the tactic looks up (`ok_` and the last component of the head constant). -/

theorem ok_get : Keeps I (MonadState.get : StateT σ Option σ) :=
  ⟨fun s a s' e hi => by
    have e' : some (s, s) = some (a, s') := e
    cases e'; exact hi⟩

theorem ok_map {f : α → β} {m : StateT σ Option α} (hm : Keeps I m) : Keeps I (f <$> m) :=
  Keeps.bind hm (fun _ => Keeps.pure)

theorem ok_foldl {f : StateT σ Option α → γ → StateT σ Option α} {init : StateT σ Option α}
    {l : List γ} (h0 : Keeps I init) (hs : ∀ acc x, Keeps I acc → Keeps I (f acc x)) :
    Keeps I (l.foldl f init) := by
  induction l generalizing init with
  | nil => exact h0
  | cons x l ih => exact ih (hs _ _ h0)

theorem ok_foldlM {f : α → γ → StateT σ Option α} {a : α} {l : List γ}
    (hs : ∀ a x, Keeps I (f a x)) : Keeps I (l.foldlM f a) := by
  induction l generalizing a with
  | nil => exact Keeps.pure
  | cons x l ih => rw [List.foldlM_cons]; exact Keeps.bind (hs _ _) (fun _ => ih)

end Comb

/-! ## The tactic -/

open Lean Meta Elab Tactic

/-- The lemma of a callee: `SR.ok_<last component of its name>`. -/
def lemmaName (c : Name) : Name :=
  match c with
  | .str _ s => `Formalization.SkaModel.SR ++ Name.mkSimple ("ok_" ++ s)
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
  throwError "sr_run: no hypothesis fits {← g.getType}"

/-- One step of `sr_run` on the goal `g`: the goals it leaves, or an error when it is stuck. -/
def srStep (g : MVarId) : TacticM (List MVarId) := g.withContext do
  let t ← instantiateMVars (← g.getType)
  -- `Ok.ok` at a function or at a step of `CMS` is opened
  let opens := t.isAppOfArity ``Ok.ok 4 &&
    (let i := (t.getArg! 1).getAppFn; i.isConstOf ``okFun || i.isConstOf ``okCMS)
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
      | _ => throwError "sr_run: bind left {gs.length} goals"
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
        catch _ => throwError "sr_run: no lemma {lem} and no hypothesis for {m}"
    | .fvar _ => applyHyp g
    | _ => throwError "sr_run: stuck at {m}"
  else
    try return ← runOn g `(tactic| first | exact OkTriv.triv _ _ | assumption | rfl)
    catch _ => pure ()
    if t'.isForall then
      let (_, g') ← g.intro (if t'.bindingName!.hasMacroScopes then `a else t'.bindingName!)
      return [g']
    throwError "sr_run: stuck at the goal {t}"

/-- The loop of `sr_run`: every goal is stepped until it is closed or stuck; the stuck goals are left. -/
def srLoop (log : Bool) : TacticM Unit := do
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
      let gs ← srStep g
      todo := gs ++ todo
    catch e =>
      s.restore
      if log then logInfo m!"sr_run: {e.toMessageData}"
      stuck := stuck.push g
  setGoals (stuck.toList ++ todo ++ rest)

/-- **The generic tactic**: walk the text of a definition, leaving the goals it cannot close. -/
elab "sr_run" : tactic => srLoop false

/-- `sr_run` that says why each goal it leaves is stuck. -/
elab "sr_run?" : tactic => srLoop true

/-- The proof of `Ok.ok rg foo` for a definition that is not recursive: its arguments, its text, the walk. -/
macro "sr_def" f:ident : tactic => `(tactic| ((repeat intro _); unfold $f; sr_run))

/-- The same for a recursive definition: its arguments, its induction, the walk of each case. -/
macro "sr_rec" f:ident : tactic => `(tactic| ((repeat intro _); fun_induction $f <;> sr_run))

end Formalization.SkaModel.SR
