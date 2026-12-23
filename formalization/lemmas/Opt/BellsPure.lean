import Lean
import lemmas.Run.BellsFinish
import lemmas.Ska.OptDriver

/-! # The pure form of "keeps the bells" and its tactic (track SC, 2026-12-23)

`+optimize` and its passes are pure functions on the block map (`Option`, folds, no state monad).  The class `Ok`
of `lemmas/Run/BellsCore.lean` is extended to the block map (`BellsB P`) and to a straight (its blocks); the
tactic `bp_run` walks the text of a pure definition: `Option.bind`, `Option.map`, a fold, `match` / `if`, a
constructor, a projection, and at a callee `foo` the lemma `BL.ok_foo`. -/

set_option linter.unusedSectionVars false

namespace Formalization.SkaModel.BL

open Nock Formalization.SkaModel Formalization.SkaModel.Comp

/-- A block map is ok when every bell of every block is in `P`. -/
instance okBlocks {Map : Type → Type} [HoonMap Map] : Ok (Map Blob) := ⟨BellsB⟩
/-- A straight is ok when its blocks are. -/
instance okStraight {Map : Type → Type} [HoonMap Map] : Ok (Straight Map) := ⟨fun P s => BellsB P s.blocks⟩

section Rules

variable {Map : Type → Type} [HoonMap Map] {P : Bell → Prop} {α β γ : Type}

theorem ok_HoonMap_get {m : Map Blob} {k : Nat} (hm : Ok.ok P m) : Ok.ok P (HoonMap.get m k) :=
  fun b e => hm k b e
theorem ok_HoonMap_put {m : Map Blob} {k : Nat} {b : Blob} (hm : Ok.ok P m) (hb : Ok.ok P b) :
    Ok.ok P (HoonMap.put m k b) := BellsB.put hm hb
theorem ok_HoonMap_del {m : Map Blob} {k : Nat} (hm : Ok.ok P m) : Ok.ok P (HoonMap.del m k) := BellsB.del hm k
theorem ok_HoonMap_empty : Ok.ok P (HoonMap.empty : Map Blob) := BellsB.empty P
theorem ok_Straight_blocks {s : Straight Map} (h : Ok.ok P s) : Ok.ok P s.blocks := h
theorem ok_Straight_mk {need : NeedOrd} {nargs : Nat} {blocks : Map Blob} (h : Ok.ok P blocks) :
    Ok.ok P (Straight.mk need nargs blocks) := h
theorem ok_withBlocks {s : Straight Map} {bl : Map Blob} (h : Ok.ok P bl) : Ok.ok P (Opt.withBlocks s bl) := h

theorem ok_Option_bind [Ok α] [Ok β] {x : Option α} {f : α → Option β} (hx : Ok.ok P x)
    (hf : ∀ a, Ok.ok P a → Ok.ok P (f a)) : Ok.ok P (x.bind f) := by
  cases x with
  | none => exact fun _ h => nomatch h
  | some a => exact hf a (hx a rfl)
theorem ok_Option_map [Ok α] [Ok β] {x : Option α} {f : α → β} (hx : Ok.ok P x)
    (hf : ∀ a, Ok.ok P a → Ok.ok P (f a)) : Ok.ok P (x.map f) := by
  cases x with
  | none => exact fun _ h => nomatch h
  | some a => exact (ok_some _).2 (hf a (hx a rfl))
theorem ok_Bind_bind [Ok α] [Ok β] {x : Option α} {f : α → Option β} (hx : Ok.ok P x)
    (hf : ∀ a, Ok.ok P a → Ok.ok P (f a)) : Ok.ok P (x >>= f) := ok_Option_bind hx hf
theorem ok_Functor_map [Ok α] [Ok β] {x : Option α} {f : α → β} (hx : Ok.ok P x)
    (hf : ∀ a, Ok.ok P a → Ok.ok P (f a)) : Ok.ok P (f <$> x) := ok_Option_map hx hf
theorem ok_Option_some [Ok α] {a : α} (h : Ok.ok P a) : Ok.ok P (some a) := (ok_some a).2 h
theorem ok_Option_none [Ok α] : Ok.ok P (none : Option α) := fun _ h => nomatch h
theorem ok_Pure_pure [Ok α] {a : α} (h : Ok.ok P a) : Ok.ok P (pure a : Option α) := (ok_some a).2 h
theorem ok_Option_getD [Ok α] {x : Option α} {d : α} (hx : Ok.ok P x) (hd : Ok.ok P d) : Ok.ok P (x.getD d) := by
  cases x with
  | none => exact hd
  | some a => exact hx a rfl
theorem ok_Prod_mk [Ok α] [Ok β] {a : α} {b : β} (ha : Ok.ok P a) (hb : Ok.ok P b) : Ok.ok P (a, b) := ⟨ha, hb⟩
theorem ok_Prod_fst [Ok α] [Ok β] {p : α × β} (h : Ok.ok P p) : Ok.ok P p.1 := h.1
theorem ok_Prod_snd [Ok α] [Ok β] {p : α × β} (h : Ok.ok P p) : Ok.ok P p.2 := h.2
theorem ok_Blob_mk {par : List Nat} {body : List Pole} {fin : Termin} (hb : Ok.ok P body) (hf : Ok.ok P fin) :
    Ok.ok P (Blob.mk par body fin) := ⟨hf, hb⟩
theorem ok_Blob_body {b : Blob} (h : Ok.ok P b) : Ok.ok P b.body := h.2
theorem ok_Blob_fin {b : Blob} (h : Ok.ok P b) : Ok.ok P b.fin := h.1
theorem ok_List_nil [Ok α] : Ok.ok P ([] : List α) := fun _ h => nomatch h
theorem ok_List_cons [Ok α] {a : α} {l : List α} (ha : Ok.ok P a) (hl : Ok.ok P l) : Ok.ok P (a :: l) :=
  (ok_cons a l).2 ⟨ha, hl⟩
theorem ok_HAppend_hAppend [Ok α] {l m : List α} (hl : Ok.ok P l) (hm : Ok.ok P m) : Ok.ok P (l ++ m) :=
  (ok_append l m).2 ⟨hl, hm⟩
theorem ok_List_reverse [Ok α] {l : List α} (hl : Ok.ok P l) : Ok.ok P l.reverse :=
  fun x hx => hl x (List.mem_reverse.1 hx)
theorem ok_List_filter [Ok α] {l : List α} {p : α → Bool} (hl : Ok.ok P l) : Ok.ok P (l.filter p) :=
  fun x hx => hl x (List.mem_filter.1 hx).1
theorem ok_List_map [Ok α] [Ok β] {l : List α} {f : α → β} (hl : Ok.ok P l)
    (hf : ∀ a, Ok.ok P a → Ok.ok P (f a)) : Ok.ok P (l.map f) := fun y hy => by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  exact hf x (hl x hx)
theorem ok_List_filterMap [Ok α] [Ok β] {l : List α} {f : α → Option β} (hl : Ok.ok P l)
    (hf : ∀ a, Ok.ok P a → Ok.ok P (f a)) : Ok.ok P (l.filterMap f) := fun y hy => by
  obtain ⟨x, hx, e⟩ := List.mem_filterMap.1 hy
  exact hf x (hl x hx) y e
theorem ok_List_flatten [Ok α] {l : List (List α)} (hl : Ok.ok P l) : Ok.ok P l.flatten := fun y hy => by
  obtain ⟨m, hm, hy⟩ := List.mem_flatten.1 hy
  exact hl m hm y hy
theorem ok_List_flatMap [Ok α] [Ok β] {l : List α} {f : α → List β} (hl : Ok.ok P l)
    (hf : ∀ a, Ok.ok P a → Ok.ok P (f a)) : Ok.ok P (l.flatMap f) := fun y hy => by
  obtain ⟨x, hx, hy⟩ := List.mem_flatMap.1 hy
  exact hf x (hl x hx) y hy
theorem ok_List_take [Ok α] {l : List α} {n : Nat} (hl : Ok.ok P l) : Ok.ok P (l.take n) :=
  fun x hx => hl x (List.mem_of_mem_take hx)
theorem ok_List_drop [Ok α] {l : List α} {n : Nat} (hl : Ok.ok P l) : Ok.ok P (l.drop n) :=
  fun x hx => hl x (List.mem_of_mem_drop hx)
theorem ok_List_foldl [Ok α] [Ok γ] {f : α → γ → α} {init : α} {l : List γ} (h0 : Ok.ok P init)
    (hl : Ok.ok P l) (hs : ∀ acc, Ok.ok P acc → ∀ x, Ok.ok P x → Ok.ok P (f acc x)) :
    Ok.ok P (l.foldl f init) := by
  induction l generalizing init with
  | nil => exact h0
  | cons x l ih =>
    have h1 := (ok_cons x l).1 hl
    exact ih (hs _ h0 x h1.1) h1.2
theorem ok_List_foldlM [Ok α] [Ok γ] {f : α → γ → Option α} {init : α} {l : List γ} (h0 : Ok.ok P init)
    (hl : Ok.ok P l) (hs : ∀ acc, Ok.ok P acc → ∀ x, Ok.ok P x → Ok.ok P (f acc x)) :
    Ok.ok P (l.foldlM f init) := by
  induction l generalizing init with
  | nil => exact (ok_some _).2 h0
  | cons x l ih =>
    have h1 := (ok_cons x l).1 hl
    rw [List.foldlM_cons]
    exact ok_Option_bind (hs _ h0 x h1.1) (fun a ha => ih ha h1.2)

end Rules

/-! ## The tactic -/

open Lean Meta Elab Tactic

/-- The lemma of a constant by its last two name components: `BL.ok_<parent>_<last>`. -/
def qualName (c : Name) : Name :=
  match c with
  | .str (.str _ p) s => `Formalization.SkaModel.BL ++ Name.mkSimple ("ok_" ++ p ++ "_" ++ s)
  | _ => .anonymous

/-- Apply the first hypothesis that fits and that is an implication (an induction hypothesis) or `Ok.ok` of a
function (a gate passed as an argument).  `Ok.ok` of a list or an option is a `∀` too, but applying it would
turn the goal into a membership. -/
def applyHypP (g : MVarId) : TacticM (List MVarId) := g.withContext do
  for d in (← getLCtx).decls.toList.reverse.filterMap id do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ty.isForall || (ty.isAppOfArity ``Ok.ok 4 && (ty.getArg! 1).getAppFn.isConstOf ``okFun) do continue
    unless ← Meta.isProp ty do continue
    let s ← saveState
    try
      return ← g.apply d.toExpr
    catch _ => s.restore
  throwError "bp_run: no hypothesis fits {← g.getType}"

/-- One step of `bp_run` on the goal `g`: the goals it leaves, or an error when it is stuck. -/
def bpStep (g : MVarId) : TacticM (List MVarId) := g.withContext do
  let t ← instantiateMVars (← g.getType)
  try return ← runOn g `(tactic| first | exact OkTriv.triv _ _ | assumption | exact True.intro)
  catch _ => pure ()
  if t.isForall then
    let (_, g') ← g.intro (if t.bindingName!.hasMacroScopes then `a else t.bindingName!)
    return [g']
  if t.isAppOfArity ``And 2 then return ← runOn g `(tactic| constructor)
  if t.isAppOfArity ``Ok.ok 4 then
    if (t.getArg! 1).getAppFn.isConstOf ``okFun then
      let t' ← withTransparency .instances (whnf t)
      return [← g.replaceTargetDefEq t']
    let e := t.appArg!.consumeMData
    let e' := e.headBeta
    if e' != t.appArg! then return [← g.replaceTargetDefEq (mkApp t.appFn! e')]
    if e.isLet then return [← g.replaceTargetDefEq (mkApp t.appFn! (e.letBody!.instantiate1 e.letValue!))]
    if e.isAppOf ``ite || e.isAppOf ``dite || (← isMatcherApp e) then return ← runOn g `(tactic| split)
    if let .const c _ := e.getAppFn then
      for lem in [qualName c, lemmaName c] do
        if (← getEnv).contains lem then
          let s ← saveState
          try return ← runOn g `(tactic| apply $(mkIdent lem))
          catch _ => s.restore
      let s ← saveState
      try return ← applyHypP g
      catch _ => s.restore
    if e.getAppFn.isFVar then
      -- a local definition (`let`) is opened; else a hypothesis (a gate passed as an argument)
      if let some v ← e.getAppFn.fvarId!.getValue? then
        return [← g.replaceTargetDefEq (mkApp t.appFn! (mkAppN v e.getAppArgs).headBeta)]
      if e.getAppNumArgs > 0 then
        let s ← saveState
        try return ← applyHypP g
        catch _ => s.restore
  runOn g `(tactic| first
    | (simp only [bl_simp, and_true, true_and, and_self, implies_true] at *
       try (first | assumption | (simp only [bl_simp, and_true, true_and, and_self, implies_true, *]; done)))
    | split
    | simp only [bl_simp, and_true, true_and, and_self, implies_true, *])

/-- The loop of `bp_run`: every goal is stepped until it is closed or stuck; the stuck goals are left. -/
def bpLoop (log : Bool) : TacticM Unit := do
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
      let gs ← bpStep g
      todo := gs ++ todo
    catch e =>
      s.restore
      if log then logInfo m!"bp_run: {e.toMessageData}"
      stuck := stuck.push g
  setGoals (stuck.toList ++ todo ++ rest)

/-- **The generic tactic for pure definitions**: walk the text, leaving the goals it cannot close. -/
elab "bp_run" : tactic => bpLoop false

/-- `bp_run` that says why each goal it leaves is stuck. -/
elab "bp_run?" : tactic => bpLoop true

/-- The arguments of a function with their `Ok` facts, and no further (the result of a pure function is a value:
`Ok.ok` of an option or a list is itself a `∀`, which must stay closed). -/
elab "bp_intro" : tactic => do
  let mut g ← getMainGoal
  let rest := (← getGoals).tail
  let mut go := true
  while go do
    let t ← instantiateMVars (← g.getType)
    if t.isAppOfArity ``Ok.ok 4 && (t.getArg! 1).getAppFn.isConstOf ``okFun then
      let t' ← withTransparency .instances (whnf t)
      g ← g.replaceTargetDefEq t'
      let (_, g1) ← g.intro1
      let (_, g2) ← g1.intro1
      g := g2
    else go := false
  setGoals (g :: rest)

/-- The proof of `Ok.ok P foo` for a pure definition that is not recursive. -/
macro "bp_def" f:ident : tactic => `(tactic| (bp_intro; unfold $f; bp_run))

/-- The proof of `Ok.ok P foo` for a pure recursive definition. -/
macro "bp_rec" f:ident : tactic => `(tactic| (bp_intro; fun_induction $f <;> bp_run))

end Formalization.SkaModel.BL
