import Lean
import lemmas.Run.NoSub
import lemmas.Run.NoSubAttr

/-! # The step form of "keeps `NoSubB`" and its tactic (track NS, 2026-12-23)

The fact `walkNoSub` is syntactic: no definition in the call tree of the soft walk `runLCS2` writes a block with
a call by subject.  It is proved one definition at a time, and every definition has the SAME statement,
`Ok.ok foo`, where `Ok` is a type-directed predicate (a class):

* an op is ok when `opOK`, a terminator when `finOK`, a block when `blobOK`;
* a list, a pair, an option are ok by their parts;
* a function is ok when it takes ok arguments to ok results;
* a step of `CM` / `CMS` is ok when it `Keeps` the invariant `NoSubB` of the block map and hands back an ok value;
* everything else (registers, needs, lazy needs, goals, the environment) is ok: no other type of the walk holds
  an op (checked on the closure of `runLCS2` in Lean's environment: `Pole`, `Termin`, `Blob`, `Gen` only).

So the arguments that are runs (`rp`, `rq`, the gate of `walkLazy`) and the op lists that travel as values
(`copyNeed`, `lookPath`, `kernNeed`, `meetMoves`) need no hand-written statement.  The tactic `ns_run` walks the
text of a definition: `bind`, `pure`, a crash, `match` / `if`, and at a callee `foo` the lemma `NS.ok_foo`. -/

namespace Formalization.SkaModel.NS

open Nock Formalization.SkaModel Formalization.SkaModel.Comp

/-- **The predicate carried through the walk**, by the type. -/
class Ok (α : Type) where
  ok : α → Prop

/-- A type that holds no op: everything is ok. -/
instance (priority := low) okAny {α : Type} : Ok α := ⟨fun _ => True⟩
instance okPole : Ok Pole := ⟨fun p => opOK p = true⟩
instance okTermin : Ok Termin := ⟨fun t => finOK t = true⟩
instance okBlob : Ok Blob := ⟨fun b => blobOK b = true⟩
instance okList {α : Type} [Ok α] : Ok (List α) := ⟨fun l => ∀ x ∈ l, Ok.ok x⟩
instance okOption {α : Type} [Ok α] : Ok (Option α) := ⟨fun o => ∀ x, o = some x → Ok.ok x⟩
instance okProd {α β : Type} [Ok α] [Ok β] : Ok (α × β) := ⟨fun p => Ok.ok p.1 ∧ Ok.ok p.2⟩
instance okFun {α β : Type} [Ok α] [Ok β] : Ok (α → β) := ⟨fun f => ∀ a, Ok.ok a → Ok.ok (f a)⟩

/-- **The step form**: a step of a state monad over `Option` keeps the invariant `I` and hands back an ok
value.  (A structure, so that no tactic opens it by accident.) -/
structure Keeps {σ α : Type} [Ok α] (I : σ → Prop) (f : StateT σ Option α) : Prop where
  keep : ∀ s a s', f s = some (a, s') → I s → I s' ∧ Ok.ok a

instance okCM {Map : Type → Type} [HoonMap Map] {α : Type} [Ok α] : Ok (StateT (Gen Map) Option α) :=
  ⟨Keeps (fun g => NoSubB g.blocks)⟩
instance okCMS {Map : Type → Type} [HoonMap Map] {α : Type} [Ok α] : Ok (StateT (GenSf Map) Option α) :=
  ⟨Keeps (fun s => NoSubB s.g.blocks)⟩

/-- A type all of whose values are ok (found by instance search: the types with no op inside). -/
class OkTriv (α : Type) [Ok α] : Prop where
  triv : ∀ a : α, Ok.ok a

instance {α : Type} : @OkTriv α okAny := ⟨fun _ => trivial⟩
instance {α : Type} [Ok α] [OkTriv α] : OkTriv (List α) := ⟨fun _ _ _ => OkTriv.triv _⟩
instance {α : Type} [Ok α] [OkTriv α] : OkTriv (Option α) := ⟨fun _ _ _ => OkTriv.triv _⟩
instance {α β : Type} [Ok α] [Ok β] [OkTriv α] [OkTriv β] : OkTriv (α × β) :=
  ⟨fun _ => ⟨OkTriv.triv _, OkTriv.triv _⟩⟩
instance {α β : Type} [Ok α] [Ok β] [OkTriv β] : OkTriv (α → β) := ⟨fun _ _ _ => OkTriv.triv _⟩

/-! ## The simp set -/

@[ns_simp] theorem ok_triv {α : Type} [Ok α] [OkTriv α] (a : α) : Ok.ok a = True := eq_true (OkTriv.triv a)
@[ns_simp] theorem ok_pole (p : Pole) : Ok.ok p = (opOK p = true) := rfl
@[ns_simp] theorem ok_termin (t : Termin) : Ok.ok t = (finOK t = true) := rfl
@[ns_simp] theorem ok_blob (b : Blob) : Ok.ok b ↔ (finOK b.fin = true ∧ Ok.ok b.body) := by
  show blobOK b = true ↔ _
  unfold blobOK
  rw [Bool.and_eq_true, List.all_eq_true]; rfl
@[ns_simp] theorem ok_nil {α : Type} [Ok α] : Ok.ok ([] : List α) = True := eq_true (fun _ h => nomatch h)
@[ns_simp] theorem ok_cons {α : Type} [Ok α] (a : α) (l : List α) : Ok.ok (a :: l) ↔ (Ok.ok a ∧ Ok.ok l) :=
  List.forall_mem_cons
@[ns_simp] theorem ok_append {α : Type} [Ok α] (l m : List α) : Ok.ok (l ++ m) ↔ (Ok.ok l ∧ Ok.ok m) := by
  show (∀ x ∈ l ++ m, Ok.ok x) ↔ (∀ x ∈ l, Ok.ok x) ∧ (∀ x ∈ m, Ok.ok x)
  simp only [List.mem_append]
  exact ⟨fun h => ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩,
    fun h x hx => hx.elim (h.1 x) (h.2 x)⟩
@[ns_simp] theorem ok_list_map {α β : Type} [Ok β] (f : α → β) (l : List α) :
    Ok.ok (l.map f) ↔ ∀ x ∈ l, Ok.ok (f x) := by
  show (∀ y ∈ l.map f, Ok.ok y) ↔ _
  simp only [List.mem_map]
  exact ⟨fun h x hx => h _ ⟨x, hx, rfl⟩, fun h y ⟨x, hx, e⟩ => e ▸ h x hx⟩
theorem ok_tail {α : Type} [Ok α] {l : List α} (h : Ok.ok l) : Ok.ok l.tail :=
  fun x hx => h x (List.mem_of_mem_tail hx)
@[ns_simp] theorem ok_pair {α β : Type} [Ok α] [Ok β] (a : α) (b : β) : Ok.ok (a, b) ↔ (Ok.ok a ∧ Ok.ok b) :=
  Iff.rfl
@[ns_simp] theorem ok_some {α : Type} [Ok α] (a : α) : Ok.ok (some a) ↔ Ok.ok a :=
  ⟨fun h => h a rfl, fun h x e => by cases e; exact h⟩
@[ns_simp] theorem ok_none {α : Type} [Ok α] : Ok.ok (Option.none : Option α) = True :=
  eq_true (fun _ h => nomatch h)
@[ns_simp] theorem ok_blob_mk (par : List Nat) (body : List Pole) (fin : Termin) :
    Ok.ok (Blob.mk par body fin) ↔ (finOK fin = true ∧ Ok.ok body) := ok_blob _

@[simp, ns_simp] theorem opOK_imm (n : Noun) (d : Nat) : opOK (Pole.imm n d) = true := rfl
@[simp, ns_simp] theorem opOK_mov (s d : Nat) : opOK (Pole.mov s d) = true := rfl
@[simp, ns_simp] theorem opOK_inc (s d : Nat) : opOK (Pole.inc s d) = true := rfl
@[simp, ns_simp] theorem opOK_con (h t d : Nat) : opOK (Pole.con h t d) = true := rfl
@[simp, ns_simp] theorem opOK_hed (s d : Nat) : opOK (Pole.hed s d) = true := rfl
@[simp, ns_simp] theorem opOK_tal (s d : Nat) : opOK (Pole.tal s d) = true := rfl
@[simp, ns_simp] theorem opOK_cel (p : Nat) : opOK (Pole.cel p) = true := rfl
@[simp, ns_simp] theorem opOK_lob (p : Nat) : opOK (Pole.lob p) = true := rfl
@[simp, ns_simp] theorem opOK_equ (l r : Nat) : opOK (Pole.equ l r) = true := rfl
@[simp, ns_simp] theorem opOK_hsp (n : Nat) (f : Noun) : opOK (Pole.hsp n f) = true := rfl
@[simp, ns_simp] theorem opOK_hse (n : Nat) (f : Noun) : opOK (Pole.hse n f) = true := rfl
@[simp, ns_simp] theorem opOK_hdp (n : Nat) (p : Nat) (f : Noun) : opOK (Pole.hdp n p f) = true := rfl
@[simp, ns_simp] theorem opOK_hde (n : Nat) (p : Nat) (f : Noun) : opOK (Pole.hde n p f) = true := rfl
@[simp, ns_simp] theorem opOK_hmp (a : Bell) (v : List Nat) (f : Noun) : opOK (Pole.hmp a v f) = true := rfl
@[simp, ns_simp] theorem opOK_hme (a : Bell) (v : List Nat) (f : Noun) : opOK (Pole.hme a v f) = true := rfl
@[simp, ns_simp] theorem opOK_hcp (n : Noun) (f : Noun) : opOK (Pole.hcp n f) = true := rfl
@[simp, ns_simp] theorem opOK_hce (n : Noun) (f : Noun) : opOK (Pole.hce n f) = true := rfl
@[simp, ns_simp] theorem opOK_spy (e p d : Nat) : opOK (Pole.spy e p d) = true := rfl
@[simp, ns_simp] theorem opOK_nok (u f d : Nat) : opOK (Pole.nok u f d) = true := rfl
@[simp, ns_simp] theorem opOK_cal (a : Bell) (v : List Nat) (d : Nat) : opOK (Pole.cal a v d) = true := rfl
@[simp, ns_simp] theorem opOK_caf (a : Bell) (v : List Nat) (d : Nat) (n : Ring) : opOK (Pole.caf a v d n) = true := rfl
@[simp, ns_simp] theorem opOK_cam (a : Bell) (v : List Nat) (d : Nat) (k : Noun) : opOK (Pole.cam a v d k) = true := rfl
@[simp, ns_simp] theorem finOK_clq (s : Nat) (z o : Jmp) : finOK (Termin.clq s z o) = true := rfl
@[simp, ns_simp] theorem finOK_eqq (l r : Nat) (z o : Jmp) : finOK (Termin.eqq l r z o) = true := rfl
@[simp, ns_simp] theorem finOK_brn (s : Nat) (z o : Jmp) : finOK (Termin.brn s z o) = true := rfl
@[simp, ns_simp] theorem finOK_brz (s : Nat) (z o : Jmp) : finOK (Termin.brz s z o) = true := rfl
@[simp, ns_simp] theorem finOK_hop (t : Jmp) : finOK (Termin.hop t) = true := rfl
@[simp, ns_simp] theorem finOK_jmp (a : Bell) (v : List Nat) : finOK (Termin.jmp a v) = true := rfl
@[simp, ns_simp] theorem finOK_jmf (a : Bell) (v : List Nat) (n : Ring) : finOK (Termin.jmf a v n) = true := rfl
@[simp, ns_simp] theorem finOK_don (s : Nat) : finOK (Termin.don s) = true := rfl
@[simp, ns_simp] theorem finOK_bom (o : Option Nat) : finOK (Termin.bom o) = true := rfl
@[simp, ns_simp] theorem finOK_lti (n : Nat) (s : Nat) (z o : Jmp) : finOK (Termin.lti n s z o) = true := rfl
@[simp, ns_simp] theorem opOK_csm_cell (a : Bell) (s d : Nat) (h t : Noun) :
    opOK (Pole.csm a s d (Noun.cell h t)) = true := rfl

/-! ## The combinators -/

section Comb

variable {σ α β γ : Type} {I : σ → Prop}

theorem Keeps.pure [Ok α] {a : α} (h : Ok.ok a) : Keeps I (Pure.pure a : StateT σ Option α) :=
  ⟨fun s b s' e hi => by
    have e' : some (a, s) = some (b, s') := e
    cases e'; exact ⟨hi, h⟩⟩

/-- A crash. -/
theorem Keeps.none [Ok α] : Keeps I (fun _ => Option.none : StateT σ Option α) :=
  ⟨fun _ _ _ e _ => nomatch e⟩

theorem Keeps.bind [Ok α] [Ok β] {f : StateT σ Option α} {k : α → StateT σ Option β}
    (hf : Keeps I f) (hk : ∀ a, Ok.ok a → Keeps I (k a)) : Keeps I (f >>= k) :=
  ⟨fun s b s' e hi => by
    have e' : (f s).bind (fun p => k p.1 p.2) = some (b, s') := e
    cases hfs : f s with
    | none => rw [hfs] at e'; exact nomatch e'
    | some p =>
      rw [hfs] at e'
      have h1 := hf.keep s p.1 p.2 hfs hi
      exact (hk p.1 h1.2).keep p.2 b s' e' h1.1⟩

/-- `get`: the state as a value (no op-carrying instance on a state type, so it is ok). -/
theorem Keeps.get [Ok σ] [OkTriv σ] : Keeps I (MonadState.get : StateT σ Option σ) :=
  ⟨fun s a s' e hi => by
    have e' : some (s, s) = some (a, s') := e
    cases e'; exact ⟨hi, OkTriv.triv _⟩⟩

/-- A step that leaves the state where the invariant reads it. -/
theorem Keeps.of_same [Ok α] {f : StateT σ Option α}
    (h : ∀ s a s', f s = some (a, s') → (I s → I s') ∧ Ok.ok a) : Keeps I f :=
  ⟨fun s a s' e hi => ⟨(h s a s' e).1 hi, (h s a s' e).2⟩⟩

/-- An `Option` as a step: `fun s => x.map fun a => (a, s)`. -/
theorem Keeps.optMap [Ok α] {x : Option α} (h : Ok.ok x) : Keeps I (fun s => x.map fun a => (a, s) : StateT σ Option α) :=
  ⟨fun s a s' e hi => by
    cases x with
    | none => exact nomatch e
    | some v =>
      have e' : some (v, s) = some (a, s') := e
      cases e'; exact ⟨hi, h _ rfl⟩⟩

theorem Keeps.map [Ok α] [Ok β] {f : α → β} {m : StateT σ Option α} (hm : Keeps I m)
    (hf : ∀ a, Ok.ok a → Ok.ok (f a)) : Keeps I (f <$> m) :=
  Keeps.bind hm (fun a ha => Keeps.pure (hf a ha))

theorem Keeps.foldl [Ok α] {f : StateT σ Option α → γ → StateT σ Option α} {init : StateT σ Option α}
    {l : List γ} (h0 : Keeps I init) (hs : ∀ acc x, Keeps I acc → Keeps I (f acc x)) :
    Keeps I (l.foldl f init) := by
  induction l generalizing init with
  | nil => exact h0
  | cons x l ih => exact ih (hs _ _ h0)

theorem Keeps.foldlM [Ok α] {f : α → γ → StateT σ Option α} {a : α} {l : List γ}
    (ha : Ok.ok a) (hs : ∀ a x, Ok.ok a → Keeps I (f a x)) : Keeps I (l.foldlM f a) := by
  induction l generalizing a with
  | nil => exact Keeps.pure ha
  | cons x l ih => rw [List.foldlM_cons]; exact Keeps.bind (hs _ _ ha) (fun b hb => ih hb)

/-! The same under the names the tactic looks up (`ok_` and the last component of the head constant). -/

/-- A raw step that at each state is some step that keeps the invariant. -/
theorem Keeps.of_point [Ok α] {f : StateT σ Option α} (h : ∀ s, ∃ m : StateT σ Option α, Keeps I m ∧ f s = m s) :
    Keeps I f :=
  ⟨fun s a s' e hi => by
    obtain ⟨m, hm, eq⟩ := h s
    exact hm.keep s a s' (eq ▸ e) hi⟩

theorem ok_get [Ok σ] [OkTriv σ] : Keeps I (MonadState.get : StateT σ Option σ) := Keeps.get

theorem ok_foldl [Ok α] {f : StateT σ Option α → γ → StateT σ Option α} {init : StateT σ Option α}
    {l : List γ} (h0 : Keeps I init) (hs : ∀ acc x, Keeps I acc → Keeps I (f acc x)) :
    Keeps I (l.foldl f init) := Keeps.foldl h0 hs

theorem ok_foldlM [Ok α] {f : α → γ → StateT σ Option α} {a : α} {l : List γ}
    (ha : Ok.ok a) (hs : ∀ a x, Ok.ok a → Keeps I (f a x)) : Keeps I (l.foldlM f a) := Keeps.foldlM ha hs

theorem ok_map [Ok α] [Ok β] {f : α → β} {m : StateT σ Option α} (hm : Keeps I m)
    (hf : ∀ a, Ok.ok a → Ok.ok (f a)) : Keeps I (f <$> m) := Keeps.map hm hf

end Comb

/-! ## The tactic -/

open Lean Meta Elab Tactic

/-- The lemma of a callee: `NS.ok_<last component of its name>`. -/
def lemmaName (c : Name) : Name :=
  match c with
  | .str _ s => `Formalization.SkaModel.NS ++ Name.mkSimple ("ok_" ++ s)
  | _ => .anonymous

/-- Run a tactic on one goal; the goals it leaves. -/
def runOn (g : MVarId) (stx : TacticM (TSyntax `tactic)) : TacticM (List MVarId) := do
  let s ← stx
  Lean.Elab.Tactic.run g (evalTactic s)

/-- Apply the first hypothesis that fits (an induction hypothesis, a run passed as an argument).  `apply`
at the default transparency: the conclusion of the hypothesis may be `Ok.ok` of a function, still to be opened. -/
def applyHyp (g : MVarId) : TacticM (List MVarId) := g.withContext do
  for d in (← getLCtx).decls.toList.reverse.filterMap id do
    if d.isImplementationDetail then continue
    unless ← Meta.isProp d.type do continue
    let s ← saveState
    try
      return ← g.apply d.toExpr
    catch _ => s.restore
  throwError "ns_run: no hypothesis fits {← g.getType}"

/-- One step of `ns_run` on the goal `g`: the goals it leaves, or an error when it is stuck. -/
def nsStep (g : MVarId) : TacticM (List MVarId) := g.withContext do
  let t ← instantiateMVars (← g.getType)
  -- `Ok.ok` at a function or at a step is opened; at a value (a list, a pair, ..) it is left to the simp set
  let opens := t.isAppOfArity ``Ok.ok 3 &&
    (let i := (t.getArg! 1).getAppFn; i.isConstOf ``okFun || i.isConstOf ``okCM || i.isConstOf ``okCMS)
  let t' ← if opens then withTransparency .instances (whnf t) else pure t
  if t'.isAppOfArity ``Keeps 5 then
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
        let (_, g2) ← g2.intro (n.appendAfter "_ok")
        return [g1, g2]
      | _ => throwError "ns_run: bind left {gs.length} goals"
    if m.isAppOf ``Pure.pure then return ← runOn g `(tactic| refine Keeps.pure ?_)
    if m.isLambda then return ← runOn g `(tactic| first | exact Keeps.none | refine Keeps.optMap ?_)
    if m.isAppOf ``ite || m.isAppOf ``dite || (← isMatcherApp m) then return ← runOn g `(tactic| split)
    match m.getAppFn with
    | .const c _ =>
      let lem := lemmaName c
      if (← getEnv).contains lem then
        runOn g `(tactic| apply $(mkIdent lem))
      else
        try applyHyp g
        catch _ => throwError "ns_run: no lemma {lem} and no hypothesis for {m}"
    | .fvar _ => applyHyp g
    | _ => throwError "ns_run: stuck at {m}"
  else
    try return ← runOn g `(tactic| first | exact OkTriv.triv _ | assumption | rfl)
    catch _ => pure ()
    if t'.isForall then
      let (_, g') ← g.intro (if t'.bindingName!.hasMacroScopes then `a else t'.bindingName!)
      return [g']
    -- a value made by a callee that has a lemma (`lensHop`)
    if t.isAppOfArity ``Ok.ok 3 then
      if let .const c _ := t.appArg!.getAppFn then
        let lem := lemmaName c
        if (← getEnv).contains lem then
          let s ← saveState
          try return ← runOn g `(tactic| apply $(mkIdent lem))
          catch _ => s.restore
    runOn g `(tactic| first
      | (simp only [ns_simp, and_true, true_and, and_self, implies_true] at *
         try (first | assumption | (simp only [ns_simp, and_true, true_and, and_self, implies_true, *]; done)))
      | split
      | simp only [ns_simp, and_true, true_and, and_self, implies_true, *])

/-- The loop of `ns_run`: every goal is stepped until it is closed or stuck; the stuck goals are left. -/
def nsLoop (log : Bool) : TacticM Unit := do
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
      let gs ← nsStep g
      todo := gs ++ todo
    catch e =>
      s.restore
      if log then logInfo m!"ns_run: {e.toMessageData}"
      stuck := stuck.push g
  setGoals (stuck.toList ++ todo ++ rest)

/-- **The generic tactic**: walk the text of a definition, leaving the goals it cannot close. -/
elab "ns_run" : tactic => nsLoop false

/-- `ns_run` that says why each goal it leaves is stuck. -/
elab "ns_run?" : tactic => nsLoop true

/-- The proof of `Ok.ok foo` for a definition that is not recursive: its arguments, its text, the walk. -/
macro "ns_def" f:ident : tactic => `(tactic| ((repeat intro _); unfold $f; ns_run))

end Formalization.SkaModel.NS
