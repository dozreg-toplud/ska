import Lean
import proofs.Sound.Run.RetsEmit
import proofs.Sound.Run.RetsEmitAttr

/-! # The step form of "keeps the clause of products in parts" and its tactic

The pattern and the combinators of `proofs/Sound/Run/BellsCore.lean`, over a table of shapes and a shape (`Par`).
Every definition has the statement `Ok.ok P foo`, where `Ok` is a type-directed predicate:

* an op is ok when it is plain (`opOK`: no call that awaits `%rtl` ops and no `%rtl`), and a LIST of ops when each op is;
* a block is ok when its body is complete (`bodyOK`) and its end fits (`finOK`).  A body with a call in it is not an ok
  list: the few places that write one say so by hand (`callBody`);
* an entry of `soft.gen` is ok when it has `softOK`;
* a step of `CM` keeps the clause of the blocks, a step of `CMS` that and `SoftsOK`;
* everything else is ok.

Where the text needs a fact about the value of a step (the number of registers that `+rets-regs` gives, the answer of
`+callee-rets`), the tactic `rw_run` takes the lemma `RW.bind_foo` in the place of `Keeps.bind`. -/

namespace Formalization.SkaModel.RW

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.Opt

/-- **The predicate carried through the walk**, by the type. -/
class Ok (α : Type) where
  ok : Par → α → Prop

/-- A type that holds no op: everything is ok. -/
instance (priority := low) okAny {α : Type} : Ok α := ⟨fun _ _ => True⟩
instance okPole : Ok Pole := ⟨opOK⟩
instance okTermin : Ok Termin := ⟨finOK⟩
instance okBlob : Ok Blob := ⟨blobOK⟩
instance okSoftCall : Ok SoftCall := ⟨softOK⟩
instance okList {α : Type} [Ok α] : Ok (List α) := ⟨fun P l => ∀ x ∈ l, Ok.ok P x⟩
instance okOption {α : Type} [Ok α] : Ok (Option α) := ⟨fun P o => ∀ x, o = some x → Ok.ok P x⟩
instance okProd {α β : Type} [Ok α] [Ok β] : Ok (α × β) := ⟨fun P p => Ok.ok P p.1 ∧ Ok.ok P p.2⟩
instance okFun {α β : Type} [Ok α] [Ok β] : Ok (α → β) := ⟨fun P f => ∀ a, Ok.ok P a → Ok.ok P (f a)⟩

/-- **The step form**: a step of a state monad over `Option` keeps the invariant `I` and hands back an ok
value.  (A structure, so that no tactic opens it by accident.) -/
structure Keeps {σ α : Type} [Ok α] (P : Par) (I : σ → Prop) (f : StateT σ Option α) : Prop where
  keep : ∀ s a s', f s = some (a, s') → I s → I s' ∧ Ok.ok P a

/-- The invariant of the state of `CMS`: the blocks and the open soft calls. -/
def InvS {Map : Type → Type} [HoonMap Map] (P : Par) (s : GenSf Map) : Prop :=
  BlocksOK P s.g.blocks ∧ SoftsOK P s.soft

/-- The invariant of the state of `CM`: the blocks. -/
def InvG {Map : Type → Type} [HoonMap Map] (P : Par) (g : Gen Map) : Prop := BlocksOK P g.blocks

instance okCM {Map : Type → Type} [HoonMap Map] {α : Type} [Ok α] : Ok (StateT (Gen Map) Option α) :=
  ⟨fun P => Keeps P (InvG P)⟩
instance okCMS {Map : Type → Type} [HoonMap Map] {α : Type} [Ok α] : Ok (StateT (GenSf Map) Option α) :=
  ⟨fun P => Keeps P (InvS P)⟩

/-- A step of the map path of `+to-straight` (the state: `re-gen` and the map of registers; no invariant). -/
instance okRM {Map : Type → Type} {α : Type} [Ok α] : Ok (StateT (Nat × Map Nat) Option α) :=
  ⟨fun P => Keeps P (fun _ => True)⟩

/-- A type all of whose values are ok (found by instance search: the types with no op inside). -/
class OkTriv (α : Type) [Ok α] : Prop where
  triv : ∀ (P : Par) (a : α), Ok.ok P a

instance {α : Type} : @OkTriv α okAny := ⟨fun _ _ => trivial⟩
instance {α : Type} [Ok α] [OkTriv α] : OkTriv (List α) := ⟨fun _ _ _ _ => OkTriv.triv _ _⟩
instance {α : Type} [Ok α] [OkTriv α] : OkTriv (Option α) := ⟨fun _ _ _ _ => OkTriv.triv _ _⟩
instance {α β : Type} [Ok α] [Ok β] [OkTriv α] [OkTriv β] : OkTriv (α × β) :=
  ⟨fun _ _ => ⟨OkTriv.triv _ _, OkTriv.triv _ _⟩⟩
instance {α β : Type} [Ok α] [Ok β] [OkTriv β] : OkTriv (α → β) := ⟨fun _ _ _ _ => OkTriv.triv _ _⟩

/-! ## The simp set -/

section Simp
variable {P : Par}

@[rw_simp] theorem ok_triv {α : Type} [Ok α] [OkTriv α] (a : α) : Ok.ok P a = True := eq_true (OkTriv.triv P a)
@[rw_simp] theorem ok_pole (p : Pole) : Ok.ok P p = opOK P p := rfl
@[rw_simp] theorem ok_termin (t : Termin) : Ok.ok P t = finOK P t := rfl
@[rw_simp] theorem ok_softCall (c : SoftCall) : Ok.ok P c = softOK P c := rfl
@[rw_simp] theorem ok_blob (b : Blob) : Ok.ok P b ↔ (finOK P b.fin ∧ bodyOK P b.body) := Iff.rfl
@[rw_simp] theorem ok_nil {α : Type} [Ok α] : Ok.ok P ([] : List α) = True := eq_true (fun _ h => nomatch h)
@[rw_simp] theorem ok_cons {α : Type} [Ok α] (a : α) (l : List α) :
    Ok.ok P (a :: l) ↔ (Ok.ok P a ∧ Ok.ok P l) := List.forall_mem_cons
@[rw_simp] theorem ok_append {α : Type} [Ok α] (l m : List α) :
    Ok.ok P (l ++ m) ↔ (Ok.ok P l ∧ Ok.ok P m) := by
  show (∀ x ∈ l ++ m, Ok.ok P x) ↔ (∀ x ∈ l, Ok.ok P x) ∧ (∀ x ∈ m, Ok.ok P x)
  simp only [List.mem_append]
  exact ⟨fun h => ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩,
    fun h x hx => hx.elim (h.1 x) (h.2 x)⟩
@[rw_simp] theorem ok_list_map {α β : Type} [Ok β] (f : α → β) (l : List α) :
    Ok.ok P (l.map f) ↔ ∀ x ∈ l, Ok.ok P (f x) := by
  show (∀ y ∈ l.map f, Ok.ok P y) ↔ _
  simp only [List.mem_map]
  exact ⟨fun h x hx => h _ ⟨x, hx, rfl⟩, fun h y ⟨x, hx, e⟩ => e ▸ h x hx⟩
theorem ok_tail {α : Type} [Ok α] {l : List α} (h : Ok.ok P l) : Ok.ok P l.tail :=
  fun x hx => h x (List.mem_of_mem_tail hx)
theorem ok_dropLast {α : Type} [Ok α] {l : List α} (h : Ok.ok P l) : Ok.ok P l.dropLast :=
  fun x hx => h x (List.dropLast_subset l hx)
theorem ok_getLast? {α : Type} [Ok α] {l : List α} (h : Ok.ok P l) : Ok.ok P l.getLast? :=
  fun x hx => h x (List.mem_of_getLast? hx)
theorem ok_toList {α : Type} [Ok α] {o : Option α} (h : Ok.ok P o) : Ok.ok P o.toList :=
  fun x hx => h x (Option.mem_toList.mp hx)
@[rw_simp] theorem ok_pair {α β : Type} [Ok α] [Ok β] (a : α) (b : β) :
    Ok.ok P (a, b) ↔ (Ok.ok P a ∧ Ok.ok P b) := Iff.rfl
@[rw_simp] theorem ok_some {α : Type} [Ok α] (a : α) : Ok.ok P (some a) ↔ Ok.ok P a :=
  ⟨fun h => h a rfl, fun h x e => by cases e; exact h⟩
@[rw_simp] theorem ok_none {α : Type} [Ok α] : Ok.ok P (Option.none : Option α) = True :=
  eq_true (fun _ h => nomatch h)
@[rw_simp] theorem ok_blob_mk (par : List Nat) (body : List Pole) (fin : Termin) :
    Ok.ok P (Blob.mk par body fin) ↔ (finOK P fin ∧ bodyOK P body) := Iff.rfl

/-! The bodies: plain ops in front, behind or alone. -/

@[rw_simp] theorem bodyOK_nil : bodyOK P [] = True := eq_true rfl
@[rw_simp] theorem bodyOK_cons {p : Pole} {l : List Pole} (h : opOK P p) : bodyOK P (p :: l) = bodyOK P l :=
  congrArg (· = true) (rtlGo_plain_append P.R l [p] 1 (fun q hq => by cases List.mem_singleton.1 hq; exact h))
@[rw_simp] theorem bodyOK_plain {l : List Pole} (h : Ok.ok P l) : bodyOK P l = True := eq_true (rtlGo_plain P.R l 1 h)
@[rw_simp] theorem bodyOK_front {l m : List Pole} (h : Ok.ok P l) : bodyOK P (l ++ m) = bodyOK P m :=
  congrArg (· = true) (rtlGo_plain_append P.R m l 1 h)
@[rw_simp] theorem bodyOK_behind {l m : List Pole} (h : Ok.ok P m) : bodyOK P (l ++ m) = bodyOK P l :=
  congrArg (· = true) (rtlGo_append_plain P.R h l 1 0)

/-! The ops and the terminators, by their constructors. -/

@[simp, rw_simp] theorem opOK_imm (n : Noun) (d : Nat) : opOK P (Pole.imm n d) = True := eq_true rfl
@[simp, rw_simp] theorem opOK_mov (s d : Nat) : opOK P (Pole.mov s d) = True := eq_true rfl
@[simp, rw_simp] theorem opOK_inc (s d : Nat) : opOK P (Pole.inc s d) = True := eq_true rfl
@[simp, rw_simp] theorem opOK_con (h t d : Nat) : opOK P (Pole.con h t d) = True := eq_true rfl
@[simp, rw_simp] theorem opOK_hed (s d : Nat) : opOK P (Pole.hed s d) = True := eq_true rfl
@[simp, rw_simp] theorem opOK_tal (s d : Nat) : opOK P (Pole.tal s d) = True := eq_true rfl
@[simp, rw_simp] theorem opOK_cel (p : Nat) : opOK P (Pole.cel p) = True := eq_true rfl
@[simp, rw_simp] theorem opOK_lob (p : Nat) : opOK P (Pole.lob p) = True := eq_true rfl
@[simp, rw_simp] theorem opOK_equ (l r : Nat) : opOK P (Pole.equ l r) = True := eq_true rfl
@[simp, rw_simp] theorem opOK_hsp (n : Nat) (f : Noun) : opOK P (Pole.hsp n f) = True := eq_true rfl
@[simp, rw_simp] theorem opOK_hse (n : Nat) (f : Noun) : opOK P (Pole.hse n f) = True := eq_true rfl
@[simp, rw_simp] theorem opOK_hdp (n : Nat) (p : Nat) (f : Noun) : opOK P (Pole.hdp n p f) = True := eq_true rfl
@[simp, rw_simp] theorem opOK_hde (n : Nat) (p : Nat) (f : Noun) : opOK P (Pole.hde n p f) = True := eq_true rfl
@[simp, rw_simp] theorem opOK_hmp (a : Bell) (v : List Nat) (f : Noun) : opOK P (Pole.hmp a v f) = True := eq_true rfl
@[simp, rw_simp] theorem opOK_htp (n : TraceTag) (p : Nat) (f : Noun) : opOK P (Pole.htp n p f) = True := eq_true rfl
@[simp, rw_simp] theorem opOK_hcp (n : Noun) (f : Noun) : opOK P (Pole.hcp n f) = True := eq_true rfl
@[simp, rw_simp] theorem opOK_hte : opOK P Pole.hte = True := eq_true rfl
@[simp, rw_simp] theorem opOK_spy (e p d : Nat) : opOK P (Pole.spy e p d) = True := eq_true rfl
@[simp, rw_simp] theorem opOK_nok (u f d : Nat) : opOK P (Pole.nok u f d) = True := eq_true rfl
@[simp, rw_simp] theorem opOK_cal (a : Bell) (v : List Nat) (d : Nat) : opOK P (Pole.cal a v d) = False := eq_false (fun h => nomatch h)
@[simp, rw_simp] theorem opOK_caf (a : Bell) (v : List Nat) (d : Nat) (n : Ring) : opOK P (Pole.caf a v d n) = False := eq_false (fun h => nomatch h)
@[simp, rw_simp] theorem opOK_cam (a : Bell) (v : List Nat) (d : Nat) (k : Noun) : opOK P (Pole.cam a v d k) = True := eq_true rfl
@[simp, rw_simp] theorem finOK_clq (s : Nat) (z o : Jmp) : finOK P (Termin.clq s z o) = True := eq_true rfl
@[simp, rw_simp] theorem finOK_eqq (l r : Nat) (z o : Jmp) : finOK P (Termin.eqq l r z o) = True := eq_true rfl
@[simp, rw_simp] theorem finOK_brn (s : Nat) (z o : Jmp) : finOK P (Termin.brn s z o) = True := eq_true rfl
@[simp, rw_simp] theorem finOK_brz (s : Nat) (z o : Jmp) : finOK P (Termin.brz s z o) = True := eq_true rfl
@[simp, rw_simp] theorem finOK_hop (t : Jmp) : finOK P (Termin.hop t) = True := eq_true rfl
@[simp, rw_simp] theorem finOK_jmp (a : Bell) (v : List Nat) : finOK P (Termin.jmp a v) = (P.R a = P.s) := by simp [finOK, retsFin]
@[simp, rw_simp] theorem finOK_jmf (a : Bell) (v : List Nat) (n : Ring) : finOK P (Termin.jmf a v n) = (P.R a = P.s) := by simp [finOK, retsFin]
@[simp, rw_simp] theorem finOK_don (s : Nat) : finOK P (Termin.don s) = (P.s = Rets.one) := by simp [finOK, retsFin]
@[simp, rw_simp] theorem finOK_dox (v : List Nat) (n : Rets) :
    finOK P (Termin.dox v n) = (n = P.s ∧ v.length = n.size) := by simp [finOK, retsFin]
@[simp, rw_simp] theorem finOK_bom (o : Option Nat) : finOK P (Termin.bom o) = True := eq_true rfl
@[simp, rw_simp] theorem finOK_lti (n : Nat) (s : Nat) (z o : Jmp) : finOK P (Termin.lti n s z o) = True := eq_true rfl
@[simp, rw_simp] theorem opOK_csl (a : Bell) (s d : Nat) : opOK P (Pole.csl a s d) = True := eq_true rfl
@[simp, rw_simp] theorem opOK_csf (a : Bell) (s d : Nat) (n : Ring) : opOK P (Pole.csf a s d n) = True := eq_true rfl
@[simp, rw_simp] theorem opOK_csm (a : Bell) (s d : Nat) (k : Noun) : opOK P (Pole.csm a s d k) = True := eq_true rfl
@[simp, rw_simp] theorem finOK_jsp (a : Bell) (s : Nat) : finOK P (Termin.jsp a s) = (P.s = Rets.one) := by simp [finOK, retsFin]
@[simp, rw_simp] theorem finOK_jsf (a : Bell) (s : Nat) (n : Ring) : finOK P (Termin.jsf a s n) = (P.s = Rets.one) := by simp [finOK, retsFin]

end Simp

/-! ## The combinators -/

section Comb

variable {σ α β γ : Type} {I : σ → Prop} {P : Par}

theorem Keeps.pure [Ok α] {a : α} (h : Ok.ok P a) : Keeps P I (Pure.pure a : StateT σ Option α) :=
  ⟨fun s b s' e hi => by
    have e' : some (a, s) = some (b, s') := e
    cases e'; exact ⟨hi, h⟩⟩

/-- A crash. -/
theorem Keeps.none [Ok α] : Keeps P I (fun _ => Option.none : StateT σ Option α) :=
  ⟨fun _ _ _ e _ => nomatch e⟩

theorem Keeps.bind [Ok α] [Ok β] {f : StateT σ Option α} {k : α → StateT σ Option β}
    (hf : Keeps P I f) (hk : ∀ a, Ok.ok P a → Keeps P I (k a)) : Keeps P I (f >>= k) :=
  ⟨fun s b s' e hi => by
    have e' : (f s).bind (fun p => k p.1 p.2) = some (b, s') := e
    cases hfs : f s with
    | none => rw [hfs] at e'; exact nomatch e'
    | some p =>
      rw [hfs] at e'
      have h1 := hf.keep s p.1 p.2 hfs hi
      exact (hk p.1 h1.2).keep p.2 b s' e' h1.1⟩

/-- `bind` with a fact about the value that the first step hands back. -/
theorem Keeps.bindV [Ok α] [Ok β] {f : StateT σ Option α} {k : α → StateT σ Option β} {Q : α → Prop}
    (hf : Keeps P I f) (hq : ∀ s a s', f s = some (a, s') → Q a)
    (hk : ∀ a, Ok.ok P a → Q a → Keeps P I (k a)) : Keeps P I (f >>= k) :=
  ⟨fun s b s' e hi => by
    have e' : (f s).bind (fun p => k p.1 p.2) = some (b, s') := e
    cases hfs : f s with
    | none => rw [hfs] at e'; exact nomatch e'
    | some p =>
      rw [hfs] at e'
      have h1 := hf.keep s p.1 p.2 hfs hi
      exact (hk p.1 h1.2 (hq s p.1 p.2 hfs)).keep p.2 b s' e' h1.1⟩

/-- `get`: the state as a value (no op-carrying instance on a state type, so it is ok). -/
theorem Keeps.get [Ok σ] [OkTriv σ] : Keeps P I (MonadState.get : StateT σ Option σ) :=
  ⟨fun s a s' e hi => by
    have e' : some (s, s) = some (a, s') := e
    cases e'; exact ⟨hi, OkTriv.triv _ _⟩⟩

/-- An `Option` as a step: `fun s => x.map fun a => (a, s)`. -/
theorem Keeps.optMap [Ok α] {x : Option α} (h : Ok.ok P x) : Keeps P I (fun s => x.map fun a => (a, s) : StateT σ Option α) :=
  ⟨fun s a s' e hi => by
    cases x with
    | none => exact nomatch e
    | some v =>
      have e' : some (v, s) = some (a, s') := e
      cases e'; exact ⟨hi, h _ rfl⟩⟩

theorem Keeps.map [Ok α] [Ok β] {f : α → β} {m : StateT σ Option α} (hm : Keeps P I m)
    (hf : ∀ a, Ok.ok P a → Ok.ok P (f a)) : Keeps P I (f <$> m) :=
  Keeps.bind hm (fun a ha => Keeps.pure (hf a ha))

theorem Keeps.foldl [Ok α] {f : StateT σ Option α → γ → StateT σ Option α} {init : StateT σ Option α}
    {l : List γ} (h0 : Keeps P I init) (hs : ∀ acc x, Keeps P I acc → Keeps P I (f acc x)) :
    Keeps P I (l.foldl f init) := by
  induction l generalizing init with
  | nil => exact h0
  | cons x l ih => exact ih (hs _ _ h0)

theorem Keeps.foldlM [Ok α] {f : α → γ → StateT σ Option α} {a : α} {l : List γ}
    (ha : Ok.ok P a) (hs : ∀ a x, Ok.ok P a → Keeps P I (f a x)) : Keeps P I (l.foldlM f a) := by
  induction l generalizing a with
  | nil => exact Keeps.pure ha
  | cons x l ih => rw [List.foldlM_cons]; exact Keeps.bind (hs _ _ ha) (fun b hb => ih hb)

/-! The same under the names the tactic looks up (`ok_` and the last component of the head constant). -/

/-- A raw step that at each state is some step that keeps the invariant. -/
theorem Keeps.of_point [Ok α] {f : StateT σ Option α} (h : ∀ s, ∃ m : StateT σ Option α, Keeps P I m ∧ f s = m s) :
    Keeps P I f :=
  ⟨fun s a s' e hi => by
    obtain ⟨m, hm, eq⟩ := h s
    exact hm.keep s a s' (eq ▸ e) hi⟩

theorem ok_get [Ok σ] [OkTriv σ] : Keeps P I (MonadState.get : StateT σ Option σ) := Keeps.get

theorem ok_foldl [Ok α] {f : StateT σ Option α → γ → StateT σ Option α} {init : StateT σ Option α}
    {l : List γ} (h0 : Keeps P I init) (hs : ∀ acc x, Keeps P I acc → Keeps P I (f acc x)) :
    Keeps P I (l.foldl f init) := Keeps.foldl h0 hs

theorem ok_foldlM [Ok α] {f : α → γ → StateT σ Option α} {a : α} {l : List γ}
    (ha : Ok.ok P a) (hs : ∀ a x, Ok.ok P a → Keeps P I (f a x)) : Keeps P I (l.foldlM f a) := Keeps.foldlM ha hs

theorem ok_mapM [Ok α] [Ok β] {f : α → StateT σ Option β} {l : List α}
    (hf : ∀ a, Ok.ok P a → Keeps P I (f a)) (hl : Ok.ok P l) : Keeps P I (l.mapM f) := by
  induction l with
  | nil => rw [List.mapM_nil]; exact Keeps.pure (fun _ h => nomatch h)
  | cons x l ih =>
    rw [List.mapM_cons]
    have h1 := (ok_cons x l).1 hl
    exact Keeps.bind (hf x h1.1) (fun b hb => Keeps.bind (ih h1.2) (fun bs hbs => Keeps.pure ((ok_cons b bs).2 ⟨hb, hbs⟩)))

end Comb

/-! ## The tactic -/

open Lean Meta Elab Tactic

/-- The lemma of a callee: `RW.ok_<last component of its name>`. -/
def lemmaName (c : Name) : Name :=
  match c with
  | .str _ s => `Formalization.SkaModel.RW ++ Name.mkSimple ("ok_" ++ s)
  | _ => .anonymous

/-- The lemma of a `bind` at the step `f` with a fact about its value: `RW.bind_foo`, `RW.bind_liftS_foo`. -/
def bindName (f : Expr) : Name :=
  let f := f.consumeMData
  let last (e : Expr) : String := match e.getAppFn with
    | .const (.str _ s) _ => s
    | _ => ""
  let s := if f.isAppOf ``Comp.liftS then "liftS_" ++ last f.appArg!.consumeMData else last f
  `Formalization.SkaModel.RW ++ Name.mkSimple ("bind_" ++ s)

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
  throwError "rw_run: no hypothesis fits {← g.getType}"

/-- One step of `rw_run` on the goal `g`: the goals it leaves, or an error when it is stuck. -/
def rwStep (g : MVarId) : TacticM (List MVarId) := g.withContext do
  let t ← instantiateMVars (← g.getType)
  -- `Ok.ok` at a function or at a step is opened; at a value (a list, a pair, ..) it is left to the simp set
  let opens := t.isAppOfArity ``Ok.ok 4 &&
    (let i := (t.getArg! 1).getAppFn; i.isConstOf ``okFun || i.isConstOf ``okCM || i.isConstOf ``okCMS || i.isConstOf ``okRM)
  let t' ← if opens then withTransparency .instances (whnf t) else pure t
  if t'.isAppOfArity ``Keeps 6 then
    let g ← if t' == t then pure g else g.replaceTargetDefEq t'
    let m := (t'.appArg!).consumeMData.headBeta
    if m.isLet then
      let g' ← g.replaceTargetDefEq (mkApp t'.appFn! (m.letBody!.instantiate1 m.letValue!))
      return [g']
    if m.isAppOf ``Bind.bind then
      let k := m.appArg!
      let bn := bindName (m.getArg! 4)
      if (← getEnv).contains bn then
        return ← runOn g `(tactic| apply $(mkIdent bn))
      let gs ← runOn g `(tactic| refine Keeps.bind ?_ ?_)
      match gs with
      | [g1, g2] =>
        let n := if k.isLambda then k.bindingName! else `x
        let n := if n.hasMacroScopes || n == `_ || n.isInternal then `x else n
        let (_, g2) ← g2.intro n
        let (_, g2) ← g2.intro (n.appendAfter "_ok")
        return [g1, g2]
      | _ => throwError "rw_run: bind left {gs.length} goals"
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
        catch _ => throwError "rw_run: no lemma {lem} and no hypothesis for {m}"
    | .fvar _ => applyHyp g
    | _ => throwError "rw_run: stuck at {m}"
  else
    try return ← runOn g `(tactic| first | exact OkTriv.triv _ _ | assumption | rfl)
    catch _ => pure ()
    if t'.isForall then
      let (_, g') ← g.intro (if t'.bindingName!.hasMacroScopes then `a else t'.bindingName!)
      return [g']
    -- a value made by a callee that has a lemma (`lensHop`)
    if t.isAppOfArity ``Ok.ok 4 then
      if let .const c _ := t.appArg!.getAppFn then
        let lem := lemmaName c
        if (← getEnv).contains lem then
          let s ← saveState
          try return ← runOn g `(tactic| apply $(mkIdent lem))
          catch _ => s.restore
    runOn g `(tactic| first
      | (simp only [rw_simp, and_true, true_and, and_self, implies_true] at *
         try (first | assumption | (simp only [rw_simp, and_true, true_and, and_self, implies_true, *]; done)))
      | split
      | simp only [rw_simp, and_true, true_and, and_self, implies_true, *])

/-- The loop of `rw_run`: every goal is stepped until it is closed or stuck; the stuck goals are left. -/
def rwLoop (log : Bool) : TacticM Unit := do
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
      let gs ← rwStep g
      todo := gs ++ todo
    catch e =>
      s.restore
      if log then logInfo m!"rw_run: {e.toMessageData}"
      stuck := stuck.push g
  setGoals (stuck.toList ++ todo ++ rest)

/-- **The generic tactic**: walk the text of a definition, leaving the goals it cannot close. -/
elab "rw_run" : tactic => rwLoop false

/-- `rw_run` that says why each goal it leaves is stuck. -/
elab "rw_run?" : tactic => rwLoop true

/-- The proof of `Ok.ok P foo` for a definition that is not recursive: its arguments, its text, the walk. -/
macro "rw_def" f:ident : tactic => `(tactic| ((repeat intro _); unfold $f; rw_run))

/-- The proof of `Ok.ok P foo` for a recursive definition: its arguments, its induction, the walk of each case. -/
macro "rw_rec" f:ident : tactic => `(tactic| ((repeat intro _); fun_induction $f <;> rw_run))

end Formalization.SkaModel.RW
