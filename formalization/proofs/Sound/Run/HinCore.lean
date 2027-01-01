import Lean
import proofs.Sound.Interpreter.PairOf
import proofs.Model.Ska.SccLoopSoft2
import proofs.Sound.Run.HinAttr

/-! # The bracket of the hints through the walk: the step forms and their tactic

The static bracket `Safe bl o h` (`proofs/Sound/Interpreter/PairOf.lean`) is a statement about the block map that a
compile ends with.  The walk makes that map back to front: a block is emitted when the blocks it jumps to are there.
So the fact about one step of the walk is about the FINAL map: "the block I hand back is safe at the stack `h` in the
final map, where the blocks I was told to go on to are".  The final map is not known at the step.  Here it is a
parameter `G : Nat → List Hin → Prop` (in the end `Safe` of the final map), and a state of the walk is tied to it by
`Emb G`: every block of the state is safe at a stack in the sense of `G` exactly when its ops step the stack and its
targets are safe behind them (`MidG`).  The final state has `Emb` of its own `Safe`.

A step is described by two statements, each type directed (the class `Hk`, after `Ok` of
`proofs/Sound/Run/NoSubCore.lean`):

* `Fr` (the frame, `Hk.ok1`): what the step hands back holds no hint op where ops are put in front of old blocks,
  the labels from `bo-gen` up stay free (`Fresh`), and `Emb` of the state behind gives `Emb` of the state before: an
  old block is replaced only by blocks that are safe at the same stacks.
* `Val` (the value, `Hk.ok2 G h`): with `Emb` of the state behind, the jumps handed back go to blocks that are safe at
  the stack `h`, given that the jumps taken as arguments do.

`Val` of a bind needs `Emb` of the state in the middle, which is the frame of what follows; so the frame is proved
first, for every definition, and the value second.  The tactic `hk_run` walks the text of a definition as `ns_run`
does; at a bind of a value goal it proves the two frames by the lemmas `fr_foo` and goes on with the value. -/

namespace Formalization.SkaModel.HK

open Nock Formalization.SkaModel Formalization.SkaModel.Comp

/-- The statement about the final block map: the block `o` is safe at the stack `h`. -/
abbrev GP := Nat → List Hin → Prop

/-- An op that is no hint op: it leaves the stack of open hints as it is. -/
def hq : Pole → Bool
  | Pole.hsp _ _ => false
  | Pole.hse _ _ => false
  | Pole.hdp _ _ _ => false
  | Pole.hde _ _ _ => false
  | Pole.htp _ _ _ => false
  | Pole.hmp _ _ _ => false
  | Pole.hcp _ _ => false
  | Pole.hte => false
  | _ => true

theorem hq_eval {p : Pole} (h : hq p = true) (st : List Hin) : evalPairN p st = some st := by
  cases p <;> first | rfl | cases h

theorem stepHin_hq : ∀ (l : List Pole), (∀ p ∈ l, hq p = true) → ∀ st : List Hin, stepHin l st = some st
  | [], _, _ => rfl
  | p :: l, h, st => by
    simp only [stepHin, hq_eval (h p List.mem_cons_self) st, Option.bind_some]
    exact stepHin_hq l (fun q hq' => h q (List.mem_cons_of_mem _ hq')) st

theorem stepHin_app : ∀ (l1 l2 : List Pole) (h : List Hin),
    stepHin (l1 ++ l2) h = (stepHin l1 h).bind (stepHin l2)
  | [], _, _ => rfl
  | p :: l1, l2, h => by
    simp only [List.cons_append, stepHin]
    cases evalPairN p h with
    | none => rfl
    | some h1 => simp only [Option.bind_some]; exact stepHin_app l1 l2 h1

/-- Ops without hints in front of a body: the same steps. -/
theorem stepHin_front {K : List Pole} (hK : ∀ p ∈ K, hq p = true) (l : List Pole) (h : List Hin) :
    stepHin (K ++ l) h = stepHin l h := by
  rw [stepHin_app, stepHin_hq K hK h]; rfl

/-- What a terminator asks of the stack `h` behind the body: none open where the activation ends, and the targets
safe at `h`. -/
def fin2 (G : GP) (h : List Hin) (t : Termin) : Prop :=
  (endsAct t = true → h = []) ∧ ∀ j, j ∈ Opt.getJmps t → G j.there h

/-- A block is safe at `h` by its text: its ops step `h`, and its terminator is content behind them. -/
def MidG (G : GP) (b : Blob) (h : List Hin) : Prop := ∃ h', stepHin b.body h = some h' ∧ fin2 G h' b.fin

/-- A block whose body holds no hint op is safe where its terminator is content. -/
theorem MidG.quiet {G : GP} {b : Blob} {h : List Hin} (hb : ∀ p ∈ b.body, hq p = true) :
    MidG G b h ↔ fin2 G h b.fin := by
  unfold MidG
  rw [stepHin_hq b.body hb h]
  exact ⟨fun ⟨_, e, hf⟩ => by cases e; exact hf, fun hf => ⟨h, rfl, hf⟩⟩

variable {Map : Type → Type} [HoonMap Map]

/-- **The state is tied to `G`**: each of its blocks is safe at a stack, in the sense of `G`, exactly when its text
says so. -/
def Emb (G : GP) (g : Gen Map) : Prop :=
  ∀ o b, HoonMap.get g.blocks o = some b → ∀ h, G o h ↔ MidG G b h

/-- The state emits code, and the labels from `bo-gen` up hold no block. -/
def Fresh (g : Gen Map) : Prop := g.drop = false ∧ ∀ o, g.bo ≤ o → HoonMap.get g.blocks o = none

/-! ## The two predicates, by the type -/

/-- **The predicates carried through the walk**, by the type: `ok1` for the frame, `ok2` for the value at the
stack `h`. -/
class Hk (α : Type) where
  ok1 : GP → α → Prop
  ok2 : GP → List Hin → α → Prop

/-- A type that holds no op and no label to jump to: nothing is said. -/
instance (priority := low) hkAny {α : Type} : Hk α := ⟨fun _ _ => True, fun _ _ _ => True⟩
instance hkPole : Hk Pole := ⟨fun _ p => hq p = true, fun _ _ _ => True⟩
instance hkJmp : Hk Jmp := ⟨fun _ _ => True, fun G h j => G j.there h⟩
instance hkTermin : Hk Termin := ⟨fun _ _ => True, fun G h t => fin2 G h t⟩
instance hkList {α : Type} [Hk α] : Hk (List α) :=
  ⟨fun G l => ∀ x ∈ l, Hk.ok1 G x, fun G h l => ∀ x ∈ l, Hk.ok2 G h x⟩
instance hkBlob : Hk Blob := ⟨fun G b => Hk.ok1 G b.body, fun G h b => fin2 G h b.fin⟩
instance hkOption {α : Type} [Hk α] : Hk (Option α) :=
  ⟨fun G o => ∀ x, o = some x → Hk.ok1 G x, fun G h o => ∀ x, o = some x → Hk.ok2 G h x⟩
instance hkProd {α β : Type} [Hk α] [Hk β] : Hk (α × β) :=
  ⟨fun G p => Hk.ok1 G p.1 ∧ Hk.ok1 G p.2, fun G h p => Hk.ok2 G h p.1 ∧ Hk.ok2 G h p.2⟩
instance hkFun {α β : Type} [Hk α] [Hk β] : Hk (α → β) :=
  ⟨fun G f => ∀ a, Hk.ok1 G a → Hk.ok1 G (f a),
   fun G h f => ∀ a, Hk.ok1 G a → Hk.ok2 G h a → Hk.ok2 G h (f a)⟩

/-- The goal of a run at the stack `h`: its targets are safe at `h`; a product is returned with no hint open. -/
def goal2 {S : Type} (G : GP) (h : List Hin) : CGoalL S → Prop
  | CGoalL.pick z o => G z.there h ∧ G o.there h
  | CGoalL.done => h = []
  | CGoalL.next _ th => G th.there h

instance hkNext {S : Type} : Hk (NextL S) := ⟨fun _ _ => True, fun G h n => G n.th.there h⟩
instance hkGoal {S : Type} : Hk (CGoalL S) := ⟨fun _ _ => True, fun G h g => goal2 G h g⟩

/-- **The frame of a step**: what it hands back is ok for the frame; the invariant `W`, which runs forward, is
kept; and under `W` before, the invariant `I` behind gives `I` before. -/
structure Fr {σ α : Type} [Hk α] (G : GP) (W I : σ → Prop) (m : StateT σ Option α) : Prop where
  keep : ∀ s a s', m s = some (a, s') → Hk.ok1 G a ∧ (W s → W s') ∧ (W s → I s' → I s)

/-- **The value of a step** at the stack `h`: under `W` before and `I` behind, `Q` of what it hands back.  (`G` and
`h` are named for the tactic, which reads them off the goal.) -/
structure Val {σ α : Type} (G : GP) (h : List Hin) (W I : σ → Prop) (m : StateT σ Option α) (Q : α → Prop) :
    Prop where
  keep : ∀ s a s', m s = some (a, s') → W s → I s' → Q a

instance hkCM {α : Type} [Hk α] : Hk (StateT (Gen Map) Option α) :=
  ⟨fun G m => Fr G Fresh (Emb G) m, fun G h m => Val G h Fresh (Emb G) m (Hk.ok2 G h)⟩
instance hkCMS {α : Type} [Hk α] : Hk (StateT (GenSf Map) Option α) :=
  ⟨fun G m => Fr G (fun s => Fresh s.g) (fun s => Emb G s.g) m,
   fun G h m => Val G h (fun s => Fresh s.g) (fun s => Emb G s.g) m (Hk.ok2 G h)⟩

/-- A type of which the frame says nothing (found by instance search). -/
class HkT1 (α : Type) [Hk α] : Prop where
  t1 : ∀ (G : GP) (a : α), Hk.ok1 G a

/-- A type of which the value says nothing: it holds no label to jump to. -/
class HkT2 (α : Type) [Hk α] : Prop where
  t2 : ∀ (G : GP) (h : List Hin) (a : α), Hk.ok2 G h a

instance {α : Type} : @HkT1 α hkAny := ⟨fun _ _ => trivial⟩
instance {α : Type} : @HkT2 α hkAny := ⟨fun _ _ _ => trivial⟩
instance : HkT2 Pole := ⟨fun _ _ _ => trivial⟩
instance : HkT1 Jmp := ⟨fun _ _ => trivial⟩
instance : HkT1 Termin := ⟨fun _ _ => trivial⟩
instance {S : Type} : HkT1 (NextL S) := ⟨fun _ _ => trivial⟩
instance {S : Type} : HkT1 (CGoalL S) := ⟨fun _ _ => trivial⟩
instance {α : Type} [Hk α] [HkT1 α] : HkT1 (List α) := ⟨fun _ _ _ _ => HkT1.t1 _ _⟩
instance {α : Type} [Hk α] [HkT2 α] : HkT2 (List α) := ⟨fun _ _ _ _ _ => HkT2.t2 _ _ _⟩
instance {α : Type} [Hk α] [HkT1 α] : HkT1 (Option α) := ⟨fun _ _ _ _ => HkT1.t1 _ _⟩
instance {α : Type} [Hk α] [HkT2 α] : HkT2 (Option α) := ⟨fun _ _ _ _ _ => HkT2.t2 _ _ _⟩
instance {α β : Type} [Hk α] [Hk β] [HkT1 α] [HkT1 β] : HkT1 (α × β) := ⟨fun _ _ => ⟨HkT1.t1 _ _, HkT1.t1 _ _⟩⟩
instance {α β : Type} [Hk α] [Hk β] [HkT2 α] [HkT2 β] : HkT2 (α × β) :=
  ⟨fun _ _ _ => ⟨HkT2.t2 _ _ _, HkT2.t2 _ _ _⟩⟩
instance {α β : Type} [Hk α] [Hk β] [HkT1 β] : HkT1 (α → β) := ⟨fun _ _ _ _ => HkT1.t1 _ _⟩
instance {α β : Type} [Hk α] [Hk β] [HkT2 β] : HkT2 (α → β) := ⟨fun _ _ _ _ _ _ => HkT2.t2 _ _ _⟩

/-! ## The simp set -/

section Simp

variable {G : GP} {h : List Hin}

@[hk_simp] theorem ok1_triv {α : Type} [Hk α] [HkT1 α] (a : α) : Hk.ok1 G a = True := eq_true (HkT1.t1 G a)
@[hk_simp] theorem ok2_triv {α : Type} [Hk α] [HkT2 α] (a : α) : Hk.ok2 G h a = True := eq_true (HkT2.t2 G h a)
@[hk_simp] theorem ok1_pole (p : Pole) : Hk.ok1 G p = (hq p = true) := rfl
@[hk_simp] theorem ok2_pole (p : Pole) : Hk.ok2 G h p = True := rfl
@[hk_simp] theorem ok1_jmp (j : Jmp) : Hk.ok1 G j = True := rfl
@[hk_simp] theorem ok2_jmp (j : Jmp) : Hk.ok2 G h j = G j.there h := rfl
@[hk_simp] theorem ok1_termin (t : Termin) : Hk.ok1 G t = True := rfl
@[hk_simp] theorem ok1_blob (b : Blob) : Hk.ok1 G b = Hk.ok1 G b.body := rfl
@[hk_simp] theorem ok2_blob (b : Blob) : Hk.ok2 G h b = Hk.ok2 G h b.fin := rfl
@[hk_simp] theorem ok1_next {S : Type} (n : NextL S) : Hk.ok1 G n = True := rfl
@[hk_simp] theorem ok2_next {S : Type} (n : NextL S) : Hk.ok2 G h n = G n.th.there h := rfl
@[hk_simp] theorem ok1_goal {S : Type} (g : CGoalL S) : Hk.ok1 G g = True := rfl
@[hk_simp] theorem ok2_goal_pick {S : Type} (z o : Jmp) :
    Hk.ok2 G h (CGoalL.pick z o : CGoalL S) = (G z.there h ∧ G o.there h) := rfl
@[hk_simp] theorem ok2_goal_done {S : Type} : Hk.ok2 G h (CGoalL.done : CGoalL S) = (h = []) := rfl
@[hk_simp] theorem ok2_goal_next {S : Type} (laz : Lazy S) (th : Jmp) :
    Hk.ok2 G h (CGoalL.next laz th) = G th.there h := rfl
@[hk_simp] theorem ok2_next_goal {S : Type} (n : NextL S) : Hk.ok2 G h n.goal = G n.th.there h := rfl
@[hk_simp] theorem jmp0_there (o : Nat) : (jmp0 o).there = o := rfl

@[hk_simp] theorem ok1_nil {α : Type} [Hk α] : Hk.ok1 G ([] : List α) = True := eq_true (fun _ h => nomatch h)
@[hk_simp] theorem ok2_nil {α : Type} [Hk α] : Hk.ok2 G h ([] : List α) = True := eq_true (fun _ h => nomatch h)
@[hk_simp] theorem ok1_cons {α : Type} [Hk α] (a : α) (l : List α) :
    Hk.ok1 G (a :: l) ↔ (Hk.ok1 G a ∧ Hk.ok1 G l) := List.forall_mem_cons
@[hk_simp] theorem ok2_cons {α : Type} [Hk α] (a : α) (l : List α) :
    Hk.ok2 G h (a :: l) ↔ (Hk.ok2 G h a ∧ Hk.ok2 G h l) := List.forall_mem_cons
@[hk_simp] theorem ok1_append {α : Type} [Hk α] (l m : List α) :
    Hk.ok1 G (l ++ m) ↔ (Hk.ok1 G l ∧ Hk.ok1 G m) := by
  show (∀ x ∈ l ++ m, Hk.ok1 G x) ↔ (∀ x ∈ l, Hk.ok1 G x) ∧ (∀ x ∈ m, Hk.ok1 G x)
  simp only [List.mem_append]
  exact ⟨fun h => ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩,
    fun h x hx => hx.elim (h.1 x) (h.2 x)⟩
@[hk_simp] theorem ok1_list_map {α β : Type} [Hk β] (f : α → β) (l : List α) :
    Hk.ok1 G (l.map f) ↔ ∀ x ∈ l, Hk.ok1 G (f x) := by
  show (∀ y ∈ l.map f, Hk.ok1 G y) ↔ _
  simp only [List.mem_map]
  exact ⟨fun h x hx => h _ ⟨x, hx, rfl⟩, fun h y ⟨x, hx, e⟩ => e ▸ h x hx⟩
theorem ok1_tail {α : Type} [Hk α] {l : List α} (h : Hk.ok1 G l) : Hk.ok1 G l.tail :=
  fun x hx => h x (List.mem_of_mem_tail hx)
@[hk_simp] theorem ok1_pair {α β : Type} [Hk α] [Hk β] (a : α) (b : β) :
    Hk.ok1 G (a, b) ↔ (Hk.ok1 G a ∧ Hk.ok1 G b) := Iff.rfl
@[hk_simp] theorem ok2_pair {α β : Type} [Hk α] [Hk β] (a : α) (b : β) :
    Hk.ok2 G h (a, b) ↔ (Hk.ok2 G h a ∧ Hk.ok2 G h b) := Iff.rfl
@[hk_simp] theorem ok1_some {α : Type} [Hk α] (a : α) : Hk.ok1 G (some a) ↔ Hk.ok1 G a :=
  ⟨fun h => h a rfl, fun h x e => by cases e; exact h⟩
@[hk_simp] theorem ok2_some {α : Type} [Hk α] (a : α) : Hk.ok2 G h (some a) ↔ Hk.ok2 G h a :=
  ⟨fun h => h a rfl, fun h x e => by cases e; exact h⟩
@[hk_simp] theorem ok1_none {α : Type} [Hk α] : Hk.ok1 G (Option.none : Option α) = True :=
  eq_true (fun _ h => nomatch h)
@[hk_simp] theorem ok2_none {α : Type} [Hk α] : Hk.ok2 G h (Option.none : Option α) = True :=
  eq_true (fun _ h => nomatch h)
@[hk_simp] theorem ok1_blob_mk (par : List Nat) (body : List Pole) (fin : Termin) :
    Hk.ok1 G (Blob.mk par body fin) = Hk.ok1 G body := rfl
@[hk_simp] theorem ok2_blob_mk (par : List Nat) (body : List Pole) (fin : Termin) :
    Hk.ok2 G h (Blob.mk par body fin) = Hk.ok2 G h fin := rfl

@[simp, hk_simp] theorem hq_imm (n : Noun) (d : Nat) : hq (Pole.imm n d) = true := rfl
@[simp, hk_simp] theorem hq_mov (s d : Nat) : hq (Pole.mov s d) = true := rfl
@[simp, hk_simp] theorem hq_inc (s d : Nat) : hq (Pole.inc s d) = true := rfl
@[simp, hk_simp] theorem hq_con (a t d : Nat) : hq (Pole.con a t d) = true := rfl
@[simp, hk_simp] theorem hq_hed (s d : Nat) : hq (Pole.hed s d) = true := rfl
@[simp, hk_simp] theorem hq_tal (s d : Nat) : hq (Pole.tal s d) = true := rfl
@[simp, hk_simp] theorem hq_cel (p : Nat) : hq (Pole.cel p) = true := rfl
@[simp, hk_simp] theorem hq_lob (p : Nat) : hq (Pole.lob p) = true := rfl
@[simp, hk_simp] theorem hq_equ (l r : Nat) : hq (Pole.equ l r) = true := rfl
@[simp, hk_simp] theorem hq_spy (e p d : Nat) : hq (Pole.spy e p d) = true := rfl
@[simp, hk_simp] theorem hq_nok (u f d : Nat) : hq (Pole.nok u f d) = true := rfl
@[simp, hk_simp] theorem hq_cal (a : Bell) (v : List Nat) (d : Nat) : hq (Pole.cal a v d) = true := rfl
@[simp, hk_simp] theorem hq_caf (a : Bell) (v : List Nat) (d : Nat) (n : Ring) : hq (Pole.caf a v d n) = true := rfl
@[simp, hk_simp] theorem hq_cam (a : Bell) (v : List Nat) (d : Nat) (k : Noun) : hq (Pole.cam a v d k) = true := rfl
@[simp, hk_simp] theorem hq_csl (a : Bell) (s d : Nat) : hq (Pole.csl a s d) = true := rfl
@[simp, hk_simp] theorem hq_csf (a : Bell) (s d : Nat) (n : Ring) : hq (Pole.csf a s d n) = true := rfl
@[simp, hk_simp] theorem hq_csm (a : Bell) (s d : Nat) (k : Noun) : hq (Pole.csm a s d k) = true := rfl
@[simp, hk_simp] theorem hq_rtl (i d : Nat) : hq (Pole.rtl i d) = true := rfl

theorem fin2_two {t : Termin} {z o : Jmp} (he : endsAct t = false) (hj : Opt.getJmps t = [z, o]) :
    fin2 G h t ↔ (G z.there h ∧ G o.there h) := by
  unfold fin2
  rw [he, hj]
  simp

theorem fin2_end {t : Termin} (he : endsAct t = true) (hj : Opt.getJmps t = []) : fin2 G h t ↔ h = [] := by
  unfold fin2
  rw [he, hj]
  simp

@[hk_simp] theorem ok2_clq (s : Nat) (z o : Jmp) :
    Hk.ok2 G h (Termin.clq s z o) ↔ (G z.there h ∧ G o.there h) := fin2_two rfl rfl
@[hk_simp] theorem ok2_eqq (l r : Nat) (z o : Jmp) :
    Hk.ok2 G h (Termin.eqq l r z o) ↔ (G z.there h ∧ G o.there h) := fin2_two rfl rfl
@[hk_simp] theorem ok2_brn (s : Nat) (z o : Jmp) :
    Hk.ok2 G h (Termin.brn s z o) ↔ (G z.there h ∧ G o.there h) := fin2_two rfl rfl
@[hk_simp] theorem ok2_brz (s : Nat) (z o : Jmp) :
    Hk.ok2 G h (Termin.brz s z o) ↔ (G z.there h ∧ G o.there h) := fin2_two rfl rfl
@[hk_simp] theorem ok2_lti (n s : Nat) (z o : Jmp) :
    Hk.ok2 G h (Termin.lti n s z o) ↔ (G z.there h ∧ G o.there h) := fin2_two rfl rfl
@[hk_simp] theorem ok2_hop (t : Jmp) : Hk.ok2 G h (Termin.hop t) ↔ G t.there h := by
  show fin2 G h (Termin.hop t) ↔ _
  unfold fin2
  simp [Opt.getJmps, endsAct]
@[hk_simp] theorem ok2_jmp_fin (a : Bell) (v : List Nat) : Hk.ok2 G h (Termin.jmp a v) ↔ h = [] := fin2_end rfl rfl
@[hk_simp] theorem ok2_jmf (a : Bell) (v : List Nat) (n : Ring) : Hk.ok2 G h (Termin.jmf a v n) ↔ h = [] :=
  fin2_end rfl rfl
@[hk_simp] theorem ok2_jsp (a : Bell) (s : Nat) : Hk.ok2 G h (Termin.jsp a s) ↔ h = [] := fin2_end rfl rfl
@[hk_simp] theorem ok2_jsf (a : Bell) (s : Nat) (n : Ring) : Hk.ok2 G h (Termin.jsf a s n) ↔ h = [] :=
  fin2_end rfl rfl
@[hk_simp] theorem ok2_don (s : Nat) : Hk.ok2 G h (Termin.don s) ↔ h = [] := fin2_end rfl rfl
@[hk_simp] theorem ok2_dox (v : List Nat) (n : Rets) : Hk.ok2 G h (Termin.dox v n) ↔ h = [] := fin2_end rfl rfl
@[hk_simp] theorem ok2_bom (o : Option Nat) : Hk.ok2 G h (Termin.bom o) = True :=
  eq_true (by show fin2 G h (Termin.bom o); unfold fin2; simp [Opt.getJmps, endsAct])

end Simp

/-! ## The combinators -/

section Comb

variable {σ α β γ : Type} {G : GP} {h : List Hin} {W I : σ → Prop}

theorem Fr.pure [Hk α] {a : α} (ha : Hk.ok1 G a) : Fr G W I (Pure.pure a : StateT σ Option α) :=
  ⟨fun s b s' e => by
    have e' : some (a, s) = some (b, s') := e
    cases e'; exact ⟨ha, id, fun _ hi => hi⟩⟩

/-- A crash. -/
theorem Fr.none [Hk α] : Fr G W I (fun _ => Option.none : StateT σ Option α) :=
  ⟨fun _ _ _ e => nomatch e⟩

theorem Fr.bind [Hk α] [Hk β] {f : StateT σ Option α} {k : α → StateT σ Option β}
    (hf : Fr G W I f) (hk : ∀ a, Hk.ok1 G a → Fr G W I (k a)) : Fr G W I (f >>= k) :=
  ⟨fun s b s' e => by
    have e' : (f s).bind (fun p => k p.1 p.2) = some (b, s') := e
    cases hfs : f s with
    | none => rw [hfs] at e'; exact nomatch e'
    | some p =>
      rw [hfs] at e'
      have h1 := hf.keep s p.1 p.2 hfs
      have h2 := (hk p.1 h1.1).keep p.2 b s' e'
      exact ⟨h2.1, fun w => h2.2.1 (h1.2.1 w), fun w hi => h1.2.2 w (h2.2.2 (h1.2.1 w) hi)⟩⟩

/-- `get`: the state as a value. -/
theorem Fr.get [Hk σ] [HkT1 σ] : Fr G W I (MonadState.get : StateT σ Option σ) :=
  ⟨fun s a s' e => by
    have e' : some (s, s) = some (a, s') := e
    cases e'; exact ⟨HkT1.t1 _ _, id, fun _ hi => hi⟩⟩

/-- An `Option` as a step. -/
theorem Fr.optMap [Hk α] {x : Option α} (hx : Hk.ok1 G x) :
    Fr G W I (fun s => x.map fun a => (a, s) : StateT σ Option α) :=
  ⟨fun s a s' e => by
    cases x with
    | none => exact nomatch e
    | some v =>
      have e' : some (v, s) = some (a, s') := e
      cases e'; exact ⟨hx _ rfl, id, fun _ hi => hi⟩⟩

theorem Fr.map [Hk α] [Hk β] {f : α → β} {m : StateT σ Option α} (hm : Fr G W I m)
    (hf : ∀ a, Hk.ok1 G a → Hk.ok1 G (f a)) : Fr G W I (f <$> m) :=
  Fr.bind hm (fun a ha => Fr.pure (hf a ha))

theorem Fr.foldl [Hk α] {f : StateT σ Option α → γ → StateT σ Option α} {init : StateT σ Option α}
    {l : List γ} (h0 : Fr G W I init) (hs : ∀ acc x, Fr G W I acc → Fr G W I (f acc x)) :
    Fr G W I (l.foldl f init) := by
  induction l generalizing init with
  | nil => exact h0
  | cons x l ih => exact ih (hs _ _ h0)

theorem Fr.foldlM [Hk α] {f : α → γ → StateT σ Option α} {a : α} {l : List γ}
    (ha : Hk.ok1 G a) (hs : ∀ a x, Hk.ok1 G a → Fr G W I (f a x)) : Fr G W I (l.foldlM f a) := by
  induction l generalizing a with
  | nil => exact Fr.pure ha
  | cons x l ih => rw [List.foldlM_cons]; exact Fr.bind (hs _ _ ha) (fun b hb => ih hb)

/-- A raw step that at each state is some step with a frame. -/
theorem Fr.of_point [Hk α] {f : StateT σ Option α} (hp : ∀ s, ∃ m : StateT σ Option α, Fr G W I m ∧ f s = m s) :
    Fr G W I f :=
  ⟨fun s a s' e => by
    obtain ⟨m, hm, eq⟩ := hp s
    exact hm.keep s a s' (eq ▸ e)⟩

theorem Val.pure {a : α} {Q : α → Prop} (ha : Q a) : Val G h W I (Pure.pure a : StateT σ Option α) Q :=
  ⟨fun s b s' e _ _ => by
    have e' : some (a, s) = some (b, s') := e
    cases e'; exact ha⟩

theorem Val.none {Q : α → Prop} : Val G h W I (fun _ => Option.none : StateT σ Option α) Q :=
  ⟨fun _ _ _ e => nomatch e⟩

theorem Val.mono {m : StateT σ Option α} {Q R : α → Prop} (hm : Val G h W I m Q) (hq : ∀ a, Q a → R a) :
    Val G h W I m R := ⟨fun s a s' e w hi => hq a (hm.keep s a s' e w hi)⟩

/-- **The value of a bind**: the frame of the continuation gives the invariant in the middle. -/
theorem Val.bind [Hk α] [Hk β] {f : StateT σ Option α} {k : α → StateT σ Option β} {Q : α → Prop}
    {R : β → Prop} (hf1 : Fr G W I f) (hf2 : Val G h W I f Q) (hk1 : ∀ a, Hk.ok1 G a → Fr G W I (k a))
    (hk2 : ∀ a, Hk.ok1 G a → Q a → Val G h W I (k a) R) : Val G h W I (f >>= k) R :=
  ⟨fun s b s' e w hi => by
    have e' : (f s).bind (fun p => k p.1 p.2) = some (b, s') := e
    cases hfs : f s with
    | none => rw [hfs] at e'; exact nomatch e'
    | some p =>
      rw [hfs] at e'
      have h1 := hf1.keep s p.1 p.2 hfs
      have h2 := (hk1 p.1 h1.1).keep p.2 b s' e'
      have him := h2.2.2 (h1.2.1 w) hi
      exact (hk2 p.1 h1.1 (hf2.keep s p.1 p.2 hfs w him)).keep p.2 b s' e' (h1.2.1 w) hi⟩

/-- The same with the type directed statement of the first step. -/
theorem Val.bindT [Hk α] [Hk β] {f : StateT σ Option α} {k : α → StateT σ Option β}
    {R : β → Prop} (hf1 : Fr G W I f) (hf2 : Val G h W I f (Hk.ok2 G h)) (hk1 : ∀ a, Hk.ok1 G a → Fr G W I (k a))
    (hk2 : ∀ a, Hk.ok1 G a → Hk.ok2 G h a → Val G h W I (k a) R) : Val G h W I (f >>= k) R :=
  Val.bind hf1 hf2 hk1 hk2

/-- A bind whose first step hands back a label as a number. -/
theorem Val.bindN [Hk β] {f : StateT σ Option Nat} {k : Nat → StateT σ Option β}
    {R : β → Prop} (hf1 : Fr G W I f) (hf2 : Val G h W I f (fun o => G o h)) (hk1 : ∀ a, Hk.ok1 G a → Fr G W I (k a))
    (hk2 : ∀ a, Hk.ok1 G a → G a h → Val G h W I (k a) R) : Val G h W I (f >>= k) R :=
  Val.bind hf1 hf2 hk1 hk2

/-- A bind whose first step hands back a register and a label. -/
theorem Val.bindN2 [Hk β] {f : StateT σ Option (Nat × Nat)} {k : Nat × Nat → StateT σ Option β}
    {R : β → Prop} (hf1 : Fr G W I f) (hf2 : Val G h W I f (fun p => G p.2 h))
    (hk1 : ∀ a, Hk.ok1 G a → Fr G W I (k a))
    (hk2 : ∀ a, Hk.ok1 G a → G a.2 h → Val G h W I (k a) R) : Val G h W I (f >>= k) R :=
  Val.bind hf1 hf2 hk1 hk2

/-- The stack of a value statement is a name only: the statement is its `Q`. -/
theorem Val.restack {h' : List Hin} {m : StateT σ Option α} {Q : α → Prop} (hv : Val G h' W I m Q) :
    Val G h W I m Q := ⟨hv.keep⟩

/-- The statement of a step is the one its type gives. -/
theorem Val.std [Hk α] {m : StateT σ Option α} (hv : Val G h W I m (Hk.ok2 G h)) : Val G h W I m (Hk.ok2 G h) := hv

/-- A step whose value holds no label: nothing to say. -/
theorem Val.triv [Hk α] [HkT2 α] {m : StateT σ Option α} : Val G h W I m (Hk.ok2 G h) :=
  ⟨fun _ _ _ _ _ _ => HkT2.t2 _ _ _⟩

theorem Val.optMap {x : Option α} {Q : α → Prop} (hx : ∀ a, x = some a → Q a) :
    Val G h W I (fun s => x.map fun a => (a, s) : StateT σ Option α) Q :=
  ⟨fun s a s' e _ _ => by
    cases x with
    | none => exact nomatch e
    | some v =>
      have e' : some (v, s) = some (a, s') := e
      cases e'; exact hx _ rfl⟩

theorem Val.foldlM [Hk α] {f : α → γ → StateT σ Option α} {a : α} {l : List γ} {Q : α → Prop}
    (ha1 : Hk.ok1 G a) (ha : Q a) (hs1 : ∀ a x, Hk.ok1 G a → Fr G W I (f a x))
    (hs : ∀ a x, Hk.ok1 G a → Q a → Val G h W I (f a x) Q) : Val G h W I (l.foldlM f a) Q := by
  induction l generalizing a with
  | nil => exact Val.pure ha
  | cons x l ih =>
    rw [List.foldlM_cons]
    exact Val.bind (hs1 _ _ ha1) (hs _ _ ha1 ha) (fun b hb => Fr.foldlM hb hs1) (fun b hb1 hb => ih hb1 hb)

theorem Val.of_point {f : StateT σ Option α} {Q : α → Prop}
    (hp : ∀ s, ∃ m : StateT σ Option α, Val G h W I m Q ∧ f s = m s) : Val G h W I f Q :=
  ⟨fun s a s' e => by
    obtain ⟨m, hm, eq⟩ := hp s
    exact hm.keep s a s' (eq ▸ e)⟩

/-! The same under the names the tactic looks up. -/

theorem fr_get [Hk σ] [HkT1 σ] : Fr G W I (MonadState.get : StateT σ Option σ) := Fr.get

theorem fr_foldl [Hk α] {f : StateT σ Option α → γ → StateT σ Option α} {init : StateT σ Option α}
    {l : List γ} (h0 : Fr G W I init) (hs : ∀ acc x, Fr G W I acc → Fr G W I (f acc x)) :
    Fr G W I (l.foldl f init) := Fr.foldl h0 hs

theorem fr_foldlM [Hk α] {f : α → γ → StateT σ Option α} {a : α} {l : List γ}
    (ha : Hk.ok1 G a) (hs : ∀ a x, Hk.ok1 G a → Fr G W I (f a x)) : Fr G W I (l.foldlM f a) := Fr.foldlM ha hs

theorem vl_foldlM [Hk α] {f : α → γ → StateT σ Option α} {a : α} {l : List γ}
    (ha1 : Hk.ok1 G a) (ha : Hk.ok2 G h a) (hs1 : ∀ a x, Hk.ok1 G a → Fr G W I (f a x))
    (hs : ∀ a x, Hk.ok1 G a → Hk.ok2 G h a → Val G h W I (f a x) (Hk.ok2 G h)) :
    Val G h W I (l.foldlM f a) (Hk.ok2 G h) := Val.foldlM ha1 ha hs1 hs

end Comb

/-! ## Raw steps of `CMS` that leave the `Gen` part -/

section Raw

variable {Map : Type → Type} [HoonMap Map] {G : GP}

/-- A step of `CMS` that leaves the `Gen` part as it was. -/
theorem Fr.of_g {α : Type} [Hk α] {f : CMS Map α}
    (hf : ∀ s a s', f s = some (a, s') → s'.g = s.g ∧ Hk.ok1 G a) :
    Fr G (fun s : GenSf Map => Fresh s.g) (fun s => Emb G s.g) f :=
  ⟨fun s a s' e => by
    obtain ⟨hg, ha⟩ := hf s a s' e
    exact ⟨ha, fun w => hg ▸ w, fun _ hi => hg ▸ hi⟩⟩

/-- A raw step of `CMS` that maps an `Option` read from the state and leaves the `Gen` part as it was. -/
theorem Fr.of_g_map {α β : Type} [Hk β] {x : GenSf Map → Option α} {f : GenSf Map → α → β × GenSf Map}
    (hg : ∀ s c, (f s c).2.g = s.g) (hb : ∀ s c, Hk.ok1 G (f s c).1) :
    Fr G (fun s : GenSf Map => Fresh s.g) (fun s => Emb G s.g) (fun s => (x s).map (f s)) :=
  Fr.of_g fun s a s' e => by
    cases hx : x s with
    | none => rw [hx] at e; exact nomatch e
    | some c =>
      rw [hx] at e
      have e' : f s c = (a, s') := Option.some.inj e
      have h1 := hg s c; have h2 := hb s c
      rw [e'] at h1 h2; exact ⟨h1, h2⟩

end Raw

/-! ## The tactic -/

open Lean Meta Elab Tactic

/-- The lemma of a callee: `HK.<pre><last component of its name>`. -/
def lemmaName (pre : String) (c : Name) : Name :=
  match c with
  | .str _ s => `Formalization.SkaModel.HK ++ Name.mkSimple (pre ++ s)
  | _ => .anonymous

/-- Run a tactic on one goal; the goals it leaves. -/
def runOn (g : MVarId) (stx : TacticM (TSyntax `tactic)) : TacticM (List MVarId) := do
  let s ← stx
  Lean.Elab.Tactic.run g (Term.withoutErrToSorry <| Tactic.withoutRecover <| evalTactic s)

/-- Apply the first hypothesis that fits (an induction hypothesis, a run passed as an argument). -/
def applyHyp (g : MVarId) : TacticM (List MVarId) := g.withContext do
  for d in (← getLCtx).decls.toList.reverse.filterMap id do
    if d.isImplementationDetail then continue
    unless ← Meta.isProp d.type do continue
    let s ← saveState
    try
      return ← g.apply d.toExpr
    catch _ => s.restore
  throwError "hk_run: no hypothesis fits {← g.getType}"

/-- Apply the first hypothesis that is a value statement as written (an induction hypothesis). -/
def applyValHyp (g : MVarId) : TacticM (List MVarId) := g.withContext do
  for d in (← getLCtx).decls.toList.reverse.filterMap id do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ty.getForallBody.isAppOf ``Val do continue
    let s ← saveState
    try
      return ← g.apply d.toExpr
    catch _ => s.restore
  throwError "hk_run: no value hypothesis fits {← g.getType}"

/-- Is the instance of an `Hk.ok1` / `Hk.ok2` goal one that is opened (a function, a step)? -/
def opensInst (i : Expr) : Bool :=
  let i := i.getAppFn
  i.isConstOf ``hkFun || i.isConstOf ``hkCM || i.isConstOf ``hkCMS

/-- Intro a binder under a readable name, with its type beta reduced. -/
def introB (g : MVarId) (n : Name) : MetaM (FVarId × MVarId) := do
  let (fv, g) ← g.intro n
  g.withContext do
    let ty := (← instantiateMVars (← fv.getType)).headBeta
    let g ← g.replaceLocalDeclDefEq fv ty
    return (fv, g)

/-- Has the head of a step a value lemma?  A lifted step is asked for the step under the lift. -/
partial def hasVl (env : Environment) (e : Expr) : Bool :=
  let e := e.consumeMData.headBeta
  match e.getAppFn with
  | .const c _ =>
    if (c == ``Comp.liftS) && e.getAppNumArgs ≥ 1 then hasVl env e.appArg!
    else env.contains (lemmaName "vl_" c)
  | _ => false

mutual

/-- One step of `hk_run` on the goal `g`: the goals it leaves, or an error when it is stuck. -/
partial def hkStep (g : MVarId) : TacticM (List MVarId) := g.withContext do
  let t ← instantiateMVars (← g.getType)
  let opens := (t.isAppOfArity ``Hk.ok1 4 || t.isAppOfArity ``Hk.ok2 5) && opensInst (t.getArg! 1)
  let t' ← if opens then withTransparency .instances (whnf t) else pure t
  if t'.isAppOfArity ``Fr 7 then
    let g ← if t' == t then pure g else g.replaceTargetDefEq t'
    let m := (t'.appArg!).consumeMData.headBeta
    if m.isLet then
      let g' ← g.replaceTargetDefEq (mkApp t'.appFn! (m.letBody!.instantiate1 m.letValue!))
      return [g']
    if m.isAppOf ``Bind.bind then
      let k := m.appArg!
      let gs ← runOn g `(tactic| refine Fr.bind ?_ ?_)
      match gs with
      | [g1, g2] =>
        let n := if k.isLambda then k.bindingName! else `x
        let n := if n.hasMacroScopes || n == `_ || n.isInternal then `x else n
        let (_, g2) ← g2.intro n
        let (_, g2) ← g2.intro (n.appendAfter "_ok")
        return [g1, g2]
      | _ => throwError "hk_run: bind left {gs.length} goals"
    if m.isAppOf ``Pure.pure then return ← runOn g `(tactic| refine Fr.pure ?_)
    if m.isLambda then
      return ← runOn g `(tactic| first
        | exact Fr.none
        | refine Fr.optMap ?_
        | exact Fr.of_g_map (fun _ _ => rfl) (fun _ _ => trivial))
    if m.isAppOf ``ite || m.isAppOf ``dite || (← isMatcherApp m) then return ← runOn g `(tactic| split)
    match m.getAppFn with
    | .const c _ =>
      let lem := lemmaName "fr_" c
      if (← getEnv).contains lem then
        runOn g `(tactic| apply $(mkIdent lem))
      else
        try applyHyp g
        catch _ => throwError "hk_run: no lemma {lem} and no hypothesis for {m}"
    | .fvar _ => applyHyp g
    | _ => throwError "hk_run: stuck at {m}"
  else if t'.isAppOfArity ``Val 8 then
    let g ← if t' == t then pure g else g.replaceTargetDefEq t'
    let m := (t'.getArg! 6).consumeMData.headBeta
    let q := t'.getArg! 7
    let env ← getEnv
    -- a value that holds no label (a statement still open is left to the lemma of the step, if it has one)
    if !(q.getAppFn.isMVar && hasVl env m) then
      try
        let r ← runOn g `(tactic| exact Val.triv)
        return r
      catch _ => pure ()
    if m.isLet then
      let g' ← g.replaceTargetDefEq
        (mkApp (mkApp t'.appFn!.appFn! (m.letBody!.instantiate1 m.letValue!)) q)
      return [g']
    -- the lemma of a callee, when it has one
    let callee : Option Name := match m.getAppFn with
      | .const c _ => some (lemmaName "vl_" c)
      | _ => none
    let hasLem := match callee with
      | some l => env.contains l
      | none => false
    -- a statement still open, at a step without a lemma: the one its type gives
    if q.getAppFn.isMVar && !(hasVl env m) && !(m.isAppOf ``Bind.bind) then
      try
        let r ← runOn g `(tactic| apply Val.std)
        return r
      catch _ => pure ()
    if m.isAppOf ``Bind.bind then
      let f := m.appFn!.appArg!
      let k := m.appArg!
      let fLem : Bool := hasVl env f
      let n := if k.isLambda then k.bindingName! else `x
      let n := if n.hasMacroScopes || n == `_ || n.isInternal then `x else n
      let fc := f.consumeMData.headBeta
      let inline := fc.isAppOf ``ite || fc.isAppOf ``dite || (← isMatcherApp fc)
      -- a first step written in place that hands back a label: its statement is tried, and kept if it closes
      if inline && !fLem then
        for lem in [``Val.bindN, ``Val.bindN2] do
          let s ← saveState
          try
            let gs ← runOn g `(tactic| refine $(mkIdent lem) ?_ ?_ ?_ ?_)
            match gs with
            | [g1, g2, g3, g4] =>
              hkClose g1
              hkClose g3
              hkClose g2
              let (_, g4) ← g4.intro n
              let (_, g4) ← g4.intro (n.appendAfter "_ok")
              let (_, g4) ← introB g4 (n.appendAfter "_v")
              return [g4]
            | _ => throwError "hk_run: bind left {gs.length} goals"
          catch _ => s.restore
      -- a first step that a hypothesis states (a recursive call): its statement is the hypothesis'
      if !fLem then
        let s ← saveState
        try
          let gs ← runOn g `(tactic| apply Val.bind)
          match gs.take 4 with
          | [g1, g2, g3, g4] =>
            let rest ← applyValHyp g2
            hkClose g1
            hkClose g3
            let rest ← hkAll rest
            let (_, g4) ← g4.intro n
            let (_, g4) ← g4.intro (n.appendAfter "_ok")
            let (_, g4) ← introB g4 (n.appendAfter "_v")
            return rest ++ [g4]
          | _ => throwError "hk_run: bind left {gs.length} goals"
        catch _ => s.restore
      let gs ← if fLem then runOn g `(tactic| apply Val.bind)
               else runOn g `(tactic| refine Val.bindT ?_ ?_ ?_ ?_)
      let gs := gs.take 4
      match gs with
      | [g1, g2, g3, g4] =>
        hkClose g1
        hkClose g3
        let (_, g4) ← g4.intro n
        let (_, g4) ← g4.intro (n.appendAfter "_ok")
        -- the value of the first step is settled before its statement is read
        let rest ← hkAll [g2]
        let (_, g4) ← introB g4 (n.appendAfter "_v")
        return rest ++ [g4]
      | _ => throwError "hk_run: bind left {gs.length} goals"
    if m.isAppOf ``Pure.pure then return ← runOn g `(tactic| refine Val.pure ?_)
    if m.isLambda then
      return ← runOn g `(tactic| first | exact Val.none | (refine Val.optMap ?_; intro _ _))
    if m.isAppOf ``ite || m.isAppOf ``dite || (← isMatcherApp m) then return ← runOn g `(tactic| split)
    if hasLem then
      let lem := callee.get!
      return ← runOn g `(tactic| first | apply $(mkIdent lem) | (apply Val.mono; apply $(mkIdent lem)))
    match m.getAppFn with
    | .const _ _ =>
      try applyHyp g
      catch _ => throwError "hk_run: no lemma and no hypothesis for {m}"
    | .fvar _ => applyHyp g
    | _ => throwError "hk_run: stuck at {m}"
  else
    try return ← runOn g `(tactic| first | exact HkT1.t1 _ _ | exact HkT2.t2 _ _ _ | assumption | rfl)
    catch _ => pure ()
    if t'.isForall then
      let g ← if t' == t then pure g else g.replaceTargetDefEq t'
      let (_, g') ← g.intro (if t'.bindingName!.hasMacroScopes then `a else t'.bindingName!)
      return [g']
    -- a value made by a callee that has a lemma
    if t.isAppOfArity ``Hk.ok1 4 || t.isAppOfArity ``Hk.ok2 5 then
      if let .const c _ := t.appArg!.getAppFn then
        let lem := lemmaName (if t.isAppOfArity ``Hk.ok1 4 then "fr_" else "vl_") c
        if (← getEnv).contains lem then
          let s ← saveState
          try return ← runOn g `(tactic| apply $(mkIdent lem))
          catch _ => s.restore
    runOn g `(tactic| first
      | (simp only [hk_simp, and_true, true_and, and_self, implies_true] at *
         try subst_vars
         try (first | assumption | (simp only [hk_simp, and_true, true_and, and_self, implies_true, *]; done)))
      | split
      | simp only [hk_simp, and_true, true_and, and_self, implies_true, *])

/-- Step the goals until each is closed or stuck; the stuck goals. -/
partial def hkAll (gs : List MVarId) : TacticM (List MVarId) := do
  let mut todo := gs
  let mut stuck : Array MVarId := #[]
  let mut fuel := 20000
  while !todo.isEmpty && fuel > 0 do
    fuel := fuel - 1
    let g := todo.head!
    todo := todo.tail
    if ← g.isAssigned then continue
    let s ← saveState
    try
      let gs ← hkStep g
      todo := gs ++ todo
    catch _ =>
      s.restore
      stuck := stuck.push g
  return stuck.toList ++ todo

/-- A goal that must be closed whole (the frames inside a value goal). -/
partial def hkClose (g : MVarId) : TacticM Unit := do
  let left ← hkAll [g]
  unless left.isEmpty do
    throwError "hk_run: a frame is left open: {← left.head!.getType}"

end

/-- **The generic tactic**: walk the text of a definition, leaving the goals it cannot close. -/
elab "hk_run" : tactic => do
  let g ← getMainGoal
  let rest := (← getGoals).tail
  let left ← hkAll [g]
  setGoals (left ++ rest)

/-- One step, with its error: for finding where the walk of a text is stuck. -/
elab "hk_step" : tactic => do
  let g ← getMainGoal
  let rest := (← getGoals).tail
  let left ← hkStep g
  setGoals (left ++ rest)

/-- The proof of a statement for a definition that is not recursive: its arguments, its text, the walk. -/
macro "hk_def" f:ident : tactic => `(tactic| ((repeat intro _); unfold $f; hk_run))

/-- The same under the induction of a recursive definition. -/
macro "hk_rec" f:ident : tactic => `(tactic| ((repeat intro _); fun_induction $f <;> hk_run))

end Formalization.SkaModel.HK
