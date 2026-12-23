import Lean
import lemmas.Run.Bells
import lemmas.Run.BellsAttr

/-! # The step form of "keeps the bells in `P`" and its tactic (track SC, 2026-12-23)

The pattern of track NS (`lemmas/Run/NoSubCore.lean`; the combinators and the tactic are its text), over a
predicate `P` on bells.  The fact is syntactic: no definition in the call tree of the compile of one function
writes an op, a terminator or an entry of `soft.gen` with a bell that is not a bell of the nomm it was handed or of
an op or an entry it read.  It is proved one definition at a time, and every definition has the SAME statement,
`Ok.ok P foo`, where `Ok` is a type-directed predicate (a class):

* a bell is ok when it is in `P`; an op when `opOK P`, a terminator when `finOK P`, a block when `blobOK P`; an
  entry of `soft.gen` when its bell is in `P`; a nomm when `nommOK P`;
* a list, a pair, an option are ok by their parts;
* a function is ok when it takes ok arguments to ok results;
* a step of `CM` is ok when it `Keeps` `BellsB P` of the block map and hands back an ok value; a step of `CMS`
  when it keeps `InvS P`: `BellsB P` of the block map and `SoftB P` of `soft.gen`;
* everything else (registers, needs, lazy needs, goals, the environment) is ok: no other type of the compile
  holds a bell (checked on the closure in Lean's environment).

The tactic `bl_run` walks the text of a definition: `bind`, `pure`, a crash, `match` / `if`, and at a callee
`foo` the lemma `BL.ok_foo`. -/

namespace Formalization.SkaModel.BL

open Nock Formalization.SkaModel Formalization.SkaModel.Comp

/-- **The predicate carried through the walk**, by the type. -/
class Ok (α : Type) where
  ok : (Bell → Prop) → α → Prop

/-- A type that holds no bell: everything is ok. -/
instance (priority := low) okAny {α : Type} : Ok α := ⟨fun _ _ => True⟩
instance okBell : Ok Bell := ⟨fun P b => P b⟩
instance okPole : Ok Pole := ⟨opOK⟩
instance okTermin : Ok Termin := ⟨finOK⟩
instance okBlob : Ok Blob := ⟨blobOK⟩
instance okSoftCall : Ok SoftCall := ⟨fun P c => P c.b⟩
instance okNomm : Ok Nomm := ⟨nommOK⟩
instance okList {α : Type} [Ok α] : Ok (List α) := ⟨fun P l => ∀ x ∈ l, Ok.ok P x⟩
instance okOption {α : Type} [Ok α] : Ok (Option α) := ⟨fun P o => ∀ x, o = some x → Ok.ok P x⟩
instance okProd {α β : Type} [Ok α] [Ok β] : Ok (α × β) := ⟨fun P p => Ok.ok P p.1 ∧ Ok.ok P p.2⟩
instance okFun {α β : Type} [Ok α] [Ok β] : Ok (α → β) := ⟨fun P f => ∀ a, Ok.ok P a → Ok.ok P (f a)⟩

/-- **The step form**: a step of a state monad over `Option` keeps the invariant `I` and hands back an ok
value.  (A structure, so that no tactic opens it by accident.) -/
structure Keeps {σ α : Type} [Ok α] (P : Bell → Prop) (I : σ → Prop) (f : StateT σ Option α) : Prop where
  keep : ∀ s a s', f s = some (a, s') → I s → I s' ∧ Ok.ok P a

/-- The invariant of the state of `CMS`: the blocks and the open soft calls. -/
def InvS {Map : Type → Type} [HoonMap Map] (P : Bell → Prop) (s : GenSf Map) : Prop :=
  BellsB P s.g.blocks ∧ SoftB P s.soft

/-- The invariant of the state of `CM`: the blocks. -/
def InvG {Map : Type → Type} [HoonMap Map] (P : Bell → Prop) (g : Gen Map) : Prop := BellsB P g.blocks

instance okCM {Map : Type → Type} [HoonMap Map] {α : Type} [Ok α] : Ok (StateT (Gen Map) Option α) :=
  ⟨fun P => Keeps P (InvG P)⟩
instance okCMS {Map : Type → Type} [HoonMap Map] {α : Type} [Ok α] : Ok (StateT (GenSf Map) Option α) :=
  ⟨fun P => Keeps P (InvS P)⟩

/-- A step of the map path of `+to-straight` (the state: `re-gen` and the map of registers; no invariant). -/
instance okRM {Map : Type → Type} {α : Type} [Ok α] : Ok (StateT (Nat × Map Nat) Option α) :=
  ⟨fun P => Keeps P (fun _ => True)⟩

/-- A type all of whose values are ok (found by instance search: the types with no bell inside). -/
class OkTriv (α : Type) [Ok α] : Prop where
  triv : ∀ (P : Bell → Prop) (a : α), Ok.ok P a

instance {α : Type} : @OkTriv α okAny := ⟨fun _ _ => trivial⟩
instance {α : Type} [Ok α] [OkTriv α] : OkTriv (List α) := ⟨fun _ _ _ _ => OkTriv.triv _ _⟩
instance {α : Type} [Ok α] [OkTriv α] : OkTriv (Option α) := ⟨fun _ _ _ _ => OkTriv.triv _ _⟩
instance {α β : Type} [Ok α] [Ok β] [OkTriv α] [OkTriv β] : OkTriv (α × β) :=
  ⟨fun _ _ => ⟨OkTriv.triv _ _, OkTriv.triv _ _⟩⟩
instance {α β : Type} [Ok α] [Ok β] [OkTriv β] : OkTriv (α → β) := ⟨fun _ _ _ _ => OkTriv.triv _ _⟩

/-! ## The simp set -/

section Simp
variable {P : Bell → Prop}

@[bl_simp] theorem ok_triv {α : Type} [Ok α] [OkTriv α] (a : α) : Ok.ok P a = True := eq_true (OkTriv.triv P a)
@[bl_simp] theorem ok_bell (b : Bell) : Ok.ok P b = P b := rfl
@[bl_simp] theorem ok_pole (p : Pole) : Ok.ok P p = opOK P p := rfl
@[bl_simp] theorem ok_termin (t : Termin) : Ok.ok P t = finOK P t := rfl
@[bl_simp] theorem ok_softCall (c : SoftCall) : Ok.ok P c = P c.b := rfl
@[bl_simp] theorem ok_blob (b : Blob) : Ok.ok P b ↔ (finOK P b.fin ∧ Ok.ok P b.body) := Iff.rfl
@[bl_simp] theorem ok_nil {α : Type} [Ok α] : Ok.ok P ([] : List α) = True := eq_true (fun _ h => nomatch h)
@[bl_simp] theorem ok_cons {α : Type} [Ok α] (a : α) (l : List α) :
    Ok.ok P (a :: l) ↔ (Ok.ok P a ∧ Ok.ok P l) := List.forall_mem_cons
@[bl_simp] theorem ok_append {α : Type} [Ok α] (l m : List α) :
    Ok.ok P (l ++ m) ↔ (Ok.ok P l ∧ Ok.ok P m) := by
  show (∀ x ∈ l ++ m, Ok.ok P x) ↔ (∀ x ∈ l, Ok.ok P x) ∧ (∀ x ∈ m, Ok.ok P x)
  simp only [List.mem_append]
  exact ⟨fun h => ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩,
    fun h x hx => hx.elim (h.1 x) (h.2 x)⟩
@[bl_simp] theorem ok_list_map {α β : Type} [Ok β] (f : α → β) (l : List α) :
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
theorem ok_mem {α : Type} [Ok α] {l : List α} (h : Ok.ok P l) {x : α} (hx : x ∈ l) : Ok.ok P x := h x hx
@[bl_simp] theorem ok_pair {α β : Type} [Ok α] [Ok β] (a : α) (b : β) :
    Ok.ok P (a, b) ↔ (Ok.ok P a ∧ Ok.ok P b) := Iff.rfl
@[bl_simp] theorem ok_some {α : Type} [Ok α] (a : α) : Ok.ok P (some a) ↔ Ok.ok P a :=
  ⟨fun h => h a rfl, fun h x e => by cases e; exact h⟩
@[bl_simp] theorem ok_none {α : Type} [Ok α] : Ok.ok P (Option.none : Option α) = True :=
  eq_true (fun _ h => nomatch h)
@[bl_simp] theorem ok_blob_mk (par : List Nat) (body : List Pole) (fin : Termin) :
    Ok.ok P (Blob.mk par body fin) ↔ (finOK P fin ∧ Ok.ok P body) := Iff.rfl

/-! The nomm, by its constructors. -/

@[bl_simp] theorem ok_nomm_cons (p q : Nomm) : Ok.ok P (Nomm.cons p q) ↔ (Ok.ok P p ∧ Ok.ok P q) := Iff.rfl
@[bl_simp] theorem ok_nomm_n0 (a : Nat) : Ok.ok P (Nomm.n0 a) = True := rfl
@[bl_simp] theorem ok_nomm_n1 (k : Noun) : Ok.ok P (Nomm.n1 k) = True := rfl
@[bl_simp] theorem ok_nomm_n2 (p q : Nomm) (info : Option (Bell × Option Noun)) :
    Ok.ok P (Nomm.n2 p q info) ↔ (Ok.ok P p ∧ Ok.ok P q ∧ Ok.ok P info) :=
  ⟨fun h => ⟨h.1, h.2.1, fun x e => ⟨h.2.2 x e, OkTriv.triv _ _⟩⟩, fun h => ⟨h.1, h.2.1, fun x e => (h.2.2 x e).1⟩⟩
@[bl_simp] theorem ok_nomm_n3 (p : Nomm) : Ok.ok P (Nomm.n3 p) ↔ Ok.ok P p := Iff.rfl
@[bl_simp] theorem ok_nomm_n4 (p : Nomm) : Ok.ok P (Nomm.n4 p) ↔ Ok.ok P p := Iff.rfl
@[bl_simp] theorem ok_nomm_n5 (p q : Nomm) : Ok.ok P (Nomm.n5 p q) ↔ (Ok.ok P p ∧ Ok.ok P q) := Iff.rfl
@[bl_simp] theorem ok_nomm_n6 (p q r : Nomm) :
    Ok.ok P (Nomm.n6 p q r) ↔ (Ok.ok P p ∧ Ok.ok P q ∧ Ok.ok P r) := Iff.rfl
@[bl_simp] theorem ok_nomm_n7 (p q : Nomm) : Ok.ok P (Nomm.n7 p q) ↔ (Ok.ok P p ∧ Ok.ok P q) := Iff.rfl
@[bl_simp] theorem ok_nomm_n10 (a : Nat) (v q : Nomm) :
    Ok.ok P (Nomm.n10 a v q) ↔ (Ok.ok P v ∧ Ok.ok P q) := Iff.rfl
@[bl_simp] theorem ok_nomm_n11s (t : Nat) (q : Nomm) (b : Noun) : Ok.ok P (Nomm.n11s t q b) ↔ Ok.ok P q := Iff.rfl
@[bl_simp] theorem ok_nomm_n11d (t : Nat) (h q : Nomm) (b : Noun) :
    Ok.ok P (Nomm.n11d t h q b) ↔ (Ok.ok P h ∧ Ok.ok P q) := Iff.rfl
@[bl_simp] theorem ok_nomm_n12 (p q : Nomm) : Ok.ok P (Nomm.n12 p q) ↔ (Ok.ok P p ∧ Ok.ok P q) := Iff.rfl
@[bl_simp] theorem ok_nomm_mean (p : Nomm) (b : Bell) (q : Nomm) (body : Noun) (k : Option Noun) :
    Ok.ok P (Nomm.mean p b q body k) ↔ (P b ∧ Ok.ok P p ∧ Ok.ok P q) := Iff.rfl

/-! The ops and the terminators, by their constructors. -/

@[simp, bl_simp] theorem opOK_imm (n : Noun) (d : Nat) : opOK P (Pole.imm n d) = True := rfl
@[simp, bl_simp] theorem opOK_mov (s d : Nat) : opOK P (Pole.mov s d) = True := rfl
@[simp, bl_simp] theorem opOK_inc (s d : Nat) : opOK P (Pole.inc s d) = True := rfl
@[simp, bl_simp] theorem opOK_con (h t d : Nat) : opOK P (Pole.con h t d) = True := rfl
@[simp, bl_simp] theorem opOK_hed (s d : Nat) : opOK P (Pole.hed s d) = True := rfl
@[simp, bl_simp] theorem opOK_tal (s d : Nat) : opOK P (Pole.tal s d) = True := rfl
@[simp, bl_simp] theorem opOK_cel (p : Nat) : opOK P (Pole.cel p) = True := rfl
@[simp, bl_simp] theorem opOK_lob (p : Nat) : opOK P (Pole.lob p) = True := rfl
@[simp, bl_simp] theorem opOK_equ (l r : Nat) : opOK P (Pole.equ l r) = True := rfl
@[simp, bl_simp] theorem opOK_hsp (n : Nat) (f : Noun) : opOK P (Pole.hsp n f) = True := rfl
@[simp, bl_simp] theorem opOK_hse (n : Nat) (f : Noun) : opOK P (Pole.hse n f) = True := rfl
@[simp, bl_simp] theorem opOK_hdp (n : Nat) (p : Nat) (f : Noun) : opOK P (Pole.hdp n p f) = True := rfl
@[simp, bl_simp] theorem opOK_hde (n : Nat) (p : Nat) (f : Noun) : opOK P (Pole.hde n p f) = True := rfl
@[simp, bl_simp] theorem opOK_hmp (a : Bell) (v : List Nat) (f : Noun) : opOK P (Pole.hmp a v f) = P a := rfl
@[simp, bl_simp] theorem opOK_hme (a : Bell) (v : List Nat) (f : Noun) : opOK P (Pole.hme a v f) = True := rfl
@[simp, bl_simp] theorem opOK_hcp (n : Noun) (f : Noun) : opOK P (Pole.hcp n f) = True := rfl
@[simp, bl_simp] theorem opOK_hce (n : Noun) (f : Noun) : opOK P (Pole.hce n f) = True := rfl
@[simp, bl_simp] theorem opOK_spy (e p d : Nat) : opOK P (Pole.spy e p d) = True := rfl
@[simp, bl_simp] theorem opOK_nok (u f d : Nat) : opOK P (Pole.nok u f d) = True := rfl
@[simp, bl_simp] theorem opOK_cal (a : Bell) (v : List Nat) (d : Nat) : opOK P (Pole.cal a v d) = P a := rfl
@[simp, bl_simp] theorem opOK_caf (a : Bell) (v : List Nat) (d : Nat) (n : Ring) : opOK P (Pole.caf a v d n) = P a := rfl
@[simp, bl_simp] theorem opOK_cam (a : Bell) (v : List Nat) (d : Nat) (k : Noun) : opOK P (Pole.cam a v d k) = P a := rfl
@[simp, bl_simp] theorem finOK_clq (s : Nat) (z o : Jmp) : finOK P (Termin.clq s z o) = True := rfl
@[simp, bl_simp] theorem finOK_eqq (l r : Nat) (z o : Jmp) : finOK P (Termin.eqq l r z o) = True := rfl
@[simp, bl_simp] theorem finOK_brn (s : Nat) (z o : Jmp) : finOK P (Termin.brn s z o) = True := rfl
@[simp, bl_simp] theorem finOK_brz (s : Nat) (z o : Jmp) : finOK P (Termin.brz s z o) = True := rfl
@[simp, bl_simp] theorem finOK_hop (t : Jmp) : finOK P (Termin.hop t) = True := rfl
@[simp, bl_simp] theorem finOK_jmp (a : Bell) (v : List Nat) : finOK P (Termin.jmp a v) = P a := rfl
@[simp, bl_simp] theorem finOK_jmf (a : Bell) (v : List Nat) (n : Ring) : finOK P (Termin.jmf a v n) = P a := rfl
@[simp, bl_simp] theorem finOK_don (s : Nat) : finOK P (Termin.don s) = True := rfl
@[simp, bl_simp] theorem finOK_bom (o : Option Nat) : finOK P (Termin.bom o) = True := rfl
@[simp, bl_simp] theorem finOK_lti (n : Nat) (s : Nat) (z o : Jmp) : finOK P (Termin.lti n s z o) = True := rfl
@[simp, bl_simp] theorem opOK_csl (a : Bell) (s d : Nat) : opOK P (Pole.csl a s d) = P a := rfl
@[simp, bl_simp] theorem opOK_csf (a : Bell) (s d : Nat) (n : Ring) : opOK P (Pole.csf a s d n) = P a := rfl
@[simp, bl_simp] theorem opOK_csm (a : Bell) (s d : Nat) (k : Noun) : opOK P (Pole.csm a s d k) = P a := rfl
@[simp, bl_simp] theorem finOK_jsp (a : Bell) (s : Nat) : finOK P (Termin.jsp a s) = P a := rfl
@[simp, bl_simp] theorem finOK_jsf (a : Bell) (s : Nat) (n : Ring) : finOK P (Termin.jsf a s n) = P a := rfl

end Simp

/-! ## The combinators -/

section Comb

variable {σ α β γ : Type} {I : σ → Prop} {P : Bell → Prop}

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

/-- `get`: the state as a value (no op-carrying instance on a state type, so it is ok). -/
theorem Keeps.get [Ok σ] [OkTriv σ] : Keeps P I (MonadState.get : StateT σ Option σ) :=
  ⟨fun s a s' e hi => by
    have e' : some (s, s) = some (a, s') := e
    cases e'; exact ⟨hi, OkTriv.triv _ _⟩⟩

/-- A step that leaves the state where the invariant reads it. -/
theorem Keeps.of_same [Ok α] {f : StateT σ Option α}
    (h : ∀ s a s', f s = some (a, s') → (I s → I s') ∧ Ok.ok P a) : Keeps P I f :=
  ⟨fun s a s' e hi => ⟨(h s a s' e).1 hi, (h s a s' e).2⟩⟩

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

theorem ok_map [Ok α] [Ok β] {f : α → β} {m : StateT σ Option α} (hm : Keeps P I m)
    (hf : ∀ a, Ok.ok P a → Ok.ok P (f a)) : Keeps P I (f <$> m) := Keeps.map hm hf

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

/-- The lemma of a callee: `BL.ok_<last component of its name>`. -/
def lemmaName (c : Name) : Name :=
  match c with
  | .str _ s => `Formalization.SkaModel.BL ++ Name.mkSimple ("ok_" ++ s)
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
  throwError "bl_run: no hypothesis fits {← g.getType}"

/-- One step of `bl_run` on the goal `g`: the goals it leaves, or an error when it is stuck. -/
def blStep (g : MVarId) : TacticM (List MVarId) := g.withContext do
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
      let gs ← runOn g `(tactic| refine Keeps.bind ?_ ?_)
      match gs with
      | [g1, g2] =>
        let n := if k.isLambda then k.bindingName! else `x
        let n := if n.hasMacroScopes || n == `_ || n.isInternal then `x else n
        let (_, g2) ← g2.intro n
        let (_, g2) ← g2.intro (n.appendAfter "_ok")
        return [g1, g2]
      | _ => throwError "bl_run: bind left {gs.length} goals"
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
        catch _ => throwError "bl_run: no lemma {lem} and no hypothesis for {m}"
    | .fvar _ => applyHyp g
    | _ => throwError "bl_run: stuck at {m}"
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
      | (simp only [bl_simp, and_true, true_and, and_self, implies_true] at *
         try (first | assumption | (simp only [bl_simp, and_true, true_and, and_self, implies_true, *]; done)))
      | split
      | simp only [bl_simp, and_true, true_and, and_self, implies_true, *])

/-- The loop of `bl_run`: every goal is stepped until it is closed or stuck; the stuck goals are left. -/
def blLoop (log : Bool) : TacticM Unit := do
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
      let gs ← blStep g
      todo := gs ++ todo
    catch e =>
      s.restore
      if log then logInfo m!"bl_run: {e.toMessageData}"
      stuck := stuck.push g
  setGoals (stuck.toList ++ todo ++ rest)

/-- **The generic tactic**: walk the text of a definition, leaving the goals it cannot close. -/
elab "bl_run" : tactic => blLoop false

/-- `bl_run` that says why each goal it leaves is stuck. -/
elab "bl_run?" : tactic => blLoop true

/-- The proof of `Ok.ok P foo` for a definition that is not recursive: its arguments, its text, the walk. -/
macro "bl_def" f:ident : tactic => `(tactic| ((repeat intro _); unfold $f; bl_run))

/-- The proof of `Ok.ok P foo` for a recursive definition: its arguments, its induction, the walk of each case. -/
macro "bl_rec" f:ident : tactic => `(tactic| ((repeat intro _); fun_induction $f <;> bl_run))

end Formalization.SkaModel.BL
