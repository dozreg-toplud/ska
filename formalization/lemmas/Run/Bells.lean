import lemmas.Run.Model.Ska.SccLoopSoft2
import lemmas.Run.NoSubWalk
import lemmas.Run.Model.Checks.Ska.RawStGenCheck

/-! # The bells of the ops of compiled code (track SC, 2026-12-23)

The clause `CacheBells` (`lemmas/Total/StrClosedDefs.lean`) says that every bell of a call op, of a call end and of
a `%hmp` op of a cached straight is reached in the call graph from the bell of the function.  It is a static fact
of the code emission: the walk `+run` writes an op with a bell only at a `%2` site or a `%mean` of the nomm it
walks, with the bell of that site; every later step moves or renames ops and keeps their bells; the pessimized
finish adds a jump to the function itself.

This file holds the carried form, over a predicate `P` on bells:

* `opOK P p`: the bell of the op `p`, when it is a call op (`%cal`, `%caf`, `%cam`, `%csl`, `%csf`, `%csm`) or a
  `%hmp`, is in `P`.  The bell of a `%hme` is NOT constrained: `Total.StrBells` does not read it (nothing calls
  it), and no step of the model makes a call op or a `%hmp` from a `%hme` (that is what the proofs say with this
  definition);
* `finOK P t`: the bell of the terminator `t`, when it holds one (`%jmp`, `%jmf`, `%jsp`, `%jsf`), is in `P`;
* `blobOK P b`, `BellsB P blocks`: every op and the terminator of a block, of every block of a map;
* `SoftB P soft`: the bell of every open soft call (`soft.gen`) is in `P` (`+soft-emit` writes ops with it);
* `nommOK P nm`: the callee of every direct call (`[%2 p q [b key]]`) and the bell of every `%mean` of the nomm is
  in `P`.  (`Total.callB` lists the same bells: `nommOK_iff_callB`, `lemmas/Total/StrClosedGlue.lean`.)

The theorems that the walk keeps `BellsB P` and `SoftB P` when the nomm has `nommOK P` are in
`lemmas/Run/BellsWalk.lean`.

(The import of `lemmas.Run.NoSubWalk` is for one thing only: the files of track NS open the same model
definitions, and Lean must generate the auxiliary equations of a definition once.) -/

namespace Formalization.SkaModel.BL

open Nock Formalization.SkaModel Formalization.SkaModel.Comp

/-- The bell of a call op and of a `%hmp` is in `P`. -/
def opOK (P : Bell → Prop) : Pole → Prop
  | Pole.hmp a _ _ => P a
  | Pole.cal a _ _ => P a
  | Pole.caf a _ _ _ => P a
  | Pole.cam a _ _ _ => P a
  | Pole.csl a _ _ => P a
  | Pole.csf a _ _ _ => P a
  | Pole.csm a _ _ _ => P a
  | _ => True

/-- The bell of a terminator, when it holds one, is in `P`. -/
def finOK (P : Bell → Prop) : Termin → Prop
  | Termin.jmp a _ => P a
  | Termin.jmf a _ _ => P a
  | Termin.jsp a _ => P a
  | Termin.jsf a _ _ => P a
  | _ => True

/-- Every bell of a block is in `P`. -/
def blobOK (P : Bell → Prop) (b : Blob) : Prop := finOK P b.fin ∧ ∀ p ∈ b.body, opOK P p

/-- Every bell of every block of the map is in `P`. -/
def BellsB {Map : Type → Type} [HoonMap Map] (P : Bell → Prop) (blocks : Map Blob) : Prop :=
  ∀ o b, HoonMap.get blocks o = some b → blobOK P b

/-- The bell of every open soft call is in `P`. -/
def SoftB {Map : Type → Type} [HoonMap Map] (P : Bell → Prop) (soft : Map SoftCall) : Prop :=
  ∀ o c, HoonMap.get soft o = some c → P c.b

/-- The callee of every direct call and the bell of every `%mean` of the nomm is in `P`. -/
def nommOK (P : Bell → Prop) : Nomm → Prop
  | Nomm.cons p q => nommOK P p ∧ nommOK P q
  | Nomm.n0 _ => True
  | Nomm.n1 _ => True
  | Nomm.n2 p q info => nommOK P p ∧ nommOK P q ∧ ∀ x, info = some x → P x.1
  | Nomm.n3 p => nommOK P p
  | Nomm.n4 p => nommOK P p
  | Nomm.n5 p q => nommOK P p ∧ nommOK P q
  | Nomm.n6 p q r => nommOK P p ∧ nommOK P q ∧ nommOK P r
  | Nomm.n7 p q => nommOK P p ∧ nommOK P q
  | Nomm.n10 _ v q => nommOK P v ∧ nommOK P q
  | Nomm.n11s _ q _ => nommOK P q
  | Nomm.n11d _ h q _ => nommOK P h ∧ nommOK P q
  | Nomm.n12 p q => nommOK P p ∧ nommOK P q
  | Nomm.mean p b q _ _ => P b ∧ nommOK P p ∧ nommOK P q

theorem opOK.mono {P Q : Bell → Prop} (h : ∀ a, P a → Q a) {p : Pole} (hp : opOK P p) : opOK Q p := by
  cases p <;> first | exact h _ hp | trivial

theorem finOK.mono {P Q : Bell → Prop} (h : ∀ a, P a → Q a) {t : Termin} (ht : finOK P t) : finOK Q t := by
  cases t <;> first | exact h _ ht | trivial

theorem blobOK.mono {P Q : Bell → Prop} (h : ∀ a, P a → Q a) {b : Blob} (hb : blobOK P b) : blobOK Q b :=
  ⟨finOK.mono h hb.1, fun p hp => opOK.mono h (hb.2 p hp)⟩

theorem BellsB.mono {Map : Type → Type} [HoonMap Map] {P Q : Bell → Prop} (h : ∀ a, P a → Q a) {blocks : Map Blob}
    (hb : BellsB P blocks) : BellsB Q blocks := fun o b e => blobOK.mono h (hb o b e)

/-- The empty map of blocks. -/
theorem BellsB.empty {Map : Type → Type} [HoonMap Map] (P : Bell → Prop) :
    BellsB P (HoonMap.empty : Map Blob) := fun o b e => by
  rw [HoonMap.get_empty] at e; exact nomatch e

/-- The empty map of soft calls. -/
theorem SoftB.empty {Map : Type → Type} [HoonMap Map] (P : Bell → Prop) :
    SoftB P (HoonMap.empty : Map SoftCall) := fun o c e => by
  rw [HoonMap.get_empty] at e; exact nomatch e

/-- The block map with one block put. -/
theorem BellsB.put {Map : Type → Type} [HoonMap Map] {P : Bell → Prop} {blocks : Map Blob} (h : BellsB P blocks)
    {o : Nat} {b : Blob} (hb : blobOK P b) : BellsB P (HoonMap.put blocks o b) := by
  intro o' b' e
  rw [HoonMap.get_put] at e
  split at e
  · cases e; exact hb
  · exact h o' b' e

/-- The block map with one block deleted. -/
theorem BellsB.del {Map : Type → Type} [HoonMap Map] {P : Bell → Prop} {blocks : Map Blob} (h : BellsB P blocks)
    (o : Nat) : BellsB P (HoonMap.del blocks o) := by
  intro o' b' e
  rw [HoonMap.get_del] at e
  split at e
  · exact nomatch e
  · exact h o' b' e

/-- The soft map with one entry put. -/
theorem SoftB.put {Map : Type → Type} [HoonMap Map] {P : Bell → Prop} {soft : Map SoftCall} (h : SoftB P soft)
    {o : Nat} {c : SoftCall} (hc : P c.b) : SoftB P (HoonMap.put soft o c) := by
  intro o' c' e
  rw [HoonMap.get_put] at e
  split at e
  · cases e; exact hc
  · exact h o' c' e

/-- The soft map with one entry deleted. -/
theorem SoftB.del {Map : Type → Type} [HoonMap Map] {P : Bell → Prop} {soft : Map SoftCall} (h : SoftB P soft)
    (o : Nat) : SoftB P (HoonMap.del soft o) := by
  intro o' c' e
  rw [HoonMap.get_del] at e
  split at e
  · exact nomatch e
  · exact h o' c' e

end Formalization.SkaModel.BL
