import proofs.Sound.Run.ArVal
import proofs.Sound.Optimizer.BellsPasses

/-! # The counts of the registers of the call ops of compiled code

The interpreter asserts at every call by arguments that the code of the callee takes as many arguments as the call
passes (`callBodyH`, `proofs/Sound/Interpreter/Checked.lean`).  That the compiler's code passes the assertion is a
static fact of the code emission: the walk `+run` writes a call by arguments (`%cal`, `%caf`, `%cam`, `%jmp`,
`%jmf`) and a `%hmp` only at a `%2` site or a `%mean` of the nomm it walks, with the registers that
`+need-ord-alloc-regs` gave for the need `(callee-need b)` of the callee; every later step moves ops or renames their
registers and keeps the bell and the length of the list.

This file holds the carried form, over a predicate `P` on a bell and a count (the pattern of
`proofs/Sound/Run/Bells.lean`, whose predicate is on the bell alone):

* `opOK P p`: a `%cal`, `%caf`, `%cam` or `%hmp` with the bell `a` and the registers `v` has `P a v.length`.  The
  calls of a whole subject (`%csl`, `%csf`, `%csm`) pass one register by their form and are not constrained; nor
  is a `%hme` (nothing reads its list);
* `finOK P t`: a `%jmp` or `%jmf` with the bell `a` and the registers `v` has `P a v.length`;
* `blobOK P b`, `SitesB P blocks`: every op and the terminator of a block, of every block of a map;
* `softOK P c`, `SoftsB P soft`: an open soft call of the kinds `%call` (0) and `%tail` (1) has `P` of its bell and
  of the number of registers of its need (`+soft-emit` writes the call again with them); the kind `%mean` (2) is
  not constrained (`+soft-emit` moves its ops);
* `cntN n`: the number of registers that `+need-ord-alloc-regs` gives for the need `n`; where `+count-args` answers
  it is that count (`cntN_of_count`).

(The imports are of the two families that open the same model definitions, so that Lean generates the auxiliary
equations of a definition once: see the note in `proofs/Sound/Run/Bells.lean`.) -/

namespace Formalization.SkaModel.AR

open Nock Formalization.SkaModel Formalization.SkaModel.Comp

/-- The number of registers of the need that `+need-ord-alloc-regs` gives for `n`. -/
def cntN : NeedOrd → Nat
  | NeedOrd.none => 0
  | NeedOrd.this => 1
  | NeedOrd.pair p q => cntN p + cntN q
  | NeedOrd.both h t => cntN h + cntN t + 1
  | NeedOrd.lax h t => cntN h + cntN t + 2

/-- Where `+count-args` answers, it is `cntN`. -/
theorem cntN_of_count : ∀ (n : NeedOrd) (k : Nat), countArgs n = some k → cntN n = k
  | NeedOrd.none, k, h => by cases h; rfl
  | NeedOrd.this, k, h => by cases h; rfl
  | NeedOrd.pair p q, k, h => by
    simp only [countArgs] at h
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b, hb, h⟩ := Option.map_eq_some_iff.mp h
    subst h
    simp only [cntN, cntN_of_count p a ha, cntN_of_count q b hb]
  | NeedOrd.both p q, k, h => by
    simp only [countArgs] at h
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b, hb, h⟩ := Option.map_eq_some_iff.mp h
    subst h
    simp only [cntN, cntN_of_count p a ha, cntN_of_count q b hb]
  | NeedOrd.lax _ _, k, h => by simp [countArgs] at h

/-- A call by arguments and a `%hmp` pass as many registers as `P` says of the bell. -/
def opOK (P : Bell → Nat → Prop) : Pole → Prop
  | Pole.hmp a v _ => P a v.length
  | Pole.cal a v _ => P a v.length
  | Pole.caf a v _ _ => P a v.length
  | Pole.cam a v _ _ => P a v.length
  | _ => True

/-- A tail call by arguments passes as many registers as `P` says of the bell. -/
def finOK (P : Bell → Nat → Prop) : Termin → Prop
  | Termin.jmp a v => P a v.length
  | Termin.jmf a v _ => P a v.length
  | _ => True

/-- Every call by arguments of a block. -/
def blobOK (P : Bell → Nat → Prop) (b : Blob) : Prop := finOK P b.fin ∧ ∀ p ∈ b.body, opOK P p

/-- Every call by arguments of every block of the map. -/
def SitesB {Map : Type → Type} [HoonMap Map] (P : Bell → Nat → Prop) (blocks : Map Blob) : Prop :=
  ∀ o b, HoonMap.get blocks o = some b → blobOK P b

/-- An open soft call that `+soft-emit` writes a call by arguments for: its bell and the registers of its need. -/
def softOK (P : Bell → Nat → Prop) (c : SoftCall) : Prop := c.kin = 2 ∨ P c.b (flattenNeed c.ned).length

/-- Every open soft call. -/
def SoftsB {Map : Type → Type} [HoonMap Map] (P : Bell → Nat → Prop) (soft : Map SoftCall) : Prop :=
  ∀ o c, HoonMap.get soft o = some c → softOK P c

theorem opOK.mono {P Q : Bell → Nat → Prop} (h : ∀ a n, P a n → Q a n) {p : Pole} (hp : opOK P p) : opOK Q p := by
  cases p <;> first | exact h _ _ hp | trivial

theorem finOK.mono {P Q : Bell → Nat → Prop} (h : ∀ a n, P a n → Q a n) {t : Termin} (ht : finOK P t) :
    finOK Q t := by
  cases t <;> first | exact h _ _ ht | trivial

theorem blobOK.mono {P Q : Bell → Nat → Prop} (h : ∀ a n, P a n → Q a n) {b : Blob} (hb : blobOK P b) :
    blobOK Q b :=
  ⟨finOK.mono h hb.1, fun p hp => opOK.mono h (hb.2 p hp)⟩

theorem SitesB.mono {Map : Type → Type} [HoonMap Map] {P Q : Bell → Nat → Prop} (h : ∀ a n, P a n → Q a n)
    {blocks : Map Blob} (hb : SitesB P blocks) : SitesB Q blocks := fun o b e => blobOK.mono h (hb o b e)

/-- The empty map of blocks. -/
theorem SitesB.empty {Map : Type → Type} [HoonMap Map] (P : Bell → Nat → Prop) :
    SitesB P (HoonMap.empty : Map Blob) := fun o b e => by
  rw [HoonMap.get_empty] at e; exact nomatch e

/-- The empty map of soft calls. -/
theorem SoftsB.empty {Map : Type → Type} [HoonMap Map] (P : Bell → Nat → Prop) :
    SoftsB P (HoonMap.empty : Map SoftCall) := fun o c e => by
  rw [HoonMap.get_empty] at e; exact nomatch e

/-- The block map with one block put. -/
theorem SitesB.put {Map : Type → Type} [HoonMap Map] {P : Bell → Nat → Prop} {blocks : Map Blob}
    (h : SitesB P blocks) {o : Nat} {b : Blob} (hb : blobOK P b) : SitesB P (HoonMap.put blocks o b) := by
  intro o' b' e
  rw [HoonMap.get_put] at e
  split at e
  · cases e; exact hb
  · exact h o' b' e

/-- The block map with one block deleted. -/
theorem SitesB.del {Map : Type → Type} [HoonMap Map] {P : Bell → Nat → Prop} {blocks : Map Blob}
    (h : SitesB P blocks) (o : Nat) : SitesB P (HoonMap.del blocks o) := by
  intro o' b' e
  rw [HoonMap.get_del] at e
  split at e
  · exact nomatch e
  · exact h o' b' e

/-- The soft map with one entry put. -/
theorem SoftsB.put {Map : Type → Type} [HoonMap Map] {P : Bell → Nat → Prop} {soft : Map SoftCall}
    (h : SoftsB P soft) {o : Nat} {c : SoftCall} (hc : softOK P c) : SoftsB P (HoonMap.put soft o c) := by
  intro o' c' e
  rw [HoonMap.get_put] at e
  split at e
  · cases e; exact hc
  · exact h o' c' e

/-- The soft map with one entry deleted. -/
theorem SoftsB.del {Map : Type → Type} [HoonMap Map] {P : Bell → Nat → Prop} {soft : Map SoftCall}
    (h : SoftsB P soft) (o : Nat) : SoftsB P (HoonMap.del soft o) := by
  intro o' c' e
  rw [HoonMap.get_del] at e
  split at e
  · exact nomatch e
  · exact h o' c' e

end Formalization.SkaModel.AR
