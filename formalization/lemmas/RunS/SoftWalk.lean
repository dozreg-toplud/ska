import lemmas.RunS.RunSoftSubj
import lemmas.RunS.RunLaxOrd
import lemmas.RunS.SoftBlocks

/-! # The walk over the text of `+soft-emit` with an owner for every new block

(Track RN1, twenty-eighth run, Fable 5.2, 2026-12-17.)

`+soft-emit` of one open call puts new blocks at fresh labels and rewrites `head`, `last`, `plain` and the
epilogue of the call.  For the step "one `softEmit` keeps the invariant with the other calls open" three things
are needed of the code behind it, and the triple `Tg` of `SoftBlocks.lean` (one property of every target) gives
none of them:

* an order of the new graph (`StOK.acyc` of the hybrid state);
* that a block reached in the new graph is reached in the old one, up to the new blocks of the call;
* which registers a new or rewritten block names.

All three follow from ONE ghost value: an **owner** `π x` for every label `x`, the label itself for an old one
and one of `head`, `last`, `plain`, the epilogue of the call for a fresh one.  Every edge `x → t` of a new or
rewritten block either stays with the owner (`π t = π x`, `t` fresh, and `x` old or `t < x`: the blocks are
emitted targets first), or goes down the old graph from the owner (`OP (π x) (π t)`), and every register of
the block is one that the owner may name (`Old (π x) r`) or a fresh one.

1. `WPar`, `WFact`, `WHolds`, `Chg`, `WOK`: the parameters, the facts a walk carries (a label usable as a target
   by an owner, a fresh label with its owner, a fresh register), the invariant.
2. `Wlk P K m Q`: the triple with a ghost state; its rules.
3. `ReSpec`: steps that write `re-gen` only, with the registers they make.
4. One lemma per function of the text; `softEmit_wk`. -/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! ## 1. The parameters, the facts, the invariant -/

/-- The registers that the body and the terminator of a block name. -/
def useRegs (b : Blob) : List Nat := b.body.flatMap Opt.poleRegs ++ Opt.finRegs b.fin

/-- The registers a block names: its parameters, its body, its terminator. -/
def allRegs (b : Blob) : List Nat := b.par ++ useRegs b

/-- The parameters of a walk: the blocks, `bo-gen`, `re-gen`, `cond.gen` and `tags.gen` of the state before;
the owners; `OP R t`: the old label `t` is below the owner `R` in the old graph; `Old R r`: the owner `R` may
name the old register `r`. -/
structure WPar where
  B0 : TM Blob
  bo0 : Nat
  re0 : Nat
  cond0 : TM (Nat × List Nat)
  tags0 : TM (List Nat)
  Own : Nat → Prop
  OP : Nat → Nat → Prop
  Old : Nat → Nat → Prop

/-- What a walk asks of its parameters. -/
structure WPar.OK (P : WPar) : Prop where
  own_lt : ∀ R, P.Own R → R < P.bo0
  op_old : ∀ R b, P.Own R → HoonMap.get P.B0 R = some b → ∀ t ∈ finTargets b.fin, t < P.bo0 ∧ P.OP R t
  old_lt : ∀ R r, P.Old R r → r < P.re0
  old_use : ∀ R b, P.Own R → HoonMap.get P.B0 R = some b → ∀ r ∈ useRegs b, P.Old R r

/-- A fact that a walk carries. -/
inductive WFact where
  /-- the owner `R` may jump to `t` -/
  | lab (R t : Nat)
  /-- `t` is a fresh label with the owner `R` -/
  | own (R t : Nat)
  /-- `r` is a fresh register -/
  | reg (r : Nat)

/-- The owner `R` may jump to `t`: `t` is a fresh label of `R`, or the owner of `t` is below `R`. -/
def LP (P : WPar) (π : Nat → Nat) (g : Gen TM) (R t : Nat) : Prop :=
  t < g.bo ∧ ((P.bo0 ≤ t ∧ π t = R) ∨ P.OP R (π t))

def WHolds (P : WPar) (π : Nat → Nat) (g : Gen TM) : WFact → Prop
  | .lab R t => LP P π g R t
  | .own R t => P.bo0 ≤ t ∧ t < g.bo ∧ π t = R
  | .reg r => P.re0 ≤ r ∧ r < g.re

theorem WHolds.mono {P : WPar} {π π' : Nat → Nat} {g g' : Gen TM} {f : WFact} (h : WHolds P π g f)
    (hbo : g.bo ≤ g'.bo) (hre : g.re ≤ g'.re) (hπ : ∀ x, x < g.bo → π' x = π x) : WHolds P π' g' f := by
  cases f with
  | lab R t =>
    obtain ⟨h1, h2⟩ := h
    refine ⟨Nat.lt_of_lt_of_le h1 hbo, ?_⟩
    rw [hπ t h1]; exact h2
  | own R t =>
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨h1, Nat.lt_of_lt_of_le h2 hbo, by rw [hπ t h2]; exact h3⟩
  | reg r => exact ⟨h.1, Nat.lt_of_lt_of_le h.2 hre⟩

/-- The block `b` at `x` is new or rewritten: its owner is an owner; every target stays with the owner or goes
down from it; every register is below `re-gen`, and is one the owner may name or a fresh one. -/
structure Chg (P : WPar) (π : Nat → Nat) (g : Gen TM) (x : Nat) (b : Blob) : Prop where
  own : P.Own (π x)
  tgt : ∀ t ∈ finTargets b.fin, t < g.bo ∧
    ((P.bo0 ≤ t ∧ π t = π x ∧ (x < P.bo0 ∨ t < x)) ∨ P.OP (π x) (π t))
  regs : ∀ r ∈ allRegs b, r < g.re ∧ (P.Old (π x) r ∨ P.re0 ≤ r)

theorem Chg.mono {P : WPar} {π π' : Nat → Nat} {g g' : Gen TM} {x : Nat} {b : Blob} (h : Chg P π g x b)
    (hx : x < g.bo) (hbo : g.bo ≤ g'.bo) (hre : g.re ≤ g'.re) (hπ : ∀ x, x < g.bo → π' x = π x) :
    Chg P π' g' x b := by
  refine ⟨by rw [hπ x hx]; exact h.own, fun t ht => ?_, fun r hr => ?_⟩
  · obtain ⟨h1, h2⟩ := h.tgt t ht
    refine ⟨Nat.lt_of_lt_of_le h1 hbo, ?_⟩
    rw [hπ t h1, hπ x hx]; exact h2
  · obtain ⟨h1, h2⟩ := h.regs r hr
    refine ⟨Nat.lt_of_lt_of_le h1 hre, ?_⟩
    rw [hπ x hx]; exact h2

/-- **The invariant of a walk.** -/
structure WOK (P : WPar) (π : Nat → Nat) (g : Gen TM) : Prop where
  bo : P.bo0 ≤ g.bo
  re : P.re0 ≤ g.re
  nodrop : g.drop = false
  cond : g.cond = P.cond0
  tags : g.tags = P.tags0
  idp : ∀ x, x < P.bo0 → π x = x
  blk : ∀ x b, HoonMap.get g.blocks x = some b → x < g.bo ∧ (HoonMap.get P.B0 x = some b ∨ Chg P π g x b)
  keep : ∀ x b, HoonMap.get P.B0 x = some b → (HoonMap.get g.blocks x).isSome = true

/-- What the block at an owner gives a walk: its targets are targets the owner may jump to, its registers are
registers the owner may name or fresh ones. -/
theorem read_facts {P : WPar} (hP : P.OK) {π : Nat → Nat} {g : Gen TM} (hW : WOK P π g) {R : Nat} (hR : P.Own R)
    {b : Blob} (hb : HoonMap.get g.blocks R = some b) :
    (∀ t ∈ finTargets b.fin, LP P π g R t) ∧ ∀ r ∈ useRegs b, P.Old R r ∨ (P.re0 ≤ r ∧ r < g.re) := by
  have hRl := hP.own_lt R hR
  have hπR := hW.idp R hRl
  rcases (hW.blk R b hb).2 with h | h
  · refine ⟨fun t ht => ?_, fun r hr => Or.inl (hP.old_use R b hR h r hr)⟩
    obtain ⟨h1, h2⟩ := hP.op_old R b hR h t ht
    exact ⟨Nat.lt_of_lt_of_le h1 hW.bo, Or.inr (by rw [hW.idp t h1]; exact h2)⟩
  · refine ⟨fun t ht => ?_, fun r hr => ?_⟩
    · obtain ⟨h1, h2⟩ := h.tgt t ht
      rw [hπR] at h2
      refine ⟨h1, ?_⟩
      rcases h2 with ⟨a, b', _⟩ | h2
      · exact Or.inl ⟨a, b'⟩
      · exact Or.inr h2
    · obtain ⟨h1, h2⟩ := h.regs r (List.mem_append_right _ hr)
      rw [hπR] at h2
      rcases h2 with h2 | h2
      · exact Or.inl h2
      · exact Or.inr ⟨h2, h1⟩

/-! ## 2. The triple and its rules -/

/-- **The triple**: from a state of the invariant where the facts `K` hold, the step leaves a state of the
invariant, with an owner for every label it made, where the facts `Q` of its result hold. -/
def Wlk (P : WPar) (K : WFact → Prop) {α : Type} (m : CM TM α) (Q : α → WFact → Prop) : Prop :=
  ∀ π g a g', WOK P π g → (∀ f, K f → WHolds P π g f) → m g = some (a, g') →
    ∃ π', (∀ x, x < g.bo → π' x = π x) ∧ g.bo ≤ g'.bo ∧ g.re ≤ g'.re ∧ WOK P π' g' ∧
      ∀ f, Q a f → WHolds P π' g' f

variable {P : WPar} {K : WFact → Prop}

theorem Wlk.pure {α : Type} {Q : α → WFact → Prop} (a : α) (hQ : ∀ f, Q a f → K f) :
    Wlk P K (Pure.pure a : CM TM α) Q := fun π g a' g' hW hK h => by
  have h' : some (a, g) = some (a', g') := h
  cases h'
  exact ⟨π, fun _ _ => rfl, Nat.le_refl _, Nat.le_refl _, hW, fun f hf => hK f (hQ f hf)⟩

theorem Wlk.crash {α : Type} {Q : α → WFact → Prop} : Wlk P K (crashM : CM TM α) Q :=
  fun π g a g' _ _ h => by cases h

theorem Wlk.bind {α β : Type} {m : CM TM α} {f : α → CM TM β} {Q : α → WFact → Prop} {R : β → WFact → Prop}
    (hm : Wlk P K m Q) (hf : ∀ a, Wlk P (fun x => K x ∨ Q a x) (f a) R) : Wlk P K (m >>= f) R := by
  intro π g b g' hW hK h
  obtain ⟨a, g1, e1, e2⟩ := bindC_some h
  obtain ⟨π1, a1, b1, r1, W1, q1⟩ := hm π g a g1 hW hK e1
  obtain ⟨π2, a2, b2, r2, W2, q2⟩ := hf a π1 g1 b g' W1
    (fun x hx => hx.elim (fun hk => (hK x hk).mono b1 r1 a1) (q1 x)) e2
  exact ⟨π2, fun x hx => (a2 x (Nat.lt_of_lt_of_le hx b1)).trans (a1 x hx), Nat.le_trans b1 b2,
    Nat.le_trans r1 r2, W2, q2⟩

theorem Wlk.post {α : Type} {m : CM TM α} {Q Q' : α → WFact → Prop} (h : Wlk P K m Q)
    (hq : ∀ a f, Q' a f → Q a f) : Wlk P K m Q' := fun π g a g' hW hK hm => by
  obtain ⟨π1, a1, b1, r1, W1, q1⟩ := h π g a g' hW hK hm
  exact ⟨π1, a1, b1, r1, W1, fun f hf => q1 f (hq a f hf)⟩

/-- More facts known. -/
theorem Wlk.more {α : Type} {m : CM TM α} {Q : α → WFact → Prop} {K' : WFact → Prop} (h : Wlk P K m Q)
    (hK : ∀ f, K f → K' f) : Wlk P K' m Q := fun π g a g' hW hK' hm =>
  h π g a g' hW (fun f hf => hK' f (hK f hf)) hm

/-- A fact that follows from the facts known. -/
theorem Wlk.know {α : Type} {m : CM TM α} {Q : α → WFact → Prop} (x : WFact)
    (hx : ∀ π g, WOK P π g → (∀ f, K f → WHolds P π g f) → WHolds P π g x)
    (h : Wlk P (fun f => K f ∨ f = x) m Q) : Wlk P K m Q := fun π g a g' hW hK hm =>
  h π g a g' hW (fun f hf => by
    rcases hf with hf | hf
    · exact hK f hf
    · rw [hf]; exact hx π g hW hK) hm

/-- An old label below the owner is a target the owner may jump to. -/
theorem Wlk.know_old {α : Type} {m : CM TM α} {Q : α → WFact → Prop} (R t : Nat) (ht : t < P.bo0)
    (hop : P.OP R t) (h : Wlk P (fun f => K f ∨ f = WFact.lab R t) m Q) : Wlk P K m Q :=
  Wlk.know (WFact.lab R t) (fun π g hW _ => show LP P π g R t from
    ⟨Nat.lt_of_lt_of_le ht hW.bo, Or.inr (by rw [hW.idp t ht]; exact hop)⟩) h

/-- A fresh label of an owner below `R` is a target `R` may jump to. -/
theorem Wlk.know_via {α : Type} {m : CM TM α} {Q : α → WFact → Prop} (R R' t : Nat) (hk : K (WFact.own R' t))
    (hop : P.OP R R') (h : Wlk P (fun f => K f ∨ f = WFact.lab R t) m Q) : Wlk P K m Q :=
  Wlk.know (WFact.lab R t) (fun π g hW hK => by
    obtain ⟨_, h2, h3⟩ := hK _ hk
    exact show LP P π g R t from ⟨h2, Or.inr (by rw [h3]; exact hop)⟩) h

/-- `+emit` with the owner `R`: the targets are targets `R` may jump to, the registers are registers `R` may
name or fresh ones.  The label is a fresh label of `R`. -/
theorem Wlk.emit (hP : P.OK) (R : Nat) (hR : P.Own R) (b : Blob) (ht : ∀ t ∈ finTargets b.fin, K (WFact.lab R t))
    (hr : ∀ r ∈ allRegs b, P.Old R r ∨ K (WFact.reg r)) :
    Wlk P K (emit b : CM TM Nat) (fun a f => f = WFact.own R a ∨ f = WFact.lab R a) := by
  intro π g a g' hW hK h
  obtain ⟨rfl, rfl⟩ := emitC_at hW.nodrop h
  obtain ⟨π', hdef⟩ : ∃ π' : Nat → Nat, ∀ y, π' y = if y = g.bo then R else π y := ⟨_, fun _ => rfl⟩
  have hπ : ∀ x, x < g.bo → π' x = π x := fun x hx => by
    rw [hdef, if_neg (Nat.ne_of_lt hx)]
  have hself : π' g.bo = R := by
    rw [hdef, if_pos rfl]
  refine ⟨π', hπ, Nat.le_succ _, Nat.le_refl _,
    ⟨Nat.le_succ_of_le hW.bo, hW.re, hW.nodrop, hW.cond, hW.tags, fun x hx => ?_, fun x b' hx => ?_,
      fun x b' hx => ?_⟩, fun f hf => ?_⟩
  · rw [hπ x (Nat.lt_of_lt_of_le hx hW.bo)]; exact hW.idp x hx
  · have hx' : HoonMap.get (HoonMap.put g.blocks g.bo b) x = some b' := hx
    rw [HoonMap.get_put] at hx'
    by_cases e : x = g.bo
    · rw [if_pos e] at hx'
      cases hx'
      subst e
      refine ⟨Nat.lt_succ_self _, Or.inr ⟨by rw [hself]; exact hR, fun t ht' => ?_, fun r hr' => ?_⟩⟩
      · obtain ⟨h1, h2⟩ := hK _ (ht t ht')
        refine ⟨Nat.lt_succ_of_lt h1, ?_⟩
        rw [hself, hπ t h1]
        rcases h2 with ⟨a1, a2⟩ | h2
        · exact Or.inl ⟨a1, a2, Or.inr h1⟩
        · exact Or.inr h2
      · rw [hself]
        rcases hr r hr' with h1 | h1
        · exact ⟨Nat.lt_of_lt_of_le (hP.old_lt R r h1) hW.re, Or.inl h1⟩
        · obtain ⟨h2, h3⟩ := hK _ h1
          exact ⟨h3, Or.inr h2⟩
    · rw [if_neg e] at hx'
      obtain ⟨h1, h2⟩ := hW.blk x b' hx'
      refine ⟨Nat.lt_succ_of_lt h1, h2.imp id fun hc => hc.mono h1 (Nat.le_succ _) (Nat.le_refl _) hπ⟩
  · show (HoonMap.get (HoonMap.put g.blocks g.bo b) x).isSome = true
    have h0 := hW.keep x b' hx
    rw [HoonMap.get_put]
    split
    · rfl
    · exact h0
  · rcases hf with hf | hf
    · rw [hf]; exact ⟨hW.bo, Nat.lt_succ_self _, hself⟩
    · rw [hf]; exact ⟨Nat.lt_succ_self _, Or.inl ⟨hW.bo, hself⟩⟩

/-- `+emir` of the owner `R`. -/
theorem Wlk.emir (hP : P.OK) (R : Nat) (hR : P.Own R) (b : Blob) (ht : ∀ t ∈ finTargets b.fin, K (WFact.lab R t))
    (hr : ∀ r ∈ allRegs b, P.Old R r ∨ K (WFact.reg r)) :
    Wlk P K (emir R b : CM TM Unit) (fun _ _ => False) := by
  intro π g a g' hW hK h
  have h' : some ((), if g.drop then g else ({ g with blocks := HoonMap.put g.blocks R b } : Gen TM)) =
      some (a, g') := h
  rw [if_neg (by rw [hW.nodrop]; exact Bool.false_ne_true)] at h'
  cases h'
  have hRl := hP.own_lt R hR
  have hπR := hW.idp R hRl
  refine ⟨π, fun _ _ => rfl, Nat.le_refl _, Nat.le_refl _,
    ⟨hW.bo, hW.re, hW.nodrop, hW.cond, hW.tags, hW.idp, fun x b' hx => ?_, fun x b' hx => ?_⟩,
    fun f hf => hf.elim⟩
  · have hx' : HoonMap.get (HoonMap.put g.blocks R b) x = some b' := hx
    rw [HoonMap.get_put] at hx'
    by_cases e : x = R
    · rw [if_pos e] at hx'
      cases hx'
      subst e
      refine ⟨Nat.lt_of_lt_of_le hRl hW.bo, Or.inr ⟨by rw [hπR]; exact hR, fun t ht' => ?_, fun r hr' => ?_⟩⟩
      · obtain ⟨h1, h2⟩ := hK _ (ht t ht')
        refine ⟨h1, ?_⟩
        rw [hπR]
        rcases h2 with ⟨a1, a2⟩ | h2
        · exact Or.inl ⟨a1, a2, Or.inl hRl⟩
        · exact Or.inr h2
      · rw [hπR]
        rcases hr r hr' with h1 | h1
        · exact ⟨Nat.lt_of_lt_of_le (hP.old_lt x r h1) hW.re, Or.inl h1⟩
        · obtain ⟨h2, h3⟩ := hK _ h1
          exact ⟨h3, Or.inr h2⟩
    · rw [if_neg e] at hx'
      obtain ⟨h1, h2⟩ := hW.blk x b' hx'
      exact ⟨h1, h2.imp id fun hc => hc.mono h1 (Nat.le_refl _) (Nat.le_refl _) (fun _ _ => rfl)⟩
  · show (HoonMap.get (HoonMap.put g.blocks R b) x).isSome = true
    have h0 := hW.keep x b' hx
    rw [HoonMap.get_put]
    split
    · rfl
    · exact h0

/-- `+got:by` of the block of the owner `R`, then the rest: the targets of the block are targets `R` may jump
to, its registers are registers `R` may name or fresh ones. -/
theorem Wlk.blobAt (hP : P.OK) (R : Nat) (hR : P.Own R) {β : Type} {f : Blob → CM TM β} {Q : β → WFact → Prop}
    (hf : ∀ b : Blob,
      (∀ r ∈ useRegs b, P.Old R r ∨ ((∃ t ∈ finTargets b.fin, WFact.reg r = WFact.lab R t) ∨
        ∃ r' ∈ useRegs b, WFact.reg r = WFact.reg r' ∧ P.re0 ≤ r')) →
      Wlk P (fun x => K x ∨ ((∃ t ∈ finTargets b.fin, x = WFact.lab R t) ∨
        ∃ r ∈ useRegs b, x = WFact.reg r ∧ P.re0 ≤ r)) (f b) Q) :
    Wlk P K (blobAt R >>= f) Q := by
  intro π g b g' hW hK h
  have h' : (Comp.blobAt R g).bind (fun p => f p.1 p.2) = some (b, g') := h
  unfold Comp.blobAt at h'
  cases hb : HoonMap.get g.blocks R with
  | none => simp [hb] at h'
  | some b0 =>
    simp only [hb, Option.map_some, Option.bind_some] at h'
    obtain ⟨F1, F2⟩ := read_facts hP hW hR hb
    refine hf b0 (fun r hr => (F2 r hr).imp id fun h2 => Or.inr ⟨r, hr, rfl, h2.1⟩) π g b g' hW (fun x hx => ?_) h'
    rcases hx with hx | ⟨t, ht, rfl⟩ | ⟨r, hr, rfl, hge⟩
    · exact hK x hx
    · exact F1 t ht
    · rcases F2 r hr with h2 | h2
      · exact absurd (hP.old_lt R r h2) (Nat.not_lt.2 hge)
      · exact h2

/-- `+hop-of` of the block of the owner `R`, then the rest. -/
theorem Wlk.hopOf (hP : P.OK) (R : Nat) (hR : P.Own R) (body : Bool) {β : Type} {f : Blob × Jmp → CM TM β}
    {Q : β → WFact → Prop}
    (hf : ∀ p : Blob × Jmp, p.1.par = [] → p.1.fin = Termin.hop p.2 → p.2.args = [] →
      (∀ r ∈ useRegs p.1, P.Old R r ∨ ((∃ t ∈ finTargets p.1.fin, WFact.reg r = WFact.lab R t) ∨
        ∃ r' ∈ useRegs p.1, WFact.reg r = WFact.reg r' ∧ P.re0 ≤ r')) →
      Wlk P (fun x => K x ∨ ((∃ t ∈ finTargets p.1.fin, x = WFact.lab R t) ∨
        ∃ r ∈ useRegs p.1, x = WFact.reg r ∧ P.re0 ≤ r)) (f p) Q) :
    Wlk P K (hopOf R body >>= f) Q := by
  intro π g b g' hW hK h
  have h' : (Comp.hopOf R body g).bind (fun p => f p.1 p.2) = some (b, g') := h
  cases hh : Comp.hopOf R body g with
  | none => rw [hh] at h'; cases h'
  | some p =>
    rw [hh] at h'
    unfold Comp.hopOf at hh
    cases hb : HoonMap.get g.blocks R with
    | none => simp [hb] at hh
    | some b0 =>
      simp only [hb, Option.bind_some] at hh
      split at hh
      · rename_i hpar
        split at hh
        · rename_i t hfin
          split at hh
          · rename_i hargs
            cases hh
            obtain ⟨F1, F2⟩ := read_facts hP hW hR hb
            refine hf (b0, t) hpar.1 hfin hargs (fun r hr => (F2 r hr).imp id fun h2 => Or.inr ⟨r, hr, rfl, h2.1⟩)
              π g b g' hW (fun x hx => ?_) h'
            rcases hx with hx | ⟨t', ht', rfl⟩ | ⟨r, hr, rfl, hge⟩
            · exact hK x hx
            · exact F1 t' ht'
            · rcases F2 r hr with h2 | h2
              · exact absurd (hP.old_lt R r h2) (Nat.not_lt.2 hge)
              · exact h2
          · cases hh
        · cases hh
      · cases hh

theorem Wlk.foldlM {α β : Type} (f : β → α → CM TM β) (Q : β → WFact → Prop) :
    ∀ (l : List α) (K : WFact → Prop) (b : β), (∀ x, Q b x → K x) →
      (∀ K' b a, a ∈ l → (∀ x, K x → K' x) → (∀ x, Q b x → K' x) → Wlk P K' (f b a) Q) →
      Wlk P K (l.foldlM f b) Q := by
  intro l
  induction l with
  | nil => intro K b hb _; exact Wlk.pure b hb
  | cons a l ih =>
    intro K b hb hf
    rw [List.foldlM_cons]
    refine Wlk.bind (hf K b a List.mem_cons_self (fun _ h => h) hb) fun b' => ?_
    exact ih _ b' (fun x hx => Or.inr hx)
      (fun K' b'' a' ha' hK' hb'' => hf K' b'' a' (List.mem_cons_of_mem _ ha') (fun x hx => hK' x (Or.inl hx)) hb'')

/-! ## 3. Steps that write `re-gen` only -/

/-- The step writes `re-gen` only, which grows; its result has `S`, and the registers `F` of its result are
fresh. -/
def ReSpec {α : Type} (m : CM TM α) (F : α → Nat → Prop) (S : α → Prop) : Prop :=
  ∀ g a g', m g = some (a, g') → g' = { g with re := g'.re } ∧ g.re ≤ g'.re ∧ S a ∧
    ∀ r, F a r → g.re ≤ r ∧ r < g'.re

theorem WOK.re_only {P : WPar} {π : Nat → Nat} {g g' : Gen TM} (hW : WOK P π g) (h1 : g' = { g with re := g'.re })
    (h2 : g.re ≤ g'.re) : WOK P π g' := by
  have eb : g'.blocks = g.blocks := by rw [h1]
  have eo : g'.bo = g.bo := by rw [h1]
  refine ⟨by rw [eo]; exact hW.bo, Nat.le_trans hW.re h2, by rw [h1]; exact hW.nodrop, by rw [h1]; exact hW.cond,
    by rw [h1]; exact hW.tags, hW.idp, fun x b hx => ?_, fun x b hx => by rw [eb]; exact hW.keep x b hx⟩
  rw [eb] at hx
  obtain ⟨a1, a2⟩ := hW.blk x b hx
  rw [eo]
  exact ⟨a1, a2.imp id fun hc => hc.mono a1 (by rw [eo]; exact Nat.le_refl _) h2 (fun _ _ => rfl)⟩

/-- A step that writes `re-gen` only, then the rest with its fresh registers. -/
theorem Wlk.bindR {α β : Type} {m : CM TM α} {f : α → CM TM β} {F : α → Nat → Prop} {S : α → Prop}
    {Q : β → WFact → Prop} (hm : ReSpec m F S)
    (hf : ∀ a, S a → Wlk P (fun x => K x ∨ ∃ r, x = WFact.reg r ∧ F a r) (f a) Q) : Wlk P K (m >>= f) Q := by
  intro π g b g' hW hK h
  obtain ⟨a, g1, e1, e2⟩ := bindC_some h
  obtain ⟨h1, h2, h3, h4⟩ := hm g a g1 e1
  have eo : g1.bo = g.bo := by rw [h1]
  have W1 := hW.re_only h1 h2
  obtain ⟨π2, a2, b2, r2, W2, q2⟩ := hf a h3 π g1 b g' W1 (fun x hx => by
    rcases hx with hx | ⟨r, rfl, hr⟩
    · exact (hK x hx).mono (by rw [eo]; exact Nat.le_refl _) h2 (fun _ _ => rfl)
    · obtain ⟨c1, c2⟩ := h4 r hr
      exact ⟨Nat.le_trans hW.re c1, c2⟩) e2
  exact ⟨π2, fun x hx => a2 x (by rw [eo]; exact hx), by rw [← eo]; exact b2, Nat.le_trans h2 r2, W2, q2⟩

theorem ReSpec.re : ReSpec (re : CM TM Nat) (fun a r => r = a) (fun _ => True) := fun g a g' h => by
  have h' : some (g.re, ({ g with re := g.re + 1 } : Gen TM)) = some (a, g') := h
  cases h'
  exact ⟨rfl, Nat.le_succ _, trivial, fun r hr => by subst hr; exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩⟩

theorem ReSpec.get : ReSpec (get : CM TM (Gen TM)) (fun _ _ => False) (fun _ => True) := fun g a g' h => by
  have h' : some (g, g) = some (a, g') := h
  cases h'
  exact ⟨rfl, Nat.le_refl _, trivial, fun r hr => hr.elim⟩

theorem ReSpec.reN (n : Nat) : ReSpec (reN n : CM TM (List Nat)) (fun l r => r ∈ l) (fun _ => True) :=
  fun g l g' h => by
    obtain ⟨e1, e2⟩ := reN_spec n g g' l h
    refine ⟨by rw [e1], by rw [e1]; exact Nat.le_add_right _ _, trivial, fun r hr => ?_⟩
    rw [e2, List.mem_range'_1] at hr
    rw [e1]; exact hr

theorem ReSpec.alloc (lo : NeedOrd) :
    ReSpec (needOrdAllocRegs lo : CM TM Need) (fun l r => r ∈ flattenNeed l) (fun _ => True) :=
  fun g l g' h => by
    obtain ⟨e1, e2, _, e4, _⟩ := alloc_sem lo g g' l h
    exact ⟨e1, e2, trivial, e4⟩

/-! ## 3b. The registers of the cuts and of `+soft-cons` -/

/-- A source of the cuts: one of the sources given (`S`), or a register made from `lo` on. -/
def CutCls (S : Nat → Prop) (lo : Nat) (g : Gen TM) (r : Nat) : Prop := S r ∨ (lo ≤ r ∧ r < g.re)

theorem CutCls.mono {S : Nat → Prop} {lo : Nat} {g g' : Gen TM} {r : Nat} (h : CutCls S lo g r)
    (hre : g.re ≤ g'.re) : CutCls S lo g' r := h.imp id fun h => ⟨h.1, Nat.lt_of_lt_of_le h.2 hre⟩

/-- What one cut does to the registers: only `re-gen` grows; the table, the ops and the parts handed on name
sources and registers of the needs (`N`), and the need of a part handed on is in `N`. -/
def ClsSpec (S : Nat → Prop) (lo : Nat) (N : Nat → Prop)
    (f : Nat → Nat → Nat → Nat → SoftGot → SoftChk → CutM) : Prop :=
  ∀ (src x node pre : Nat) (got : SoftGot) (chk : SoftChk) (g g' : Gen TM) (ops : List Pole)
    (tops : List (Nat × Nat × Need)) (got' : SoftGot) (chk' : SoftChk),
    f src x node pre got chk g = some ((ops, tops, got', chk'), g') →
    lo ≤ g.re → CutCls S lo g src → (∀ e ∈ got, CutCls S lo g e.2) →
    g' = { g with re := g'.re } ∧ g.re ≤ g'.re ∧ (∀ e ∈ got', CutCls S lo g' e.2) ∧
    (∀ p ∈ ops, ∀ r ∈ Opt.poleRegs p, CutCls S lo g' r ∨ N r) ∧
    ∀ t ∈ tops, CutCls S lo g' t.2.1 ∧ ∀ r ∈ flattenNeed t.2.2, N r

theorem mem_ite_single {α : Type} {c : Prop} [Decidable c] {a p : α} (h : p ∈ (if c then [] else [a])) :
    p = a := by
  split at h
  · cases h
  · exact List.mem_singleton.1 h

theorem all_ite_cons {α : Type} {c : Bool} {a : α} {l : List α} {Pr : α → Prop} (ha : Pr a)
    (hl : ∀ e ∈ l, Pr e) : ∀ e ∈ (if c then a :: l else l), Pr e := by
  intro e he
  cases c with
  | false => exact hl e (by simpa using he)
  | true =>
    rcases (by simpa using he : e = a ∨ e ∈ l) with h | h
    · rw [h]; exact ha
    · exact hl e h

theorem cutGo_cls {S : Nat → Prop} {lo : Nat} {N : Nat → Prop} (org : Nat)
    {fh ft : Nat → Nat → Nat → Nat → SoftGot → SoftChk → CutM}
    (hh : ClsSpec S lo N fh) (ht : ClsSpec S lo N ft) (pfx : List Pole) (useH useT : Bool)
    (src x : Nat) (ph pt : Nat × Nat) (got : SoftGot) (chk : SoftChk) (g g' : Gen TM) (ops : List Pole)
    (tops : List (Nat × Nat × Need)) (got' : SoftGot) (chk' : SoftChk)
    (hk : cutGo org pfx useH useT fh ft src x ph pt got chk g = some ((ops, tops, got', chk'), g'))
    (hlo : lo ≤ g.re) (hs : CutCls S lo g src) (hgot : ∀ e ∈ got, CutCls S lo g e.2)
    (hpfx : ∀ p ∈ pfx, ∀ r ∈ Opt.poleRegs p, CutCls S lo g r ∨ N r) :
    g' = { g with re := g'.re } ∧ g.re ≤ g'.re ∧ (∀ e ∈ got', CutCls S lo g' e.2) ∧
    (∀ p ∈ ops, ∀ r ∈ Opt.poleRegs p, CutCls S lo g' r ∨ N r) ∧
    ∀ t ∈ tops, CutCls S lo g' t.2.1 ∧ ∀ r ∈ flattenNeed t.2.2, N r := by
  unfold cutGo at hk
  obtain ⟨rh, g1, e1, hk⟩ := bindC_some hk
  obtain ⟨rt, g2, e2, hk⟩ := bindC_some hk
  obtain ⟨⟨oa, ta, got3, chk2⟩, g3, eh, hk⟩ := bindC_some hk
  obtain ⟨⟨ob, tb, gotZ, chkZ⟩, gZ, et, hk⟩ := bindC_some hk
  have hk' := Option.some.inj hk
  cases hk'
  have c1 := gotReg_cases _ g g1 rh e1
  have c2 := gotReg_cases _ g1 g2 rt e2
  have G1 : g1 = { g with re := g1.re } ∧ g.re ≤ g1.re ∧ CutCls S lo g1 rh := by
    rcases c1 with ⟨e, e'⟩ | ⟨_, e', e⟩
    · subst e'; exact ⟨rfl, Nat.le_refl _, hgot _ (lookup_mem _ _ _ e)⟩
    · subst e; subst e'; exact ⟨rfl, Nat.le_succ _, Or.inr ⟨hlo, Nat.lt_succ_self _⟩⟩
  have G2 : g2 = { g1 with re := g2.re } ∧ g1.re ≤ g2.re ∧ CutCls S lo g2 rt := by
    rcases c2 with ⟨e, e'⟩ | ⟨_, e', e⟩
    · subst e'; exact ⟨rfl, Nat.le_refl _, (hgot _ (lookup_mem _ _ _ e)).mono G1.2.1⟩
    · subst e; subst e'; exact ⟨rfl, Nat.le_succ _, Or.inr ⟨Nat.le_trans hlo G1.2.1, Nat.lt_succ_self _⟩⟩
  have L2 : g.re ≤ g2.re := Nat.le_trans G1.2.1 G2.2.1
  obtain ⟨r3, l3, hg3, ho3, ht3⟩ := hh rh _ ph.1 ph.2 _ _ g2 g3 oa ta got3 chk2 eh (Nat.le_trans hlo L2)
    (G1.2.2.mono G2.2.1)
    (all_ite_cons (Pr := fun e : (Nat × Nat) × Nat => CutCls S lo g2 e.2) G2.2.2
      (all_ite_cons (Pr := fun e : (Nat × Nat) × Nat => CutCls S lo g2 e.2) (G1.2.2.mono G2.2.1) (fun e he => (hgot e he).mono L2)))
  have L3 : g.re ≤ g3.re := Nat.le_trans L2 l3
  obtain ⟨r4, l4, hg4, ho4, ht4⟩ := ht rt _ pt.1 pt.2 got3 chk2 g3 g' ob tb got' chk' et (Nat.le_trans hlo L3)
    (G2.2.2.mono l3) hg3
  have L4 : g.re ≤ g'.re := Nat.le_trans L3 l4
  have hsZ : CutCls S lo g' src := hs.mono L4
  refine ⟨gen_re_trans (gen_re_trans (gen_re_trans G1.1 G2.1) r3) r4, L4, hg4, fun p hp r hr => ?_, fun t htm => ?_⟩
  · simp only [List.mem_append] at hp
    rcases hp with ((((hp | hp) | hp) | hp) | hp) | hp
    · exact (hpfx p hp r hr).imp (fun h => h.mono L4) id
    · rw [mem_ite_single hp] at hr
      simp only [Opt.poleRegs, List.mem_singleton] at hr
      subst hr; exact Or.inl hsZ
    · rw [mem_ite_single hp] at hr
      simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact Or.inl hsZ
      · exact Or.inl (G1.2.2.mono (Nat.le_trans G2.2.1 (Nat.le_trans l3 l4)))
    · exact (ho3 p hp r hr).imp (fun h => h.mono l4) id
    · rw [mem_ite_single hp] at hr
      simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact Or.inl hsZ
      · exact Or.inl (G2.2.2.mono (Nat.le_trans l3 l4))
    · exact ho4 p hp r hr
  · rcases List.mem_append.1 htm with h | h
    · exact ⟨(ht3 t h).1.mono l4, (ht3 t h).2⟩
    · exact ht4 t h

theorem cutGoH_cls {S : Nat → Prop} {lo : Nat} {N : Nat → Prop} (sur : NeedOrd) (k : Sock) (org : Nat)
    (pfx : List Pole) {h t : Need}
    (hh : ClsSpec S lo N (fun s x n p g c => softCutM sur k org s h x n p g c))
    (ht : ClsSpec S lo N (fun s x n p g c => softCutM sur k org s t x n p g c))
    (src x node pre : Nat) (got : SoftGot) (chk : SoftChk) (g g' : Gen TM) (ops : List Pole)
    (tops : List (Nat × Nat × Need)) (got' : SoftGot) (chk' : SoftChk)
    (hk : cutGoH sur k org pfx h t src x node pre got chk g = some ((ops, tops, got', chk'), g'))
    (hlo : lo ≤ g.re) (hs : CutCls S lo g src) (hgot : ∀ e ∈ got, CutCls S lo g e.2)
    (hpfx : ∀ p ∈ pfx, ∀ r ∈ Opt.poleRegs p, CutCls S lo g r ∨ N r) :
    g' = { g with re := g'.re } ∧ g.re ≤ g'.re ∧ (∀ e ∈ got', CutCls S lo g' e.2) ∧
    (∀ p ∈ ops, ∀ r ∈ Opt.poleRegs p, CutCls S lo g' r ∨ N r) ∧
    ∀ t ∈ tops, CutCls S lo g' t.2.1 ∧ ∀ r ∈ flattenNeed t.2.2, N r := by
  unfold cutGoH at hk
  cases hp : softHalves node pre with
  | none => rw [hp] at hk; simp [crashM] at hk
  | some pp =>
    obtain ⟨ph, pt⟩ := pp
    rw [hp] at hk
    exact cutGo_cls org hh ht pfx _ _ src x ph pt got chk g g' ops tops got' chk' hk hlo hs hgot hpfx

/-- **The registers of one cut.** -/
theorem softCutM_cls (S : Nat → Prop) (lo : Nat) (N : Nat → Prop) (sur : NeedOrd) (k : Sock) (org : Nat) :
    ∀ (ned : Need), (∀ r ∈ flattenNeed ned, N r) →
      ClsSpec S lo N (fun src x node pre got chk => softCutM sur k org src ned x node pre got chk)
  | Need.none, _ => by
    intro src x node pre got chk g g' ops tops got' chk' hk _ _ hgot
    have hk' := Option.some.inj hk
    cases hk'
    exact ⟨rfl, Nat.le_refl _, hgot, fun p hp => (by cases hp), fun t ht => by cases ht⟩
  | Need.lax _ _ _ _, _ => by
    intro src x node pre got chk g g' ops tops got' chk' hk
    simp [softCutM, crashM] at hk
  | Need.this r, hN => by
    intro src x node pre got chk g g' ops tops got' chk' hk _ hs hgot
    replace hk : softCutM (Map := TM) sur k org src (Need.this r) x node pre got chk g =
      some ((ops, tops, got', chk'), g') := hk
    rw [softCutM] at hk
    by_cases htop : node ≠ 0 ∧ pre = 1
    · rw [if_pos htop] at hk
      have hk' := Option.some.inj hk
      cases hk'
      refine ⟨rfl, Nat.le_refl _, hgot, fun p hp => (by cases hp), fun t ht => ?_⟩
      rw [List.mem_singleton.1 ht]; exact ⟨hs, hN⟩
    · rw [if_neg htop] at hk
      have hk' := Option.some.inj hk
      cases hk'
      refine ⟨rfl, Nat.le_refl _, hgot, fun p hp x' hx' => ?_, fun t ht => by cases ht⟩
      rw [mem_ite_single hp] at hx'
      simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hx'
      rcases hx' with rfl | rfl
      · exact Or.inl hs
      · exact Or.inr (hN _ (by simp [flattenNeed]))
  | Need.pair h t, hN => by
    have IHh := softCutM_cls S lo N sur k org h (fun r hr => hN r (by simp [flattenNeed, hr]))
    have IHt := softCutM_cls S lo N sur k org t (fun r hr => hN r (by simp [flattenNeed, hr]))
    intro src x node pre got chk g g' ops tops got' chk' hk hlo hs hgot
    replace hk : softCutM (Map := TM) sur k org src (Need.pair h t) x node pre got chk g =
      some ((ops, tops, got', chk'), g') := hk
    rw [softCutM_pair] at hk
    by_cases htop : node ≠ 0 ∧ pre = 1
    · rw [if_pos htop] at hk
      cases hsu : sureAt node sur k with
      | none => rw [hsu] at hk; simp [crashM] at hk
      | some bb =>
        cases bb with
        | false =>
          rw [hsu] at hk
          have hk' := Option.some.inj hk
          cases hk'
          refine ⟨rfl, Nat.le_refl _, hgot, fun p hp => (by cases hp), fun t ht => ?_⟩
          rw [List.mem_singleton.1 ht]; exact ⟨hs, hN⟩
        | true =>
          rw [hsu] at hk
          exact cutGoH_cls sur k org _ IHh IHt src x node pre got chk g g' ops tops got' chk' hk hlo hs hgot
            (fun p hp => by cases hp)
    · rw [if_neg htop] at hk
      exact cutGoH_cls sur k org _ IHh IHt src x node pre got chk g g' ops tops got' chk' hk hlo hs hgot
        (fun p hp => by cases hp)
  | Need.both r h t, hN => by
    have IHh := softCutM_cls S lo N sur k org h (fun r hr => hN r (by simp [flattenNeed, hr]))
    have IHt := softCutM_cls S lo N sur k org t (fun r hr => hN r (by simp [flattenNeed, hr]))
    intro src x node pre got chk g g' ops tops got' chk' hk hlo hs hgot
    replace hk : softCutM (Map := TM) sur k org src (Need.both r h t) x node pre got chk g =
      some ((ops, tops, got', chk'), g') := hk
    rw [softCutM_both] at hk
    have hpfx : ∀ p ∈ (if src = r then [] else [Pole.mov src r]), ∀ y ∈ Opt.poleRegs p,
        CutCls S lo g y ∨ N y := fun p hp y hy => by
      rw [mem_ite_single hp] at hy
      simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact Or.inl hs
      · exact Or.inr (hN _ (by simp [flattenNeed]))
    by_cases htop : node ≠ 0 ∧ pre = 1
    · rw [if_pos htop] at hk
      cases hsu : sureAt node sur k with
      | none => rw [hsu] at hk; simp [crashM] at hk
      | some bb =>
        cases bb with
        | false =>
          rw [hsu] at hk
          have hk' := Option.some.inj hk
          cases hk'
          refine ⟨rfl, Nat.le_refl _, hgot, fun p hp => (by cases hp), fun t ht => ?_⟩
          rw [List.mem_singleton.1 ht]; exact ⟨hs, hN⟩
        | true =>
          rw [hsu] at hk
          exact cutGoH_cls sur k org _ IHh IHt src x node pre got chk g g' ops tops got' chk' hk hlo hs hgot hpfx
    · rw [if_neg htop] at hk
      exact cutGoH_cls sur k org _ IHh IHt src x node pre got chk g g' ops tops got' chk' hk hlo hs hgot hpfx

/-- **The registers of the cuts of all requests**: only `re-gen` grows; the ops and the sources of the parts
handed on name sources of the requests (`S`), registers made by the cuts, and registers of the needs of the
requests (`N`); the need of a part handed on is in `N`. -/
theorem softCutsM_cls (S : Nat → Prop) (lo : Nat) (N : Nat → Prop) (axs : List (Nat × Nat)) (sur : NeedOrd)
    (k : Sock) :
    ∀ (reqs : List (Nat × Need × Nat × Nat)) (got : SoftGot) (chk : SoftChk)
      (acc : List Pole × List (Nat × Nat × Need)) (g g' : Gen TM) (ops : List Pole)
      (tops : List (Nat × Nat × Need)),
    softCutsM axs sur k reqs got chk acc g = some ((ops, tops), g') →
    lo ≤ g.re → (∀ q ∈ reqs, S q.1 ∧ ∀ r ∈ flattenNeed q.2.1, N r) → (∀ e ∈ got, CutCls S lo g e.2) →
    (∀ p ∈ acc.1, ∀ r ∈ Opt.poleRegs p, CutCls S lo g r ∨ N r) →
    (∀ t ∈ acc.2, CutCls S lo g t.2.1 ∧ ∀ r ∈ flattenNeed t.2.2, N r) →
    g' = { g with re := g'.re } ∧ g.re ≤ g'.re ∧
    (∀ p ∈ ops, ∀ r ∈ Opt.poleRegs p, CutCls S lo g' r ∨ N r) ∧
    ∀ t ∈ tops, CutCls S lo g' t.2.1 ∧ ∀ r ∈ flattenNeed t.2.2, N r
  | [], got, chk, acc, g, g', ops, tops, hk, _, _, _, ha1, ha2 => by
    have hk' : (some (acc, g) : Option ((List Pole × List (Nat × Nat × Need)) × Gen TM)) =
        some ((ops, tops), g') := hk
    cases hk'
    exact ⟨rfl, Nat.le_refl _, ha1, ha2⟩
  | (src, ned, node, pre) :: rest, got, chk, acc, g, g', ops, tops, hk, hlo, hq, hgot, ha1, ha2 => by
    obtain ⟨o, t, got1, chk1, g1, e1, e2⟩ := softCutsM_cons hk
    obtain ⟨r1, l1, hg1, ho1, ht1⟩ := softCutM_cls S lo N sur k _ ned (hq _ List.mem_cons_self).2 src 1 node pre
      got chk g g1 o t got1 chk1 e1 hlo (Or.inl (hq _ List.mem_cons_self).1) hgot
    obtain ⟨r2, l2, ho2, ht2⟩ := softCutsM_cls S lo N axs sur k rest got1 chk1 _ g1 g' ops tops e2
      (Nat.le_trans hlo l1) (fun q hq' => hq q (List.mem_cons_of_mem _ hq')) hg1
      (fun p hp r hr => by
        rcases List.mem_append.1 hp with h | h
        · exact (ha1 p h r hr).imp (fun h => h.mono l1) id
        · exact ho1 p h r hr)
      (fun t' ht' => by
        rcases List.mem_append.1 ht' with h | h
        · exact ⟨(ha2 t' h).1.mono l1, (ha2 t' h).2⟩
        · exact ht1 t' h)
    exact ⟨gen_re_trans r1 r2, Nat.le_trans l1 l2, ho2, ht2⟩

/-- **The registers of `+soft-cons`**: only `re-gen` grows; the register it answers and the registers of its ops
are registers of `tom` (`T`), registers of the need (`N`), or made by it. -/
theorem softConsM_cls (T N : Nat → Prop) (tom : List (Nat × Nat)) (hT : ∀ p ∈ tom, T p.2) :
    ∀ (ned : Need) (axe : Nat) (k : Sock) (g g' : Gen TM) (kon : List Pole) (rub : Nat) (lo : Nat),
      softConsM tom ned axe k g = some ((kon, rub), g') → (∀ r ∈ flattenNeed ned, N r) → lo ≤ g.re →
      g' = { g with re := g'.re } ∧ g.re ≤ g'.re ∧ (T rub ∨ N rub ∨ (lo ≤ rub ∧ rub < g'.re)) ∧
      ∀ p ∈ kon, ∀ x ∈ Opt.poleRegs p, T x ∨ N x ∨ (lo ≤ x ∧ x < g'.re)
  | ned, axe, k, g, g', kon, rub, lo, hk, hn, hlo => by
    cases hl : tom.lookup axe with
    | some r' =>
      rw [softConsM.eq_def] at hk; simp only [hl] at hk
      have hk' := Option.some.inj hk
      cases hk'
      exact ⟨rfl, Nat.le_refl _, Or.inl (hT _ (lookup_mem_pair hl)), fun p hp => by cases hp⟩
    | none =>
      cases ned with
      | this r =>
        rw [softConsM.eq_def] at hk; simp only [hl] at hk
        have hk' := Option.some.inj hk
        cases hk'
        exact ⟨rfl, Nat.le_refl _, Or.inr (Or.inl (hn rub (by simp [flattenNeed]))), fun p hp => by cases hp⟩
      | both r h t =>
        rw [softConsM.eq_def] at hk; simp only [hl] at hk
        have hk' := Option.some.inj hk
        cases hk'
        exact ⟨rfl, Nat.le_refl _, Or.inr (Or.inl (hn rub (by simp [flattenNeed]))), fun p hp => by cases hp⟩
      | lax a b c d =>
        rw [softConsM.eq_def] at hk; simp only [hl] at hk
        simp [crashM] at hk
      | none =>
        rw [softConsM.eq_def] at hk; simp only [hl] at hk
        obtain ⟨r, g1, e1, hk⟩ := bindC_some hk
        have e1' : some (g.re, ({ g with re := g.re + 1 } : Gen TM)) = some (r, g1) := e1
        cases e1'
        cases k with
        | void => simp [crashM] at hk
        | mk c d =>
          have hk' := Option.some.inj hk
          cases hk'
          refine ⟨rfl, Nat.le_succ _, Or.inr (Or.inr ⟨hlo, Nat.lt_succ_self _⟩), fun p hp x hx => ?_⟩
          simp only [List.mem_singleton] at hp
          subst hp
          simp only [Opt.poleRegs, List.mem_singleton] at hx
          subst hx
          exact Or.inr (Or.inr ⟨hlo, Nat.lt_succ_self _⟩)
      | pair h t =>
        rw [softConsM.eq_def] at hk; simp only [hl] at hk
        obtain ⟨⟨oh, rh⟩, g1, e1, hk⟩ := bindC_some hk
        obtain ⟨⟨ot, rt⟩, g2, e2, hk⟩ := bindC_some hk
        obtain ⟨r, g3, e3, hk⟩ := bindC_some hk
        have e3' : some (g2.re, ({ g2 with re := g2.re + 1 } : Gen TM)) = some (r, g3) := e3
        cases e3'
        have hk' := Option.some.inj hk
        cases hk'
        obtain ⟨q1, l1, r1, p1⟩ := softConsM_cls T N tom hT h _ _ g g1 oh rh lo e1
          (fun r hr => hn r (by simp [flattenNeed, hr])) hlo
        obtain ⟨q2, l2, r2, p2⟩ := softConsM_cls T N tom hT t _ _ g1 g2 ot rt lo e2
          (fun r hr => hn r (by simp [flattenNeed, hr])) (Nat.le_trans hlo l1)
        have up : ∀ {x : Nat} {n : Nat}, n ≤ g2.re → (T x ∨ N x ∨ (lo ≤ x ∧ x < n)) →
            (T x ∨ N x ∨ (lo ≤ x ∧ x < g2.re + 1)) := fun hn' h =>
          h.imp id (fun h => h.imp id fun h => ⟨h.1, by omega⟩)
        refine ⟨gen_re_trans (gen_re_trans q1 q2) rfl, by show g.re ≤ g2.re + 1; omega,
          Or.inr (Or.inr ⟨by omega, Nat.lt_succ_self _⟩), fun p hp x hx => ?_⟩
        simp only [List.mem_append, List.mem_singleton] at hp
        rcases hp with (hp | hp) | hp
        · exact up l2 (p1 p hp x hx)
        · exact up (Nat.le_refl _) (p2 p hp x hx)
        · subst hp
          simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl
          · exact up l2 r1
          · exact up (Nat.le_refl _) r2
          · exact Or.inr (Or.inr ⟨by omega, Nat.lt_succ_self _⟩)

/-- The moves of the parts handed on whole name their sources and registers of their needs. -/
theorem softMoves_regs (tops : List (Nat × Nat × Need)) :
    ∀ p ∈ softMoves tops, ∀ r ∈ Opt.poleRegs p, ∃ t ∈ tops, r = t.2.1 ∨ r ∈ flattenNeed t.2.2 := by
  intro p hp r hr
  unfold softMoves at hp
  obtain ⟨⟨q, s, ned⟩, ht, e⟩ := List.mem_filterMap.1 hp
  refine ⟨_, ht, ?_⟩
  cases ned with
  | this d =>
    simp only at e
    split at e
    · cases e
    · cases e
      simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (by simp [flattenNeed])
  | both d h t =>
    simp only at e
    split at e
    · cases e
    · cases e
      simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (by simp [flattenNeed])
  | none => simp at e
  | pair h t => simp at e
  | lax a b c d => simp at e

/-- A try is a part handed on, with the registers of its need among those of the part. -/
theorem softTriesP_cls (tops : List (Nat × Nat × Need)) :
    ∀ t ∈ softTriesP tops, ∃ t0 ∈ tops, t.2.1 = t0.2.1 ∧ ∀ r ∈ flattenNeed t.2.2, r ∈ flattenNeed t0.2.2 := by
  intro t ht
  unfold softTriesP at ht
  obtain ⟨⟨q, s, ned⟩, h0, e⟩ := List.mem_filterMap.1 ht
  refine ⟨_, h0, ?_⟩
  cases ned with
  | this d => simp at e
  | none => simp at e
  | lax a b c d => simp at e
  | both d h t' =>
    simp only [Option.some.injEq] at e
    subst e
    exact ⟨rfl, fun r hr => by simp only [flattenNeed, List.mem_cons, List.mem_append] at hr ⊢; exact Or.inr hr⟩
  | pair h t' =>
    simp only [Option.some.injEq] at e
    subst e
    exact ⟨rfl, fun r hr => hr⟩

end Formalization.SkaModel.RunSpec
