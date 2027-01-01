import proofs.Sound.Run.RunSoftSubj
import proofs.Sound.Run.RunConv
import proofs.Sound.Run.RunLaxOrd
import proofs.Sound.Run.SoftBlocks

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # The walk over the text of `+soft-emit` with an owner for every new block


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
open Formalization.Compiler (TreapMap)
open Lazy

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {mine : Formalization.SkaModel.Rets}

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
  /-- an old register that may be a parameter of a new block (for (NED-PAR)) -/
  Par : Nat → Prop

/-- What a walk asks of its parameters. -/
structure WPar.OK (P : WPar) : Prop where
  own_lt : ∀ R, P.Own R → R < P.bo0
  op_old : ∀ R b, P.Own R → HoonMap.get P.B0 R = some b → ∀ t ∈ finTargets b.fin, t < P.bo0 ∧ P.OP R t
  old_lt : ∀ R r, P.Old R r → r < P.re0
  old_use : ∀ R b, P.Own R → HoonMap.get P.B0 R = some b → ∀ r ∈ useRegs b, P.Old R r
  /-- only an old label may name an old register: a register that EVERY label may name is a fresh one -/
  old_bo : ∀ R r, P.Old R r → R < P.bo0

/-- A fact that a walk carries. -/
inductive WFact where
  /-- the owner `R` may jump to `t` -/
  | lab (R t : Nat)
  /-- `t` is a fresh label with the owner `R` -/
  | own (R t : Nat)
  /-- the owner `R` may name the register `r`: an old register of `R`, or a fresh one -/
  | use (R r : Nat)

/-- The owner `R` may jump to `t`: `t` is a fresh label of `R`, or the owner of `t` is below `R`. -/
def LP (P : WPar) (π : Nat → Nat) (g : Gen TM) (R t : Nat) : Prop :=
  t < g.bo ∧ ((P.bo0 ≤ t ∧ π t = R) ∨ P.OP R (π t))

def WHolds (P : WPar) (π : Nat → Nat) (g : Gen TM) : WFact → Prop
  | .lab R t => LP P π g R t
  | .own R t => P.bo0 ≤ t ∧ t < g.bo ∧ π t = R
  | .use R r => P.Old R r ∨ (P.re0 ≤ r ∧ r < g.re)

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
  | use R r => exact h.imp id fun h => ⟨h.1, Nat.lt_of_lt_of_le h.2 hre⟩

/-- The block `b` at `x` is new or rewritten: its owner is an owner; every target stays with the owner or goes
down from it; every register is below `re-gen`, and is one the owner may name or a fresh one. -/
structure Chg (P : WPar) (π : Nat → Nat) (g : Gen TM) (x : Nat) (b : Blob) : Prop where
  own : P.Own (π x)
  tgt : ∀ t ∈ finTargets b.fin, t < g.bo ∧
    ((P.bo0 ≤ t ∧ π t = π x ∧ (x < P.bo0 ∨ t < x)) ∨ P.OP (π x) (π t))
  regs : ∀ r ∈ allRegs b, r < g.re ∧ (P.Old (π x) r ∨ P.re0 ≤ r)
  /-- (the parameter frame) a parameter is a register of `Par` or a fresh one -/
  pars : ∀ r ∈ b.par, P.Par r ∨ P.re0 ≤ r

theorem Chg.mono {P : WPar} {π π' : Nat → Nat} {g g' : Gen TM} {x : Nat} {b : Blob} (h : Chg P π g x b)
    (hx : x < g.bo) (hbo : g.bo ≤ g'.bo) (hre : g.re ≤ g'.re) (hπ : ∀ x, x < g.bo → π' x = π x) :
    Chg P π' g' x b := by
  refine ⟨by rw [hπ x hx]; exact h.own, fun t ht => ?_, fun r hr => ?_, h.pars⟩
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

/-- The old registers that an owner may name are known. -/
theorem Wlk.knowOld {α : Type} {m : CM TM α} {Q : α → WFact → Prop}
    (h : Wlk P (fun f => K f ∨ ∃ R r, f = WFact.use R r ∧ P.Old R r) m Q) : Wlk P K m Q := fun π g a g' hW hK hm =>
  h π g a g' hW (fun f hf => by
    rcases hf with hf | ⟨R, r, rfl, ho⟩
    · exact hK f hf
    · exact Or.inl ho) hm

/-- `+emit` with the owner `R`: the targets are targets `R` may jump to, the registers are registers `R` may
name or fresh ones.  The label is a fresh label of `R`. -/
theorem Wlk.emit (hP : P.OK) (R : Nat) (hR : P.Own R) (b : Blob) (ht : ∀ t ∈ finTargets b.fin, K (WFact.lab R t))
    (hr : ∀ r ∈ allRegs b, K (WFact.use R r))
    (hpar : ∀ r ∈ b.par, P.Par r ∨ ∀ R', K (WFact.use R' r) := by intro r hr; cases hr) :
    Wlk P K (emit b : CM TM Nat) (fun a f => f = WFact.own R a ∨ f = WFact.lab R a) := by
  intro π g a g' hW hK h
  obtain ⟨rfl, rfl⟩ := emitC_at hW.nodrop h
  obtain ⟨π', hdef⟩ : ∃ π' : Nat → Nat, ∀ y, π' y = if y = g.bo then R else π y := ⟨_, fun _ => rfl⟩
  have hπ : ∀ x, x < g.bo → π' x = π x := fun x hx => by
    rw [hdef, ite_eq_right (Nat.ne_of_lt hx)]
  have hself : π' g.bo = R := by
    rw [hdef, ite_eq_left rfl]
  refine ⟨π', hπ, Nat.le_succ _, Nat.le_refl _,
    ⟨Nat.le_succ_of_le hW.bo, hW.re, hW.nodrop, hW.cond, hW.tags, fun x hx => ?_, fun x b' hx => ?_,
      fun x b' hx => ?_⟩, fun f hf => ?_⟩
  · rw [hπ x (Nat.lt_of_lt_of_le hx hW.bo)]; exact hW.idp x hx
  · have hx' : HoonMap.get (HoonMap.put g.blocks g.bo b) x = some b' := hx
    rw [HoonMap.get_put] at hx'
    by_cases e : x = g.bo
    · rw [ite_eq_left e] at hx'
      cases hx'
      subst e
      refine ⟨Nat.lt_succ_self _, Or.inr ⟨by rw [hself]; exact hR, fun t ht' => ?_, fun r hr' => ?_,
        fun r hr' => ?_⟩⟩
      · obtain ⟨h1, h2⟩ := hK _ (ht t ht')
        refine ⟨Nat.lt_succ_of_lt h1, ?_⟩
        rw [hself, hπ t h1]
        rcases h2 with ⟨a1, a2⟩ | h2
        · exact Or.inl ⟨a1, a2, Or.inr h1⟩
        · exact Or.inr h2
      · rw [hself]
        rcases hK _ (hr r hr') with h1 | ⟨h2, h3⟩
        · exact ⟨Nat.lt_of_lt_of_le (hP.old_lt R r h1) hW.re, Or.inl h1⟩
        · exact ⟨h3, Or.inr h2⟩
      · rcases hpar r hr' with h1 | h1
        · exact Or.inl h1
        · rcases hK _ (h1 P.bo0) with h2 | ⟨h2, _⟩
          · exact absurd (hP.old_bo _ _ h2) (Nat.lt_irrefl _)
          · exact Or.inr h2
    · rw [ite_eq_right e] at hx'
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
    (hr : ∀ r ∈ allRegs b, K (WFact.use R r))
    (hpar : ∀ r ∈ b.par, P.Par r ∨ ∀ R', K (WFact.use R' r) := by intro r hr; cases hr) :
    Wlk P K (emir R b : CM TM Unit) (fun _ _ => False) := by
  intro π g a g' hW hK h
  have h' : some ((), if g.drop then g else ({ g with blocks := HoonMap.put g.blocks R b } : Gen TM)) =
      some (a, g') := h
  rw [ite_eq_right (by rw [hW.nodrop]; exact Bool.false_ne_true)] at h'
  cases h'
  have hRl := hP.own_lt R hR
  have hπR := hW.idp R hRl
  refine ⟨π, fun _ _ => rfl, Nat.le_refl _, Nat.le_refl _,
    ⟨hW.bo, hW.re, hW.nodrop, hW.cond, hW.tags, hW.idp, fun x b' hx => ?_, fun x b' hx => ?_⟩,
    fun f hf => hf.elim⟩
  · have hx' : HoonMap.get (HoonMap.put g.blocks R b) x = some b' := hx
    rw [HoonMap.get_put] at hx'
    by_cases e : x = R
    · rw [ite_eq_left e] at hx'
      cases hx'
      subst e
      refine ⟨Nat.lt_of_lt_of_le hRl hW.bo, Or.inr ⟨by rw [hπR]; exact hR, fun t ht' => ?_, fun r hr' => ?_,
        fun r hr' => ?_⟩⟩
      · obtain ⟨h1, h2⟩ := hK _ (ht t ht')
        refine ⟨h1, ?_⟩
        rw [hπR]
        rcases h2 with ⟨a1, a2⟩ | h2
        · exact Or.inl ⟨a1, a2, Or.inl hRl⟩
        · exact Or.inr h2
      · rw [hπR]
        rcases hK _ (hr r hr') with h1 | ⟨h2, h3⟩
        · exact ⟨Nat.lt_of_lt_of_le (hP.old_lt x r h1) hW.re, Or.inl h1⟩
        · exact ⟨h3, Or.inr h2⟩
      · rcases hpar r hr' with h1 | h1
        · exact Or.inl h1
        · rcases hK _ (h1 P.bo0) with h2 | ⟨h2, _⟩
          · exact absurd (hP.old_bo _ _ h2) (Nat.lt_irrefl _)
          · exact Or.inr h2
    · rw [ite_eq_right e] at hx'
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
      Wlk P (fun x => K x ∨ ((∃ t ∈ finTargets b.fin, x = WFact.lab R t) ∨
        ∃ r ∈ useRegs b, x = WFact.use R r)) (f b) Q) :
    Wlk P K (blobAt R >>= f) Q := by
  intro π g b g' hW hK h
  have h' : (Comp.blobAt R g).bind (fun p => f p.1 p.2) = some (b, g') := h
  unfold Comp.blobAt at h'
  cases hb : HoonMap.get g.blocks R with
  | none => simp [hb] at h'
  | some b0 =>
    simp only [hb, Option.map_some, Option.bind_some] at h'
    obtain ⟨F1, F2⟩ := read_facts hP hW hR hb
    refine hf b0 π g b g' hW (fun x hx => ?_) h'
    rcases hx with hx | ⟨t, ht, rfl⟩ | ⟨r, hr, rfl⟩
    · exact hK x hx
    · exact F1 t ht
    · exact F2 r hr

/-- `+hop-of` of the block of the owner `R`, then the rest. -/
theorem Wlk.hopOf (hP : P.OK) (R : Nat) (hR : P.Own R) (body : Bool) {β : Type} {f : Blob × Jmp → CM TM β}
    {Q : β → WFact → Prop}
    (hf : ∀ p : Blob × Jmp, p.1.par = [] → p.1.fin = Termin.hop p.2 → p.2.args = [] →
      Wlk P (fun x => K x ∨ ((∃ t ∈ finTargets p.1.fin, x = WFact.lab R t) ∨
        ∃ r ∈ useRegs p.1, x = WFact.use R r)) (f p) Q) :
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
            refine hf (b0, t) hpar.1 hfin hargs π g b g' hW (fun x hx => ?_) h'
            rcases hx with hx | ⟨t', ht', rfl⟩ | ⟨r, hr, rfl⟩
            · exact hK x hx
            · exact F1 t' ht'
            · exact F2 r hr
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
    (hf : ∀ a, S a → Wlk P (fun x => K x ∨ ∃ R r, x = WFact.use R r ∧ F a r) (f a) Q) :
    Wlk P K (m >>= f) Q := by
  intro π g b g' hW hK h
  obtain ⟨a, g1, e1, e2⟩ := bindC_some h
  obtain ⟨h1, h2, h3, h4⟩ := hm g a g1 e1
  have eo : g1.bo = g.bo := by rw [h1]
  have W1 := hW.re_only h1 h2
  obtain ⟨π2, a2, b2, r2, W2, q2⟩ := hf a h3 π g1 b g' W1 (fun x hx => by
    rcases hx with hx | ⟨R, r, rfl, hr⟩
    · exact (hK x hx).mono (by rw [eo]; exact Nat.le_refl _) h2 (fun _ _ => rfl)
    · obtain ⟨c1, c2⟩ := h4 r hr
      exact Or.inr ⟨Nat.le_trans hW.re c1, c2⟩) e2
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
    · rw [ite_eq_left htop] at hk
      have hk' := Option.some.inj hk
      cases hk'
      refine ⟨rfl, Nat.le_refl _, hgot, fun p hp => (by cases hp), fun t ht => ?_⟩
      rw [List.mem_singleton.1 ht]; exact ⟨hs, hN⟩
    · rw [ite_eq_right htop] at hk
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
    · rw [ite_eq_left htop] at hk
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
    · rw [ite_eq_right htop] at hk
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
    · rw [ite_eq_left htop] at hk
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
    · rw [ite_eq_right htop] at hk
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
are registers of `tom` (`T`), registers of the need (`N`), or made by it; a walk reads a register of `tom` and
writes a register made by it. -/
theorem softConsM_cls (T N : Nat → Prop) (tom : List (Nat × Nat)) (hT : ∀ p ∈ tom, T p.2) :
    ∀ (ned : Need) (axe : Nat) (k : Sock) (g g' : Gen TM) (wal : List SoftWalk) (kon : List Pole) (rub : Nat)
      (lo : Nat),
      softConsM tom ned axe k g = some ((wal, kon, rub), g') → (∀ r ∈ flattenNeed ned, N r) → lo ≤ g.re →
      g' = { g with re := g'.re } ∧ g.re ≤ g'.re ∧ (T rub ∨ N rub ∨ (lo ≤ rub ∧ rub < g'.re)) ∧
      (∀ p ∈ kon, ∀ x ∈ Opt.poleRegs p, T x ∨ N x ∨ (lo ≤ x ∧ x < g'.re)) ∧
      ∀ j ∈ wal, T j.1 ∧ lo ≤ j.2.2.2 ∧ j.2.2.2 < g'.re
  | ned, axe, k, g, g', wal, kon, rub, lo, hk, hn, hlo => by
    cases hl : tom.lookup axe with
    | some r' =>
      rw [softConsM.eq_def] at hk; simp only [hl] at hk
      split at hk
      · obtain ⟨res, g1, e1, hk⟩ := bindC_some hk
        have e1' : some (g.re, ({ g with re := g.re + 1 } : Gen TM)) = some (res, g1) := e1
        cases e1'
        have hk' := Option.some.inj hk
        cases hk'
        exact ⟨rfl, Nat.le_succ _, Or.inr (Or.inr ⟨hlo, Nat.lt_succ_self _⟩), (fun p hp => by cases hp),
          fun j hj => by
            rw [List.mem_singleton.1 hj]
            exact ⟨hT _ (lookup_mem_pair hl), hlo, Nat.lt_succ_self _⟩⟩
      · have hk' := Option.some.inj hk
        cases hk'
        exact ⟨rfl, Nat.le_refl _, Or.inl (hT _ (lookup_mem_pair hl)), (fun p hp => by cases hp),
          fun j hj => by cases hj⟩
    | none =>
      cases ned with
      | this r =>
        rw [softConsM.eq_def] at hk; simp only [hl] at hk
        have hk' := Option.some.inj hk
        cases hk'
        exact ⟨rfl, Nat.le_refl _, Or.inr (Or.inl (hn rub (by simp [flattenNeed]))), (fun p hp => by cases hp),
          fun j hj => by cases hj⟩
      | both r h t =>
        rw [softConsM.eq_def] at hk; simp only [hl] at hk
        have hk' := Option.some.inj hk
        cases hk'
        exact ⟨rfl, Nat.le_refl _, Or.inr (Or.inl (hn rub (by simp [flattenNeed]))), (fun p hp => by cases hp),
          fun j hj => by cases hj⟩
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
          refine ⟨rfl, Nat.le_succ _, Or.inr (Or.inr ⟨hlo, Nat.lt_succ_self _⟩), fun p hp x hx => ?_,
            fun j hj => by cases hj⟩
          simp only [List.mem_singleton] at hp
          subst hp
          simp only [Opt.poleRegs, List.mem_singleton] at hx
          subst hx
          exact Or.inr (Or.inr ⟨hlo, Nat.lt_succ_self _⟩)
      | pair h t =>
        rw [softConsM.eq_def] at hk; simp only [hl] at hk
        obtain ⟨⟨wh, oh, rh⟩, g1, e1, hk⟩ := bindC_some hk
        obtain ⟨⟨wt, ot, rt⟩, g2, e2, hk⟩ := bindC_some hk
        obtain ⟨r, g3, e3, hk⟩ := bindC_some hk
        have e3' : some (g2.re, ({ g2 with re := g2.re + 1 } : Gen TM)) = some (r, g3) := e3
        cases e3'
        have hk' := Option.some.inj hk
        cases hk'
        obtain ⟨q1, l1, r1, p1, w1⟩ := softConsM_cls T N tom hT h _ _ g g1 wh oh rh lo e1
          (fun r hr => hn r (by simp [flattenNeed, hr])) hlo
        obtain ⟨q2, l2, r2, p2, w2⟩ := softConsM_cls T N tom hT t _ _ g1 g2 wt ot rt lo e2
          (fun r hr => hn r (by simp [flattenNeed, hr])) (Nat.le_trans hlo l1)
        have up : ∀ {x : Nat} {n : Nat}, n ≤ g2.re → (T x ∨ N x ∨ (lo ≤ x ∧ x < n)) →
            (T x ∨ N x ∨ (lo ≤ x ∧ x < g2.re + 1)) := fun hn' h =>
          h.imp id (fun h => h.imp id fun h => ⟨h.1, by omega⟩)
        refine ⟨gen_re_trans (gen_re_trans q1 q2) rfl, by show g.re ≤ g2.re + 1; omega,
          Or.inr (Or.inr ⟨by omega, Nat.lt_succ_self _⟩), fun p hp x hx => ?_, fun j hj => ?_⟩
        · simp only [List.mem_append, List.mem_singleton] at hp
          rcases hp with (hp | hp) | hp
          · exact up l2 (p1 p hp x hx)
          · exact up (Nat.le_refl _) (p2 p hp x hx)
          · subst hp
            simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl
            · exact up l2 r1
            · exact up (Nat.le_refl _) r2
            · exact Or.inr (Or.inr ⟨by omega, Nat.lt_succ_self _⟩)
        · rcases List.mem_append.1 hj with hj | hj
          · obtain ⟨a, b, c⟩ := w1 j hj
            exact ⟨a, b, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le c l2)⟩
          · obtain ⟨a, b, c⟩ := w2 j hj
            exact ⟨a, b, Nat.lt_succ_of_lt c⟩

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

/-! ## 4. The functions of the text of `+soft-emit` -/

/-- A fact of the context of a walk, among the facts known. -/
syntax "ctx_tac" : tactic
macro_rules
  | `(tactic| ctx_tac) => `(tactic| first
      | assumption
      | exact Or.inr rfl
      | exact Or.inr (Or.inl rfl)
      | exact Or.inr (Or.inr rfl)
      | exact Or.inr ⟨_, rfl⟩
      | exact Or.inr (Or.inr ⟨_, rfl⟩)
      | exact Or.inr ⟨_, _, rfl, rfl⟩
      | exact Or.inr ⟨_, _, rfl, by assumption⟩
      | exact Or.inr (Or.inl ⟨_, by assumption, rfl⟩)
      | exact Or.inr (Or.inr ⟨_, by assumption, rfl⟩)
      | (refine Or.inl ?_; ctx_tac))

/-- The targets of a terminator are targets the owner may jump to, from the facts known. -/
macro "tgt_wk" : tactic => `(tactic|
  (intro t ht; simp [finTargets, jmp0] at ht <;>
    first | (subst ht; ctx_tac) | (rcases ht with h1 | h1 <;> (subst h1; ctx_tac))))

theorem allRegs_of {Pr : Nat → Prop} (b : Blob) (h1 : ∀ r ∈ b.par, Pr r)
    (h2 : ∀ p ∈ b.body, ∀ r ∈ Opt.poleRegs p, Pr r) (h3 : ∀ r ∈ Opt.finRegs b.fin, Pr r) :
    ∀ r ∈ allRegs b, Pr r := by
  intro r hr
  unfold allRegs useRegs at hr
  rcases List.mem_append.1 hr with h | h
  · exact h1 r h
  · rcases List.mem_append.1 h with h | h
    · obtain ⟨p, hp, hrp⟩ := List.mem_flatMap.1 h
      exact h2 p hp r hrp
    · exact h3 r h

theorem mem_const_args {l : List Nat} {z x : Nat} (h : x ∈ (l.map fun _ => some z).filterMap id) : x = z := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    simp only [List.map_cons, List.filterMap_cons, id] at h
    rcases List.mem_cons.1 h with h | h
    · exact h
    · exact ih h

theorem mem_some_args {l : List Nat} {x : Nat} (h : x ∈ (l.map some).filterMap id) : x ∈ l := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    simp only [List.map_cons, List.filterMap_cons, id] at h
    rcases List.mem_cons.1 h with h | h
    · rw [h]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem finRegs_jumpOpR_some (b : Bell) (rin : Option Ring) (s : Nat) :
    Opt.finRegs (jumpOpR b rin (some s) []) = [s] := by
  cases rin <;> rfl

theorem poleRegs_callP (b : Bell) (rin : Option Ring) (key : Option Noun) (v : List Nat) (d : Nat) :
    ∀ r ∈ Opt.poleRegs (match key with
      | some k => Pole.cam b v d k
      | Option.none => callOpR b rin Option.none Option.none v d), r = d ∨ r ∈ v := by
  intro r hr
  cases key with
  | some k => simpa [Opt.poleRegs] using hr
  | none => cases rin <;> simpa [callOpR, Opt.poleRegs] using hr

theorem poleRegs_callS (b : Bell) (rin : Option Ring) (key : Option Noun) (s d : Nat) :
    ∀ r ∈ Opt.poleRegs (match key with
      | some k => Pole.csm b s d k
      | Option.none => callOpR b rin Option.none (some s) [] d), r = s ∨ r = d := by
  intro r hr
  cases key with
  | some k => simpa [Opt.poleRegs] using hr
  | none => cases rin <;> simpa [callOpR, Opt.poleRegs] using hr

theorem monoTryLoop_wk (hP : P.OK) (R : Nat) (hR : P.Own R) : ∀ (ned : Need) (K : WFact → Prop) (fail r o : Nat),
    K (WFact.lab R fail) → K (WFact.lab R o) → (∀ x ∈ flattenNeed ned, K (WFact.use R x)) →
    K (WFact.use R r) →
    Wlk P K (monoTryLoop fail ned r o : CM TM Nat) (fun a f => f = WFact.lab R a) := by
  intro ned
  induction ned with
  | none =>
    intro K fail r o hf ho hn hr; unfold Comp.monoTryLoop
    exact Wlk.pure _ (fun f h => h ▸ ho)
  | lax _ _ _ _ => intro K fail r o hf ho hn hr; unfold Comp.monoTryLoop; exact Wlk.crash
  | this rn =>
    intro K fail r o hf ho hn hr; unfold Comp.monoTryLoop
    split
    · exact Wlk.crash
    · refine (Wlk.emit hP R hR _ (by tgt_wk) ?_).post (fun a f h => Or.inr h)
      refine allRegs_of _ (fun x hx => by cases hx) (fun p hp x hx => ?_) (fun x hx => by cases hx)
      rw [List.mem_singleton.1 hp] at hx
      simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hr
      · exact hn _ (by simp [flattenNeed])
  | pair h t ihh iht =>
    intro K fail r o hf ho hn hr; unfold Comp.monoTryLoop
    refine Wlk.bindR ReSpec.re (fun rt _ => ?_)
    refine Wlk.bindR ReSpec.re (fun rh _ => ?_)
    refine Wlk.bind (iht _ fail rt o (by ctx_tac) (by ctx_tac)
      (fun x hx => by have := hn x (by simp [flattenNeed, hx]); ctx_tac) (by ctx_tac)) (fun ot => ?_)
    refine Wlk.bind (ihh _ fail rh ot (by ctx_tac) (by ctx_tac)
      (fun x hx => by have := hn x (by simp [flattenNeed, hx]); ctx_tac) (by ctx_tac)) (fun oh => ?_)
    refine Wlk.bind (Wlk.emit hP R hR _ (by tgt_wk) ?_) (fun os => ?_)
    · refine allRegs_of _ (fun x hx => by cases hx) (fun p hp x hx => ?_) (fun x hx => by cases hx)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;>
        (simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hx
         rcases hx with rfl | rfl <;> ctx_tac)
    · refine (Wlk.emit hP R hR _ (by tgt_wk) ?_).post (fun a f h => Or.inr h)
      refine allRegs_of _ (fun x hx => by cases hx) (fun p hp => by cases hp) (fun x hx => ?_)
      simp [Opt.finRegs, Opt.jmpRegs, jmp0] at hx
      subst hx; ctx_tac
  | both rn h t ihh iht =>
    intro K fail r o hf ho hn hr; unfold Comp.monoTryLoop
    refine Wlk.bindR ReSpec.re (fun rt _ => ?_)
    refine Wlk.bindR ReSpec.re (fun rh _ => ?_)
    refine Wlk.bind (iht _ fail rt o (by ctx_tac) (by ctx_tac)
      (fun x hx => by have := hn x (by simp [flattenNeed, hx]); ctx_tac) (by ctx_tac)) (fun ot => ?_)
    refine Wlk.bind (ihh _ fail rh ot (by ctx_tac) (by ctx_tac)
      (fun x hx => by have := hn x (by simp [flattenNeed, hx]); ctx_tac) (by ctx_tac)) (fun oh => ?_)
    split
    · exact Wlk.crash
    · refine Wlk.bind (Wlk.emit hP R hR _ (by tgt_wk) ?_) (fun os => ?_)
      · have hrn := hn rn (by simp [flattenNeed])
        refine allRegs_of _ (fun x hx => by cases hx) (fun p hp x hx => ?_) (fun x hx => by cases hx)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl <;>
          (simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hx
           rcases hx with rfl | rfl <;> ctx_tac)
      · refine (Wlk.emit hP R hR _ (by tgt_wk) ?_).post (fun a f h => Or.inr h)
        refine allRegs_of _ (fun x hx => by cases hx) (fun p hp => by cases hp) (fun x hx => ?_)
        simp [Opt.finRegs, Opt.jmpRegs, jmp0] at hx
        subst hx; ctx_tac

theorem softTry_wk (hP : P.OK) (R : Nat) (hR : P.Own R) (K : WFact → Prop) (src : Nat) (ned : Need)
    (pre f nxt : Nat) (hn : K (WFact.lab R nxt)) (hned : ∀ x ∈ flattenNeed ned, K (WFact.use R x))
    (hs : K (WFact.use R src)) (hp : K (WFact.use R pre)) (hf : K (WFact.use R f))
    (hnedP : ∀ x ∈ flattenNeed ned, P.Par x) (hfP : ∀ R', K (WFact.use R' f)) :
    Wlk P K (softTry src ned pre f nxt : CM TM Nat) (fun a x => x = WFact.lab R a) := by
  unfold Comp.softTry
  refine Wlk.bind (Wlk.emit hP R hR _ (by tgt_wk) ?_ ?_) (fun merge => ?_)
  · refine allRegs_of _ (fun x hx => ?_) (fun p hp => by cases hp) (fun x hx => ?_)
    · rcases List.mem_append.1 hx with h | h
      · exact hned x h
      · rw [List.mem_singleton.1 h]; exact hf
    · simp [Opt.finRegs, Opt.jmpRegs, jmp0] at hx
  · intro x hx
    rcases List.mem_append.1 hx with h | h
    · exact Or.inl (hnedP x h)
    · rw [List.mem_singleton.1 h]; exact Or.inr hfP
  refine Wlk.bindR (ReSpec.alloc _) (fun tem _ => ?_)
  refine Wlk.bind (Wlk.emit hP R hR _ (by tgt_wk) ?_) (fun good => ?_)
  · refine allRegs_of _ (fun x hx => by cases hx) (fun p hp => by cases hp) (fun x hx => ?_)
    have hx' : x ∈ ((flattenNeed tem).map some ++ [some pre]).filterMap id := hx
    rw [List.filterMap_append] at hx'
    rcases List.mem_append.1 hx' with h | h
    · have := mem_some_args h; ctx_tac
    · simp at h; subst h; ctx_tac
  refine Wlk.bindR ReSpec.re (fun zero _ => ?_)
  refine Wlk.bindR ReSpec.re (fun one _ => ?_)
  refine Wlk.bind (Wlk.emit hP R hR _ (by tgt_wk) ?_) (fun bad => ?_)
  · refine allRegs_of _ (fun x hx => by cases hx) (fun p hp x hx => ?_) (fun x hx => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;>
        (simp only [Opt.poleRegs, List.mem_singleton] at hx
         subst hx; ctx_tac)
    · have hx' : x ∈ ((flattenNeed ned).map (fun _ => some zero) ++ [some one]).filterMap id := hx
      rw [List.filterMap_append] at hx'
      rcases List.mem_append.1 hx' with h | h
      · rw [mem_const_args h]; ctx_tac
      · simp at h; subst h; ctx_tac
  exact monoTryLoop_wk hP R hR tem _ bad src good (by ctx_tac) (by ctx_tac) (fun x hx => by ctx_tac) (by ctx_tac)

theorem softFlagLoop_wk (hP : P.OK) (R : Nat) (hR : P.Own R) (f0 : Nat) :
    ∀ (tops : List (Nat × Nat × Need)) (K : WFact → Prop) (fla : List Nat) (nxt : Nat), K (WFact.lab R nxt) →
    (∀ q ∈ tops, K (WFact.use R q.2.1) ∧ ∀ x ∈ flattenNeed q.2.2, K (WFact.use R x)) →
    (∀ q ∈ tops, ∀ x ∈ flattenNeed q.2.2, P.Par x) →
    (∀ x ∈ fla, ∀ R', K (WFact.use R' x)) → (∀ R', K (WFact.use R' f0)) →
    Wlk P K (softFlagLoop f0 tops fla nxt : CM TM (Nat × Nat))
      (fun p x => x = WFact.lab R p.1 ∨ ∃ R', x = WFact.use R' p.2) := by
  intro tops
  induction tops with
  | nil =>
    intro K fla nxt hn _ _ _ h0; unfold Comp.softFlagLoop
    exact Wlk.pure _ (fun f h => by
      rcases h with rfl | ⟨R', rfl⟩
      · exact hn
      · exact h0 R')
  | cons q tops ih =>
    intro K fla nxt hn ht htP hfl h0
    obtain ⟨a, r, ned⟩ := q
    cases fla with
    | nil => unfold Comp.softFlagLoop; exact Wlk.crash
    | cons fl fla =>
      unfold Comp.softFlagLoop
      have hq := ht (a, r, ned) List.mem_cons_self
      refine Wlk.bind (softTry_wk hP R hR K r ned _ fl nxt hn hq.2 hq.1 (by
        cases fla with
        | nil => exact h0 R
        | cons p _ => exact hfl p (by simp) R) (hfl fl (by simp) R)
        (htP (a, r, ned) List.mem_cons_self) (hfl fl (by simp))) (fun n => ?_)
      refine Wlk.bind (ih _ fla n (by ctx_tac)
        (fun q' hq' => ⟨by have := (ht q' (List.mem_cons_of_mem _ hq')).1; ctx_tac,
          fun x hx => by have := (ht q' (List.mem_cons_of_mem _ hq')).2 x hx; ctx_tac⟩)
        (fun q' hq' => htP q' (List.mem_cons_of_mem _ hq'))
        (fun x hx R' => by have := hfl x (List.mem_cons_of_mem _ hx) R'; ctx_tac)
        (fun R' => by have := h0 R'; ctx_tac)) (fun p => ?_)
      obtain ⟨fir, x⟩ := p
      exact Wlk.pure _ (fun f h => by
        rcases h with rfl | ⟨R', rfl⟩
        · ctx_tac
        · have := hfl fl (by simp) R'; ctx_tac)

theorem softFlag_wk (hP : P.OK) (K : WFact → Prop) (s : SoftCall) (ops : List Pole)
    (tries : List (Nat × Nat × Need)) (ht lt : Jmp) (fail : Nat)
    (hh : P.Own s.head) (hl : P.Own s.last) (hlt : lt.args = [])
    (h1 : K (WFact.lab s.head ht.there)) (h2 : K (WFact.lab s.last lt.there)) (h3 : K (WFact.lab s.last fail))
    (hops : ∀ p ∈ ops, ∀ r ∈ Opt.poleRegs p, K (WFact.use s.head r))
    (htr : ∀ q ∈ tries, K (WFact.use s.head q.2.1) ∧ ∀ x ∈ flattenNeed q.2.2, K (WFact.use s.head x))
    (htrP : ∀ q ∈ tries, ∀ x ∈ flattenNeed q.2.2, P.Par x) :
    Wlk P K (softFlag s ops tries ht lt fail : CM TM Nat) (fun f x => ∃ R', x = WFact.use R' f) := by
  unfold Comp.softFlag
  refine Wlk.bindR ReSpec.re (fun f0 _ => ?_)
  refine Wlk.bindR (ReSpec.reN _) (fun fla _ => ?_)
  refine Wlk.bind (softFlagLoop_wk hP s.head hh f0 _ _ _ _ (by ctx_tac)
    (fun q hq => ⟨by have := (htr q (List.mem_reverse.1 hq)).1; ctx_tac,
      fun x hx => by have := (htr q (List.mem_reverse.1 hq)).2 x hx; ctx_tac⟩)
    (fun q hq => htrP q (List.mem_reverse.1 hq))
    (fun x hx R' => by have hx' := List.mem_reverse.1 hx; ctx_tac) (fun R' => by ctx_tac)) (fun p => ?_)
  obtain ⟨first, f⟩ := p
  refine Wlk.bind (Wlk.emir hP _ hh _ (by tgt_wk) ?_) (fun _ => ?_)
  · refine allRegs_of _ (fun x hx => by cases hx) (fun p hp x hx => ?_) (fun x hx => ?_)
    · rcases List.mem_append.1 hp with h | h
      · have := hops p h x hx; ctx_tac
      · rw [List.mem_singleton.1 h] at hx
        simp only [Opt.poleRegs, List.mem_singleton] at hx
        subst hx; ctx_tac
    · simp [Opt.finRegs, Opt.jmpRegs, jmp0] at hx
  refine Wlk.bind (Wlk.emir hP _ hl _ (by tgt_wk) ?_) (fun _ => ?_)
  · refine allRegs_of _ (fun x hx => by cases hx) (fun p hp => by cases hp) (fun x hx => ?_)
    simp [Opt.finRegs, Opt.jmpRegs, jmp0, hlt] at hx
    subst hx; ctx_tac
  exact Wlk.pure _ (fun x h => by
    obtain ⟨R', rfl⟩ := h
    ctx_tac)

/-- The facts known, under a name. -/
theorem Wlk.gen {α : Type} {m : CM TM α} {Q : α → WFact → Prop}
    (h : ∀ K' : WFact → Prop, (∀ f, K f → K' f) → Wlk P K' m Q) : Wlk P K m Q := h K (fun _ h => h)

/-- `re` where the flag is set, else the register given. -/
theorem ReSpec.reIf (c : Bool) (x : Nat) :
    ReSpec (if c = true then Comp.re else pure x : CM TM Nat) (fun a r => c = true ∧ r = a) (fun a => c = false → a = x) := by
  intro g a g' h
  cases c with
  | true =>
    have h' : some (g.re, ({ g with re := g.re + 1 } : Gen TM)) = some (a, g') := h
    cases h'
    exact ⟨rfl, Nat.le_succ _, (fun h => by cases h),
      fun r hr => by obtain ⟨_, rfl⟩ := hr; exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩⟩
  | false =>
    have h' : some (x, g) = some (a, g') := h
    cases h'
    exact ⟨rfl, Nat.le_refl _, fun _ => rfl, fun r hr => by cases hr.1⟩

/-- **`+soft-walk-emit` with an owner**: every block of a walk has the owner `R`, who may jump to `nxt` and name
`src` and `res`; the block the walk answers is a target `R` may jump to. -/
theorem softWalkM_wk (hP : P.OK) (R : Nat) (hR : P.Own R) :
    ∀ (ned : Need) (K : WFact → Prop) (src : Nat) (k : Sock) (res nxt : Nat),
    K (WFact.lab R nxt) → K (WFact.use R src) → K (WFact.use R res) → (∀ R', K (WFact.use R' res)) →
    Wlk P K (softWalkM src ned k res nxt : CM TM Nat) (fun a f => f = WFact.lab R a) := by
  intro ned
  induction ned with
  | none =>
    intro K src k res nxt hn hs hr hrP; unfold Comp.softWalkM
    split
    · exact Wlk.pure _ (fun f h => h ▸ hn)
    · split
      · split
        · refine (Wlk.emit hP R hR _ (by tgt_wk) ?_).post (fun a f h => Or.inr h)
          refine allRegs_of _ (fun x hx => by cases hx) (fun p hp x hx => ?_) (fun x hx => ?_)
          · rw [List.mem_singleton.1 hp] at hx
            simp only [Opt.poleRegs, List.mem_singleton] at hx
            subst hx; exact hr
          · simp [Opt.finRegs, Opt.jmpRegs, jmp0] at hx
        · exact Wlk.crash
      · rename_i heq; cases heq
      · rename_i hx _; exact (hx rfl).elim
  | lax _ _ _ _ =>
    intro K src k res nxt hn hs hr hrP; unfold Comp.softWalkM
    split
    · exact Wlk.pure _ (fun f h => h ▸ hn)
    · split
      · rename_i heq; cases heq
      · rename_i heq; cases heq
      · exact Wlk.crash
  | this r =>
    intro K src k res nxt hn hs hr hrP; unfold Comp.softWalkM
    split
    · exact Wlk.pure _ (fun f h => h ▸ hn)
    · split
      · rename_i heq; cases heq
      · rename_i heq; cases heq
      · exact Wlk.crash
  | both r h t _ _ =>
    intro K src k res nxt hn hs hr hrP; unfold Comp.softWalkM
    split
    · exact Wlk.pure _ (fun f h => h ▸ hn)
    · split
      · rename_i heq; cases heq
      · rename_i heq; cases heq
      · exact Wlk.crash
  | pair h t ihh iht =>
    intro K src k res nxt hn hs hr hrP; unfold Comp.softWalkM
    split
    · exact Wlk.pure _ (fun f h => h ▸ hn)
    · split
      · rename_i heq; cases heq
      · rename_i h' t' heq
        cases heq
        refine Wlk.bind (Wlk.emit hP R hR _ (by tgt_wk) ?_ ?_) (fun mer => ?_)
        · refine allRegs_of _ (fun x hx => ?_) (fun p hp => by cases hp) (fun x hx => ?_)
          · rw [List.mem_singleton.1 hx]; exact hr
          · simp [Opt.finRegs, Opt.jmpRegs, jmp0] at hx
        · intro x hx
          rw [List.mem_singleton.1 hx]; exact Or.inr hrP
        refine Wlk.bind (Wlk.emit hP R hR _ (by tgt_wk) ?_) (fun atm => ?_)
        · refine allRegs_of _ (fun x hx => by cases hx) (fun p hp => by cases hp) (fun x hx => ?_)
          simp [Opt.finRegs, Opt.jmpRegs] at hx
          subst hx; ctx_tac
        refine Wlk.bindR ReSpec.re (fun rh _ => ?_)
        refine Wlk.bindR ReSpec.re (fun rt _ => ?_)
        refine Wlk.bindR (ReSpec.reIf _ _) (fun ph hph => ?_)
        refine Wlk.bindR (ReSpec.reIf _ _) (fun pt hpt => ?_)
        refine Wlk.bindR ReSpec.re (fun c _ => ?_)
        refine Wlk.gen (fun K1 hK1 => ?_)
        have hn1 : K1 (WFact.lab R nxt) := hK1 _ (by ctx_tac)
        have hs1 : K1 (WFact.use R src) := hK1 _ (by ctx_tac)
        have hmer : K1 (WFact.lab R mer) := hK1 _ (by ctx_tac)
        have hatm : K1 (WFact.lab R atm) := hK1 _ (by ctx_tac)
        have hrh : K1 (WFact.use R rh) := hK1 _ (by ctx_tac)
        have hrt : K1 (WFact.use R rt) := hK1 _ (by ctx_tac)
        have hc : K1 (WFact.use R c) := hK1 _ (by ctx_tac)
        have hphK : K1 (WFact.use R ph) := by
          cases hb : needHasNone h with
          | true => exact hK1 _ (Or.inl (Or.inl (Or.inr ⟨_, _, rfl, hb, rfl⟩)))
          | false => rw [hph hb]; exact hrh
        have hptK : K1 (WFact.use R pt) := by
          cases hb : needHasNone t with
          | true => exact hK1 _ (Or.inl (Or.inr ⟨_, _, rfl, hb, rfl⟩))
          | false => rw [hpt hb]; exact hrt
        have hrhA : ∀ R', K1 (WFact.use R' rh) := fun R' => hK1 _ (by ctx_tac)
        have hrtA : ∀ R', K1 (WFact.use R' rt) := fun R' => hK1 _ (by ctx_tac)
        have hphA : ∀ R', K1 (WFact.use R' ph) := fun R' => by
          cases hb : needHasNone h with
          | true => exact hK1 _ (Or.inl (Or.inl (Or.inr ⟨_, _, rfl, hb, rfl⟩)))
          | false => rw [hph hb]; exact hrhA R'
        have hptA : ∀ R', K1 (WFact.use R' pt) := fun R' => by
          cases hb : needHasNone t with
          | true => exact hK1 _ (Or.inl (Or.inr ⟨_, _, rfl, hb, rfl⟩))
          | false => rw [hpt hb]; exact hrtA R'
        refine Wlk.bind (Wlk.emit hP R hR _ (by tgt_wk) ?_) (fun con => ?_)
        · refine allRegs_of _ (fun x hx => by cases hx) (fun p hp x hx => ?_) (fun x hx => ?_)
          · rw [List.mem_singleton.1 hp] at hx
            simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
          · simp [Opt.finRegs, Opt.jmpRegs] at hx
            subst hx; exact hc
        refine Wlk.bind (iht _ rt _ pt con (by ctx_tac) (by ctx_tac) (by ctx_tac)
          (fun R' => by have := hptA R'; ctx_tac)) (fun wt => ?_)
        refine Wlk.bind (ihh _ rh _ ph wt (by ctx_tac) (by ctx_tac) (by ctx_tac)
          (fun R' => by have := hphA R'; ctx_tac)) (fun wh => ?_)
        refine Wlk.bind (Wlk.emit hP R hR _ (by tgt_wk) ?_) (fun cel => ?_)
        · refine allRegs_of _ (fun x hx => by cases hx) (fun p hp x hx => ?_) (fun x hx => ?_)
          · rcases List.mem_append.1 hp with hp | hp
            · rw [mem_ite_single hp] at hx
              simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl <;> ctx_tac
            · rw [mem_ite_single hp] at hx
              simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl <;> ctx_tac
          · simp [Opt.finRegs, Opt.jmpRegs, jmp0] at hx
        refine (Wlk.emit hP R hR _ (by tgt_wk) ?_).post (fun a f h => Or.inr h)
        refine allRegs_of _ (fun x hx => by cases hx) (fun p hp => by cases hp) (fun x hx => ?_)
        simp [Opt.finRegs, Opt.jmpRegs, jmp0] at hx
        subst hx; ctx_tac
      · rename_i hx; exact (hx _ _ rfl).elim

/-- **`+soft-walks` with an owner.** -/
theorem softWalksM_wk (hP : P.OK) (R : Nat) (hR : P.Own R) :
    ∀ (wal : List SoftWalk) (K : WFact → Prop) (nxt : Nat), K (WFact.lab R nxt) →
    (∀ j ∈ wal, K (WFact.use R j.1) ∧ K (WFact.use R j.2.2.2)) →
    (∀ j ∈ wal, ∀ R', K (WFact.use R' j.2.2.2)) →
    Wlk P K (softWalksM wal nxt : CM TM Nat) (fun a f => f = WFact.lab R a) := by
  intro wal
  induction wal with
  | nil =>
    intro K nxt hn _ _
    exact Wlk.pure _ (fun f h => h ▸ hn)
  | cons j wal ih =>
    intro K nxt hn hw hwP
    show Wlk P K (List.foldrM (fun (j : SoftWalk) n => Comp.softWalkM j.1 j.2.1 j.2.2.1 j.2.2.2 n) nxt (j :: wal)) _
    rw [List.foldrM_cons]
    refine Wlk.bind (ih K nxt hn (fun j' hj' => hw j' (List.mem_cons_of_mem _ hj'))
      (fun j' hj' => hwP j' (List.mem_cons_of_mem _ hj'))) (fun n => ?_)
    exact softWalkM_wk hP R hR _ _ _ _ _ _ (Or.inr rfl) (Or.inl (hw j List.mem_cons_self).1)
      (Or.inl (hw j List.mem_cons_self).2) (fun R' => Or.inl (hwP j List.mem_cons_self R'))

theorem softEmitMean_wk (hP : P.OK) (K : WFact → Prop) (aux : Option Noun) (out last : Nat)
    (flag : Nat → CM TM Nat) (wal : List SoftWalk) (kon : List Pole) (rub : Nat)
    (hla : P.Own last) (hout : out < P.bo0) (hlo : P.OP last out)
    (hkon : ∀ p ∈ kon, ∀ r ∈ Opt.poleRegs p, K (WFact.use last r)) (hrub : K (WFact.use last rub))
    (hwal : ∀ j ∈ wal, K (WFact.use last j.1) ∧ K (WFact.use last j.2.2.2))
    (hwalP : ∀ j ∈ wal, ∀ R', K (WFact.use R' j.2.2.2))
    (hflag : ∀ fail K', (∀ x, K x → K' x) → K' (WFact.lab last fail) →
      Wlk P K' (flag fail) (fun f x => ∃ R', x = WFact.use R' f)) :
    Wlk P K (softEmitMean aux out flag wal kon rub : CM TM Unit) (fun _ _ => False) := by
  unfold Comp.softEmitMean
  split
  · exact Wlk.crash
  · rename_i body
    refine Wlk.know_old last out hout hlo ?_
    refine Wlk.bind (Wlk.emit hP last hla _ (by tgt_wk) ?_) (fun fail0 => ?_)
    · refine allRegs_of _ (fun x hx => by cases hx) (fun p hp x hx => ?_) (fun x hx => ?_)
      · rcases List.mem_append.1 hp with h | h
        · have := hkon p h x hx; ctx_tac
        · rw [List.mem_singleton.1 h] at hx
          simp only [Opt.poleRegs, List.mem_singleton] at hx
          subst hx; ctx_tac
      · simp [Opt.finRegs, Opt.jmpRegs, jmp0] at hx
    refine Wlk.bind (softWalksM_wk hP last hla wal _ fail0 (by ctx_tac)
      (fun j hj => ⟨by have := (hwal j hj).1; ctx_tac, by have := (hwal j hj).2; ctx_tac⟩)
      (fun j hj R' => by have := hwalP j hj R'; ctx_tac)) (fun fail => ?_)
    refine Wlk.bind (hflag fail _ (fun x hx => by ctx_tac) (by ctx_tac)) (fun f => ?_)
    exact Wlk.pure _ (fun f h => h.elim)

/-! ### The registers of a product in parts -/

theorem ReSpec.retsRegs (ret : Rets) :
    ReSpec (retsRegs ret : CM TM (List Nat)) (fun l r => r ∈ l) (fun _ => True) := fun g l g' h => by
  obtain ⟨e1, e2⟩ := regsN_spec _ g g' l h
  refine ⟨by rw [e1], by rw [e1]; exact Nat.le_add_right _ _, trivial, fun r hr => ?_⟩
  rw [e2, List.mem_range'_1] at hr
  rw [e1]; exact hr

/-- `+conv` writes `re-gen` only, and a register of its ops is the register of the product, one of the registers of
the parts, or fresh. -/
theorem ReSpec.conv : ∀ (ret : Rets) (r : Nat) (v : List Nat),
    ReSpec (conv r ret v : CM TM (List Pole))
      (fun ops x => x ∈ ops.flatMap Opt.poleRegs ∧ ¬ (x = r ∨ x ∈ v)) (fun _ => True)
  | Rets.one, r, [] => fun g a g' h => by
    have h' : (none : Option (List Pole × Gen TM)) = some (a, g') := by rw [← h, Comp.conv]
    cases h'
  | Rets.one, r, x :: v => fun g a g' h => by
    have h' : some ([Pole.mov r x], g) = some (a, g') := by rw [← h, Comp.conv]; rfl
    cases h'
    refine ⟨rfl, Nat.le_refl _, trivial, fun y hy => absurd ?_ hy.2⟩
    have h1 := hy.1
    simp [Opt.poleRegs] at h1
    rcases h1 with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr List.mem_cons_self
  | Rets.pair p q, r, v => fun g a g' h => by
    rw [Comp.conv] at h
    obtain ⟨hh, g1, h1, ha⟩ := bindC_some h
    have e1 : some (g.re, { g with re := g.re + 1 }) = some (hh, g1) := h1
    cases e1
    obtain ⟨tt, g2, h2, hb⟩ := bindC_some ha
    have e2 : some (g.re + 1, { g with re := g.re + 1 + 1 }) = some (tt, g2) := h2
    cases e2
    obtain ⟨op, g3, h3, hc⟩ := bindC_some hb
    obtain ⟨oq, g4, h4, hd⟩ := bindC_some hc
    have e : some (Pole.cel r :: Pole.hed r g.re :: Pole.tal r (g.re + 1) :: (op ++ oq), g4) = some (a, g') := hd
    cases e
    obtain ⟨a1, a2, _, a4⟩ := ReSpec.conv p _ _ _ _ _ h3
    obtain ⟨b1, b2, _, b4⟩ := ReSpec.conv q _ _ _ _ _ h4
    have a2' : g.re + 1 + 1 ≤ g3.re := a2
    refine ⟨by rw [b1, a1], by omega, trivial, fun x hx => ?_⟩
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨o, ho, hxo⟩ := List.mem_flatMap.1 hx1
    have hop : ∀ x, x ∈ op.flatMap Opt.poleRegs → ¬ (x = r ∨ x ∈ v) → g.re ≤ x ∧ x < g'.re := fun x h1 h2 => by
      by_cases hc : x = g.re ∨ x ∈ v.take p.size
      · rcases hc with rfl | hc
        · omega
        · exact absurd (Or.inr (List.mem_of_mem_take hc)) h2
      · have := a4 x ⟨h1, hc⟩
        have h5 : g.re + 1 + 1 ≤ x := this.1
        omega
    have hoq : ∀ x, x ∈ oq.flatMap Opt.poleRegs → ¬ (x = r ∨ x ∈ v) → g.re ≤ x ∧ x < g'.re := fun x h1 h2 => by
      by_cases hc : x = g.re + 1 ∨ x ∈ v.drop p.size
      · rcases hc with rfl | hc
        · omega
        · exact absurd (Or.inr (List.mem_of_mem_drop hc)) h2
      · have := b4 x ⟨h1, hc⟩
        omega
    simp only [List.mem_cons, List.mem_append] at ho
    rcases ho with rfl | rfl | rfl | ho | ho
    · simp [Opt.poleRegs] at hxo; exact absurd (Or.inl hxo) hx2
    · simp [Opt.poleRegs] at hxo
      rcases hxo with rfl | rfl
      · exact absurd (Or.inl rfl) hx2
      · omega
    · simp [Opt.poleRegs] at hxo
      rcases hxo with rfl | rfl
      · exact absurd (Or.inl rfl) hx2
      · omega
    · exact hop x (List.mem_flatMap.2 ⟨o, ho, hxo⟩) hx2
    · exact hoq x (List.mem_flatMap.2 ⟨o, ho, hxo⟩) hx2

theorem rtlsFrom_regs : ∀ (l : List Nat) (i : Nat), ∀ p ∈ rtlsFrom i l, ∀ x ∈ Opt.poleRegs p, x ∈ l
  | [], _, p, hp, _, _ => by simp [rtlsFrom] at hp
  | r :: rs, i, p, hp, x, hx => by
    rw [rtlsFrom] at hp
    rcases List.mem_cons.1 hp with rfl | hp
    · simp [Opt.poleRegs] at hx; rw [hx]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (rtlsFrom_regs rs (i + 1) p hp x hx)

theorem rtls_regs {l : List Nat} : ∀ p ∈ rtls l, ∀ x ∈ Opt.poleRegs p, x ∈ l := rtlsFrom_regs l 1

theorem movsOf_regs : ∀ (as bs : List Nat) (l : List Pole), movsOf as bs = some l →
    ∀ p ∈ l, ∀ x ∈ Opt.poleRegs p, x ∈ as ∨ x ∈ bs
  | [], _, l, h, p, hp, _, _ => by rw [movsOf] at h; cases h; cases hp
  | _ :: _, [], l, h, _, _, _, _ => by rw [movsOf] at h; cases h
  | a :: as, b :: bs, l, h, p, hp, x, hx => by
    rw [movsOf] at h
    cases h1 : movsOf as bs with
    | none => rw [h1] at h; cases h
    | some l1 =>
      rw [h1] at h
      cases h
      rcases List.mem_cons.1 hp with rfl | hp
      · simp [Opt.poleRegs] at hx
        rcases hx with rfl | rfl
        · exact Or.inl List.mem_cons_self
        · exact Or.inr List.mem_cons_self
      · exact (movsOf_regs as bs l1 h1 p hp x hx).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)

/-- The head and the rest of the registers. -/
theorem Wlk.lest {β : Type} {f : Nat × List Nat → CM TM β} {Q : β → WFact → Prop} (l : List Nat)
    (hf : ∀ r rs, l = r :: rs → Wlk P K (f (r, rs)) Q) : Wlk P K (lest l >>= f) Q := by
  cases l with
  | nil => exact fun π g a g' _ _ h => by cases h
  | cons r rs => exact fun π g a g' hW hK h => hf r rs rfl π g a g' hW hK h

theorem Wlk.liftO {α β : Type} {f : α → CM TM β} {Q : β → WFact → Prop} (o : Option α)
    (hf : ∀ a, o = some a → Wlk P K (f a) Q) : Wlk P K (liftO o >>= f) Q := by
  cases o with
  | none => exact fun π g a g' _ _ h => by cases h
  | some x => exact fun π g a g' hW hK h => hf x rfl π g a g' hW hK h

theorem finRegs_hopSome (l : List Nat) (o : Nat) : Opt.finRegs (Termin.hop ⟨l.map some, o⟩) = l := by
  simp [Opt.finRegs, Opt.jmpRegs, List.filterMap_map]

/-- **`+soft-back`** makes blocks of the owner `R`, which names the registers of `kon` and the subject. -/
theorem softBack_wk (hP : P.OK) (R : Nat) (hR : P.Own R) (mine : Rets) (kon : List Pole) (b : Bell)
    (rin : Option Ring) (rub : Nat) (hkon : ∀ p ∈ kon, ∀ r ∈ Opt.poleRegs p, K (WFact.use R r))
    (hrub : K (WFact.use R rub)) :
    Wlk P K (softBack mine kon b rin rub : CM TM Nat) (fun a f => f = WFact.lab R a) := by
  unfold Comp.softBack
  cases mine with
  | one =>
    refine (Wlk.emit hP R hR _ (by intro t ht; cases rin <;> simp [finTargets] at ht) ?_).post (fun a f h => Or.inr h)
    refine allRegs_of _ (fun x hx => by cases hx) hkon (fun x hx => ?_)
    have hx' : x = rub := by cases rin <;> simpa [Opt.finRegs] using hx
    rw [hx']; exact hrub
  | pair p q =>
    refine Wlk.bindR ReSpec.re (fun w _ => ?_)
    refine Wlk.bindR (ReSpec.retsRegs _) (fun v _ => ?_)
    refine Wlk.lest v (fun r0 rs0 _ => ?_)
    refine Wlk.bindR (ReSpec.conv _ _ _) (fun ops _ => ?_)
    refine (Wlk.emit hP R hR _ (by intro t ht; simp [finTargets] at ht) ?_).post (fun a f h => Or.inr h)
    refine allRegs_of _ (fun x hx => by cases hx) (fun o ho x hx => ?_) (fun x hx => ?_)
    · rcases List.mem_append.1 ho with ho | ho
      · rcases List.mem_append.1 ho with ho | ho
        · exact Or.inl (Or.inl (Or.inl (hkon o ho x hx)))
        · rw [List.mem_singleton.1 ho] at hx
          have hx' : x = rub ∨ x = w := by cases rin <;> simpa [Opt.poleRegs] using hx
          rcases hx' with rfl | rfl
          · exact Or.inl (Or.inl (Or.inl hrub))
          · exact Or.inl (Or.inl (Or.inr ⟨_, _, rfl, rfl⟩))
      · by_cases hc : x = w ∨ x ∈ v
        · rcases hc with rfl | hc
          · exact Or.inl (Or.inl (Or.inr ⟨_, _, rfl, rfl⟩))
          · exact Or.inl (Or.inr ⟨_, _, rfl, hc⟩)
        · exact Or.inr ⟨_, _, rfl, List.mem_flatMap.2 ⟨o, ho, hx⟩, hc⟩
    · have hx' : x ∈ v := by simpa [Opt.finRegs] using hx
      exact Or.inl (Or.inr ⟨_, _, rfl, hx'⟩)

/-- What the walk of `+soft-emit` asks of the owners of a call: `head`, `last`, `plain` and the epilogue are
owners; `out` is an old label below `plain`, `plain` is below `last`; the owners `head` and `last` may name the
sources and the registers of the needs of the recorded requests, `last` the registers of the callee's need,
`plain` of a call those and `pro`. -/
structure EmitHyp (P : WPar) (e : SoftCall) : Prop where
  head : P.Own e.head
  last : P.Own e.last
  plain : P.Own e.plain
  epil : e.kin = 2 → ∀ epil body, e.epil = some (epil, body) → P.Own epil
  out_lt : e.kin ≠ 1 → e.out < P.bo0
  op_po : e.kin ≠ 1 → P.OP e.plain e.out
  op_lp : P.OP e.last e.plain
  /-- the block of the failed try of a deferred `%mean`, a block of `last`, jumps to `out` -/
  op_lo : e.kin = 2 → P.OP e.last e.out
  src : ∀ q ∈ e.req, P.Old e.head q.1 ∧ P.Old e.last q.1
  rneed : ∀ q ∈ e.req, ∀ r ∈ flattenNeed q.2.1, P.Old e.head r ∧ P.Old e.last r
  ned : ∀ r ∈ flattenNeed e.ned, P.Old e.last r ∧ (e.kin = 0 → P.Old e.plain r)
  pros : e.kin = 0 → ∀ r ∈ e.pros, P.Old e.plain r
  /-- the registers of the needs of the recorded requests may be parameters -/
  par : ∀ q ∈ e.req, ∀ r ∈ flattenNeed q.2.1, P.Par r

/-- The cuts of the recorded requests write `re-gen` only; a register of their ops or a source of a part handed
on that is no source and no register of the need of a request is fresh; the need of a part handed on is in the
need of a request. -/
theorem cuts_respec (axs : List (Nat × Nat)) (e : SoftCall) :
    ReSpec (softCutsM axs e.sur e.b.less e.req.reverse [] [] ([], []) :
        CM TM (List Pole × List (Nat × Nat × Need)))
      (fun p r => (r ∈ p.1.flatMap Opt.poleRegs ∨ r ∈ p.2.map (·.2.1)) ∧
        ¬ ((∃ q ∈ e.req, q.1 = r) ∨ ∃ q ∈ e.req, r ∈ flattenNeed q.2.1))
      (fun p => ∀ t ∈ p.2, ∀ r ∈ flattenNeed t.2.2, ∃ q ∈ e.req, r ∈ flattenNeed q.2.1) := by
  intro g p g' h
  obtain ⟨ops, tops⟩ := p
  obtain ⟨r1, l1, ho, ht⟩ := softCutsM_cls (fun r => ∃ q ∈ e.req, q.1 = r) g.re
    (fun r => ∃ q ∈ e.req, r ∈ flattenNeed q.2.1)
    axs e.sur e.b.less e.req.reverse [] [] ([], []) g g' ops tops h (Nat.le_refl _)
    (fun q hq => ⟨⟨q, List.mem_reverse.1 hq, rfl⟩, fun r hr => ⟨q, List.mem_reverse.1 hq, hr⟩⟩)
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
  refine ⟨r1, l1, fun t ht' => (ht t ht').2, fun r hr => ?_⟩
  obtain ⟨h1, h2⟩ := hr
  rcases h1 with h1 | h1
  · obtain ⟨p, hp, hrp⟩ := List.mem_flatMap.1 h1
    rcases ho p hp r hrp with (h3 | h3) | h3
    · exact absurd (Or.inl h3) h2
    · exact h3
    · exact absurd (Or.inr h3) h2
  · obtain ⟨t, ht', rfl⟩ := List.mem_map.1 h1
    rcases (ht t ht').1 with h3 | h3
    · exact absurd (Or.inl h3) h2
    · exact h3

/-- `+soft-cons` writes `re-gen` only; a register of its ops, the one it answers, or the one a walk writes, that
is no register of `tom` and none of the need is fresh; a walk reads a register of `tom`. -/
theorem cons_respec (tom : List (Nat × Nat)) (ned : Need) (axe : Nat) (k : Sock) :
    ReSpec (softConsM tom ned axe k : CM TM (List SoftWalk × List Pole × Nat))
      (fun p r => ((r ∈ p.2.1.flatMap Opt.poleRegs ∨ r = p.2.2 ∨ ∃ j ∈ p.1, r = j.2.2.2) ∧
        ¬ ((∃ q ∈ tom, q.2 = r) ∨ r ∈ flattenNeed ned)) ∨ ∃ j ∈ p.1, r = j.2.2.2)
      (fun p => ∀ j ∈ p.1, ∃ q ∈ tom, q.2 = j.1) := by
  intro g p g' h
  obtain ⟨wal, kon, rub⟩ := p
  obtain ⟨r1, l1, hr, hk, hw⟩ := softConsM_cls (fun r => ∃ q ∈ tom, q.2 = r) (fun r => r ∈ flattenNeed ned) tom
    (fun q hq => ⟨q, hq, rfl⟩) ned axe k g g' wal kon rub g.re h (fun _ h => h) (Nat.le_refl _)
  refine ⟨r1, l1, fun j hj => (hw j hj).1, fun r hr' => ?_⟩
  refine hr'.elim (fun hh => ?_) (fun hh => by obtain ⟨j, hj, rfl⟩ := hh; exact (hw j hj).2)
  obtain ⟨h1, h2⟩ := hh
  have key : (∃ q ∈ tom, q.2 = r) ∨ r ∈ flattenNeed ned ∨ (g.re ≤ r ∧ r < g'.re) := by
    rcases h1 with h1 | h1 | ⟨j, hj, h1⟩
    · obtain ⟨p, hp, hrp⟩ := List.mem_flatMap.1 h1
      exact hk p hp r hrp
    · rw [h1]; exact hr
    · rw [h1]; exact Or.inr (Or.inr (hw j hj).2)
  rcases key with h3 | h3 | h3
  · exact absurd (Or.inl h3) h2
  · exact absurd (Or.inr h3) h2
  · exact h3

set_option maxHeartbeats 3200000 in
/-- **`+soft-emit` with an owner for every new block**: from a state of the invariant, `+soft-emit` of a call
whose owners are as `EmitHyp` says leaves a state of the invariant. -/
theorem softEmit_wk (hP : P.OK) (o : Nat) (e : SoftCall) (H0 : e.req ≠ [] → EmitHyp P e) :
    Wlk P (fun _ => False) (softEmit mine o e : CM TM Unit) (fun _ _ => False) := by
  refine Wlk.knowOld ?_
  unfold Comp.softEmit
  split
  · exact Wlk.pure _ (fun _ h => h.elim)
  · rename_i hreq
    have H := H0 hreq
    split
    · exact Wlk.crash
    · refine Wlk.bindR (cuts_respec _ e) (fun p hS => ?_)
      obtain ⟨opsC, topsC⟩ := p
      dsimp only at hS ⊢
      refine Wlk.gen (fun K1 hK1 => ?_)
      have hU : ∀ R r, P.Old R r → K1 (WFact.use R r) := fun R r h => hK1 _ (Or.inl (Or.inr ⟨R, r, rfl, h⟩))
      have hcls : ∀ r, (r ∈ opsC.flatMap Opt.poleRegs ∨ r ∈ topsC.map (·.2.1)) →
          K1 (WFact.use e.head r) ∧ K1 (WFact.use e.last r) := fun r hr => by
        by_cases hc : (∃ q ∈ e.req, q.1 = r) ∨ ∃ q ∈ e.req, r ∈ flattenNeed q.2.1
        · rcases hc with ⟨q, hq, rfl⟩ | ⟨q, hq, hrq⟩
          · exact ⟨hU _ _ (H.src q hq).1, hU _ _ (H.src q hq).2⟩
          · exact ⟨hU _ _ (H.rneed q hq r hrq).1, hU _ _ (H.rneed q hq r hrq).2⟩
        · exact ⟨hK1 _ (Or.inr ⟨_, r, rfl, hr, hc⟩), hK1 _ (Or.inr ⟨_, r, rfl, hr, hc⟩)⟩
      have hneed : ∀ t ∈ topsC, ∀ r ∈ flattenNeed t.2.2,
          K1 (WFact.use e.head r) ∧ K1 (WFact.use e.last r) := fun t ht r hr => by
        obtain ⟨q, hq, hrq⟩ := hS t ht r hr
        exact ⟨hU _ _ (H.rneed q hq r hrq).1, hU _ _ (H.rneed q hq r hrq).2⟩
      have hsrc : ∀ t ∈ topsC, K1 (WFact.use e.head t.2.1) ∧ K1 (WFact.use e.last t.2.1) :=
        fun t ht => hcls _ (Or.inr (List.mem_map.2 ⟨t, ht, rfl⟩))
      have hopsC : ∀ p ∈ opsC, ∀ r ∈ Opt.poleRegs p, K1 (WFact.use e.head r) :=
        fun p hp r hr => (hcls r (Or.inl (List.mem_flatMap.2 ⟨p, hp, hr⟩))).1
      have hmov : ∀ p ∈ softMoves topsC, ∀ r ∈ Opt.poleRegs p, K1 (WFact.use e.head r) := fun p hp r hr => by
        obtain ⟨t, ht, h⟩ := softMoves_regs topsC p hp r hr
        rcases h with rfl | h
        · exact (hsrc t ht).1
        · exact (hneed t ht r h).1
      have htries : ∀ q ∈ softTriesP topsC,
          (K1 (WFact.use e.head q.2.1) ∧ ∀ x ∈ flattenNeed q.2.2, K1 (WFact.use e.head x)) ∧
          (K1 (WFact.use e.last q.2.1) ∧ ∀ x ∈ flattenNeed q.2.2, K1 (WFact.use e.last x)) := fun q hq => by
        obtain ⟨t0, ht0, e1, e2⟩ := softTriesP_cls topsC q hq
        rw [e1]
        exact ⟨⟨(hsrc t0 ht0).1, fun x hx => (hneed t0 ht0 x (e2 x hx)).1⟩,
          ⟨(hsrc t0 ht0).2, fun x hx => (hneed t0 ht0 x (e2 x hx)).2⟩⟩
      have htriesP : ∀ q ∈ softTriesP topsC, ∀ x ∈ flattenNeed q.2.2, P.Par x := fun q hq x hx => by
        obtain ⟨t0, ht0, e1, e2⟩ := softTriesP_cls topsC q hq
        obtain ⟨q', hq', hr'⟩ := hS t0 ht0 x (e2 x hx)
        exact H.par q' hq' x hr'
      split
      · exact Wlk.crash
      · refine Wlk.hopOf hP e.head H.head true (fun p hpar hfin hargs => ?_)
        obtain ⟨hed, ht⟩ := p
        dsimp only at hpar hfin hargs ⊢
        refine Wlk.gen (fun K2 hK2 => ?_)
        have hK12 : ∀ f, K1 f → K2 f := fun f h => hK2 f (Or.inl h)
        have hth : K2 (WFact.lab e.head ht.there) :=
          hK2 _ (Or.inr (Or.inl ⟨_, by rw [hfin]; simp [finTargets], rfl⟩))
        have hhedT : ∀ t ∈ finTargets hed.fin, K2 (WFact.lab e.head t) :=
          fun t ht' => hK2 _ (Or.inr (Or.inl ⟨t, ht', rfl⟩))
        have hhedR : ∀ r ∈ useRegs hed, K2 (WFact.use e.head r) :=
          fun r hr => hK2 _ (Or.inr (Or.inr ⟨r, hr, rfl⟩))
        have hopsAll : ∀ p ∈ hed.body ++ (opsC ++ softMoves topsC), ∀ r ∈ Opt.poleRegs p,
            K2 (WFact.use e.head r) := fun p hp r hr => by
          rcases List.mem_append.1 hp with h | h
          · exact hhedR r (List.mem_append_left _ (List.mem_flatMap.2 ⟨p, h, hr⟩))
          · rcases List.mem_append.1 h with h | h
            · exact hK12 _ (hopsC p h r hr)
            · exact hK12 _ (hmov p h r hr)
        have hheadB : ∀ r ∈ allRegs ⟨[], hed.body ++ (opsC ++ softMoves topsC), hed.fin⟩,
            K2 (WFact.use e.head r) :=
          allRegs_of _ (fun x hx => by cases hx) hopsAll (fun r hr => hhedR r (List.mem_append_right _ hr))
        split
        · exact Wlk.emir hP e.head H.head _ hhedT hheadB
        · refine Wlk.hopOf hP e.last H.last false (fun p hpar' hfin' hargs' => ?_)
          obtain ⟨xl, lt⟩ := p
          dsimp only at hpar' hfin' hargs' ⊢
          refine Wlk.bindR (cons_respec _ _ _ _) (fun p hS3 => ?_)
          obtain ⟨wal, kon, rub⟩ := p
          dsimp only at hS3 ⊢
          refine Wlk.gen (fun K3 hK3 => ?_)
          have hK23 : ∀ f, K2 f → K3 f := fun f h => hK3 f (Or.inl (Or.inl h))
          have hlt : K3 (WFact.lab e.last lt.there) :=
            hK3 _ (Or.inl (Or.inr (Or.inl ⟨_, by rw [hfin']; simp [finTargets], rfl⟩)))
          have hkr : ∀ r, (r ∈ kon.flatMap Opt.poleRegs ∨ r = rub ∨ ∃ j ∈ wal, r = j.2.2.2) →
              K3 (WFact.use e.last r) := fun r hr => by
            by_cases hc : (∃ q ∈ (topsC.map fun ((q, r, _) : Nat × Nat × Need) => (q, r)).reverse, q.2 = r) ∨
                r ∈ flattenNeed e.ned
            · rcases hc with ⟨q, hq, rfl⟩ | hc
              · obtain ⟨t, ht', rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hq)
                obtain ⟨a, b, c⟩ := t
                exact hK23 _ (hK12 _ (hsrc _ ht').2)
              · exact hK23 _ (hK12 _ (hU _ _ (H.ned r hc).1))
            · exact hK3 _ (Or.inr ⟨_, r, rfl, Or.inl ⟨hr, hc⟩⟩)
          have hkon : ∀ p ∈ kon, ∀ r ∈ Opt.poleRegs p, K3 (WFact.use e.last r) :=
            fun p hp r hr => hkr r (Or.inl (List.mem_flatMap.2 ⟨p, hp, hr⟩))
          have hwal : ∀ j ∈ wal, K3 (WFact.use e.last j.1) ∧ K3 (WFact.use e.last j.2.2.2) := fun j hj => by
            refine ⟨?_, hkr _ (Or.inr (Or.inr ⟨j, hj, rfl⟩))⟩
            obtain ⟨q, hq, hqj⟩ := hS3 j hj
            obtain ⟨t, ht', rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hq)
            obtain ⟨a, b, c⟩ := t
            rw [← hqj]
            exact hK23 _ (hK12 _ (hsrc _ ht').2)
          have hwalP : ∀ j ∈ wal, ∀ R', K3 (WFact.use R' j.2.2.2) :=
            fun j hj R' => hK3 _ (Or.inr ⟨R', _, rfl, Or.inr ⟨j, hj, rfl⟩⟩)
          split
          · rename_i hk2
            have hne : e.kin ≠ 1 := by rw [hk2]; decide
            exact softEmitMean_wk hP K3 e.aux e.out e.last _ wal kon rub H.last
              (H.out_lt hne) (H.op_lo hk2) hkon (hkr rub (Or.inr (Or.inl rfl))) hwal hwalP
              (fun fail K' hK' hfail => softFlag_wk hP K' e _ _ ht lt fail H.head H.last hargs'
                (hK' _ (hK23 _ hth)) (hK' _ hlt) hfail
                (fun p hp r hr => hK' _ (hK23 _ (hopsAll p hp r hr)))
                (fun q hq => ⟨hK' _ (hK23 _ (hK12 _ (htries q hq).1.1)),
                  fun x hx => hK' _ (hK23 _ (hK12 _ ((htries q hq).1.2 x hx)))⟩) htriesP)
          · refine Wlk.bind (Q := fun pes x => x = WFact.lab e.last pes) ?_ (fun pes => ?_)
            · split
              · exact softBack_wk hP e.last H.last mine [] e.b e.rin rub (fun p hp => by cases hp)
                  (hkr rub (Or.inr (Or.inl rfl)))
              · split
                · rename_i hk0
                  have hne : e.kin ≠ 1 := by rw [hk0]; decide
                  have hpros : ∀ r ∈ e.pros, K3 (WFact.use e.plain r) := fun r hr =>
                    hK23 _ (hK12 _ (hU _ _ (H.pros hk0 r hr)))
                  have hrub := hkr rub (Or.inr (Or.inl rfl))
                  refine Wlk.bindR (ReSpec.retsRegs _) (fun opt _ => ?_)
                  refine Wlk.bindR (ReSpec.retsRegs _) (fun mer _ => ?_)
                  refine Wlk.gen (fun K4 hK4 => ?_)
                  have hopt : ∀ r ∈ opt, ∀ R', K4 (WFact.use R' r) := fun r hr R' =>
                    hK4 _ (Or.inl (Or.inr ⟨_, _, rfl, hr⟩))
                  have hmer : ∀ r ∈ mer, ∀ R', K4 (WFact.use R' r) := fun r hr R' =>
                    hK4 _ (Or.inr ⟨_, _, rfl, hr⟩)
                  have hK34 : ∀ f, K3 f → K4 f := fun f h => hK4 f (Or.inl (Or.inl h))
                  refine Wlk.lest opt (fun o0 orest hopt0 => ?_)
                  refine Wlk.liftO _ (fun movs hmovs => ?_)
                  refine Wlk.know_old e.plain e.out (H.out_lt hne) (H.op_po hne) ?_
                  refine Wlk.bind (Wlk.emit hP e.plain H.plain _ (by tgt_wk) ?_ ?_) (fun merge => ?_)
                  · refine allRegs_of _ (fun x hx => Or.inl (hmer x hx _)) (fun p hp x hx => ?_) (fun x hx => ?_)
                    · rcases movsOf_regs _ _ _ hmovs p hp x hx with h | h
                      · exact Or.inl (hmer x h _)
                      · exact Or.inl (hK34 _ (hpros x h))
                    · simp [Opt.finRegs, Opt.jmpRegs, jmp0] at hx
                  · intro x hx
                    exact Or.inr (fun R' => Or.inl (hmer x hx R'))
                  refine Wlk.know_via e.last e.plain merge (by ctx_tac) H.op_lp ?_
                  refine Wlk.bind (Wlk.emir hP e.plain H.plain _ (by tgt_wk) ?_) (fun _ => ?_)
                  · refine allRegs_of _ (fun x hx => by cases hx) (fun p hp x hx => ?_) (fun x hx => ?_)
                    · rcases List.mem_cons.1 hp with rfl | hp
                      · rcases poleRegs_callP _ _ _ _ _ x hx with rfl | h
                        · have := hopt x (by rw [hopt0]; exact List.mem_cons_self) e.plain; ctx_tac
                        · have := hK34 _ (hK23 _ (hK12 _ (hU _ _ ((H.ned x h).2 hk0)))); ctx_tac
                      · have := hopt x (by rw [hopt0]; exact List.mem_cons_of_mem _ (rtls_regs p hp x hx)) e.plain
                        ctx_tac
                    · rw [finRegs_hopSome] at hx
                      have := hopt x hx e.plain; ctx_tac
                  refine Wlk.bindR ReSpec.re (fun proPes _ => ?_)
                  refine Wlk.bindR (ReSpec.retsRegs _) (fun pv _ => ?_)
                  refine Wlk.bindR (ReSpec.conv _ _ _) (fun kon' _ => ?_)
                  refine (Wlk.emit hP e.last H.last _ (by tgt_wk) ?_).post (fun a f h => Or.inr h)
                  have hrub4 := hK34 _ hrub
                  refine allRegs_of _ (fun x hx => by cases hx) (fun p hp x hx => ?_) (fun x hx => ?_)
                  · rcases List.mem_cons.1 hp with rfl | hp
                    · rcases poleRegs_callS _ _ _ _ _ x hx with rfl | rfl <;> ctx_tac
                    · by_cases hc : x = proPes ∨ x ∈ pv
                      · rcases hc with rfl | hc <;> ctx_tac
                      · exact Or.inr ⟨_, _, rfl, List.mem_flatMap.2 ⟨p, hp, hx⟩, hc⟩
                  · rw [finRegs_hopSome] at hx
                    ctx_tac
                · exact Wlk.crash
            · refine Wlk.bind (Wlk.emit hP e.last H.last _ (by tgt_wk) ?_) (fun fail0 => ?_)
              · refine allRegs_of _ (fun x hx => by cases hx) (fun p hp x hx => ?_) (fun x hx => ?_)
                · have := hkon p hp x hx; ctx_tac
                · simp [Opt.finRegs, Opt.jmpRegs, jmp0] at hx
              refine Wlk.bind (softWalksM_wk hP e.last H.last wal _ fail0 (by ctx_tac)
                (fun j hj => ⟨by have := (hwal j hj).1; ctx_tac, by have := (hwal j hj).2; ctx_tac⟩)
                (fun j hj R' => by have := hwalP j hj R'; ctx_tac)) (fun fail => ?_)
              refine Wlk.bindR ReSpec.get (fun g _ => ?_)
              split
              · exact Wlk.crash
              · refine Wlk.bind (softFlag_wk hP _ e _ _ ht lt fail H.head H.last hargs'
                  (by have := hK23 _ hth; ctx_tac) (by have := hlt; ctx_tac) (by ctx_tac)
                  (fun p hp r hr => by have := hK23 _ (hopsAll p hp r hr); ctx_tac)
                  (fun q hq => ⟨by have := hK23 _ (hK12 _ (htries q hq).1.1); ctx_tac,
                    fun x hx => by have := hK23 _ (hK12 _ ((htries q hq).1.2 x hx)); ctx_tac⟩) htriesP) (fun _ => ?_)
                exact Wlk.pure _ (fun _ h => h.elim)
              · refine Wlk.bind (Q := fun first x => x = WFact.lab e.last first)
                  (Wlk.foldlM _ _ _ _ _ (fun x hx => by rw [hx]; have := hlt; ctx_tac)
                    (fun K' nxt q hq hK' hnxt => ?_)) (fun first => ?_)
                · obtain ⟨a, r, n⟩ := q
                  exact monoTryLoop_wk hP e.last H.last n K' fail r nxt (hK' _ (by ctx_tac)) (hnxt _ rfl)
                    (fun x hx => hK' _ (by have := hK23 _ (hK12 _ ((htries _ hq).2.2 x hx)); ctx_tac))
                    (hK' _ (by have := hK23 _ (hK12 _ (htries _ hq).2.1); ctx_tac))
                · refine Wlk.bind (Wlk.emir hP e.head H.head _
                    (fun t ht' => by have := hK23 _ (hhedT t ht'); ctx_tac)
                    (fun r hr => by have := hK23 _ (hheadB r hr); ctx_tac)) (fun _ => ?_)
                  refine Wlk.emir hP e.last H.last _ (by tgt_wk) ?_
                  refine allRegs_of _ (fun x hx => by cases hx) (fun p hp => by cases hp) (fun x hx => ?_)
                  simp [Opt.finRegs, Opt.jmpRegs, jmp0] at hx

end Formalization.SkaModel.RunSpec
