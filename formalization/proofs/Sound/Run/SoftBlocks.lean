import proofs.Sound.Run.SoftKeeps
import proofs.Sound.Run.RunBase

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # Statics of `+soft-done`, part 2: the blocks and the targets of the terminators

This file imports the model of `+soft-emit`, part 1
(`SoftKeeps.lean`) and `RunBase.lean` (for `finTargets`), and no law.

`+soft-emit` puts new blocks at fresh labels (`+emit`) and rewrites old blocks (`+emir` of `head`, `last`, `plain`
and the epilogue), each with no parameter.  The target of a new terminator is a fresh label, a target that an old
terminator had (`+hop-of` of `head` and `last`, the terminator of the epilogue), or `out` of the call.  So, for
every property `T` of labels that the old targets, the fresh labels and `out` of every open call have:

* `TOK T g`: the blocks are below `bo-gen`, every target of a terminator has `T`, every label from `bo-gen` up
  has `T`;
* `BExt g g'`: `bo-gen` grows, an old block stays with its parameters or with none, no block appears below the
  old `bo-gen`;
* `Tg T E m Q`: the step `m`, from a state of `TOK T` where the labels of `E` are blocks, leaves a state of
  `TOK T` that is a `BExt` of the first, with `Q` of its result;
* `softEmit_tg`, `softDoneL_tg`, `softDone_tg`: `+soft-emit`, the fold and `+soft-done`;
* `softDone_noTarget` (D3 and the second half of D4 of `proofs/Sound/Compile`: no terminator behind `+soft-done` has
  the label `z` among its targets), `softDone_noBlock` (the first half of D4: no block at a label below `bo-gen` that
  had none), `softDone_par` (D5: a block without parameters stays one).

The only premise on the open calls beyond `T` of `out`: `plain` of a call of kind 0 is a block (`+soft-emit`
rewrites it without reading it). -/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Lazy

set_option linter.unusedSectionVars false

variable {Map : Type → Type} [HoonMap Map]

variable {mine : Formalization.SkaModel.Rets}

/-! ## 1. Steps that write neither the blocks nor `bo-gen` -/

/-- The step keeps the blocks and `bo-gen`. -/
def KeepsB {α : Type} (m : CM Map α) : Prop :=
  ∀ g a g', m g = some (a, g') → g'.blocks = g.blocks ∧ g'.bo = g.bo

theorem KeepsB.pure {α : Type} (a : α) : KeepsB (Map := Map) (Pure.pure a : CM Map α) := fun g a' g' h => by
  have h' : some (a, g) = some (a', g') := h
  cases h'; exact ⟨rfl, rfl⟩

theorem KeepsB.bind {α β : Type} {m : CM Map α} {f : α → CM Map β} (hm : KeepsB m) (hf : ∀ a, KeepsB (f a)) :
    KeepsB (m >>= f) := fun g b g' h => by
  have h' : (m g).bind (fun p => f p.1 p.2) = some (b, g') := h
  cases hmg : m g with
  | none => rw [hmg] at h'; cases h'
  | some p =>
    rw [hmg] at h'
    obtain ⟨c1, d1⟩ := hm g p.1 p.2 hmg
    obtain ⟨c2, d2⟩ := hf p.1 p.2 b g' h'
    exact ⟨c2.trans c1, d2.trans d1⟩

theorem KeepsB.crash {α : Type} : KeepsB (Map := Map) (crashM : CM Map α) := fun g a g' h => by cases h

theorem KeepsB.re : KeepsB (Map := Map) (re : CM Map Nat) := fun g a g' h => by
  have h' : some (g.re, ({ g with re := g.re + 1 } : Gen Map)) = some (a, g') := h
  cases h'; exact ⟨rfl, rfl⟩

theorem KeepsB.get : KeepsB (Map := Map) (get : CM Map (Gen Map)) := fun g a g' h => by
  have h' : some (g, g) = some (a, g') := h
  cases h'; exact ⟨rfl, rfl⟩

/-- One step of the walk over the text. -/
macro "keepsb_step" : tactic => `(tactic| first
  | exact KeepsB.pure _ | exact KeepsB.crash | exact KeepsB.re | exact KeepsB.get
  | assumption | refine KeepsB.bind ?_ (fun _ => ?_) | split)

theorem KeepsB.needOrdAllocRegs : ∀ n : NeedOrd, KeepsB (Map := Map) (needOrdAllocRegs n : CM Map Need) := by
  intro n
  induction n with
  | none => unfold Comp.needOrdAllocRegs; exact KeepsB.pure _
  | this => unfold Comp.needOrdAllocRegs; repeat keepsb_step
  | pair p q ihp ihq => unfold Comp.needOrdAllocRegs; repeat keepsb_step
  | both p q ihp ihq => unfold Comp.needOrdAllocRegs; repeat keepsb_step
  | lax p q ihp ihq => unfold Comp.needOrdAllocRegs; repeat keepsb_step

theorem KeepsB.softConsM (tom : List (Nat × Nat)) : ∀ (ned : Need) (axe : Nat) (k : Sock),
    KeepsB (Map := Map) (softConsM tom ned axe k : CM Map (List SoftWalk × List Pole × Nat)) := by
  intro ned
  induction ned with
  | none => intro axe k; unfold Comp.softConsM; repeat keepsb_step
  | lax _ _ _ _ => intro axe k; unfold Comp.softConsM; repeat keepsb_step
  | this r => intro axe k; unfold Comp.softConsM; repeat keepsb_step
  | both r h t _ _ => intro axe k; unfold Comp.softConsM; repeat keepsb_step
  | pair h t ihh iht =>
    intro axe k; unfold Comp.softConsM
    repeat (first | exact ihh _ _ | exact iht _ _ | keepsb_step)

theorem KeepsB.softCutM (sur : NeedOrd) (k : Sock) (org : Nat) : ∀ (ned : Need) (src x node pre : Nat)
    (got : SoftGot) (chk : SoftChk),
    KeepsB (Map := Map) (softCutM sur k org src ned x node pre got chk :
      CM Map (List Pole × List (Nat × Nat × Need) × SoftGot × SoftChk)) := by
  intro ned
  induction ned with
  | none => intro src x node pre got chk; unfold Comp.softCutM; exact KeepsB.pure _
  | lax _ _ _ _ => intro src x node pre got chk; unfold Comp.softCutM; exact KeepsB.crash
  | this r => intro src x node pre got chk; unfold Comp.softCutM; repeat keepsb_step
  | pair h t ihh iht =>
    intro src x node pre got chk; unfold Comp.softCutM
    repeat (first | exact ihh _ _ _ _ _ _ | exact iht _ _ _ _ _ _ | keepsb_step)
  | both r h t ihh iht =>
    intro src x node pre got chk; unfold Comp.softCutM
    repeat (first | exact ihh _ _ _ _ _ _ | exact iht _ _ _ _ _ _ | keepsb_step)

theorem KeepsB.softCutsM (axs : List (Nat × Nat)) (sur : NeedOrd) (k : Sock) :
    ∀ (reqs : List (Nat × Need × Nat × Nat)) (got : SoftGot) (chk : SoftChk)
      (acc : List Pole × List (Nat × Nat × Need)),
    KeepsB (Map := Map) (softCutsM axs sur k reqs got chk acc : CM Map (List Pole × List (Nat × Nat × Need))) := by
  intro reqs
  induction reqs with
  | nil => intro got chk acc; unfold Comp.softCutsM; exact KeepsB.pure _
  | cons q rest ih =>
    intro got chk acc
    obtain ⟨src, ned, node, pre⟩ := q
    unfold Comp.softCutsM
    repeat (first | exact ih _ _ _ | exact KeepsB.softCutM _ _ _ _ _ _ _ _ _ _ | keepsb_step)

theorem KeepsB.reN : ∀ n : Nat, KeepsB (Map := Map) (reN n : CM Map (List Nat)) := by
  intro n
  induction n with
  | zero => unfold Comp.reN; exact KeepsB.pure _
  | succ n ih => unfold Comp.reN; repeat keepsb_step

theorem KeepsB.liftO {α : Type} (x : Option α) : KeepsB (Map := Map) (liftO x : CM Map α) := by
  cases x with
  | none => exact KeepsB.crash
  | some a => exact KeepsB.pure a

theorem KeepsB.regsN : ∀ n : Nat, KeepsB (Map := Map) (regsN n : CM Map (List Nat)) := by
  intro n
  induction n with
  | zero => unfold Comp.regsN; exact KeepsB.pure _
  | succ n ih => unfold Comp.regsN; repeat keepsb_step

theorem KeepsB.retsRegs (ret : Rets) : KeepsB (Map := Map) (retsRegs ret : CM Map (List Nat)) := KeepsB.regsN _

theorem KeepsB.lest (l : List Nat) : KeepsB (Map := Map) (lest l : CM Map (Nat × List Nat)) := by
  cases l with
  | nil => exact KeepsB.crash
  | cons r rs => exact KeepsB.pure _

theorem KeepsB.conv : ∀ (ret : Rets) (r : Nat) (v : List Nat),
    KeepsB (Map := Map) (conv r ret v : CM Map (List Pole)) := by
  intro ret
  induction ret with
  | one =>
    intro r v
    cases v with
    | nil => exact KeepsB.crash
    | cons x xs => exact KeepsB.pure _
  | pair p q ihp ihq =>
    intro r v; unfold Comp.conv
    repeat (first | exact ihp _ _ | exact ihq _ _ | keepsb_step)

/-! ## 2. The invariant of the targets, the extension of the blocks, the triple -/

/-- `x` is the label of a block. -/
def Blk (g : Gen Map) (x : Nat) : Prop := (HoonMap.get g.blocks x).isSome = true

/-- The blocks are below `bo-gen`; every target of a terminator has `T`; every label from `bo-gen` up has `T`. -/
structure TOK (T : Nat → Prop) (g : Gen Map) : Prop where
  lab : ∀ x b, HoonMap.get g.blocks x = some b → x < g.bo
  tgt : ∀ x b, HoonMap.get g.blocks x = some b → ∀ t ∈ finTargets b.fin, T t
  new : ∀ t, g.bo ≤ t → T t

/-- From `g` to `g'`: `bo-gen` grows; an old block stays, with its parameters or with none; no block appears
below the old `bo-gen`. -/
structure BExt (g g' : Gen Map) : Prop where
  bo : g.bo ≤ g'.bo
  keep : ∀ x b, HoonMap.get g.blocks x = some b →
    ∃ b', HoonMap.get g'.blocks x = some b' ∧ (b'.par = b.par ∨ b'.par = [])
  none : ∀ x, x < g.bo → HoonMap.get g.blocks x = none → HoonMap.get g'.blocks x = none

theorem BExt.refl (g : Gen Map) : BExt g g := ⟨Nat.le_refl _, fun _ b h => ⟨b, h, Or.inl rfl⟩, fun _ _ h => h⟩

theorem BExt.of_eq {g g' : Gen Map} (hb : g'.blocks = g.blocks) (ho : g'.bo = g.bo) : BExt g g' :=
  ⟨by rw [ho]; exact Nat.le_refl _, fun _ b h => ⟨b, by rw [hb]; exact h, Or.inl rfl⟩, fun _ _ h => by rw [hb]; exact h⟩

theorem BExt.trans {g g1 g2 : Gen Map} (h1 : BExt g g1) (h2 : BExt g1 g2) : BExt g g2 := by
  refine ⟨Nat.le_trans h1.bo h2.bo, fun x b hb => ?_, fun x hx hn => h2.none x (Nat.lt_of_lt_of_le hx h1.bo)
    (h1.none x hx hn)⟩
  obtain ⟨b1, hb1, hp1⟩ := h1.keep x b hb
  obtain ⟨b2, hb2, hp2⟩ := h2.keep x b1 hb1
  refine ⟨b2, hb2, ?_⟩
  rcases hp2 with hp2 | hp2
  · rcases hp1 with hp1 | hp1
    · exact Or.inl (hp2.trans hp1)
    · exact Or.inr (hp2.trans hp1)
  · exact Or.inr hp2

theorem BExt.blk {g g' : Gen Map} (h : BExt g g') {x : Nat} (hx : Blk g x) : Blk g' x := by
  unfold Blk at hx ⊢
  cases hb : HoonMap.get g.blocks x with
  | none => rw [hb] at hx; cases hx
  | some b =>
    obtain ⟨b', hb', _⟩ := h.keep x b hb
    rw [hb']; rfl

/-- **The triple**: from a state of `TOK T` where the labels of `E` are blocks, the step leaves a state of
`TOK T` that extends the first, and its result has `Q`. -/
def Tg (T : Nat → Prop) (E : Nat → Prop) {α : Type} (m : CM Map α) (Q : α → Prop) : Prop :=
  ∀ g a g', TOK T g → (∀ x, E x → Blk g x) → m g = some (a, g') → TOK T g' ∧ BExt g g' ∧ Q a

variable {T : Nat → Prop} {E : Nat → Prop}

theorem Tg.pure {α : Type} {Q : α → Prop} (a : α) (hQ : Q a) : Tg (Map := Map) T E (Pure.pure a : CM Map α) Q :=
  fun g a' g' hT _ h => by
    have h' : some (a, g) = some (a', g') := h
    cases h'; exact ⟨hT, BExt.refl _, hQ⟩

theorem Tg.crash {α : Type} {Q : α → Prop} : Tg (Map := Map) T E (crashM : CM Map α) Q :=
  fun g a g' _ _ h => by cases h

theorem Tg.bind {α β : Type} {m : CM Map α} {f : α → CM Map β} {Q : α → Prop} {R : β → Prop}
    (hm : Tg T E m Q) (hf : ∀ a, Q a → Tg T E (f a) R) : Tg T E (m >>= f) R := fun g b g' hT hE h => by
  have h' : (m g).bind (fun p => f p.1 p.2) = some (b, g') := h
  cases hmg : m g with
  | none => rw [hmg] at h'; cases h'
  | some p =>
    rw [hmg] at h'
    obtain ⟨t1, e1, q1⟩ := hm g p.1 p.2 hT hE hmg
    obtain ⟨t2, e2, q2⟩ := hf p.1 q1 p.2 b g' t1 (fun x hx => e1.blk (hE x hx)) h'
    exact ⟨t2, e1.trans e2, q2⟩

/-- More labels known to be blocks. -/
theorem Tg.more {α : Type} {m : CM Map α} {Q : α → Prop} {E' : Nat → Prop} (h : Tg T E m Q)
    (hE : ∀ x, E x → E' x) : Tg T E' m Q := fun g a g' hT hE' hm => h g a g' hT (fun x hx => hE' x (hE x hx)) hm

theorem Tg.of_keepsB {α : Type} {m : CM Map α} (h : KeepsB m) : Tg T E m (fun _ => True) :=
  fun g a g' hT _ hm => by
    obtain ⟨hb, ho⟩ := h g a g' hm
    refine ⟨⟨fun x b hx => ?_, fun x b hx => ?_, fun t ht => ?_⟩, BExt.of_eq hb ho, trivial⟩
    · rw [ho]; rw [hb] at hx; exact hT.lab x b hx
    · rw [hb] at hx; exact hT.tgt x b hx
    · rw [ho] at ht; exact hT.new t ht

/-- A step that writes neither the blocks nor `bo-gen`, then the rest. -/
theorem Tg.bindK {α β : Type} {m : CM Map α} {f : α → CM Map β} {R : β → Prop}
    (hm : KeepsB m) (hf : ∀ a, Tg T E (f a) R) : Tg T E (m >>= f) R :=
  Tg.bind (Tg.of_keepsB hm) (fun a _ => hf a)

/-- `+emit`: a block at a fresh label, whose targets have `T`; the label has `T`. -/
theorem Tg.emit (b : Blob) (hb : ∀ t ∈ finTargets b.fin, T t) : Tg (Map := Map) T E (emit b : CM Map Nat) T :=
  fun g a g' hT _ h => by
    have h' : some (g.bo, if g.drop then ({ g with bo := g.bo + 1 } : Gen Map) else
        ({ g with bo := g.bo + 1, blocks := HoonMap.put g.blocks g.bo b } : Gen Map)) = some (a, g') := h
    cases h'
    by_cases hd : g.drop = true
    · rw [ite_eq_left hd]
      exact ⟨⟨fun x b' hx => Nat.lt_succ_of_lt (hT.lab x b' hx), hT.tgt, fun t ht => hT.new t (Nat.le_of_succ_le ht)⟩,
        ⟨Nat.le_succ _, fun _ b' h => ⟨b', h, Or.inl rfl⟩, fun _ _ h => h⟩, hT.new _ (Nat.le_refl _)⟩
    · rw [ite_eq_right hd]
      refine ⟨⟨fun x b' hx => ?_, fun x b' hx => ?_, fun t ht => hT.new t (Nat.le_of_succ_le ht)⟩,
        ⟨Nat.le_succ _, fun x b' hx => ⟨b', ?_, Or.inl rfl⟩, fun x hx hn => ?_⟩, hT.new _ (Nat.le_refl _)⟩
      · have hx' : HoonMap.get (HoonMap.put g.blocks g.bo b) x = some b' := hx
        rw [HoonMap.get_put] at hx'
        show x < g.bo + 1
        split at hx'
        · omega
        · exact Nat.lt_succ_of_lt (hT.lab x b' hx')
      · have hx' : HoonMap.get (HoonMap.put g.blocks g.bo b) x = some b' := hx
        rw [HoonMap.get_put] at hx'
        split at hx'
        · cases hx'; exact hb
        · exact hT.tgt x b' hx'
      · show HoonMap.get (HoonMap.put g.blocks g.bo b) x = some b'
        rw [HoonMap.get_put, ite_eq_right (Nat.ne_of_lt (hT.lab x b' hx))]; exact hx
      · show HoonMap.get (HoonMap.put g.blocks g.bo b) x = none
        rw [HoonMap.get_put, ite_eq_right (Nat.ne_of_lt hx)]; exact hn

/-- `+emir` of a label that is a block: the new block has no parameter and its targets have `T`. -/
theorem Tg.emir (o : Nat) (b : Blob) (ho : E o) (hp : b.par = []) (hb : ∀ t ∈ finTargets b.fin, T t) :
    Tg (Map := Map) T E (emir o b : CM Map Unit) (fun _ => True) := fun g a g' hT hE h => by
  have h' : some ((), if g.drop then g else ({ g with blocks := HoonMap.put g.blocks o b } : Gen Map)) =
      some (a, g') := h
  cases h'
  by_cases hd : g.drop = true
  · rw [ite_eq_left hd]; exact ⟨hT, BExt.refl _, trivial⟩
  · rw [ite_eq_right hd]
    have hblk := hE o ho
    unfold Blk at hblk
    cases hbo : HoonMap.get g.blocks o with
    | none => rw [hbo] at hblk; cases hblk
    | some b0 =>
      refine ⟨⟨fun x b' hx => ?_, fun x b' hx => ?_, hT.new⟩,
        ⟨Nat.le_refl _, fun x b' hx => ?_, fun x _ hn => ?_⟩, trivial⟩
      · have hx' : HoonMap.get (HoonMap.put g.blocks o b) x = some b' := hx
        rw [HoonMap.get_put] at hx'
        show x < g.bo
        split at hx'
        · rename_i e; rw [e]; exact hT.lab o b0 hbo
        · exact hT.lab x b' hx'
      · have hx' : HoonMap.get (HoonMap.put g.blocks o b) x = some b' := hx
        rw [HoonMap.get_put] at hx'
        split at hx'
        · cases hx'; exact hb
        · exact hT.tgt x b' hx'
      · show ∃ b'', HoonMap.get (HoonMap.put g.blocks o b) x = some b'' ∧ _
        rw [HoonMap.get_put]
        by_cases e : x = o
        · rw [ite_eq_left e]; exact ⟨b, rfl, Or.inr hp⟩
        · rw [ite_eq_right e]; exact ⟨b', hx, Or.inl rfl⟩
      · show HoonMap.get (HoonMap.put g.blocks o b) x = none
        rw [HoonMap.get_put, ite_eq_right (fun e => by rw [e, hbo] at hn; cases hn)]; exact hn

/-- `+hop-of` of `o`, then the rest: the label is a block from there on, the targets of the block have `T`. -/
theorem Tg.hopOf {β : Type} (o : Nat) (body : Bool) {f : Blob × Jmp → CM Map β} {R : β → Prop}
    (hf : ∀ p : Blob × Jmp, (∀ t ∈ finTargets p.1.fin, T t) → T p.2.there →
      Tg T (fun x => E x ∨ x = o) (f p) R) : Tg T E (hopOf o body >>= f) R := fun g b g' hT hE h => by
  have h' : (Comp.hopOf o body g).bind (fun p => f p.1 p.2) = some (b, g') := h
  cases hh : Comp.hopOf o body g with
  | none => rw [hh] at h'; cases h'
  | some p =>
    rw [hh] at h'
    unfold Comp.hopOf at hh
    cases hb : HoonMap.get g.blocks o with
    | none => simp [hb] at hh
    | some b0 =>
      simp only [hb, Option.bind_some] at hh
      split at hh
      · split at hh
        · rename_i t hfin
          split at hh
          · cases hh
            have ht : ∀ t' ∈ finTargets b0.fin, T t' := hT.tgt o b0 hb
            refine hf (b0, t) ht (ht t.there (by rw [hfin]; simp [finTargets])) g b g' hT (fun x hx => ?_) h'
            rcases hx with hx | rfl
            · exact hE x hx
            · unfold Blk; rw [hb]; rfl
          · cases hh
        · cases hh
      · cases hh

/-- `+got:by` of the block `o`, then the rest: the label is a block from there on, the targets of the block
have `T`. -/
theorem Tg.blobAt {β : Type} (o : Nat) {f : Blob → CM Map β} {R : β → Prop}
    (hf : ∀ p : Blob, (∀ t ∈ finTargets p.fin, T t) → Tg T (fun x => E x ∨ x = o) (f p) R) :
    Tg T E (blobAt o >>= f) R := fun g b g' hT hE h => by
  have h' : (Comp.blobAt o g).bind (fun p => f p.1 p.2) = some (b, g') := h
  unfold Comp.blobAt at h'
  cases hb : HoonMap.get g.blocks o with
  | none => simp [hb] at h'
  | some b0 =>
    simp only [hb, Option.map_some, Option.bind_some] at h'
    refine hf b0 (hT.tgt o b0 hb) g b g' hT (fun x hx => ?_) h'
    rcases hx with hx | rfl
    · exact hE x hx
    · unfold Blk; rw [hb]; rfl

theorem Tg.foldlM {α β : Type} {Q : β → Prop} (f : β → α → CM Map β) (hf : ∀ b a, Q b → Tg T E (f b a) Q) :
    ∀ (l : List α) (b : β), Q b → Tg (Map := Map) T E (l.foldlM f b) Q := by
  intro l
  induction l with
  | nil => intro b hb; exact Tg.pure b hb
  | cons a l ih =>
    intro b hb
    rw [List.foldlM_cons]
    exact Tg.bind (hf b a hb) fun b' hb' => ih b' hb'

/-! ## 3. The functions of the text of `+soft-emit` -/

theorem finTargets_jumpOpR (b : Bell) (rin : Option Ring) (pes : Option Nat) (sub : List Nat) :
    finTargets (jumpOpR b rin pes sub) = [] := by
  cases rin <;> cases pes <;> rfl

/-- The targets of a terminator have `T`, from the hypotheses in scope. -/
macro "tgt_tac" : tactic => `(tactic|
  (intro t ht; simp [finTargets, jmp0] at ht <;>
    first | (subst ht; assumption) | (rcases ht with h1 | h1 <;> (subst h1; assumption))))

theorem monoTryLoop_tg (fail : Nat) (hf : T fail) : ∀ (ned : Need) (r o : Nat), T o →
    Tg (Map := Map) T E (monoTryLoop fail ned r o : CM Map Nat) T := by
  intro ned
  induction ned with
  | none => intro r o ho; unfold Comp.monoTryLoop; exact Tg.pure _ ho
  | lax _ _ _ _ => intro r o ho; unfold Comp.monoTryLoop; exact Tg.crash
  | this rn =>
    intro r o ho; unfold Comp.monoTryLoop
    split
    · exact Tg.crash
    · exact Tg.emit _ (by tgt_tac)
  | pair h t ihh iht =>
    intro r o ho; unfold Comp.monoTryLoop
    refine Tg.bindK KeepsB.re (fun rt => ?_)
    refine Tg.bindK KeepsB.re (fun rh => ?_)
    refine Tg.bind (iht rt o ho) (fun ot hot => ?_)
    refine Tg.bind (ihh rh ot hot) (fun oh hoh => ?_)
    refine Tg.bind (Tg.emit _ (by tgt_tac)) (fun os hos => ?_)
    exact Tg.emit _ (by tgt_tac)
  | both rn h t ihh iht =>
    intro r o ho; unfold Comp.monoTryLoop
    refine Tg.bindK KeepsB.re (fun rt => ?_)
    refine Tg.bindK KeepsB.re (fun rh => ?_)
    refine Tg.bind (iht rt o ho) (fun ot hot => ?_)
    refine Tg.bind (ihh rh ot hot) (fun oh hoh => ?_)
    split
    · exact Tg.crash
    · refine Tg.bind (Tg.emit _ (by tgt_tac)) (fun os hos => ?_)
      exact Tg.emit _ (by tgt_tac)

theorem softTry_tg (src : Nat) (ned : Need) (pre f nxt : Nat) (hn : T nxt) :
    Tg (Map := Map) T E (softTry src ned pre f nxt : CM Map Nat) T := by
  unfold Comp.softTry
  refine Tg.bind (Tg.emit _ (by tgt_tac)) (fun merge hm => ?_)
  refine Tg.bindK (KeepsB.needOrdAllocRegs _) (fun tem => ?_)
  refine Tg.bind (Tg.emit _ (by tgt_tac)) (fun good hg => ?_)
  refine Tg.bindK KeepsB.re (fun zero => ?_)
  refine Tg.bindK KeepsB.re (fun one => ?_)
  refine Tg.bind (Tg.emit _ (by tgt_tac)) (fun bad hb => ?_)
  exact monoTryLoop_tg bad hb tem src good hg

theorem softFlagLoop_tg (f0 : Nat) : ∀ (tops : List (Nat × Nat × Need)) (fla : List Nat) (nxt : Nat), T nxt →
    Tg (Map := Map) T E (softFlagLoop f0 tops fla nxt : CM Map (Nat × Nat)) (fun p => T p.1) := by
  intro tops
  induction tops with
  | nil => intro fla nxt hn; unfold Comp.softFlagLoop; exact Tg.pure _ hn
  | cons q tops ih =>
    intro fla nxt hn
    obtain ⟨a, r, ned⟩ := q
    cases fla with
    | nil => unfold Comp.softFlagLoop; exact Tg.crash
    | cons fl fla =>
      unfold Comp.softFlagLoop
      refine Tg.bind (softTry_tg r ned _ fl nxt hn) (fun n hn' => ?_)
      refine Tg.bind (ih fla n hn') (fun p hp => ?_)
      obtain ⟨fir, x⟩ := p
      exact Tg.pure _ hp

theorem softFlag_tg (s : SoftCall) (ops : List Pole) (tries : List (Nat × Nat × Need)) (ht lt : Jmp)
    (fail : Nat) (hh : E s.head) (hl : E s.last) (h1 : T ht.there) (h2 : T lt.there) (h3 : T fail) :
    Tg (Map := Map) T E (softFlag s ops tries ht lt fail : CM Map Nat) (fun _ => True) := by
  unfold Comp.softFlag
  refine Tg.bindK KeepsB.re (fun f0 => ?_)
  refine Tg.bindK (KeepsB.reN _) (fun fla => ?_)
  refine Tg.bind (softFlagLoop_tg f0 _ _ _ h1) (fun p hp => ?_)
  obtain ⟨first, f⟩ := p
  have hp' : T first := hp
  refine Tg.bind (Tg.emir _ _ hh rfl (by tgt_tac)) (fun _ _ => ?_)
  refine Tg.bind (Tg.emir _ _ hl rfl (by tgt_tac)) (fun _ _ => ?_)
  exact Tg.pure _ trivial

/-- **`+soft-walk-emit` on the blocks and the targets**: the new blocks target one another and `nxt`; the block to
enter has `T`. -/
theorem softWalkM_tg : ∀ (ned : Need) (src : Nat) (k : Sock) (res nxt : Nat), T nxt →
    Tg (Map := Map) T E (softWalkM src ned k res nxt : CM Map Nat) T := by
  intro ned
  induction ned with
  | none =>
    intro src k res nxt hn; unfold Comp.softWalkM
    split
    · exact Tg.pure _ hn
    · split
      · split
        · exact Tg.emit _ (by tgt_tac)
        · exact Tg.crash
      · rename_i heq; cases heq
      · rename_i hx _; exact (hx rfl).elim
  | lax _ _ _ _ =>
    intro src k res nxt hn; unfold Comp.softWalkM
    split
    · exact Tg.pure _ hn
    · split
      · rename_i heq; cases heq
      · rename_i heq; cases heq
      · exact Tg.crash
  | this r =>
    intro src k res nxt hn; unfold Comp.softWalkM
    split
    · exact Tg.pure _ hn
    · split
      · rename_i heq; cases heq
      · rename_i heq; cases heq
      · exact Tg.crash
  | both r h t _ _ =>
    intro src k res nxt hn; unfold Comp.softWalkM
    split
    · exact Tg.pure _ hn
    · split
      · rename_i heq; cases heq
      · rename_i heq; cases heq
      · exact Tg.crash
  | pair h t ihh iht =>
    intro src k res nxt hn; unfold Comp.softWalkM
    split
    · exact Tg.pure _ hn
    · split
      · rename_i heq; cases heq
      · rename_i h' t' heq
        cases heq
        refine Tg.bind (Tg.emit _ (by tgt_tac)) (fun mer hmer => ?_)
        refine Tg.bind (Tg.emit _ (by tgt_tac)) (fun atm hatm => ?_)
        refine Tg.bindK KeepsB.re (fun rh => ?_)
        refine Tg.bindK KeepsB.re (fun rt => ?_)
        refine Tg.bindK (by split <;> first | exact KeepsB.re | exact KeepsB.pure _) (fun ph => ?_)
        refine Tg.bindK (by split <;> first | exact KeepsB.re | exact KeepsB.pure _) (fun pt => ?_)
        refine Tg.bindK KeepsB.re (fun c => ?_)
        refine Tg.bind (Tg.emit _ (by tgt_tac)) (fun con hcon => ?_)
        refine Tg.bind (iht _ _ _ _ hcon) (fun wt hwt => ?_)
        refine Tg.bind (ihh _ _ _ _ hwt) (fun wh hwh => ?_)
        refine Tg.bind (Tg.emit _ (by tgt_tac)) (fun cel hcel => ?_)
        exact Tg.emit _ (by tgt_tac)
      · rename_i hx; exact (hx _ _ rfl).elim

/-- **`+soft-walks` on the blocks and the targets.** -/
theorem softWalksM_tg : ∀ (wal : List SoftWalk) (nxt : Nat), T nxt →
    Tg (Map := Map) T E (softWalksM wal nxt : CM Map Nat) T := by
  intro wal
  induction wal with
  | nil => intro nxt hn; exact Tg.pure nxt hn
  | cons j wal ih =>
    intro nxt hn
    show Tg T E (List.foldrM (fun (j : SoftWalk) n => softWalkM j.1 j.2.1 j.2.2.1 j.2.2.2 n) nxt (j :: wal)) T
    rw [List.foldrM_cons]
    exact Tg.bind (ih nxt hn) fun n hn' => softWalkM_tg _ _ _ _ _ hn'

theorem softEmitMean_tg (aux : Option Noun) (out : Nat) (flag : Nat → CM Map Nat)
    (wal : List SoftWalk) (kon : List Pole) (rub : Nat) (ho : T out)
    (hflag : ∀ fail, T fail → Tg T E (flag fail) (fun _ => True)) :
    Tg (Map := Map) T E (softEmitMean aux out flag wal kon rub : CM Map Unit) (fun _ => True) := by
  unfold Comp.softEmitMean
  split
  · exact Tg.crash
  · rename_i body
    refine Tg.bind (Tg.emit _ (by tgt_tac)) (fun fail0 hfa0 => ?_)
    refine Tg.bind (softWalksM_tg wal fail0 hfa0) (fun fail hfa => ?_)
    exact Tg.bind (hflag fail hfa) (fun _ _ => Tg.pure _ trivial)

/-- `+soft-back`: one new block; its terminator (a jump by subject, or `%dox` behind the call by subject and
`+conv`) has no target. -/
theorem softBack_tg (mine : Rets) (kon : List Pole) (b : Bell) (rin : Option Ring) (rub : Nat) :
    Tg (Map := Map) T E (softBack mine kon b rin rub : CM Map Nat) T := by
  unfold Comp.softBack
  split
  · exact Tg.emit _ (by intro t ht; cases rin <;> cases ht)
  · refine Tg.bindK KeepsB.re (fun w => ?_)
    refine Tg.bindK (KeepsB.retsRegs _) (fun v => ?_)
    refine Tg.bindK (KeepsB.lest _) (fun _ => ?_)
    refine Tg.bindK (KeepsB.conv _ _ _) (fun ops => ?_)
    exact Tg.emit _ (by intro t ht; cases ht)

/-- **`+soft-emit` on the blocks and the targets**: from a state of `TOK T` where the labels of `E` are blocks,
for a call whose `out` has `T` (kinds 0 and 2) and whose `plain` is a label of `E` (kind 0). -/
theorem softEmit_tg [HoonMapKeys Map] (mine : Rets) (o : Nat) (s : SoftCall) (hout : s.kin ≠ 1 → T s.out)
    (hpl : s.kin = 0 → E s.plain) :
    Tg (Map := Map) T E (softEmit mine o s : CM Map Unit) (fun _ => True) := by
  unfold Comp.softEmit
  split
  · exact Tg.pure _ trivial
  · split
    · exact Tg.crash
    · refine Tg.bindK (KeepsB.softCutsM _ _ _ _ _ _ _) (fun p => ?_)
      obtain ⟨opsC, topsC⟩ := p
      dsimp only
      split
      · exact Tg.crash
      · refine Tg.hopOf s.head true (fun p hfin hth => ?_)
        obtain ⟨hed, ht⟩ := p
        have hth' : T ht.there := hth
        have hfin' : ∀ t ∈ finTargets hed.fin, T t := hfin
        dsimp only
        split
        · exact Tg.emir _ _ (Or.inr rfl) rfl hfin'
        · refine Tg.hopOf s.last false (fun p _ hlt => ?_)
          obtain ⟨x, lt⟩ := p
          have hlt' : T lt.there := hlt
          refine Tg.bindK (KeepsB.softConsM _ _ _ _) (fun p => ?_)
          obtain ⟨wal, kon, rub⟩ := p
          dsimp only
          split
          · rename_i hk2
            exact softEmitMean_tg _ _ _ _ _ _ (hout (by rw [hk2]; decide)) (fun fail hf =>
              softFlag_tg s _ _ ht lt fail (Or.inl (Or.inr rfl)) (Or.inr rfl) hth' hlt' hf)
          · refine Tg.bind (Q := T) ?_ (fun pes hpes => ?_)
            · split
              · exact softBack_tg _ _ _ _ _
              · split
                · rename_i hk0
                  have hso : T s.out := hout (by rw [hk0]; decide)
                  refine Tg.bindK (KeepsB.retsRegs _) (fun opt => ?_)
                  refine Tg.bindK (KeepsB.retsRegs _) (fun mer => ?_)
                  refine Tg.bindK (KeepsB.lest _) (fun p => ?_)
                  obtain ⟨o0, orest⟩ := p
                  dsimp only
                  refine Tg.bindK (KeepsB.liftO _) (fun movs => ?_)
                  refine Tg.bind (Tg.emit _ (by tgt_tac)) (fun merge hm => ?_)
                  refine Tg.bind (Tg.emir _ _ (Or.inl (Or.inl (hpl hk0))) rfl (by tgt_tac)) (fun _ _ => ?_)
                  refine Tg.bindK KeepsB.re (fun proPes => ?_)
                  refine Tg.bindK (KeepsB.retsRegs _) (fun pv => ?_)
                  refine Tg.bindK (KeepsB.conv _ _ _) (fun kon' => ?_)
                  exact Tg.emit _ (by tgt_tac)
                · exact Tg.crash
            · refine Tg.bind (Tg.emit _ (by tgt_tac)) (fun fail0 hfa0 => ?_)
              refine Tg.bind (softWalksM_tg wal fail0 hfa0) (fun fail hfa => ?_)
              refine Tg.bindK KeepsB.get (fun g => ?_)
              split
              · exact Tg.crash
              · refine Tg.bind (softFlag_tg s _ _ ht lt fail (Or.inl (Or.inr rfl)) (Or.inr rfl) hth' hlt' hfa)
                  (fun _ _ => ?_)
                exact Tg.pure _ trivial
              · refine Tg.bind (Q := T) (Tg.foldlM _ (fun nxt q hnxt => ?_) _ _ hlt') (fun first hfirst => ?_)
                · obtain ⟨a, r, n⟩ := q
                  exact monoTryLoop_tg fail hfa n r nxt hnxt
                · refine Tg.bind (Tg.emir _ _ (Or.inl (Or.inr rfl)) rfl hfin') (fun _ _ => ?_)
                  exact Tg.emir _ _ (Or.inr rfl) rfl (by tgt_tac)

/-! ## 4. The fold and `+soft-done` -/

/-- **The fold of `+soft-done` on the blocks and the targets**: `out` of every call of kind 0 or 2 has `T`, and
`plain` of every call of kind 0 is a block of the state before. -/
theorem softDoneL_tg [HoonMapKeys Map] : ∀ (l : List (Nat × SoftCall)) (g g' : Gen Map), TOK T g →
    (∀ p ∈ l, (p.2.kin ≠ 1 → T p.2.out) ∧ (p.2.kin = 0 → Blk g p.2.plain)) →
    softDoneL (softEmit mine) l g = some ((), g') → TOK T g' ∧ BExt g g'
  | [], g, g', hT, _, h => by
    have h' : some ((), g) = some ((), g') := h
    cases h'; exact ⟨hT, BExt.refl _⟩
  | (o, s) :: rest, g, g', hT, hl, h => by
    have h' : (softEmit mine o s g).bind (fun p => softDoneL (softEmit mine) rest p.2) = some ((), g') := h
    cases he : softEmit mine o s g with
    | none => rw [he] at h'; cases h'
    | some p =>
      rw [he] at h'
      obtain ⟨hs1, hs2⟩ := hl (o, s) List.mem_cons_self
      obtain ⟨t1, e1, _⟩ := softEmit_tg (T := T) (E := fun x => s.kin = 0 ∧ x = s.plain) mine o s hs1
        (fun hk => ⟨hk, rfl⟩) g p.1 p.2 hT (fun x hx => by rw [hx.2]; exact hs2 hx.1) he
      obtain ⟨t2, e2⟩ := softDoneL_tg rest p.2 g' t1
        (fun q hq => ⟨(hl q (List.mem_cons_of_mem _ hq)).1,
          fun hk => e1.blk ((hl q (List.mem_cons_of_mem _ hq)).2 hk)⟩) h'
      exact ⟨t2, e1.trans e2⟩

/-- **`+soft-done` on the blocks and the targets.** -/
theorem softDone_tg [HoonMapKeys Map] (tapS : Map SoftCall → List (Nat × SoftCall)) {st : GenSf Map}
    {g' : Gen Map} (h : softDone (softEmit mine) tapS st = some g') (hT : TOK T st.g)
    (hl : ∀ p ∈ tapS st.soft, (p.2.kin ≠ 1 → T p.2.out) ∧ (p.2.kin = 0 → Blk st.g p.2.plain)) :
    TOK T g' ∧ BExt st.g g' := by
  unfold Comp.softDone at h
  by_cases hd : st.g.drop = true
  · rw [ite_eq_left hd] at h; cases h; exact ⟨hT, BExt.refl _⟩
  · rw [ite_eq_right hd] at h
    cases hm : softDoneL (softEmit mine) (tapS st.soft) st.g with
    | none => rw [hm] at h; cases h
    | some p =>
      rw [hm] at h
      cases h
      obtain ⟨u, g2⟩ := p
      cases u
      exact softDoneL_tg _ st.g g2 hT hl hm

/-- **No terminator behind `+soft-done` has the label `z` among its targets** (D3 of `proofs/Sound/Compile` with `z`
the block of `then.nex`; the second half of D4 with `z = 0`): when none had before, `z` is below `bo-gen`, the blocks
are below `bo-gen`, and `z` is `out` of no open call of kind 0 or 2; `plain` of a call of kind 0 is a block. -/
theorem softDone_noTarget [HoonMapKeys Map] (tapS : Map SoftCall → List (Nat × SoftCall)) {st : GenSf Map}
    {g' : Gen Map} (h : softDone (softEmit mine) tapS st = some g') (z : Nat) (hz : z < st.g.bo)
    (hlab : ∀ x b, HoonMap.get st.g.blocks x = some b → x < st.g.bo)
    (htgt : ∀ x b, HoonMap.get st.g.blocks x = some b → z ∉ finTargets b.fin)
    (hout : ∀ p ∈ tapS st.soft, p.2.kin ≠ 1 → p.2.out ≠ z)
    (hpl : ∀ p ∈ tapS st.soft, p.2.kin = 0 → Blk st.g p.2.plain) :
    ∀ x b, HoonMap.get g'.blocks x = some b → z ∉ finTargets b.fin := by
  obtain ⟨t1, _⟩ := softDone_tg (T := fun t => t ≠ z) tapS h
    ⟨hlab, fun x b hb t ht e => htgt x b hb (by rw [← e]; exact ht), fun t ht e => by omega⟩
    (fun p hp => ⟨hout p hp, hpl p hp⟩)
  intro x b hb hin
  exact t1.tgt x b hb z hin rfl

/-- **No block appears behind `+soft-done` at a label below `bo-gen`** that had none (the first half of D4 of
`proofs/Sound/Compile` at the label 0), and **a block stays, with its parameters or with none** (D5: the block of
`then.nex` is there with no parameter). -/
theorem softDone_blocks [HoonMapKeys Map] (tapS : Map SoftCall → List (Nat × SoftCall)) {st : GenSf Map}
    {g' : Gen Map} (h : softDone (softEmit mine) tapS st = some g')
    (hlab : ∀ x b, HoonMap.get st.g.blocks x = some b → x < st.g.bo)
    (hpl : ∀ p ∈ tapS st.soft, p.2.kin = 0 → Blk st.g p.2.plain) : BExt st.g g' :=
  (softDone_tg (T := fun _ => True) tapS h ⟨hlab, fun _ _ _ _ _ => trivial, fun _ _ => trivial⟩
    (fun p hp => ⟨fun _ => trivial, hpl p hp⟩)).2

theorem softDone_noBlock [HoonMapKeys Map] (tapS : Map SoftCall → List (Nat × SoftCall)) {st : GenSf Map}
    {g' : Gen Map} (h : softDone (softEmit mine) tapS st = some g')
    (hlab : ∀ x b, HoonMap.get st.g.blocks x = some b → x < st.g.bo)
    (hpl : ∀ p ∈ tapS st.soft, p.2.kin = 0 → Blk st.g p.2.plain) {z : Nat} (hz : z < st.g.bo)
    (hn : HoonMap.get st.g.blocks z = none) : HoonMap.get g'.blocks z = none :=
  (softDone_blocks tapS h hlab hpl).none z hz hn

theorem softDone_par [HoonMapKeys Map] (tapS : Map SoftCall → List (Nat × SoftCall)) {st : GenSf Map}
    {g' : Gen Map} (h : softDone (softEmit mine) tapS st = some g')
    (hlab : ∀ x b, HoonMap.get st.g.blocks x = some b → x < st.g.bo)
    (hpl : ∀ p ∈ tapS st.soft, p.2.kin = 0 → Blk st.g p.2.plain) {z : Nat}
    (hb : ∃ b, HoonMap.get st.g.blocks z = some b ∧ b.par = []) :
    ∃ b, HoonMap.get g'.blocks z = some b ∧ b.par = [] := by
  obtain ⟨b, hb1, hb2⟩ := hb
  obtain ⟨b', hb', hp⟩ := (softDone_blocks tapS h hlab hpl).keep z b hb1
  exact ⟨b', hb', hp.elim (fun e => e.trans hb2) id⟩

end Formalization.SkaModel.RunSpec
