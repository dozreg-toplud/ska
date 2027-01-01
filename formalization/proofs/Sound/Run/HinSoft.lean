import proofs.Sound.Run.HinWalk
import proofs.Sound.Run.SoftBlocks
import proofs.Sound.Run.RunSoftHyb

/-! # `+soft-emit` keeps the bracket of the hints

`+soft-emit` of an open call puts new blocks at fresh labels and rewrites three old blocks: the head of the call,
`last`, and `plain` of a call of kind 0 (`+emir`).  The frame of the walk (`Fr G Fresh (Emb G)`,
`proofs/Sound/Run/HinCore.lean`) does not fit it: the block that replaces `last` is right only by what the new
blocks do, and what they do is known from `Emb` of a state where `last` still holds its old block.  So this file
reads the whole step against the blocks of the state behind it:

* `F`: the blocks of the state behind the step; `B0`: the blocks of the state before it; `P`: the labels still to be
  rewritten.
* `InS B0 P g`: `g` emits code, the labels of `P` are below `bo-gen` and hold their first block, no block is at
  `bo-gen` or above.
* `Sub F P g`: every block of `g` at a label outside `P` is the block of `F` there.
* `Tp B0 F P P' m Q`: the step `m` takes a state of `InS B0 P` to a state of `InS B0 P'`, and if `Sub F P'` holds
  behind it then `Sub F P` held before it and the result has `Q`.

`+emit` hands back a label whose block in `F` is the block emitted; `+emir` of a label of `P` takes it out of `P`.
The facts about `G`, which satisfies `Emb` at `F`, follow at the end of each definition from the blocks of `F`:

* `monoTryLoop_tp`: the block to enter is safe where the block behind and the block of the failure are, and the
  block behind is safe where the block to enter is;
* `softTry_tp`, `softFlagLoop_tp`: the block to enter is safe exactly where the block behind is;
* `softWalksM_tp`: the block to enter is safe where the block behind is;
* `softBack_tp`: the block of a tail call by subject is safe with no hint open;
* `softEmit_tp`: each of the three old blocks is safe, in the sense of `G`, exactly where its first text says. -/

namespace Formalization.SkaModel.HK

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.RunSpec

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {Map : Type → Type} [HoonMap Map]

/-! ## 1. The triple -/

/-- The state of a step of `+soft-emit`: it emits code, the labels still to be rewritten are below `bo-gen` and hold
their first block, and no block is at `bo-gen` or above. -/
structure InS (B0 : Nat → Option Blob) (P : Nat → Prop) (g : Gen Map) : Prop where
  drop : g.drop = false
  lt : ∀ x, P x → x < g.bo
  fresh : ∀ o, g.bo ≤ o → HoonMap.get g.blocks o = none
  old : ∀ x, P x → HoonMap.get g.blocks x = B0 x

/-- Every block at a label that is not to be rewritten is the block of `F`. -/
def Sub (F : Nat → Option Blob) (P : Nat → Prop) (g : Gen Map) : Prop :=
  ∀ o b, ¬ P o → HoonMap.get g.blocks o = some b → F o = some b

/-- **The triple** (see the head of the file). -/
def Tp (B0 F : Nat → Option Blob) (P P' : Nat → Prop) {α : Type} (m : CM Map α) (Q : α → Prop) : Prop :=
  ∀ g a g', m g = some (a, g') → InS B0 P g → InS B0 P' g' ∧ (Sub F P' g' → Sub F P g ∧ Q a)

section Comb

variable {B0 F : Nat → Option Blob} {P P' P1 : Nat → Prop}

theorem Tp.pure {α : Type} {Q : α → Prop} (a : α) (hQ : Q a) :
    Tp (Map := Map) B0 F P P (Pure.pure a : CM Map α) Q := fun g a' g' h hi => by
  have h' : some (a, g) = some (a', g') := h
  cases h'; exact ⟨hi, fun hs => ⟨hs, hQ⟩⟩

theorem Tp.crash {α : Type} {Q : α → Prop} : Tp (Map := Map) B0 F P P' (crashM : CM Map α) Q :=
  fun g a g' h _ => by cases h

theorem Tp.none {α : Type} {Q : α → Prop} : Tp (Map := Map) B0 F P P' (fun _ => Option.none : CM Map α) Q :=
  fun g a g' h _ => by cases h

/-- The fact of the first step is a premise of the post of the rest. -/
theorem Tp.bind {α β : Type} {m : CM Map α} {f : α → CM Map β} {Qm : α → Prop} {Q : β → Prop}
    (hm : Tp B0 F P P1 m Qm) (hf : ∀ a, Tp B0 F P1 P' (f a) (fun b => Qm a → Q b)) :
    Tp B0 F P P' (m >>= f) Q := fun g b g' h hi => by
  obtain ⟨a, g1, e1, e2⟩ := bind_some' h
  obtain ⟨i1, k1⟩ := hm g a g1 e1 hi
  obtain ⟨i2, k2⟩ := hf a g1 b g' e2 i1
  refine ⟨i2, fun hs => ?_⟩
  obtain ⟨s1, q2⟩ := k2 hs
  obtain ⟨s0, q1⟩ := k1 s1
  exact ⟨s0, q2 q1⟩

theorem Tp.mono {α : Type} {m : CM Map α} {Q0 Q : α → Prop} (h : Tp B0 F P P' m Q0) (hq : ∀ a, Q0 a → Q a) :
    Tp B0 F P P' m Q := fun g a g' e hi => by
  obtain ⟨i1, k1⟩ := h g a g' e hi
  exact ⟨i1, fun hs => ⟨(k1 hs).1, hq a (k1 hs).2⟩⟩

/-- A step that writes neither the blocks nor `bo-gen` nor the mode, with a fact of its result that holds whatever
the state. -/
theorem Tp.keeps {α : Type} {m : CM Map α} {Q : α → Prop} (hB : KeepsB m) (hC : KeepsCD m)
    (hv : ∀ g a g', m g = some (a, g') → Q a) : Tp B0 F P P m Q := fun g a g' e hi => by
  obtain ⟨hb, ho⟩ := hB g a g' e
  obtain ⟨-, hd⟩ := hC g a g' e
  refine ⟨⟨hd.trans hi.drop, fun x hx => ho ▸ hi.lt x hx, fun o ho' => ?_, fun x hx => ?_⟩, fun hs => ⟨?_, hv g a g' e⟩⟩
  · rw [hb]; exact hi.fresh o (ho ▸ ho')
  · rw [hb]; exact hi.old x hx
  · intro o b hp hg; exact hs o b hp (hb ▸ hg)

theorem Tp.bindK {α β : Type} {m : CM Map α} {f : α → CM Map β} {Q : β → Prop}
    (hB : KeepsB m) (hC : KeepsCD m) (hf : ∀ a, Tp B0 F P P' (f a) Q) : Tp B0 F P P' (m >>= f) Q :=
  Tp.bind (Tp.keeps (Q := fun _ => True) hB hC (fun _ _ _ _ => trivial)) (fun a => Tp.mono (hf a) (fun _ h _ => h))

/-- `+emit`: the block of `F` at the label is the block emitted. -/
theorem Tp.emit (b : Blob) : Tp (Map := Map) B0 F P P (emit b : CM Map Nat) (fun o => F o = some b) :=
  fun g a g' e hi => by
    obtain ⟨ha, hbo, hd, hb⟩ := emit_spec e
    simp only [hi.drop, Bool.false_eq_true, ↓reduceIte] at hb
    have hget : ∀ x, x ≠ g.bo → HoonMap.get g'.blocks x = HoonMap.get g.blocks x := fun x hx => by
      rw [hb, HoonMap.get_put, ite_eq_right hx]
    refine ⟨⟨hd.trans hi.drop, fun x hx => by have := hi.lt x hx; omega, fun o ho => ?_, fun x hx => ?_⟩,
      fun hs => ⟨fun o b' hp hg => ?_, ?_⟩⟩
    · rw [hget o (by omega)]; exact hi.fresh o (by omega)
    · rw [hget x (Nat.ne_of_lt (hi.lt x hx))]; exact hi.old x hx
    · have hne : o ≠ g.bo := fun e' => by rw [e', hi.fresh g.bo (Nat.le_refl _)] at hg; cases hg
      exact hs o b' hp (by rw [hget o hne]; exact hg)
    · refine hs a b (fun hp => ?_) (by rw [hb, ha, HoonMap.get_put, ite_eq_left rfl])
      have := hi.lt a hp; omega

/-- `+emir` of a label still to be rewritten: it is rewritten, and the block of `F` there is the new one. -/
theorem Tp.emir (x : Nat) (b : Blob) (hx : P x) :
    Tp (Map := Map) B0 F P (fun y => P y ∧ y ≠ x) (emir x b : CM Map Unit) (fun _ => F x = some b) :=
  fun g a g' e hi => by
    cases a
    obtain ⟨hb, hbo, hd⟩ := emir_spec e hi.drop
    have hget : ∀ y, y ≠ x → HoonMap.get g'.blocks y = HoonMap.get g.blocks y := fun y hy => by
      rw [hb, HoonMap.get_put, ite_eq_right hy]
    refine ⟨⟨hd, fun y hy => hbo ▸ hi.lt y hy.1, fun o ho => ?_, fun y hy => ?_⟩, fun hs => ⟨fun o b' hp hg => ?_, ?_⟩⟩
    · rw [hget o (by have := hi.lt x hx; omega)]; exact hi.fresh o (hbo ▸ ho)
    · rw [hget y hy.2]; exact hi.old y hy.1
    · have hne : o ≠ x := fun e' => hp (e' ▸ hx)
      exact hs o b' (fun hp' => hp hp'.1) (by rw [hget o hne]; exact hg)
    · exact hs x b (fun hp => hp.2 rfl) (by rw [hb, HoonMap.get_put, ite_eq_left rfl])

/-- `+hop-of` of a label still to be rewritten: its first block, of the asserted form. -/
theorem Tp.hopOf (x : Nat) (body : Bool) (hx : P x) :
    Tp (Map := Map) B0 F P P (hopOf x body : CM Map (Blob × Jmp))
      (fun p => B0 x = some p.1 ∧ p.1.par = [] ∧ (body = true ∨ p.1.body = []) ∧ p.1.fin = Termin.hop p.2 ∧
        p.2.args = []) :=
  fun g a g' e hi => by
    unfold Comp.hopOf at e
    obtain ⟨b, hg, e⟩ := Option.bind_eq_some_iff.1 e
    split at e
    · rename_i hc
      split at e
      · rename_i t hfin
        split at e
        · rename_i ha
          cases e
          exact ⟨hi, fun hs => ⟨hs, (hi.old x hx).symm.trans hg, hc.1, hc.2, hfin, ha⟩⟩
        · exact nomatch e
      · exact nomatch e
    · exact nomatch e

theorem Tp.foldlM {α β : Type} {Q : β → Prop} (f : β → α → CM Map β)
    (hf : ∀ b a, Tp B0 F P P (f b a) (fun b' => Q b → Q b')) :
    ∀ (l : List α) (b : β), Tp (Map := Map) B0 F P P (l.foldlM f b) (fun c => Q b → Q c) := by
  intro l
  induction l with
  | nil => intro b; exact Tp.pure b id
  | cons a l ih =>
    intro b
    rw [List.foldlM_cons]
    exact Tp.bind (hf b a) (fun b' => Tp.mono (ih b') (fun c hc h1 hb => hc (h1 hb)))

/-- **Labels given up**: a label that is not rewritten any more holds its first block in `F`. -/
theorem Tp.drop {α : Type} {m : CM Map α} {Q : α → Prop} (h : Tp B0 F P P' m Q) (P2 : Nat → Prop)
    (hsub : ∀ x, P2 x → P' x) :
    Tp B0 F P P2 m (fun a => Q a ∧ ∀ x, P' x → ¬ P2 x → ∀ b, B0 x = some b → F x = some b) :=
  fun g a g' e hi => by
    obtain ⟨i1, k1⟩ := h g a g' e hi
    refine ⟨⟨i1.drop, fun x hx => i1.lt x (hsub x hx), i1.fresh, fun x hx => i1.old x (hsub x hx)⟩, fun hs => ?_⟩
    obtain ⟨s0, q⟩ := k1 (fun o b hp hg => hs o b (fun h2 => hp (hsub o h2)) hg)
    exact ⟨s0, q, fun x hx hn b hb => hs x b hn ((i1.old x hx).trans hb)⟩

/-- **The end of a step**: nothing is left to rewrite; a label that was not rewritten holds its first block in `F`. -/
theorem Tp.done {α : Type} {m : CM Map α} {Q : α → Prop} (h : Tp B0 F P P' m Q) :
    Tp B0 F P (fun _ => False) m (fun a => Q a ∧ ∀ x, P' x → ∀ b, B0 x = some b → F x = some b) :=
  Tp.mono (Tp.drop h (fun _ => False) (fun _ hx => hx.elim)) (fun a hq => ⟨hq.1, fun x hx => hq.2 x hx id⟩)

end Comb

/-! ## 2. `G` at the blocks of `F` -/

/-- `G` is tied to the blocks of `F`. -/
def EmbF (G : GP) (F : Nat → Option Blob) : Prop := ∀ o b, F o = some b → ∀ st, G o st ↔ MidG G b st

section Facts

variable {B0 F : Nat → Option Blob} {P P' : Nat → Prop} {G : GP}

/-- Ops without hints behind a body: the same block, as to the stack. -/
theorem midG_back {K : List Pole} (hK : ∀ p ∈ K, hq p = true) (par par' : List Nat) (body : List Pole)
    (fin : Termin) (st : List Hin) : MidG G ⟨par, body ++ K, fin⟩ st ↔ MidG G ⟨par', body, fin⟩ st := by
  unfold MidG
  simp only
  rw [stepHin_app]
  cases stepHin body st with
  | none => simp
  | some h1 => simp [stepHin_hq K hK h1]

/-- Ops without hints in front of a body: the same block, as to the stack. -/
theorem midG_front {K : List Pole} (hK : ∀ p ∈ K, hq p = true) (par par' : List Nat) (body : List Pole)
    (fin : Termin) (st : List Hin) : MidG G ⟨par, K ++ body, fin⟩ st ↔ MidG G ⟨par', body, fin⟩ st := by
  unfold MidG
  simp only
  rw [stepHin_front hK]

/-- A block that hops: the target is safe behind the body. -/
theorem midG_hopB (par : List Nat) (body : List Pole) (j : Jmp) (st : List Hin) :
    MidG G ⟨par, body, Termin.hop j⟩ st ↔ ∃ h', stepHin body st = some h' ∧ G j.there h' :=
  exists_congr fun h' => and_congr Iff.rfl (ok2_hop j)

theorem EmbF.hop (hF : EmbF G F) {o : Nat} {par : List Nat} {body : List Pole} {j : Jmp}
    (e : F o = some ⟨par, body, Termin.hop j⟩) (hb : ∀ p ∈ body, hq p = true) (st : List Hin) :
    G o st ↔ G j.there st :=
  (hF o _ e st).trans ((MidG.quiet hb).trans (ok2_hop j))

theorem EmbF.clq (hF : EmbF G F) {o : Nat} {par : List Nat} {body : List Pole} {r : Nat} {z y : Jmp}
    (e : F o = some ⟨par, body, Termin.clq r z y⟩) (hb : ∀ p ∈ body, hq p = true) (st : List Hin) :
    G o st ↔ (G z.there st ∧ G y.there st) :=
  (hF o _ e st).trans ((MidG.quiet hb).trans (ok2_clq r z y))

theorem EmbF.brz (hF : EmbF G F) {o : Nat} {par : List Nat} {body : List Pole} {r : Nat} {z y : Jmp}
    (e : F o = some ⟨par, body, Termin.brz r z y⟩) (hb : ∀ p ∈ body, hq p = true) (st : List Hin) :
    G o st ↔ (G z.there st ∧ G y.there st) :=
  (hF o _ e st).trans ((MidG.quiet hb).trans (ok2_brz r z y))

/-! ## 3. The emitters of `+soft-emit` -/

/-- **`+mono-try-call`'s loop**: the block to enter is safe where the block behind and the block of the failure
are, and the block behind is safe where the block to enter is. -/
theorem monoTryLoop_tp (hF : EmbF G F) (fail : Nat) : ∀ (ned : Need) (r o : Nat),
    Tp (Map := Map) B0 F P P (monoTryLoop fail ned r o : CM Map Nat)
      (fun o' => ∀ st, (G o st → G fail st → G o' st) ∧ (G o' st → G o st)) := by
  intro ned
  induction ned with
  | none => intro r o; unfold Comp.monoTryLoop; exact Tp.pure _ (fun st => ⟨fun a _ => a, id⟩)
  | lax _ _ _ _ => intro r o; unfold Comp.monoTryLoop; exact Tp.crash
  | this rn =>
    intro r o; unfold Comp.monoTryLoop
    split
    · exact Tp.crash
    · refine Tp.mono (Tp.emit _) (fun o' e st => ?_)
      have a := hF.hop e (by simp) st
      exact ⟨fun ho _ => a.2 ho, a.1⟩
  | pair hh t ihh iht =>
    intro r o; unfold Comp.monoTryLoop
    refine Tp.bindK KeepsB.re KeepsCD.re (fun rt => ?_)
    refine Tp.bindK KeepsB.re KeepsCD.re (fun rh => ?_)
    refine Tp.bind (iht rt o) (fun ot => ?_)
    refine Tp.bind (ihh rh ot) (fun oh => ?_)
    refine Tp.bind (Tp.emit _) (fun os => ?_)
    refine Tp.mono (Tp.emit _) (fun o' e eos hoh hot st => ?_)
    have a := hF.clq e (by simp) st
    have b := hF.hop eos (by simp) st
    exact ⟨fun ho hf => a.2 ⟨b.2 ((hoh st).1 ((hot st).1 ho hf) hf), hf⟩,
      fun h' => (hot st).2 ((hoh st).2 (b.1 (a.1 h').1))⟩
  | both rn hh t ihh iht =>
    intro r o; unfold Comp.monoTryLoop
    refine Tp.bindK KeepsB.re KeepsCD.re (fun rt => ?_)
    refine Tp.bindK KeepsB.re KeepsCD.re (fun rh => ?_)
    refine Tp.bind (iht rt o) (fun ot => ?_)
    refine Tp.bind (ihh rh ot) (fun oh => ?_)
    split
    · exact Tp.crash
    · refine Tp.bind (Tp.emit _) (fun os => ?_)
      refine Tp.mono (Tp.emit _) (fun o' e eos hoh hot st => ?_)
      have a := hF.clq e (by simp) st
      have b := hF.hop eos (by simp) st
      exact ⟨fun ho hf => a.2 ⟨b.2 ((hoh st).1 ((hot st).1 ho hf) hf), hf⟩,
        fun h' => (hot st).2 ((hoh st).2 (b.1 (a.1 h').1))⟩

/-- **`+soft-try`**: the block to enter is safe exactly where the block behind is. -/
theorem softTry_tp (hF : EmbF G F) (src : Nat) (ned : Need) (pre f nxt : Nat) :
    Tp (Map := Map) B0 F P P (softTry src ned pre f nxt : CM Map Nat) (fun n => ∀ st, G n st ↔ G nxt st) := by
  unfold Comp.softTry
  refine Tp.bind (Tp.emit _) (fun merge => ?_)
  refine Tp.bindK (KeepsB.needOrdAllocRegs _) (KeepsCD.needOrdAllocRegs _) (fun tem => ?_)
  refine Tp.bind (Tp.emit _) (fun good => ?_)
  refine Tp.bindK KeepsB.re KeepsCD.re (fun zer => ?_)
  refine Tp.bindK KeepsB.re KeepsCD.re (fun one => ?_)
  refine Tp.bind (Tp.emit _) (fun bad => ?_)
  refine Tp.mono (monoTryLoop_tp hF bad tem src good) (fun n hn eb eg em st => ?_)
  have m := hF.hop em (by simp) st
  have g := hF.hop eg (by simp) st
  have b := hF.hop eb (by simp) st
  exact ⟨fun h => m.1 (g.1 ((hn st).2 h)), fun h => (hn st).1 (g.2 (m.2 h)) (b.2 (m.2 h))⟩

/-- **The loop of `flag`**: the first block is safe exactly where the block behind is. -/
theorem softFlagLoop_tp (hF : EmbF G F) (f0 : Nat) : ∀ (tops : List (Nat × Nat × Need)) (fla : List Nat) (nxt : Nat),
    Tp (Map := Map) B0 F P P (softFlagLoop f0 tops fla nxt : CM Map (Nat × Nat))
      (fun p => ∀ st, G p.1 st ↔ G nxt st) := by
  intro tops
  induction tops with
  | nil => intro fla nxt; unfold Comp.softFlagLoop; exact Tp.pure _ (fun _ => Iff.rfl)
  | cons q tops ih =>
    intro fla nxt
    obtain ⟨a, r, ned⟩ := q
    cases fla with
    | nil => unfold Comp.softFlagLoop; exact Tp.crash
    | cons fl fla =>
      unfold Comp.softFlagLoop
      refine Tp.bind (softTry_tp hF r ned _ fl nxt) (fun n => ?_)
      refine Tp.bind (ih fla n) (fun p => ?_)
      obtain ⟨fir, x⟩ := p
      exact Tp.pure _ (fun hp hn st => (hp st).trans (hn st))

/-- **`flag`**: the head and `last` are rewritten; the first block of the tries is safe exactly where the old
target of the head is. -/
theorem softFlag_tp (hF : EmbF G F) (s : SoftCall) (ops : List Pole) (tries : List (Nat × Nat × Need)) (ht lt : Jmp)
    (fail : Nat) (hh : P s.head) (hl : P s.last) (hne : s.last ≠ s.head) :
    Tp (Map := Map) B0 F P (fun y => (P y ∧ y ≠ s.head) ∧ y ≠ s.last)
      (softFlag s ops tries ht lt fail : CM Map Nat)
      (fun f => ∃ f0 first, F s.head = some ⟨[], ops ++ [Pole.imm (A 0) f0], Termin.hop (jmp0 first)⟩ ∧
        F s.last = some ⟨[], [], Termin.brz f lt (jmp0 fail)⟩ ∧ ∀ st, G first st ↔ G ht.there st) := by
  unfold Comp.softFlag
  refine Tp.bindK KeepsB.re KeepsCD.re (fun f0 => ?_)
  refine Tp.bindK (KeepsB.reN _) (KeepsCD.reN _) (fun fla => ?_)
  refine Tp.bind (softFlagLoop_tp hF f0 _ _ _) (fun p => ?_)
  obtain ⟨first, f⟩ := p
  refine Tp.bind (Tp.emir _ _ hh) (fun _ => ?_)
  refine Tp.bind (Tp.emir _ _ ⟨hl, hne⟩) (fun _ => ?_)
  exact Tp.pure _ (fun e2 e1 hfl => ⟨f0, first, e1, e2, hfl⟩)

/-- **`+soft-walk-emit`**: the block to enter is safe where the block behind is. -/
theorem softWalkM_tp (hF : EmbF G F) : ∀ (ned : Need) (src : Nat) (k : Sock) (res nxt : Nat),
    Tp (Map := Map) B0 F P P (softWalkM src ned k res nxt : CM Map Nat) (fun r => ∀ st, G nxt st → G r st) := by
  intro ned
  induction ned with
  | none =>
    intro src k res nxt; unfold Comp.softWalkM
    split
    · exact Tp.pure _ (fun _ h => h)
    · split
      · split
        · exact Tp.mono (Tp.emit _) (fun r e st hn => (hF.hop e (by simp) st).2 hn)
        · exact Tp.crash
      · rename_i heq; cases heq
      · rename_i hx _; exact (hx rfl).elim
  | lax _ _ _ _ =>
    intro src k res nxt; unfold Comp.softWalkM
    split
    · exact Tp.pure _ (fun _ h => h)
    · split
      · rename_i heq; cases heq
      · rename_i heq; cases heq
      · exact Tp.crash
  | this r =>
    intro src k res nxt; unfold Comp.softWalkM
    split
    · exact Tp.pure _ (fun _ h => h)
    · split
      · rename_i heq; cases heq
      · rename_i heq; cases heq
      · exact Tp.crash
  | both r hh t _ _ =>
    intro src k res nxt; unfold Comp.softWalkM
    split
    · exact Tp.pure _ (fun _ h => h)
    · split
      · rename_i heq; cases heq
      · rename_i heq; cases heq
      · exact Tp.crash
  | pair hh t ihh iht =>
    intro src k res nxt; unfold Comp.softWalkM
    split
    · exact Tp.pure _ (fun _ h => h)
    · split
      · rename_i heq; cases heq
      · rename_i h' t' heq
        cases heq
        refine Tp.bind (Tp.emit _) (fun mer => ?_)
        refine Tp.bind (Tp.emit _) (fun atm => ?_)
        refine Tp.bindK KeepsB.re KeepsCD.re (fun rh => ?_)
        refine Tp.bindK KeepsB.re KeepsCD.re (fun rt => ?_)
        refine Tp.bindK (by split <;> first | exact KeepsB.re | exact KeepsB.pure _)
          (by split <;> first | exact KeepsCD.re | exact KeepsCD.pure _) (fun ph => ?_)
        refine Tp.bindK (by split <;> first | exact KeepsB.re | exact KeepsB.pure _)
          (by split <;> first | exact KeepsCD.re | exact KeepsCD.pure _) (fun pt => ?_)
        refine Tp.bindK KeepsB.re KeepsCD.re (fun c => ?_)
        refine Tp.bind (Tp.emit _) (fun con => ?_)
        refine Tp.bind (iht _ _ _ _) (fun wt => ?_)
        refine Tp.bind (ihh _ _ _ _) (fun wh => ?_)
        refine Tp.bind (Tp.emit _) (fun cel => ?_)
        refine Tp.mono (Tp.emit _) (fun r er ecel hwh hwt econ eatm emer st hn => ?_)
        have a1 := (hF.hop emer (by simp) st).2 hn
        have a2 := (hF.hop eatm (by simp) st).2 a1
        have a3 := (hF.hop econ (by simp) st).2 a1
        have a5 := hwh st (hwt st a3)
        have a6 := (hF.hop ecel (by
          intro p hp
          rcases List.mem_append.1 hp with hp | hp <;> split at hp <;> simp at hp <;> (subst hp; rfl)) st).2 a5
        exact (hF.clq er (by simp) st).2 ⟨a6, a2⟩
      · rename_i hx; exact (hx _ _ rfl).elim

/-- **`+soft-walks`**: the block to enter is safe where the block behind is. -/
theorem softWalksM_tp (hF : EmbF G F) : ∀ (wal : List SoftWalk) (nxt : Nat),
    Tp (Map := Map) B0 F P P (softWalksM wal nxt : CM Map Nat) (fun r => ∀ st, G nxt st → G r st) := by
  intro wal
  induction wal with
  | nil => intro nxt; exact Tp.pure nxt (fun _ h => h)
  | cons j wal ih =>
    intro nxt
    show Tp B0 F P P (List.foldrM (fun (j : SoftWalk) n => softWalkM j.1 j.2.1 j.2.2.1 j.2.2.2 n) nxt (j :: wal)) _
    rw [List.foldrM_cons]
    exact Tp.bind (ih nxt) fun n => Tp.mono (softWalkM_tp hF _ _ _ _ n) (fun r hr hn st h => hr st (hn st h))

/-- The ops of `+conv` are no hint ops. -/
theorem conv_quiet {r : Nat} {ret : Rets} {v : List Nat} {g g' : Gen Map} {ops : List Pole}
    (e : conv r ret v g = some (ops, g')) : ∀ p ∈ ops, hq p = true :=
  ((fr_conv (G := fun _ _ => True) r trivial ret trivial v (fun _ _ => trivial)).keep g ops g' e).1

/-- **`+soft-back`**: the block of the tail call by subject is safe with no hint open. -/
theorem softBack_tp (hF : EmbF G F) (mine : Rets) (kon : List Pole) (hk : ∀ p ∈ kon, hq p = true) (b : Bell)
    (rin : Option Ring) (rub : Nat) :
    Tp (Map := Map) B0 F P P (softBack mine kon b rin rub : CM Map Nat) (fun pes => G pes []) := by
  unfold Comp.softBack
  split
  · refine Tp.mono (Tp.emit _) (fun pes e => (hF pes _ e []).2 ((MidG.quiet hk).2 ?_))
    cases rin
    · exact (ok2_jsp _ _).2 rfl
    · exact (ok2_jsf _ _ _).2 rfl
  · refine Tp.bindK KeepsB.re KeepsCD.re (fun w => ?_)
    refine Tp.bindK (KeepsB.retsRegs _) (KeepsCD.retsRegs _) (fun v => ?_)
    refine Tp.bindK (KeepsB.lest _) (KeepsCD.lest _) (fun _ => ?_)
    refine Tp.bind (Tp.keeps (KeepsB.conv _ _ _) (KeepsCD.conv _ _ _) (fun g a g' e => conv_quiet e)) (fun ops => ?_)
    refine Tp.mono (Tp.emit _) (fun pes e hops => (hF pes _ e []).2 ((MidG.quiet ?_).2 ((ok2_dox _ _).2 rfl)))
    intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · rcases List.mem_append.1 hp with hp | hp
      · exact hk p hp
      · rw [List.mem_singleton] at hp; subst hp; cases rin <;> rfl
    · exact hops p hp

/-! ## 4. The ops of `+soft-emit` are no hint ops -/

/-- A fact of the result of a step, whatever the state. -/
def Rs {α : Type} (m : CM Map α) (Q : α → Prop) : Prop := ∀ g a g', m g = some (a, g') → Q a

theorem Rs.pure {α : Type} {Q : α → Prop} (a : α) (h : Q a) : Rs (Map := Map) (Pure.pure a : CM Map α) Q :=
  fun g a' g' e => by
    have e' : some (a, g) = some (a', g') := e
    cases e'; exact h

theorem Rs.crash {α : Type} {Q : α → Prop} : Rs (Map := Map) (crashM : CM Map α) Q := fun _ _ _ e => by cases e

theorem Rs.bind {α β : Type} {m : CM Map α} {f : α → CM Map β} {Qm : α → Prop} {Q : β → Prop}
    (hm : Rs m Qm) (hf : ∀ a, Qm a → Rs (f a) Q) : Rs (m >>= f) Q := fun g b g' e => by
  obtain ⟨a, g1, e1, e2⟩ := bind_some' e
  exact hf a (hm g a g1 e1) g1 b g' e2

theorem Rs.bindA {α β : Type} {m : CM Map α} {f : α → CM Map β} {Q : β → Prop}
    (hf : ∀ a, Rs (f a) Q) : Rs (m >>= f) Q :=
  Rs.bind (Qm := fun _ => True) (fun _ _ _ _ => trivial) (fun a _ => hf a)

theorem quiet_app {a b : List Pole} (ha : ∀ p ∈ a, hq p = true) (hb : ∀ p ∈ b, hq p = true) :
    ∀ p ∈ a ++ b, hq p = true := fun p hp => (List.mem_append.1 hp).elim (ha p) (hb p)

theorem quiet_ite1 (c : Prop) [Decidable c] (x : Pole) (hx : hq x = true) :
    ∀ p ∈ (if c then [] else [x]), hq p = true := by
  intro p hp
  split at hp
  · cases hp
  · rw [List.mem_singleton] at hp; subst hp; exact hx

theorem quiet_nil : ∀ p ∈ ([] : List Pole), hq p = true := fun _ hp => nomatch hp

/-- The ops of `+soft-cons` are `%imm` and `%con`. -/
theorem softConsM_rs (tom : List (Nat × Nat)) : ∀ (ned : Need) (axe : Nat) (k : Sock),
    Rs (Map := Map) (softConsM tom ned axe k : CM Map (List SoftWalk × List Pole × Nat))
      (fun r => ∀ p ∈ r.2.1, hq p = true) := by
  intro ned
  induction ned with
  | pair hh t ihh iht =>
    intro axe k; unfold Comp.softConsM
    dsimp only
    split
    · split
      · exact Rs.bindA (fun res => Rs.pure _ quiet_nil)
      · exact Rs.pure _ quiet_nil
    · refine Rs.bind (ihh _ _) (fun p hp => ?_)
      obtain ⟨wh, oh, rh⟩ := p
      refine Rs.bind (iht _ _) (fun p hp' => ?_)
      obtain ⟨wt, ot, rt⟩ := p
      refine Rs.bindA (fun r => Rs.pure _ ?_)
      exact quiet_app (quiet_app hp hp') (by simp)
  | _ =>
    intro axe k; unfold Comp.softConsM
    dsimp only
    repeat' (first
      | exact Rs.pure _ quiet_nil
      | exact Rs.pure _ (by simp)
      | exact Rs.crash
      | refine Rs.bindA (fun _ => ?_)
      | split)

/-- The ops of `+soft-cut` are `%mov`, `%cel`, `%hed` and `%tal`. -/
theorem softCutM_rs (sur : NeedOrd) (k : Sock) (org : Nat) : ∀ (ned : Need) (src x node pre : Nat)
    (got : SoftGot) (chk : SoftChk),
    Rs (Map := Map) (softCutM sur k org src ned x node pre got chk :
      CM Map (List Pole × List (Nat × Nat × Need) × SoftGot × SoftChk)) (fun r => ∀ p ∈ r.1, hq p = true) := by
  intro ned
  induction ned with
  | none => intro src x node pre got chk; unfold Comp.softCutM; exact Rs.pure _ quiet_nil
  | lax _ _ _ _ => intro src x node pre got chk; unfold Comp.softCutM; exact Rs.crash
  | this r =>
    intro src x node pre got chk; unfold Comp.softCutM
    split
    · exact Rs.pure _ quiet_nil
    · exact Rs.pure _ (quiet_ite1 _ _ rfl)
  | pair hh t ihh iht =>
    intro src x node pre got chk; unfold Comp.softCutM
    dsimp only
    split
    · split
      · exact Rs.crash
      · exact Rs.pure _ quiet_nil
      · split
        · exact Rs.crash
        · refine Rs.bindA (fun rh => ?_)
          refine Rs.bindA (fun rt => ?_)
          refine Rs.bind (ihh _ _ _ _ _ _) (fun p hp => ?_)
          obtain ⟨oa, ta, got1, chk1⟩ := p
          refine Rs.bind (iht _ _ _ _ _ _) (fun p hp' => ?_)
          obtain ⟨ob, tb, got2, chk2⟩ := p
          exact Rs.pure _ (quiet_app (quiet_app (quiet_app (quiet_app (quiet_ite1 _ _ rfl) (quiet_ite1 _ _ rfl)) hp) (quiet_ite1 _ _ rfl)) hp')
    · split
      · exact Rs.crash
      · refine Rs.bindA (fun rh => ?_)
        refine Rs.bindA (fun rt => ?_)
        refine Rs.bind (ihh _ _ _ _ _ _) (fun p hp => ?_)
        obtain ⟨oa, ta, got1, chk1⟩ := p
        refine Rs.bind (iht _ _ _ _ _ _) (fun p hp' => ?_)
        obtain ⟨ob, tb, got2, chk2⟩ := p
        exact Rs.pure _ (quiet_app (quiet_app (quiet_app (quiet_app (quiet_ite1 _ _ rfl) (quiet_ite1 _ _ rfl)) hp) (quiet_ite1 _ _ rfl)) hp')
  | both r hh t ihh iht =>
    intro src x node pre got chk; unfold Comp.softCutM
    dsimp only
    split
    · split
      · exact Rs.crash
      · exact Rs.pure _ quiet_nil
      · split
        · exact Rs.crash
        · refine Rs.bindA (fun rh => ?_)
          refine Rs.bindA (fun rt => ?_)
          refine Rs.bind (ihh _ _ _ _ _ _) (fun p hp => ?_)
          obtain ⟨oa, ta, got1, chk1⟩ := p
          refine Rs.bind (iht _ _ _ _ _ _) (fun p hp' => ?_)
          obtain ⟨ob, tb, got2, chk2⟩ := p
          exact Rs.pure _ (quiet_app (quiet_app (quiet_app (quiet_app (quiet_app (quiet_ite1 _ _ rfl) (quiet_ite1 _ _ rfl))
                  (quiet_ite1 _ _ rfl)) hp) (quiet_ite1 _ _ rfl)) hp')
    · split
      · exact Rs.crash
      · refine Rs.bindA (fun rh => ?_)
        refine Rs.bindA (fun rt => ?_)
        refine Rs.bind (ihh _ _ _ _ _ _) (fun p hp => ?_)
        obtain ⟨oa, ta, got1, chk1⟩ := p
        refine Rs.bind (iht _ _ _ _ _ _) (fun p hp' => ?_)
        obtain ⟨ob, tb, got2, chk2⟩ := p
        exact Rs.pure _ (quiet_app (quiet_app (quiet_app (quiet_app (quiet_app (quiet_ite1 _ _ rfl) (quiet_ite1 _ _ rfl))
                (quiet_ite1 _ _ rfl)) hp) (quiet_ite1 _ _ rfl)) hp')

theorem softCutsM_quiet (axs : List (Nat × Nat)) (sur : NeedOrd) (k : Sock) :
    ∀ (reqs : List (Nat × Need × Nat × Nat)) (got : SoftGot) (chk : SoftChk)
      (acc : List Pole × List (Nat × Nat × Need)) (g g' : Gen Map) (r : List Pole × List (Nat × Nat × Need)),
      softCutsM axs sur k reqs got chk acc g = some (r, g') → (∀ p ∈ acc.1, hq p = true) → ∀ p ∈ r.1, hq p = true := by
  intro reqs
  induction reqs with
  | nil =>
    intro got chk acc g g' r e ha
    unfold Comp.softCutsM at e
    have e' : some (acc, g) = some (r, g') := e
    cases e'; exact ha
  | cons q rest ih =>
    intro got chk acc g g' r e ha
    obtain ⟨src, ned, node, pre⟩ := q
    unfold Comp.softCutsM at e
    cases hfit : softFits axs node pre ned 1 with
    | none => rw [hfit] at e; exact nomatch e
    | some bb =>
      rw [hfit] at e
      cases bb with
      | false => exact nomatch e
      | true =>
        dsimp only at e
        obtain ⟨g0, g1, e1, e⟩ := bind_some' e
        have e1' : some (g, g) = some (g0, g1) := e1
        cases e1'
        obtain ⟨x, g2, e2, e⟩ := bind_some' e
        obtain ⟨o, t, got', chk'⟩ := x
        have hq1 := softCutM_rs sur k _ _ _ _ _ _ _ _ _ _ _ e2
        exact ih _ _ _ _ _ _ e (quiet_app ha hq1)

theorem softMoves_quiet (tops : List (Nat × Nat × Need)) : ∀ p ∈ softMoves tops, hq p = true := by
  intro p hp
  unfold softMoves at hp
  obtain ⟨⟨q, r, ned⟩, -, hx⟩ := List.mem_filterMap.1 hp
  cases ned with
  | this d => by_cases h : r = d <;> simp [h] at hx <;> (subst hx; rfl)
  | both d _ _ => by_cases h : r = d <;> simp [h] at hx <;> (subst hx; rfl)
  | _ => cases hx

theorem movsOf_quiet : ∀ (a b : List Nat) (l : List Pole), movsOf a b = some l → ∀ p ∈ l, hq p = true
  | [], _, l, e => by cases e; intro p hp; cases hp
  | _ :: _, [], l, e => by cases e
  | a :: as, b :: bs, l, e => by
    unfold movsOf at e
    obtain ⟨l', hl, rfl⟩ := Option.map_eq_some_iff.1 e
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · rfl
    · exact movsOf_quiet as bs l' hl p hp

theorem rtls_quiet (l : List Nat) : ∀ p ∈ rtls l, hq p = true := fr_rtls (G := fun _ _ => True) l

theorem softCallOps_quiet (c : SoftCall) (v : List Nat) : ∀ p ∈ softCallOps c v, hq p = true := by
  intro p hp
  unfold softCallOps at hp
  rcases List.mem_cons.1 hp with rfl | hp
  · unfold softCallP; split <;> simp
  · exact rtls_quiet _ p hp

/-! ## 5. The old blocks, from the new ones -/

/-- A label that was not rewritten. -/
theorem old_same (hF : EmbF G F) {x : Nat} (h : ∀ b, B0 x = some b → F x = some b) :
    ∀ b0, B0 x = some b0 → ∀ st, G x st ↔ MidG G b0 st := fun b0 hb st => hF x b0 (h b0 hb) st

/-- The head with ops without hints behind its body. -/
theorem head_same (hF : EmbF G F) {x : Nat} {hed : Blob} {K : List Pole} (hB : B0 x = some hed)
    (hK : ∀ p ∈ K, hq p = true) (e : F x = some ⟨[], hed.body ++ K, hed.fin⟩) :
    ∀ b0, B0 x = some b0 → ∀ st, G x st ↔ MidG G b0 st := by
  intro b0 hb st
  rw [hB] at hb; cases hb
  exact (hF x _ e st).trans (midG_back hK [] hed.par hed.body hed.fin st)

/-- The head that hops to the first block of the tries. -/
theorem head_flag (hF : EmbF G F) {x : Nat} {hed : Blob} {ht : Jmp} {K : List Pole} {first : Nat}
    (hB : B0 x = some hed) (hfin : hed.fin = Termin.hop ht) (hK : ∀ p ∈ K, hq p = true)
    (e : F x = some ⟨[], hed.body ++ K, Termin.hop (jmp0 first)⟩) (hfirst : ∀ st, G first st ↔ G ht.there st) :
    ∀ b0, B0 x = some b0 → ∀ st, G x st ↔ MidG G b0 st := by
  intro b0 hb st
  rw [hB] at hb; cases hb
  refine (hF x _ e st).trans ((midG_back hK [] hed.par hed.body _ st).trans ?_)
  refine (midG_hopB _ _ _ st).trans ?_
  obtain ⟨par, body, fin⟩ := hed
  simp only at hfin
  subst hfin
  exact (exists_congr fun h' => and_congr Iff.rfl (hfirst h')).trans (midG_hopB par body ht st).symm

/-- The jump that `+hop-of` read at `last` is the hop to `plain`. -/
theorem lt_eq {x plain : Nat} {xb : Blob} {lt : Jmp} (hB : B0 x = some ⟨[], [], Termin.hop (jmp0 plain)⟩)
    (h1 : B0 x = some xb) (h2 : xb.fin = Termin.hop lt) : lt = jmp0 plain := by
  rw [hB] at h1; cases h1; cases h2; rfl

/-- `last` that tests the flag. -/
theorem last_flag (hF : EmbF G F) {x plain fail f : Nat} (hB : B0 x = some ⟨[], [], Termin.hop (jmp0 plain)⟩)
    (e : F x = some ⟨[], [], Termin.brz f (jmp0 plain) (jmp0 fail)⟩) (hfail : ∀ st, G plain st → G fail st) :
    ∀ b0, B0 x = some b0 → ∀ st, G x st ↔ MidG G b0 st := by
  intro b0 hb st
  rw [hB] at hb; cases hb
  refine ((hF.brz e (by simp) st).trans ?_).trans (midG_hop [] (jmp0 plain) st).symm
  exact ⟨fun h => h.1, fun h => ⟨h, hfail st h⟩⟩

/-- `last` that hops to the first of the tries. -/
theorem last_true (hF : EmbF G F) {x plain fail first : Nat} (hB : B0 x = some ⟨[], [], Termin.hop (jmp0 plain)⟩)
    (e : F x = some ⟨[], [], Termin.hop (jmp0 first)⟩)
    (hfirst : ∀ st, (G plain st → G fail st → G first st) ∧ (G first st → G plain st))
    (hfail : ∀ st, G plain st → G fail st) :
    ∀ b0, B0 x = some b0 → ∀ st, G x st ↔ MidG G b0 st := by
  intro b0 hb st
  rw [hB] at hb; cases hb
  refine ((hF.hop e (by simp) st).trans ?_).trans (midG_hop [] (jmp0 plain) st).symm
  exact ⟨(hfirst st).2, fun h => (hfirst st).1 h (hfail st h)⟩

/-- A block of one hint op that hops: the target is safe behind the op. -/
theorem midG_one_iff {p : Pole} {st st' : List Hin} (hp : evalPairN p st = some st') (par : List Nat) (j : Jmp) :
    MidG G ⟨par, [p], Termin.hop j⟩ st ↔ G j.there st' := by
  refine (midG_hopB par [p] j st).trans ⟨fun ⟨h', e, g⟩ => ?_, fun g => ⟨st', by simp [stepHin, hp], g⟩⟩
  simp only [stepHin, hp, Option.bind_some, Option.some.injEq] at e
  subst e; exact g

theorem liftO_quiet {a b : List Nat} {g g' : Gen Map} {l : List Pole}
    (e : (liftO (movsOf a b) : CM Map (List Pole)) g = some (l, g')) : ∀ p ∈ l, hq p = true := by
  unfold liftO at e
  obtain ⟨l', hl, e'⟩ := Option.map_eq_some_iff.1 e
  cases e'
  exact movsOf_quiet _ _ _ hl

/-! ## 6. `+soft-emit` -/

/-- The labels that `+soft-emit` of a call rewrites. -/
def Own3 (s : SoftCall) : Nat → Prop := fun y => y = s.head ∨ y = s.last ∨ y = s.plain

/-- The old block at `x` is safe, in the sense of `G`, exactly where its first text says. -/
def OldEq (G : GP) (B0 : Nat → Option Blob) (x : Nat) : Prop := ∀ b0, B0 x = some b0 → ∀ st, G x st ↔ MidG G b0 st

theorem own3_all {s : SoftCall} (h1 : OldEq G B0 s.head) (h2 : OldEq G B0 s.last) (h3 : OldEq G B0 s.plain) :
    ∀ x, Own3 s x → OldEq G B0 x := by
  rintro x (rfl | rfl | rfl) <;> assumption

set_option maxHeartbeats 1600000 in
/-- **`+soft-emit` keeps the bracket**: the three blocks that it rewrites are safe, in the sense of a `G` that is
tied to the blocks behind the step, exactly where their first texts say. -/
theorem softEmit_tp [HoonMapKeys Map] (hF : EmbF G F) (mine : Rets) (o : Nat) (s : SoftCall)
    (hhl : s.head ≠ s.last) (hhp : s.head ≠ s.plain) (hlp : s.last ≠ s.plain)
    (hlast : B0 s.last = some ⟨[], [], Termin.hop (jmp0 s.plain)⟩)
    (hp0 : s.kin = 0 → B0 s.plain = some ⟨[], softCallOps s (flattenNeed s.ned), Termin.hop (jmp0 s.out)⟩)
    (hp1 : s.kin = 1 → B0 s.plain = some ⟨[], [], jumpOpR s.b s.rin Option.none (flattenNeed s.ned)⟩)
    (hp2 : s.kin = 2 → ∀ body, s.aux = some body →
      B0 s.plain = some ⟨[], [Pole.hmp s.b (flattenNeed s.ned) body], Termin.hop (jmp0 s.out)⟩) :
    Tp (Map := Map) B0 F (Own3 s) (fun _ => False) (softEmit mine o s : CM Map Unit)
      (fun _ => ∀ x, Own3 s x → OldEq G B0 x) := by
  unfold Comp.softEmit
  split
  · exact Tp.mono (Tp.done (Tp.pure (Q := fun _ => True) _ trivial)) (fun _ hd x hx => old_same hF (hd.2 x hx))
  · split
    · exact Tp.crash
    · refine Tp.bind (Tp.keeps (KeepsB.softCutsM _ _ _ _ _ _ _) (KeepsCD.softCutsM _ _ _ _ _ _ _)
        (fun g a g' e => softCutsM_quiet _ _ _ _ _ _ _ _ _ _ e quiet_nil)) (fun p => ?_)
      obtain ⟨opsC, topsC⟩ := p
      dsimp only
      split
      · exact Tp.crash
      · refine Tp.bind (Tp.hopOf s.head true (Or.inl rfl)) (fun p => ?_)
        obtain ⟨hed, ht⟩ := p
        dsimp only
        split
        · refine Tp.mono (Tp.done (Tp.emir _ _ (Or.inl rfl))) (fun _ hd hhed hcut => ?_)
          refine own3_all ?_ ?_ ?_
          · exact head_same hF hhed.1 (quiet_app hcut (softMoves_quiet _)) hd.1
          · exact old_same hF (hd.2 s.last ⟨Or.inr (Or.inl rfl), hhl.symm⟩)
          · exact old_same hF (hd.2 s.plain ⟨Or.inr (Or.inr rfl), hhp.symm⟩)
        · refine Tp.bind (Tp.hopOf s.last false (Or.inr (Or.inl rfl))) (fun p => ?_)
          obtain ⟨xb, lt⟩ := p
          refine Tp.bind (Tp.keeps (KeepsB.softConsM _ _ _ _) (KeepsCD.softConsM _ _ _ _)
            (fun g a g' e => softConsM_rs _ _ _ _ g a g' e)) (fun p => ?_)
          obtain ⟨wal, kon, rub⟩ := p
          dsimp only
          split
          · rename_i hk2
            unfold Comp.softEmitMean
            split
            · exact Tp.crash
            · rename_i body haux
              refine Tp.bind (Tp.emit _) (fun fail0 => ?_)
              refine Tp.bind (softWalksM_tp hF wal fail0) (fun fail => ?_)
              refine Tp.bind (softFlag_tp hF s _ _ ht lt fail (Or.inl rfl) (Or.inr (Or.inl rfl)) hhl.symm)
                (fun f => ?_)
              refine Tp.mono (Tp.done (Tp.pure (Q := fun _ => True) _ trivial)) (fun _ hd hflag hwal ef0 hkon hlt hhed hcut => ?_)
              obtain ⟨f0, first, eh, el, hfirst⟩ := hflag
              have hplF := hd.2 s.plain ⟨⟨Or.inr (Or.inr rfl), hhp.symm⟩, hlp.symm⟩ _ (hp2 hk2 body haux)
              have elt := lt_eq hlast hlt.1 hlt.2.2.2.1
              subst elt
              have hfail : ∀ st, G s.plain st → G fail st := fun st h => by
                refine hwal st ((hF fail0 _ ef0 st).2 ?_)
                have h1 := (midG_one_iff (G := G) (st' := (Hin.t, 0) :: st) rfl [] (jmp0 s.out)).1
                  ((hF s.plain _ hplF st).1 h)
                exact (midG_front hkon [] [] _ _ st).2
                  ((midG_one_iff (G := G) (st' := (Hin.t, 0) :: st) rfl [] (jmp0 s.out)).2 h1)
              refine own3_all ?_ ?_ ?_
              · exact head_flag hF (K := (opsC ++ softMoves topsC) ++ [Pole.imm (A 0) f0]) hhed.1 hhed.2.2.2.1
                  (quiet_app (quiet_app hcut (softMoves_quiet _)) (by simp))
                  (by rw [List.append_assoc] at eh; exact eh) hfirst
              · exact last_flag hF hlast el hfail
              · exact old_same hF (hd.2 s.plain ⟨⟨Or.inr (Or.inr rfl), hhp.symm⟩, hlp.symm⟩)
          · rename_i hk2
            refine Tp.bind (P1 := fun y => Own3 s y ∧ y ≠ s.plain)
              (Qm := fun pes => OldEq G B0 s.plain ∧ ∀ st, G s.plain st → G pes st) ?_ (fun pes => ?_)
            · split
              · rename_i hk1
                refine Tp.mono (Tp.drop (softBack_tp hF mine [] quiet_nil _ _ _) _ (fun x hx => hx.1))
                  (fun pes hq' => ?_)
                have hplF := hq'.2 s.plain (Or.inr (Or.inr rfl)) (fun h => h.2 rfl) _ (hp1 hk1)
                refine ⟨old_same hF (fun b hb => hq'.2 s.plain (Or.inr (Or.inr rfl)) (fun h => h.2 rfl) b hb),
                  fun st h => ?_⟩
                have h1 := (MidG.quiet (b := ⟨[], [], jumpOpR s.b s.rin Option.none (flattenNeed s.ned)⟩) quiet_nil).1
                  ((hF s.plain _ hplF st).1 h)
                have h2 : st = [] := by
                  rw [← ok2_jumpOpR (G := G) s.b s.rin Option.none (flattenNeed s.ned)]; exact h1
                subst h2; exact hq'.1
              · split
                · rename_i hk0
                  refine Tp.bindK (KeepsB.retsRegs _) (KeepsCD.retsRegs _) (fun opt => ?_)
                  refine Tp.bindK (KeepsB.retsRegs _) (KeepsCD.retsRegs _) (fun mer => ?_)
                  refine Tp.bindK (KeepsB.lest _) (KeepsCD.lest _) (fun p => ?_)
                  obtain ⟨o0, orest⟩ := p
                  dsimp only
                  refine Tp.bind (Tp.keeps (KeepsB.liftO _) (KeepsCD.liftO _) (fun g a g' e => liftO_quiet e))
                    (fun movs => ?_)
                  refine Tp.bind (Tp.emit _) (fun merge => ?_)
                  refine Tp.bind (Tp.emir _ _ (Or.inr (Or.inr rfl))) (fun _ => ?_)
                  refine Tp.bindK KeepsB.re KeepsCD.re (fun proPes => ?_)
                  refine Tp.bindK (KeepsB.retsRegs _) (KeepsCD.retsRegs _) (fun pv => ?_)
                  refine Tp.bind (Tp.keeps (KeepsB.conv _ _ _) (KeepsCD.conv _ _ _) (fun g a g' e => conv_quiet e))
                    (fun kon' => ?_)
                  refine Tp.mono (Tp.emit _) (fun pes epes hkon' epl emer hmovs => ?_)
                  have hm : ∀ st, G merge st ↔ G s.out st := fun st => hF.hop emer hmovs st
                  have hpl : ∀ st, G s.plain st ↔ G merge st := fun st => hF.hop epl (by
                    intro p hp
                    rcases List.mem_cons.1 hp with rfl | hp
                    · split <;> simp
                    · exact rtls_quiet _ p hp) st
                  have hpe : ∀ st, G pes st ↔ G merge st := fun st => hF.hop epes (by
                    intro p hp
                    rcases List.mem_cons.1 hp with rfl | hp
                    · split <;> simp
                    · exact hkon' p hp) st
                  refine ⟨fun b0 hb st => ?_, fun st h => (hpe st).2 ((hpl st).1 h)⟩
                  rw [hp0 hk0] at hb; cases hb
                  exact ((hpl st).trans (hm st)).trans
                    ((MidG.quiet (softCallOps_quiet _ _)).trans (ok2_hop _)).symm
                · exact Tp.crash
            · refine Tp.bind (Tp.emit _) (fun fail0 => ?_)
              refine Tp.bind (softWalksM_tp hF wal fail0) (fun fail => ?_)
              refine Tp.bindK KeepsB.get KeepsCD.get (fun g => ?_)
              split
              · exact Tp.crash
              · refine Tp.bind (softFlag_tp hF s _ _ ht lt fail ⟨Or.inl rfl, hhp⟩ ⟨Or.inr (Or.inl rfl), hlp⟩
                  hhl.symm) (fun f => ?_)
                refine Tp.mono (Tp.done (Tp.pure (Q := fun _ => True) _ trivial))
                  (fun _ hd hflag hwal ef0 hpes hkon hlt hhed hcut => ?_)
                obtain ⟨f0, first, eh, el, hfirst⟩ := hflag
                have elt := lt_eq hlast hlt.1 hlt.2.2.2.1
                subst elt
                have hfail : ∀ st, G s.plain st → G fail st := fun st h =>
                  hwal st ((hF.hop ef0 hkon st).2 (hpes.2 st h))
                refine own3_all ?_ ?_ hpes.1
                · exact head_flag hF (K := (opsC ++ softMoves topsC) ++ [Pole.imm (A 0) f0]) hhed.1 hhed.2.2.2.1
                    (quiet_app (quiet_app hcut (softMoves_quiet _)) (by simp))
                    (by rw [List.append_assoc] at eh; exact eh) hfirst
                · exact last_flag hF hlast el hfail
              · refine Tp.bind (Tp.foldlM (Q := fun nxt => ∀ st, (G lt.there st → G fail st → G nxt st) ∧
                    (G nxt st → G lt.there st)) _ (fun nxt q => ?_) _ _) (fun first => ?_)
                · obtain ⟨a, r, n⟩ := q
                  refine Tp.mono (monoTryLoop_tp hF fail n r nxt) (fun o' ho' hn st => ?_)
                  exact ⟨fun h1 h2 => (ho' st).1 ((hn st).1 h1 h2) h2, fun h => (hn st).2 ((ho' st).2 h)⟩
                · refine Tp.bind (Tp.emir _ _ ⟨Or.inl rfl, hhp⟩) (fun _ => ?_)
                  refine Tp.mono (Tp.done (Tp.emir _ _ ⟨⟨Or.inr (Or.inl rfl), hlp⟩, hhl.symm⟩))
                    (fun _ hd eh hfold hwal ef0 hpes hkon hlt hhed hcut => ?_)
                  have hfirst := hfold (fun st => ⟨fun h _ => h, id⟩)
                  have elt := lt_eq hlast hlt.1 hlt.2.2.2.1
                  subst elt
                  have hfail : ∀ st, G s.plain st → G fail st := fun st h =>
                    hwal st ((hF.hop ef0 hkon st).2 (hpes.2 st h))
                  refine own3_all ?_ ?_ hpes.1
                  · exact head_same hF hhed.1 (quiet_app hcut (softMoves_quiet _)) eh
                  · exact last_true hF hlast hd.1 hfirst hfail

end Facts

/-! ## 7. The step on states, and the fold of `+soft-done` -/

/-- **A state is tied to the bracket of its own blocks.** -/
theorem emb_safe (g : Gen Map) : Emb (SkaModel.Safe g.blocks) g := fun o b hb st =>
  ⟨fun hs => by
    obtain ⟨b', hb', h', h1, h2, h3⟩ := hs.mid
    rw [hb] at hb'; cases hb'
    exact ⟨h', h1, h2, h3⟩,
   fun ⟨h', h1, h2, h3⟩ => MidSafe.safe hb ⟨h', h1, h2, h3⟩⟩

open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck

variable {mine : Formalization.SkaModel.Rets}

/-- **`+soft-emit` of an open call, on states**: the labels from `bo-gen` up stay free, and a `G` tied to the state
behind is tied to the state before. -/
theorem softEmit_emb {o : Nat} {e : SoftCall} {g g' : Gen TM} (hC : CallShape g o e) (hfr : Fresh g)
    (hrun : softEmit mine o e g = some ((), g')) : Fresh g' ∧ ∀ G : GP, Emb G g' → Emb G g := by
  have hpos := hC.pos
  have hll := hfr.lt hC.lastE
  have hin : InS (Map := TM) (fun x => HoonMap.get g.blocks x) (Own3 e) g := by
    refine ⟨hfr.1, ?_, hfr.2, fun _ _ => rfl⟩
    rintro x (rfl | rfl | rfl)
    · obtain ⟨b, hb, -⟩ := hC.head; exact hfr.lt hb
    · exact hll
    · omega
  have key : ∀ G : GP, Emb G g' → _ := fun G hi =>
    softEmit_tp (Map := TM) (B0 := fun x => HoonMap.get g.blocks x) (F := fun x => HoonMap.get g'.blocks x)
      (G := G) hi mine o e (by omega) (by omega) (by omega) hC.lastE (fun hk => hC.plain0 hk)
      (fun hk => hC.plain1 hk) (fun hk => hC.plain2x hk) g () g' hrun hin
  refine ⟨?_, fun G hi => ?_⟩
  · obtain ⟨i', -⟩ := key _ (emb_safe g')
    exact ⟨i'.drop, i'.fresh⟩
  · obtain ⟨-, k⟩ := key G hi
    obtain ⟨s0, q⟩ := k (fun o b _ hg => hg)
    intro x b hb st
    by_cases hx : Own3 e x
    · exact q x hx b hb st
    · exact hi x b (s0 x b hx hb) st

/-- **The fold of `+soft-done` keeps the bracket**, from a state of the invariant of the open calls. -/
theorem softDoneL_emb {need : Bell → Option NeedOrd} :
    ∀ (l : List (Nat × SoftCall)) (s : GenSf TM),
    AllOK mine need s → (∀ x, HoonMap.get s.sofp x = none) → (l.map (·.1)).Nodup →
    (∀ x e, HoonMap.get s.soft x = some e ↔ (x, e) ∈ l) → Fresh s.g →
    ∀ gF, softDoneL (softEmit mine) l s.g = some ((), gF) → Fresh gF ∧ ∀ G : GP, Emb G gF → Emb G s.g := by
  intro l
  induction l with
  | nil =>
    intro s _ _ _ _ hfr gF h
    have h' : some ((), s.g) = some ((), gF) := h
    cases h'
    exact ⟨hfr, fun _ hi => hi⟩
  | cons a rest ih =>
    obtain ⟨o, e⟩ := a
    intro s hA hnl hnd hmem hfr gF h
    obtain ⟨u, g1, e1, e2⟩ := bind_some' (σ := Gen TM) (x := softEmit mine o e)
      (f := fun _ => softDoneL (softEmit mine) rest) h
    cases u
    have he := (hmem o e).2 List.mem_cons_self
    obtain ⟨f1, b1⟩ := softEmit_emb (hA.ok.dom.shape o e he) hfr e1
    have hA1 : AllOK mine need (hyb s o g1) := allOK_hyb hA hnl he e1
    have hnd' := List.nodup_cons.1 hnd
    have hmem' : ∀ x e', HoonMap.get (hyb s o g1).soft x = some e' ↔ (x, e') ∈ rest := by
      intro x e'
      refine ⟨fun h => ?_, fun hx => ?_⟩
      · rw [hyb_soft] at h
        split at h
        · cases h
        · rename_i hxo
          rcases List.mem_cons.1 ((hmem x e').1 h) with h1 | h1
          · cases h1; exact absurd rfl hxo
          · exact h1
      · rw [hyb_soft, ite_eq_right (fun h => hnd'.1 (List.mem_map.2 ⟨(x, e'), hx, h⟩))]
        exact (hmem x e').2 (List.mem_cons_of_mem _ hx)
    obtain ⟨f2, b2⟩ := ih (hyb s o g1) hA1 hnl hnd'.2 hmem' f1 gF e2
    exact ⟨f2, fun G hi => b1 G (b2 G hi)⟩

end Formalization.SkaModel.HK
