import proofs.Sound.Run.ArCore

/-! # The primitives of the compile keep the counts of the calls

The definitions that read or write the state directly (`fun g => ..`), the lifts, and the pure functions that make
ops: one lemma each, by hand (the text of `proofs/Sound/Run/BellsPrim.lean`, over a predicate on a bell and a count).
Three differ from that file.  The ops of `call-op` and `jump-op` are ok when `P` holds of the bell and of the number
of registers handed (`opOK_callOpR`, `finOK_jumpOpR`), and are ok whatever is handed when the call is of a whole
subject (a cell memo key, or the register `pes`).  `+soft-new` asks `softOK` of the entry it writes (`ok_softNew`).
The fact about a value is `val_needOrdAllocRegs`: `+need-ord-alloc-regs` gives `cntN` registers. -/

namespace Formalization.SkaModel.AR

open Nock Formalization.SkaModel Formalization.SkaModel.Comp

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] {P : Bell → Nat → Prop}

/-- A step of `CM` that leaves `blocks` as it was. -/
theorem Keeps.of_blocks {α : Type} [Ok α] {f : CM Map α}
    (h : ∀ g a g', f g = some (a, g') → g'.blocks = g.blocks ∧ Ok.ok P a) :
    Keeps P (InvG P) f :=
  ⟨fun g a g' e hi => ⟨show SitesB P g'.blocks from (h g a g' e).1 ▸ hi, (h g a g' e).2⟩⟩

/-- A step of `CMS` that leaves the `Gen` part and `soft.gen` as they were. -/
theorem Keeps.of_g {α : Type} [Ok α] {f : CMS Map α}
    (h : ∀ s a s', f s = some (a, s') → (s'.g = s.g ∧ s'.soft = s.soft) ∧ Ok.ok P a) :
    Keeps P (InvS P) f :=
  ⟨fun s a s' e hi => by
    obtain ⟨⟨h1, h2⟩, h3⟩ := h s a s' e
    refine ⟨?_, h3⟩
    unfold InvS; rw [h1, h2]; exact hi⟩

/-! ## The pure functions that make ops -/

@[ar_simp] theorem ok_laxPartsOps (g r : Nat) : Ok.ok P (laxPartsOps g r) = True :=
  eq_true (by simp [laxPartsOps, ar_simp])

@[ar_simp] theorem ok_laxWholeOps (src g r : Nat) (h t : Need) : Ok.ok P (laxWholeOps src g r h t) = True :=
  eq_true (by simp [laxWholeOps, ar_simp])

@[ar_simp] theorem ok_laxWholeOps_tail (src g r : Nat) (h t : Need) :
    Ok.ok P (laxWholeOps src g r h t).tail = True :=
  eq_true (ok_tail (of_eq_true (ok_laxWholeOps src g r h t)))

/-- `call-op` by arguments: the registers handed. -/
theorem opOK_callOp {b : Bell} {subV : List Nat} (h : P b subV.length) (key : Option Noun) (pes : Option Nat)
    (pro : Nat) : opOK P (callOp b key pes subV pro) := by
  unfold callOp; repeat' split <;> first | exact h | trivial

/-- `call-op` at a cell memo key: a call of the whole subject. -/
theorem opOK_callOp_cell (b : Bell) (h t : Noun) (pes : Option Nat) (subV : List Nat) (pro : Nat) :
    opOK P (callOp b (some (Noun.cell h t)) pes subV pro) := by
  cases pes <;> trivial

/-- `call-op` with a ring, by arguments: the registers handed. -/
theorem opOK_callOpR {b : Bell} {subV : List Nat} (h : P b subV.length) (rin : Option Ring) (key : Option Noun)
    (pes : Option Nat) (pro : Nat) : opOK P (callOpR b rin key pes subV pro) := by
  unfold callOpR; split <;> first | exact h | trivial | (split <;> first | exact h | trivial)

/-- `call-op` with a ring at a cell memo key: a call of the whole subject. -/
theorem opOK_callOpR_cell (b : Bell) (rin : Option Ring) (h t : Noun) (pes : Option Nat) (subV : List Nat)
    (pro : Nat) : opOK P (callOpR b rin (some (Noun.cell h t)) pes subV pro) := by
  cases pes <;> trivial

/-- `call-op` with a ring and the register `pes`: a call of the whole subject. -/
@[simp, ar_simp] theorem opOK_callOpR_pes (b : Bell) (rin : Option Ring) (key : Option Noun) (s : Nat)
    (subV : List Nat) (pro : Nat) : opOK P (callOpR b rin key (some s) subV pro) = True := by
  cases key with
  | none => cases rin <;> rfl
  | some k => cases k <;> rfl

/-- `jump-op` by arguments: the registers handed. -/
@[simp, ar_simp] theorem finOK_jumpOpR (b : Bell) (rin : Option Ring) (subV : List Nat) :
    finOK P (jumpOpR b rin Option.none subV) = P b subV.length := by
  cases rin <;> rfl

/-- `jump-op` with the register `pes`: a jump with the whole subject. -/
@[simp, ar_simp] theorem finOK_jumpOpR_pes (b : Bell) (rin : Option Ring) (s : Nat) (subV : List Nat) :
    finOK P (jumpOpR b rin (some s) subV) = True := by
  cases rin <;> rfl

/-- `lens-hop` of `+sect`: a `%hop` stays a `%hop`, the body is kept. -/
theorem ok_lensHop : Ok.ok P lensHop := fun args _ b hb b' e => by
  unfold lensHop at e
  split at e
  · cases e; exact (ok_blob _).2 ⟨trivial, ((ok_blob b).1 hb).2⟩
  · exact nomatch e

/-! ## The state primitives of `CM` -/

theorem ok_re : Ok.ok P (@Comp.re Map) := Keeps.of_blocks fun s a s' e => by
  cases e; exact ⟨rfl, trivial⟩

theorem ok_oo : Ok.ok P (@Comp.oo Map) := Keeps.of_blocks fun s a s' e => by
  cases e; exact ⟨rfl, trivial⟩

theorem ok_idM : Ok.ok P (@Comp.idM Map) := Keeps.of_blocks fun s a s' e => by
  cases e; exact ⟨rfl, trivial⟩

theorem ok_getCond : Ok.ok P (@Comp.getCond Map) := Keeps.of_blocks fun s a s' e => by
  cases e; exact ⟨rfl, trivial⟩

theorem ok_crashM {α : Type} [Ok α] : Keeps P (InvG P) (crashM : CM Map α) :=
  Keeps.none

theorem ok_liftO {α : Type} [Ok α] {x : Option α} (h : Ok.ok P x) :
    Keeps P (InvG (Map := Map) P) (liftO x) := Keeps.optMap h

theorem ok_setTag : Ok.ok P (@Comp.setTag Map _) := fun o _ region _ => Keeps.of_blocks fun s a s' e => by
  cases e; refine ⟨?_, trivial⟩; split <;> rfl

theorem ok_copyTag : Ok.ok P (@Comp.copyTag Map _) := fun frm _ tos _ => Keeps.of_blocks fun s a s' e => by
  unfold copyTag at e
  split at e
  · cases e; exact ⟨rfl, trivial⟩
  · cases hg : HoonMap.get s.tags frm with
    | none => rw [hg] at e; exact nomatch e
    | some region => rw [hg] at e; cases e; exact ⟨rfl, trivial⟩

theorem ok_proxy : Ok.ok P (@Comp.proxy Map _) := fun r _ o _ => Keeps.of_blocks fun s a s' e => by
  unfold proxy at e
  dsimp only at e
  split at e
  · cases e; exact ⟨rfl, trivial⟩
  · cases hg : HoonMap.get s.tags o with
    | none => rw [hg] at e; exact nomatch e
    | some region => rw [hg] at e; cases e; exact ⟨rfl, trivial⟩

theorem ok_emir : Ok.ok P (@Comp.emir Map _) := fun o _ b hb => ⟨fun s a s' e h => by
  cases e; refine ⟨?_, trivial⟩
  split
  · exact h
  · exact h.put hb⟩

theorem ok_addOps : Ok.ok P (@Comp.addOps Map _) := fun o _ ops hops => ⟨fun s a s' e h => by
  unfold addOps at e
  split at e
  · cases e; exact ⟨h, trivial⟩
  · cases hg : HoonMap.get s.blocks o with
    | none => rw [hg] at e; exact nomatch e
    | some b =>
      rw [hg] at e; cases e
      refine ⟨h.put ?_, trivial⟩
      have hb := (ok_blob b).1 (h o b hg)
      exact (ok_blob _).2 ⟨hb.1, (ok_append _ _).2 ⟨hops, hb.2⟩⟩⟩

/-- `+insert-hop`: the body and the terminator of `a` go to `o2` whole, `a` gets an empty body and a `%hop`. -/
theorem ok_insertHop : Ok.ok P (@Comp.insertHop Map _) := fun a _ o1 _ o2 _ => ⟨fun s x s' e h => by
  unfold insertHop at e
  split at e
  · cases e; exact ⟨h, trivial⟩
  · cases hg : HoonMap.get s.blocks a with
    | none => rw [hg] at e; exact nomatch e
    | some b =>
      rw [hg] at e
      have hb := (ok_blob b).1 (h a b hg)
      dsimp only [Option.bind] at e
      split at e
      · split at e
        · exact nomatch e
        · cases e
          refine ⟨(h.put ?_).put ?_, trivial⟩
          · exact (ok_blob _).2 hb
          · exact (ok_blob _).2 ⟨trivial, fun _ hx => nomatch hx⟩
      · exact nomatch e⟩

/-- `~(jab by blocks)` with a gate that takes an ok block to an ok block. -/
theorem ok_jabBlock : Ok.ok P (@Comp.jabBlock Map _) := fun o _ f hf => ⟨fun s x s' e h => by
  unfold jabBlock at e
  cases hg : HoonMap.get s.blocks o with
  | none => rw [hg] at e; exact nomatch e
  | some b =>
    rw [hg] at e
    dsimp only [Option.bind] at e
    cases hfb : f b with
    | none => rw [hfb] at e; exact nomatch e
    | some b' =>
      rw [hfb] at e; cases e
      exact ⟨h.put (hf b (h o b hg) b' hfb), trivial⟩⟩

theorem ok_sectStep : Ok.ok P (@Comp.sectStep Map _) := fun rid _ yes _ made _ acc _ k _ =>
  Keeps.of_blocks fun s a s' e => by
    unfold sectStep at e
    refine ⟨?_, OkTriv.triv _ _⟩
    split at e
    · cases e; rfl
    · split at e
      · cases e; rfl
      · split at e
        · cases e; rfl
        · dsimp only at e; cases e; rfl

theorem ok_emit : Ok.ok P (@Comp.emit Map _) := by ar_def Comp.emit

/-! ## The lifts and the state primitives of `CMS` -/

theorem ok_liftS {α : Type} [Ok α] {m : CM Map α} (h : Keeps P (InvG P) m) :
    Keeps P (InvS P) (liftS m) :=
  ⟨fun s a s' e hi => by
    unfold liftS at e
    cases hm : m s.g with
    | none => rw [hm] at e; exact nomatch e
    | some p =>
      rw [hm] at e; cases e
      have h1 := h.keep s.g p.1 p.2 hm hi.1
      exact ⟨⟨h1.1, hi.2⟩, h1.2⟩⟩

theorem ok_crashS {α : Type} [Ok α] : Keeps P (InvS P) (crashS : CMS Map α) :=
  Keeps.none

theorem ok_withSoft {α : Type} [Ok α] {k : (Nat → Bool) → CMS Map α}
    (h : ∀ sf, Keeps P (InvS P) (k sf)) :
    Keeps P (InvS P) (withSoft k) :=
  ⟨fun s a s' e hi => (h s.isSoft).keep s a s' e hi⟩

theorem ok_sofpGet : Ok.ok P (@Comp.sofpGet Map _) := fun l _ => Keeps.of_g fun s a s' e => by
  cases e; exact ⟨⟨rfl, rfl⟩, OkTriv.triv _ _⟩

theorem ok_softEnd : Ok.ok P (@Comp.softEnd Map _) := fun l _ => Keeps.of_g fun s a s' e => by
  cases e; exact ⟨⟨rfl, rfl⟩, trivial⟩

/-- `+soft-new`: the entry has the kind, the bell and the need it was handed. -/
theorem ok_softNew {o kin : Nat} {b : Bell} {rin : Option Ring} {ned : Need} {sur : NeedOrd} {pros : List Nat}
    {ret : Rets} {out : Nat} {aux : Option Noun} {key : Option Noun}
    (h : kin = 2 ∨ P b (flattenNeed ned).length) :
    Keeps P (InvS P) (Comp.softNew (Map := Map) o kin b rin ned sur pros ret out aux key) :=
  ⟨fun s a s' e hi => by
    cases e; exact ⟨⟨hi.1, hi.2.put h⟩, trivial⟩⟩

theorem ok_softHead : Ok.ok P (@Comp.softHead Map _) := fun o _ => Keeps.of_g fun s a s' e => by
  unfold softHead at e
  cases hg : HoonMap.get s.soft o with
  | none => rw [hg] at e; exact nomatch e
  | some c => rw [hg] at e; cases e; exact ⟨⟨rfl, rfl⟩, trivial⟩

theorem ok_softSane : Ok.ok P (@Comp.softSane S _ Map _) := fun l _ sur _ => Keeps.of_g fun s a s' e => by
  unfold softSane at e
  cases hg : HoonMap.get s.sofp l with
  | none => rw [hg] at e; exact nomatch e
  | some p =>
    rw [hg] at e
    dsimp only [Option.bind] at e
    cases hl : softLook p sur.lok with
    | none => rw [hl] at e; exact nomatch e
    | some b => rw [hl] at e; cases e; exact ⟨⟨rfl, rfl⟩, trivial⟩

theorem ok_softSaneGot : Ok.ok P (@Comp.softSaneGot S _ Map _) := fun l _ sur _ => Keeps.of_g fun s a s' e => by
  unfold softSaneGot at e
  cases hg : HoonMap.get s.sofp l with
  | none => rw [hg] at e; exact nomatch e
  | some p =>
    rw [hg] at e
    dsimp only [Option.bind] at e
    split at e
    · cases e; exact ⟨⟨rfl, rfl⟩, trivial⟩
    · exact nomatch e

/-- `+soft-ask`: the entry it read, with one more request: the same kind, bell and need. -/
theorem ok_softAsk : Ok.ok P (@Comp.softAsk Map _) := fun l _ src _ ned _ x _ => ⟨fun s a s' e hi => by
  unfold softAsk at e
  split at e
  · cases e; exact ⟨hi, trivial⟩
  · cases h1 : HoonMap.get s.sofp l with
    | none => rw [h1] at e; exact nomatch e
    | some p =>
      rw [h1] at e
      dsimp only [Option.bind] at e
      cases h2 : softRel p.node p.pre x with
      | none => rw [h2] at e; exact nomatch e
      | some np =>
        rw [h2] at e
        dsimp only at e
        cases h3 : HoonMap.get s.soft p.o with
        | none => rw [h3] at e; exact nomatch e
        | some c =>
          rw [h3] at e; cases e
          exact ⟨⟨hi.1, hi.2.put (show softOK P _ from hi.2 _ c h3)⟩, trivial⟩⟩

theorem ok_softName : Ok.ok P (@Comp.softName Map _) := fun p _ => by
  unfold softName
  refine Keeps.bind (ok_liftS ok_oo) (fun n _ => Keeps.of_g fun s a s' e => ?_)
  cases e; exact ⟨⟨rfl, rfl⟩, trivial⟩

/-- The raw step of `+soft-bond`: the entry of the call moves to the new block, with its kind, bell and need. -/
theorem ok_softMove (call o h l : Nat) :
    Keeps P (InvS P) ((fun s => (HoonMap.get s.soft call).map fun c =>
      ((), { s with soft := HoonMap.put (HoonMap.del s.soft call) o { c with head := h, last := l } })) :
      CMS Map Unit) :=
  ⟨fun s a s' e hi => by
    cases hg : HoonMap.get s.soft call with
    | none => rw [hg] at e; exact nomatch e
    | some c =>
      rw [hg] at e; cases e
      exact ⟨⟨hi.1, (hi.2.del call).put (show softOK P _ from hi.2 _ c hg)⟩, trivial⟩⟩

/-! ## The fact about a value -/

/-- **`+need-ord-alloc-regs` gives `cntN` registers.** -/
theorem val_needOrdAllocRegs : ∀ n, RW.Val (fun x => (flattenNeed x).length = cntN n)
    (Comp.needOrdAllocRegs n : CM Map Need)
  | NeedOrd.none => RW.Val.pure rfl
  | NeedOrd.this => RW.Val.bind RW.Val.any fun _ _ => RW.Val.pure rfl
  | NeedOrd.pair p q => RW.Val.bind (val_needOrdAllocRegs p) fun _ h1 => RW.Val.bind (val_needOrdAllocRegs q)
      fun _ h2 => by
        split
        · exact RW.Val.none
        · exact RW.Val.pure (by simp [flattenNeed, cntN, h1, h2])
  | NeedOrd.both p q => RW.Val.bind RW.Val.any fun _ _ => RW.Val.bind (val_needOrdAllocRegs p) fun _ h1 =>
      RW.Val.bind (val_needOrdAllocRegs q) fun _ h2 => by
        split
        · exact RW.Val.none
        · exact RW.Val.pure (by simp [flattenNeed, cntN, h1, h2])
  | NeedOrd.lax p q => RW.Val.bind RW.Val.any fun _ _ => RW.Val.bind RW.Val.any fun _ _ =>
      RW.Val.bind (val_needOrdAllocRegs p) fun _ h1 => RW.Val.bind (val_needOrdAllocRegs q) fun _ h2 =>
        RW.Val.pure (by simp [flattenNeed, cntN, h1, h2])

end Formalization.SkaModel.AR
