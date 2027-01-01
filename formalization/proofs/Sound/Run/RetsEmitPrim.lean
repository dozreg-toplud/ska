import proofs.Sound.Run.RetsEmitCore

/-! # The primitives of the compile keep the clause of products in parts

The text of `proofs/Sound/Run/BellsPrim.lean` over a table of shapes and a shape: the definitions that read or write
the state directly, the lifts, the pure functions that make ops, one lemma each, by hand.  `+soft-new` is the one step
that asks something: the shape it is handed is the shape of the callee.  At the end the facts about values:
`+rets-regs`, `+rets-need` and `+spread` give as many registers as the shape has. -/

namespace Formalization.SkaModel.RW

open Nock Formalization.SkaModel Formalization.SkaModel.Comp

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] {P : Par}

/-- A step of `CM` that leaves `blocks` as it was. -/
theorem Keeps.of_blocks {α : Type} [Ok α] {f : CM Map α}
    (h : ∀ g a g', f g = some (a, g') → g'.blocks = g.blocks ∧ Ok.ok P a) :
    Keeps P (InvG P) f :=
  ⟨fun g a g' e hi => ⟨show BlocksOK P g'.blocks from (h g a g' e).1 ▸ hi, (h g a g' e).2⟩⟩

/-- A step of `CMS` that leaves the `Gen` part and `soft.gen` as they were. -/
theorem Keeps.of_g {α : Type} [Ok α] {f : CMS Map α}
    (h : ∀ s a s', f s = some (a, s') → (s'.g = s.g ∧ s'.soft = s.soft) ∧ Ok.ok P a) :
    Keeps P (InvS P) f :=
  ⟨fun s a s' e hi => by
    obtain ⟨⟨h1, h2⟩, h3⟩ := h s a s' e
    refine ⟨?_, h3⟩
    unfold InvS; rw [h1, h2]; exact hi⟩

/-! ## The pure functions that make ops -/

@[rw_simp] theorem ok_laxPartsOps (g r : Nat) : Ok.ok P (laxPartsOps g r) = True :=
  eq_true (by simp [laxPartsOps, rw_simp])

@[rw_simp] theorem ok_laxWholeOps (src g r : Nat) (h t : Need) : Ok.ok P (laxWholeOps src g r h t) = True :=
  eq_true (by simp [laxWholeOps, rw_simp])

@[rw_simp] theorem ok_laxWholeOps_tail (src g r : Nat) (h t : Need) :
    Ok.ok P (laxWholeOps src g r h t).tail = True :=
  eq_true (ok_tail (of_eq_true (ok_laxWholeOps src g r h t)))

/-- `call-op` of a memo key is a `%cam` or a `%csm`. -/
@[simp, rw_simp] theorem opOK_callOp_key (b : Bell) (k : Noun) (pes : Option Nat) (subV : List Nat) (pro : Nat) :
    opOK P (callOp b (some k) pes subV pro) = True := by
  cases k <;> cases pes <;> exact eq_true rfl

@[simp, rw_simp] theorem opOK_callOpR_key (b : Bell) (rin : Option Ring) (k : Noun) (pes : Option Nat) (subV : List Nat)
    (pro : Nat) : opOK P (callOpR b rin (some k) pes subV pro) = True := by
  cases k <;> cases pes <;> exact eq_true rfl

/-- `call-op` of the subject version returns one noun: `%csl`, `%csf`, `%csm`. -/
@[simp, rw_simp] theorem opOK_callOpR_pes (b : Bell) (rin : Option Ring) (key : Option Noun) (s : Nat) (subV : List Nat)
    (pro : Nat) : opOK P (callOpR b rin key (some s) subV pro) = True := by
  rcases key with _ | (_ | _) <;> cases rin <;> exact eq_true rfl

/-- `jump-op` by registers: the callee returns in the shape of this function. -/
@[simp, rw_simp] theorem finOK_jumpOpR (b : Bell) (rin : Option Ring) (subV : List Nat) :
    finOK P (jumpOpR b rin Option.none subV) = (P.R b = P.s) := by
  cases rin <;> simp [jumpOpR, finOK, retsFin]

/-- `jump-op` by the subject: this function returns one noun. -/
@[simp, rw_simp] theorem finOK_jumpOpR_pes (b : Bell) (rin : Option Ring) (s : Nat) (subV : List Nat) :
    finOK P (jumpOpR b rin (some s) subV) = (P.s = Rets.one) := by
  cases rin <;> simp [jumpOpR, finOK, retsFin]

/-- `lens-hop` of `+sect`: a `%hop` stays a `%hop`, the body is kept. -/
theorem ok_lensHop : Ok.ok P lensHop := fun args _ b hb b' e => by
  unfold lensHop at e
  split at e
  · cases e; exact (ok_blob _).2 ⟨rfl, ((ok_blob b).1 hb).2⟩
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
      exact (ok_blob _).2 ⟨hb.1, (bodyOK_front hops).mpr hb.2⟩⟩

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
          · exact (ok_blob _).2 ⟨rfl, rfl⟩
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

theorem ok_emit : Ok.ok P (@Comp.emit Map _) := by rw_def Comp.emit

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

/-- `+soft-new`: the shape it is handed is the shape of the callee. -/
theorem ok_softNew {o kin : Nat} {b : Bell} {rin : Option Ring} {ned : Need} {sur : NeedOrd} {pros : List Nat}
    {ret : Rets} {out : Nat} {aux : Option Noun} {key : Option Noun}
    (h : kin = 0 → match key with | Option.none => P.R b = ret | some _ => ret = Rets.one) :
    Keeps P (InvS P) (Comp.softNew o kin b rin ned sur pros ret out aux key : CMS Map Unit) :=
  ⟨fun s a s' e hi => by cases e; exact ⟨⟨hi.1, hi.2.put (show softOK P _ from h)⟩, trivial⟩⟩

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

/-- `+soft-ask`: the entry it read, with one more request: the same callee and shape. -/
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

/-- The raw step of `+soft-bond`: the entry of the call moves to the new block, with its callee and shape. -/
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

/-! ## Facts about values -/

/-- A fact about the value that a step hands back. -/
def Val {σ α : Type} (Q : α → Prop) (f : StateT σ Option α) : Prop := ∀ s a s', f s = some (a, s') → Q a

theorem Val.pure {σ α : Type} {Q : α → Prop} {a : α} (h : Q a) : Val Q (Pure.pure a : StateT σ Option α) :=
  fun s b s' e => by
    have e' : some (a, s) = some (b, s') := e
    cases e'; exact h

theorem Val.none {σ α : Type} {Q : α → Prop} : Val Q (fun _ => Option.none : StateT σ Option α) :=
  fun _ _ _ e => nomatch e

theorem Val.bind {σ α β : Type} {Q : β → Prop} {R : α → Prop} {f : StateT σ Option α} {k : α → StateT σ Option β}
    (hf : Val R f) (hk : ∀ a, R a → Val Q (k a)) : Val Q (f >>= k) := fun s b s' e => by
  have e' : (f s).bind (fun p => k p.1 p.2) = some (b, s') := e
  cases hfs : f s with
  | none => rw [hfs] at e'; exact nomatch e'
  | some p => rw [hfs] at e'; exact hk p.1 (hf s p.1 p.2 hfs) p.2 b s' e'

theorem Val.any {σ α : Type} {f : StateT σ Option α} : Val (fun _ => True) f := fun _ _ _ _ => trivial

theorem Val.liftS {α : Type} {Q : α → Prop} {f : CM Map α} (h : Val Q f) : Val Q (Comp.liftS f) := fun s a s' e => by
  obtain ⟨p, hp, e⟩ := Option.map_eq_some_iff.1 e
  cases e; exact h _ _ _ hp

theorem val_regsN : ∀ n, Val (fun l => l.length = n) (Comp.regsN n : CM Map (List Nat))
  | 0 => Val.pure rfl
  | n + 1 => Val.bind Val.any fun _ _ => Val.bind (val_regsN n) fun _ h => Val.pure (by simp [h])

theorem val_retsNeed : ∀ r, Val (fun n => (flattenNeed n).length = r.size) (Comp.retsNeed r : CM Map Need)
  | Rets.one => Val.bind Val.any fun _ _ => Val.pure (by simp [flattenNeed, Rets.size])
  | Rets.pair p q => Val.bind (val_retsNeed p) fun _ h1 => Val.bind (val_retsNeed q) fun _ h2 =>
      Val.pure (by simp [flattenNeed, Rets.size, h1, h2])

theorem val_spread : ∀ (r : Rets) (nex : NextL S),
    Val (fun x => x.1.length = r.size) (Comp.spread nex r : CM Map (List Nat × Nat))
  | Rets.one, nex => Val.bind Val.any fun _ _ => Val.pure rfl
  | Rets.pair p q, nex => Val.bind Val.any fun _ _ => Val.bind (val_spread q _) fun _ h2 =>
      Val.bind (val_spread p _) fun _ h1 => Val.pure (by simp [Rets.size, h1, h2])

theorem val_spreadS : ∀ (r : Rets) (nex : NextL S),
    Val (fun x => x.1.length = r.size) (Comp.spreadS nex r : CMS Map (List Nat × Nat))
  | Rets.one, nex => Val.bind Val.any fun _ _ => Val.pure rfl
  | Rets.pair p q, nex => Val.bind Val.any fun _ _ => Val.bind (val_spreadS q _) fun _ h2 =>
      Val.bind (val_spreadS p _) fun _ h1 => Val.pure (by simp [Rets.size, h1, h2])

theorem val_lest (l : List Nat) : Val (fun x => l = x.1 :: x.2) (Comp.lest l : CM Map (Nat × List Nat)) := by
  cases l with
  | nil => exact Val.none
  | cons a l => exact Val.pure rfl

theorem val_liftO {α : Type} (x : Option α) : Val (fun a => x = some a) (liftO x : CM Map α) := fun s a s' e => by
  obtain ⟨p, hp, e⟩ := Option.map_eq_some_iff.1 e
  cases e; exact hp

end Formalization.SkaModel.RW
