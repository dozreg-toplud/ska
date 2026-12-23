import lemmas.Run.NoSubCore

/-! # The primitives of the walk keep `NoSubB` (track NS, 2026-12-23)

The definitions that read or write the state directly (`fun g => ..`), the lifts, and the pure functions that
make ops: one lemma each, by hand.  The four that write `blocks`: `emir`, `addOps`, `insertHop`, `jabBlock`. -/

namespace Formalization.SkaModel.NS

open Nock Formalization.SkaModel Formalization.SkaModel.Comp

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

/-- The block map with one block put: the invariant holds when the block is ok. -/
theorem NoSubB.put {blocks : Map Blob} (h : NoSubB blocks) {o : Nat} {b : Blob} (hb : blobOK b = true) :
    NoSubB (HoonMap.put blocks o b) := by
  intro o' b' e
  rw [HoonMap.get_put] at e
  split at e
  · cases e; exact hb
  · exact h o' b' e

/-- A step of `CM` that leaves `blocks` as it was. -/
theorem Keeps.of_blocks {α : Type} [Ok α] {f : CM Map α}
    (h : ∀ g a g', f g = some (a, g') → g'.blocks = g.blocks ∧ Ok.ok a) :
    Keeps (fun g : Gen Map => NoSubB g.blocks) f :=
  ⟨fun g a g' e hi => ⟨(h g a g' e).1 ▸ hi, (h g a g' e).2⟩⟩

/-- A step of `CMS` that leaves the `Gen` part as it was. -/
theorem Keeps.of_g {α : Type} [Ok α] {f : CMS Map α}
    (h : ∀ s a s', f s = some (a, s') → s'.g = s.g ∧ Ok.ok a) :
    Keeps (fun s : GenSf Map => NoSubB s.g.blocks) f :=
  ⟨fun s a s' e hi => ⟨(h s a s' e).1 ▸ hi, (h s a s' e).2⟩⟩

/-! ## The pure functions that make ops -/

@[ns_simp] theorem ok_laxPartsOps (g r : Nat) : Ok.ok (laxPartsOps g r) = True :=
  eq_true (by simp [laxPartsOps, ns_simp])

@[ns_simp] theorem ok_laxWholeOps (src g r : Nat) (h t : Need) : Ok.ok (laxWholeOps src g r h t) = True :=
  eq_true (by simp [laxWholeOps, ns_simp])

@[ns_simp] theorem ok_laxWholeOps_tail (src g r : Nat) (h t : Need) :
    Ok.ok (laxWholeOps src g r h t).tail = True :=
  eq_true (ok_tail (of_eq_true (ok_laxWholeOps src g r h t)))

/-- `call-op` with no pessimistic register: `%cam`, `%csm` with a CELL key, or `%cal`. -/
@[ns_simp] theorem opOK_callOp (b : Bell) (key : Option Noun) (subV : List Nat) (pro : Nat) :
    opOK (callOp b key Option.none subV pro) = true := by
  cases key with
  | none => rfl
  | some k => cases k <;> rfl

/-- `call-op` with a ring, no memo key and no pessimistic register: `%cal` or `%caf`. -/
@[ns_simp] theorem opOK_callOpR (b : Bell) (rin : Option Noun) (subV : List Nat) (pro : Nat) :
    opOK (callOpR b rin Option.none Option.none subV pro) = true := by
  cases rin <;> rfl

/-- `jump-op` with no pessimistic register: `%jmp` or `%jmf`. -/
@[ns_simp] theorem finOK_jumpOpR (b : Bell) (rin : Option Noun) (subV : List Nat) :
    finOK (jumpOpR b rin Option.none subV) = true := by
  cases rin <;> rfl

/-- `lens-hop` of `+sect`: a `%hop` stays a `%hop`, the body is kept. -/
theorem ok_lensHop : Ok.ok lensHop := fun args _ b hb b' e => by
  unfold lensHop at e
  split at e
  · cases e; exact (ok_blob _).2 ⟨rfl, ((ok_blob b).1 hb).2⟩
  · exact nomatch e

/-! ## The state primitives of `CM` -/

theorem ok_re : Ok.ok (@Comp.re Map) := Keeps.of_blocks fun s a s' e => by
  cases e; exact ⟨rfl, trivial⟩

theorem ok_oo : Ok.ok (@Comp.oo Map) := Keeps.of_blocks fun s a s' e => by
  cases e; exact ⟨rfl, trivial⟩

theorem ok_idM : Ok.ok (@Comp.idM Map) := Keeps.of_blocks fun s a s' e => by
  cases e; exact ⟨rfl, trivial⟩

theorem ok_getCond : Ok.ok (@Comp.getCond Map) := Keeps.of_blocks fun s a s' e => by
  cases e; exact ⟨rfl, trivial⟩

theorem ok_crashM {α : Type} [Ok α] : Keeps (fun g : Gen Map => NoSubB g.blocks) (crashM : CM Map α) :=
  Keeps.none

theorem ok_liftO {α : Type} [Ok α] {x : Option α} (h : Ok.ok x) :
    Keeps (fun g : Gen Map => NoSubB g.blocks) (liftO x) := Keeps.optMap h

theorem ok_setTag : Ok.ok (@Comp.setTag Map _) := fun o _ region _ => Keeps.of_blocks fun s a s' e => by
  cases e; refine ⟨?_, trivial⟩; split <;> rfl

theorem ok_copyTag : Ok.ok (@Comp.copyTag Map _) := fun frm _ tos _ => Keeps.of_blocks fun s a s' e => by
  unfold copyTag at e
  split at e
  · cases e; exact ⟨rfl, trivial⟩
  · cases hg : HoonMap.get s.tags frm with
    | none => rw [hg] at e; exact nomatch e
    | some region => rw [hg] at e; cases e; exact ⟨rfl, trivial⟩

theorem ok_proxy : Ok.ok (@Comp.proxy Map _) := fun r _ o _ => Keeps.of_blocks fun s a s' e => by
  unfold proxy at e
  dsimp only at e
  split at e
  · cases e; exact ⟨rfl, trivial⟩
  · cases hg : HoonMap.get s.tags o with
    | none => rw [hg] at e; exact nomatch e
    | some region => rw [hg] at e; cases e; exact ⟨rfl, trivial⟩

theorem ok_emir : Ok.ok (@Comp.emir Map _) := fun o _ b hb => ⟨fun s a s' e h => by
  cases e; refine ⟨?_, trivial⟩
  split
  · exact h
  · exact h.put hb⟩

theorem ok_addOps : Ok.ok (@Comp.addOps Map _) := fun o _ ops hops => ⟨fun s a s' e h => by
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
theorem ok_insertHop : Ok.ok (@Comp.insertHop Map _) := fun a _ o1 _ o2 _ => ⟨fun s x s' e h => by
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
          · exact (ok_blob _).2 ⟨rfl, fun _ hx => nomatch hx⟩
      · exact nomatch e⟩

/-- `~(jab by blocks)` with a gate that takes an ok block to an ok block. -/
theorem ok_jabBlock : Ok.ok (@Comp.jabBlock Map _) := fun o _ f hf => ⟨fun s x s' e h => by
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

theorem ok_sectStep : Ok.ok (@Comp.sectStep Map _) := fun rid _ yes _ made _ acc _ k _ =>
  Keeps.of_blocks fun s a s' e => by
    unfold sectStep at e
    refine ⟨?_, OkTriv.triv _⟩
    split at e
    · cases e; rfl
    · split at e
      · cases e; rfl
      · split at e
        · cases e; rfl
        · dsimp only at e; cases e; rfl

theorem ok_emit : Ok.ok (@Comp.emit Map _) := by ns_def Comp.emit

/-! ## The lifts and the state primitives of `CMS` -/

theorem ok_liftS {α : Type} [Ok α] {m : CM Map α} (h : Keeps (fun g : Gen Map => NoSubB g.blocks) m) :
    Keeps (fun s : GenSf Map => NoSubB s.g.blocks) (liftS m) :=
  ⟨fun s a s' e hi => by
    unfold liftS at e
    cases hm : m s.g with
    | none => rw [hm] at e; exact nomatch e
    | some p =>
      rw [hm] at e; cases e
      exact h.keep s.g p.1 p.2 hm hi⟩

theorem ok_crashS {α : Type} [Ok α] : Keeps (fun s : GenSf Map => NoSubB s.g.blocks) (crashS : CMS Map α) :=
  Keeps.none

theorem ok_withSoft {α : Type} [Ok α] {k : (Nat → Bool) → CMS Map α}
    (h : ∀ sf, Keeps (fun s : GenSf Map => NoSubB s.g.blocks) (k sf)) :
    Keeps (fun s : GenSf Map => NoSubB s.g.blocks) (withSoft k) :=
  ⟨fun s a s' e hi => (h s.isSoft).keep s a s' e hi⟩

theorem ok_sofpGet : Ok.ok (@Comp.sofpGet Map _) := fun l _ => Keeps.of_g fun s a s' e => by
  cases e; exact ⟨rfl, OkTriv.triv _⟩

theorem ok_softEnd : Ok.ok (@Comp.softEnd Map _) := fun l _ => Keeps.of_g fun s a s' e => by
  cases e; exact ⟨rfl, trivial⟩

theorem ok_softNew : Ok.ok (@Comp.softNew Map _) :=
  fun o _ kin _ b _ rin _ ned _ sur _ pro _ out _ aux _ key _ => Keeps.of_g fun s a s' e => by
    cases e; exact ⟨rfl, trivial⟩

theorem ok_softHead : Ok.ok (@Comp.softHead Map _) := fun o _ => Keeps.of_g fun s a s' e => by
  unfold softHead at e
  cases hg : HoonMap.get s.soft o with
  | none => rw [hg] at e; exact nomatch e
  | some c => rw [hg] at e; cases e; exact ⟨rfl, trivial⟩

theorem ok_softSaneGot : Ok.ok (@Comp.softSaneGot S _ Map _) := fun l _ sur _ => Keeps.of_g fun s a s' e => by
  unfold softSaneGot at e
  cases hg : HoonMap.get s.sofp l with
  | none => rw [hg] at e; exact nomatch e
  | some p =>
    rw [hg] at e
    dsimp only [Option.bind] at e
    split at e
    · cases e; exact ⟨rfl, trivial⟩
    · exact nomatch e

theorem ok_softAsk : Ok.ok (@Comp.softAsk Map _) := fun l _ src _ ned _ x _ => Keeps.of_g fun s a s' e => by
  unfold softAsk at e
  split at e
  · cases e; exact ⟨rfl, trivial⟩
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
        | some c => rw [h3] at e; cases e; exact ⟨rfl, trivial⟩

/-- A raw step of `CMS` that maps an `Option` read from the state and leaves the `Gen` part as it was. -/
theorem Keeps.of_g_map {α β : Type} [Ok β] {x : GenSf Map → Option α} {f : GenSf Map → α → β × GenSf Map}
    (hg : ∀ s c, (f s c).2.g = s.g) (hb : ∀ s c, Ok.ok (f s c).1) :
    Keeps (fun s : GenSf Map => NoSubB s.g.blocks) (fun s => (x s).map (f s)) :=
  Keeps.of_g fun s a s' e => by
    cases hx : x s with
    | none => rw [hx] at e; exact nomatch e
    | some c =>
      rw [hx] at e
      have e' : f s c = (a, s') := Option.some.inj e
      have h1 := hg s c; have h2 := hb s c
      rw [e'] at h1 h2; exact ⟨h1, h2⟩

theorem ok_softName : Ok.ok (@Comp.softName Map _) := fun p _ => by
  unfold softName
  refine Keeps.bind (ok_liftS ok_oo) (fun n _ => Keeps.of_g fun s a s' e => ?_)
  cases e; exact ⟨rfl, trivial⟩

end Formalization.SkaModel.NS
