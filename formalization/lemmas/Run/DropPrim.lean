import lemmas.Run.DropCore

/-! # The primitives of the walk keep the mode of `gen` (helper k24, 2026-12-24)

The definitions that read or write the state directly (`fun g => ..`) and the lifts: one lemma each, by hand. -/

set_option linter.unusedSectionVars false

namespace Formalization.SkaModel.DK

open Nock Formalization.SkaModel Formalization.SkaModel.Comp

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

/-! ## The state primitives of `CM` -/

theorem ok_re : Ok.ok (@Comp.re Map) := ⟨fun s a s' e => by cases e; rfl⟩

theorem ok_oo : Ok.ok (@Comp.oo Map) := ⟨fun s a s' e => by cases e; rfl⟩

theorem ok_idM : Ok.ok (@Comp.idM Map) := ⟨fun s a s' e => by cases e; rfl⟩

theorem ok_getCond : Ok.ok (@Comp.getCond Map) := ⟨fun s a s' e => by cases e; rfl⟩

theorem ok_crashM {α : Type} : Keeps (fun g : Gen Map => g.drop) (crashM : CM Map α) := Keeps.none

theorem ok_liftO {α : Type} {x : Option α} : Keeps (fun g : Gen Map => g.drop) (liftO x) := Keeps.optMap

theorem ok_setTag : Ok.ok (@Comp.setTag Map _) := fun o _ region _ => ⟨fun s a s' e => by
  cases e; split <;> rfl⟩

theorem ok_copyTag : Ok.ok (@Comp.copyTag Map _) := fun frm _ tos _ => ⟨fun s a s' e => by
  unfold copyTag at e
  split at e
  · cases e; rfl
  · cases hg : HoonMap.get s.tags frm with
    | none => rw [hg] at e; exact nomatch e
    | some region => rw [hg] at e; cases e; rfl⟩

theorem ok_proxy : Ok.ok (@Comp.proxy Map _) := fun r _ o _ => ⟨fun s a s' e => by
  unfold proxy at e
  dsimp only at e
  split at e
  · cases e; rfl
  · cases hg : HoonMap.get s.tags o with
    | none => rw [hg] at e; exact nomatch e
    | some region => rw [hg] at e; cases e; rfl⟩

theorem ok_emir : Ok.ok (@Comp.emir Map _) := fun o _ b _ => ⟨fun s a s' e => by
  cases e; split <;> rfl⟩

theorem ok_addOps : Ok.ok (@Comp.addOps Map _) := fun o _ ops _ => ⟨fun s a s' e => by
  unfold addOps at e
  split at e
  · cases e; rfl
  · cases hg : HoonMap.get s.blocks o with
    | none => rw [hg] at e; exact nomatch e
    | some b => rw [hg] at e; cases e; rfl⟩

theorem ok_insertHop : Ok.ok (@Comp.insertHop Map _) := fun a _ o1 _ o2 _ => ⟨fun s x s' e => by
  unfold insertHop at e
  split at e
  · cases e; rfl
  · cases hg : HoonMap.get s.blocks a with
    | none => rw [hg] at e; exact nomatch e
    | some b =>
      rw [hg] at e
      dsimp only [Option.bind] at e
      split at e
      · split at e
        · exact nomatch e
        · cases e; rfl
      · exact nomatch e⟩

theorem ok_jabBlock : Ok.ok (@Comp.jabBlock Map _) := fun o _ f _ => ⟨fun s x s' e => by
  unfold jabBlock at e
  cases hg : HoonMap.get s.blocks o with
  | none => rw [hg] at e; exact nomatch e
  | some b =>
    rw [hg] at e
    dsimp only [Option.bind] at e
    cases hfb : f b with
    | none => rw [hfb] at e; exact nomatch e
    | some b' => rw [hfb] at e; cases e; rfl⟩

theorem ok_sectStep : Ok.ok (@Comp.sectStep Map _) := fun rid _ yes _ made _ acc _ k _ => ⟨fun s a s' e => by
  unfold sectStep at e
  split at e
  · cases e; rfl
  · split at e
    · cases e; rfl
    · split at e
      · cases e; rfl
      · dsimp only at e; cases e; rfl⟩

theorem ok_emit : Ok.ok (@Comp.emit Map _) := by dk_def Comp.emit

/-! ## The lifts and the state primitives of `CMS` -/

theorem ok_liftS {α : Type} {m : CM Map α} (h : Keeps (fun g : Gen Map => g.drop) m) :
    Keeps (fun s : GenSf Map => s.g.drop) (liftS m) :=
  ⟨fun s a s' e => by
    unfold liftS at e
    cases hm : m s.g with
    | none => rw [hm] at e; exact nomatch e
    | some p => rw [hm] at e; cases e; exact h.keep s.g p.1 p.2 hm⟩

theorem ok_crashS {α : Type} : Keeps (fun s : GenSf Map => s.g.drop) (crashS : CMS Map α) := Keeps.none

theorem ok_withSoft {α : Type} {k : (Nat → Bool) → CMS Map α}
    (h : ∀ sf, Keeps (fun s : GenSf Map => s.g.drop) (k sf)) :
    Keeps (fun s : GenSf Map => s.g.drop) (withSoft k) :=
  ⟨fun s a s' e => (h s.isSoft).keep s a s' e⟩

theorem ok_sofpGet : Ok.ok (@Comp.sofpGet Map _) := fun l _ => ⟨fun s a s' e => by cases e; rfl⟩

theorem ok_softEnd : Ok.ok (@Comp.softEnd Map _) := fun l _ => ⟨fun s a s' e => by cases e; rfl⟩

theorem ok_softNew : Ok.ok (@Comp.softNew Map _) :=
  fun o _ kin _ b _ rin _ ned _ sur _ pro _ out _ aux _ key _ => ⟨fun s a s' e => by cases e; rfl⟩

theorem ok_softHead : Ok.ok (@Comp.softHead Map _) := fun o _ => ⟨fun s a s' e => by
  unfold softHead at e
  cases hg : HoonMap.get s.soft o with
  | none => rw [hg] at e; exact nomatch e
  | some c => rw [hg] at e; cases e; rfl⟩

theorem ok_softSaneGot : Ok.ok (@Comp.softSaneGot S _ Map _) := fun l _ sur _ => ⟨fun s a s' e => by
  unfold softSaneGot at e
  cases hg : HoonMap.get s.sofp l with
  | none => rw [hg] at e; exact nomatch e
  | some p =>
    rw [hg] at e
    dsimp only [Option.bind] at e
    split at e
    · cases e; rfl
    · exact nomatch e⟩

theorem ok_softAsk : Ok.ok (@Comp.softAsk Map _) := fun l _ src _ ned _ x _ => ⟨fun s a s' e => by
  unfold softAsk at e
  split at e
  · cases e; rfl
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
        | some c => rw [h3] at e; cases e; rfl⟩

/-- A raw step of `CMS` that maps an `Option` read from the state and leaves the `Gen` part as it was. -/
theorem Keeps.of_g_map {α β : Type} {x : GenSf Map → Option α} {f : GenSf Map → α → β × GenSf Map}
    (hg : ∀ s c, (f s c).2.g = s.g) : Keeps (fun s : GenSf Map => s.g.drop) (fun s => (x s).map (f s)) :=
  ⟨fun s a s' e => by
    cases hx : x s with
    | none => rw [hx] at e; exact nomatch e
    | some c =>
      rw [hx] at e
      have e' : f s c = (a, s') := Option.some.inj e
      have h1 := hg s c
      rw [e'] at h1; exact congrArg Gen.drop h1⟩

theorem ok_softName : Ok.ok (@Comp.softName Map _) := fun p _ => by
  unfold softName
  refine Keeps.bind (ok_liftS ok_oo) (fun n => ⟨fun s a s' e => ?_⟩)
  cases e; rfl

end Formalization.SkaModel.DK
