import lemmas.Total.Ret

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# Track TOT, run thirteen: targets, and steps that keep every terminator

Moved in front of the case lemmas of `+run` (from `TermSoft.lean` and `EntCoerce.lean`), where the clause `entry`
of a run is said.

* `Tgt bl t`: `t` is a target of the block map (a terminator jumps to it or a `%bom` names it).
* `SameFin bl bl'`: no block is new and every block keeps its terminator; `SameFin.tgt`.
* `FinC`, `FinS`: a step of `CM` / `CMS` with that law, closed under `pure`, bind, crash, `liftS`.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)

/-- Run thirteen, toward the clause `entry`: `t` is a target in the block map: a terminator jumps to it or a
`%bom` names it. -/
def Tgt (bl : TM Blob) (t : Nat) : Prop :=
  ∃ k b, HoonMap.get bl k = some b ∧ (t ∈ finTargets b.fin ∨ bomLabel b.fin = some t)

/-- No block is new and every block keeps its terminator. -/
def SameFin (bl bl' : TM Blob) : Prop :=
  ∀ k, (HoonMap.get bl' k).map (·.fin) = (HoonMap.get bl k).map (·.fin)

theorem SameFin.refl (bl : TM Blob) : SameFin bl bl := fun _ => rfl

theorem SameFin.trans {a b c : TM Blob} (h : SameFin a b) (h' : SameFin b c) : SameFin a c :=
  fun k => (h' k).trans (h k)

/-- A target behind a step that keeps the terminators was a target. -/
theorem SameFin.tgt {bl bl' : TM Blob} (h : SameFin bl bl') {t : Nat} (ht : Tgt bl' t) : Tgt bl t := by
  obtain ⟨k, b', hb', hj⟩ := ht
  have hk := h k
  rw [hb'] at hk
  cases hb : HoonMap.get bl k with
  | none => rw [hb] at hk; cases hk
  | some b =>
    rw [hb] at hk
    have e : b'.fin = b.fin := Option.some.inj hk
    exact ⟨k, b, hb, by rw [← e]; exact hj⟩

/-- A step of `CM` makes no block and keeps every terminator. -/
def FinC {α : Type} (m : CM TM α) : Prop := ∀ g a g', m g = some (a, g') → SameFin g.blocks g'.blocks

theorem FinC.pure {α : Type} (a : α) : FinC (Pure.pure a : CM TM α) := fun g a' g' h => by
  have h' : some (a, g) = some (a', g') := h
  cases h'; exact SameFin.refl _

theorem FinC.bind {α β : Type} {m : CM TM α} {f : α → CM TM β} (hm : FinC m) (hf : ∀ a, FinC (f a)) :
    FinC (m >>= f) := fun g b g' h => by
  have h' : (m g).bind (fun p => f p.1 p.2) = some (b, g') := h
  cases hmg : m g with
  | none => rw [hmg] at h'; cases h'
  | some p =>
    rw [hmg] at h'
    exact (hm g p.1 p.2 hmg).trans (hf p.1 p.2 b g' h')

theorem FinC.addOps (o : Nat) (ops : List Pole) : FinC (addOps o ops : CM TM Unit) := fun g a g' h => by
  unfold Comp.addOps at h
  by_cases hd : g.drop = true
  · rw [if_pos hd] at h; cases h; exact SameFin.refl _
  · rw [if_neg hd] at h
    cases hb : HoonMap.get g.blocks o with
    | none => rw [hb] at h; cases h
    | some b =>
      rw [hb] at h
      cases h
      intro k
      show (HoonMap.get (HoonMap.put g.blocks o { b with body := ops ++ b.body }) k).map (·.fin) = _
      rw [HoonMap.get_put]
      by_cases e : k = o
      · rw [if_pos e, e, hb]; rfl
      · rw [if_neg e]

/-! ## Steps of `CMS` -/

/-- A step of `CMS` makes no block and keeps every terminator. -/
def FinS {α : Type} (m : CMS TM α) : Prop := ∀ s a s', m s = some (a, s') → SameFin s.g.blocks s'.g.blocks

theorem FinS.pure {α : Type} (a : α) : FinS (Pure.pure a : CMS TM α) := fun s a' s' h => by
  have h' : some (a, s) = some (a', s') := h
  cases h'; exact SameFin.refl _

theorem FinS.bind {α β : Type} {m : CMS TM α} {f : α → CMS TM β} (hm : FinS m) (hf : ∀ a, FinS (f a)) :
    FinS (m >>= f) := fun s b s' h => by
  have h' : (m s).bind (fun p => f p.1 p.2) = some (b, s') := h
  cases hms : m s with
  | none => rw [hms] at h'; cases h'
  | some p =>
    rw [hms] at h'
    exact (hm s p.1 p.2 hms).trans (hf p.1 p.2 b s' h')

theorem FinS.crash {α : Type} : FinS (crashS : CMS TM α) := fun s a s' h => by cases h

theorem FinS.liftS {α : Type} {m : CM TM α} (hm : FinC m) : FinS (Comp.liftS m : CMS TM α) := fun s a s' h => by
  have h' : (m s.g).map (fun p => (p.1, ({ s with g := p.2 } : GenSf TM))) = some (a, s') := h
  cases hmg : m s.g with
  | none => rw [hmg] at h'; cases h'
  | some p =>
    rw [hmg] at h'
    cases h'
    exact hm s.g p.1 p.2 hmg

/-- A step that leaves the state `g` of the blocks as it is. -/
theorem FinS.of_same {α : Type} {m : CMS TM α} (h : ∀ s a s', m s = some (a, s') → s'.g = s.g) : FinS m :=
  fun s a s' e k => by rw [h s a s' e]

theorem FinS.sofpGet (l : Nat) : FinS (sofpGet l : CMS TM (Option SoftPart)) :=
  FinS.of_same fun s a s' h => by
    have h' : some (HoonMap.get s.sofp l, s) = some (a, s') := h
    cases h'; rfl

theorem FinS.addOps (o : Nat) (ops : List Pole) : FinS (Comp.liftS (Comp.addOps o ops) : CMS TM Unit) :=
  FinS.liftS (FinC.addOps o ops)

end Formalization.SkaModel.Total
