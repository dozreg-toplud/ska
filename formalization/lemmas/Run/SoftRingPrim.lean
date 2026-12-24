import lemmas.Run.SoftRingCore

/-! # The primitives of `CMS` keep the rings of the soft calls (track DRV, run nine, 2026-12-24)

The definitions that read or write the state of `CMS` directly (`fun s => ..`) and the lift: one lemma each, by
hand.  Three of them write `soft.gen`:

* `softNew` (`+soft-new`): the new entry is of kind 2 or holds `rg b` of its own bell: a CONDITION of the lemma,
  closed at each of the four sites;
* `softAsk` (`+soft-ask`): the entry it read, with one more request: no condition;
* the raw step of `softBond` (`+soft-bond`; `Keeps.of_move`): the entry it read, at another key, with `head` and
  `last` changed: no condition.

Everything else leaves `soft.gen` as it was (`Keeps.of_soft`); `liftS m` does for every step `m` of `CM`. -/

set_option linter.unusedSectionVars false

namespace Formalization.SkaModel.SR

open Nock Formalization.SkaModel Formalization.SkaModel.Comp

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] {rg : Bell → Option Noun}

/-- A step of `CMS` that leaves `soft.gen` as it was. -/
theorem Keeps.of_soft {α : Type} {f : CMS Map α} (h : ∀ s a s', f s = some (a, s') → s'.soft = s.soft) :
    Keeps (SoftQ rg) f :=
  ⟨fun s a s' e hi k c hc => hi k c ((h s a s' e) ▸ hc)⟩

/-- `SoftQ` with one entry put. -/
theorem SoftQ.put {s : GenSf Map} (h : SoftQ rg s) {o : Nat} {c : SoftCall} (hc : c.kin = 2 ∨ c.rin = rg c.b)
    {s' : GenSf Map} (e : s'.soft = HoonMap.put s.soft o c) : SoftQ rg s' := by
  intro k c' hk
  rw [e, HoonMap.get_put] at hk
  split at hk
  · cases hk; exact hc
  · exact h k c' hk

/-- `SoftQ` reads `soft.gen` only. -/
theorem SoftQ.congr {s s' : GenSf Map} (h : SoftQ rg s) (e : s'.soft = s.soft) : SoftQ rg s' :=
  fun k c hc => h k c (e ▸ hc)

/-- The state with no soft call. -/
theorem SoftQ.empty {s : GenSf Map} (e : s.soft = HoonMap.empty) : SoftQ rg s := fun k c hc => by
  rw [e, HoonMap.get_empty] at hc
  exact nomatch hc

/-! ## The lift and the state primitives -/

/-- **A step of `CM` leaves `soft.gen`**, whatever the step. -/
theorem ok_liftS {α : Type} {m : CM Map α} : Keeps (SoftQ rg) (liftS m) :=
  Keeps.of_soft fun s a s' e => by
    unfold liftS at e
    cases hm : m s.g with
    | none => rw [hm] at e; exact nomatch e
    | some p => rw [hm] at e; cases e; rfl

theorem ok_crashS {α : Type} : Keeps (SoftQ rg) (crashS : CMS Map α) := Keeps.none

theorem ok_withSoft {α : Type} {k : (Nat → Bool) → CMS Map α} (h : ∀ sf, Keeps (SoftQ rg) (k sf)) :
    Keeps (SoftQ rg) (withSoft k) :=
  ⟨fun s a s' e hi => (h s.isSoft).keep s a s' e hi⟩

theorem ok_sofpGet : Ok.ok rg (@Comp.sofpGet Map _) := fun l _ => Keeps.of_soft fun s a s' e => by cases e; rfl

theorem ok_softEnd : Ok.ok rg (@Comp.softEnd Map _) := fun l _ => Keeps.of_soft fun s a s' e => by cases e; rfl

/-- **`+soft-new`**: the entry it writes is of kind 2 or holds the ring of its bell. -/
theorem ok_softNew {o kin : Nat} {b : Bell} {rin : Option Noun} {ned : Need} {sur : NeedOrd} {pro out : Nat}
    {aux : Option (Nat × Noun)} {key : Option Noun} (h : kin = 2 ∨ rin = rg b) :
    Keeps (SoftQ rg) (softNew o kin b rin ned sur pro out aux key : CMS Map Unit) :=
  ⟨fun s a s' e hi => by
    cases e
    exact hi.put (c := ⟨kin, b, rin, ned, sur, o, o, o, pro, out, aux, key, []⟩) h rfl⟩

theorem ok_softHead : Ok.ok rg (@Comp.softHead Map _) := fun o _ => Keeps.of_soft fun s a s' e => by
  unfold softHead at e
  cases hg : HoonMap.get s.soft o with
  | none => rw [hg] at e; exact nomatch e
  | some c => rw [hg] at e; cases e; rfl

theorem ok_softSane : Ok.ok rg (@Comp.softSane S _ Map _) := fun l _ sur _ => Keeps.of_soft fun s a s' e => by
  unfold softSane at e
  cases hg : HoonMap.get s.sofp l with
  | none => rw [hg] at e; exact nomatch e
  | some p =>
    rw [hg] at e
    dsimp only [Option.bind] at e
    cases hl : softLook p sur.lok with
    | none => rw [hl] at e; exact nomatch e
    | some b => rw [hl] at e; cases e; rfl

theorem ok_softSaneGot : Ok.ok rg (@Comp.softSaneGot S _ Map _) := fun l _ sur _ => Keeps.of_soft fun s a s' e => by
  unfold softSaneGot at e
  cases hg : HoonMap.get s.sofp l with
  | none => rw [hg] at e; exact nomatch e
  | some p =>
    rw [hg] at e
    dsimp only [Option.bind] at e
    split at e
    · cases e; rfl
    · exact nomatch e

/-- **`+soft-ask`**: the entry it read, with one more request. -/
theorem ok_softAsk : Ok.ok rg (@Comp.softAsk Map _) := fun l _ src _ ned _ x _ => ⟨fun s a s' e hi => by
  unfold softAsk at e
  split at e
  · cases e; exact hi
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
          rw [h3] at e
          cases e
          exact hi.put (c := { c with req := (src, ned, np.1, np.2) :: c.req }) (hi p.o c h3) rfl⟩

/-- **The raw step of `+soft-bond`**: the entry at `call` moves to the key `o`, with `head` and `last` changed. -/
theorem Keeps.of_move {call o h l : Nat} :
    Keeps (SoftQ rg) (fun s => (HoonMap.get s.soft call).map fun c =>
      ((), { s with soft := HoonMap.put (HoonMap.del s.soft call) o { c with head := h, last := l } }) :
      CMS Map Unit) :=
  ⟨fun s a s' e hi => by
    cases hg : HoonMap.get s.soft call with
    | none => rw [hg] at e; exact nomatch e
    | some c =>
      rw [hg] at e
      cases e
      intro k c' hk
      dsimp only at hk
      rw [HoonMap.get_put] at hk
      split at hk
      · cases hk; exact hi call c hg
      · rw [HoonMap.get_del] at hk
        split at hk
        · exact nomatch hk
        · exact hi k c' hk⟩

theorem ok_softName : Ok.ok rg (@Comp.softName Map _) := fun p _ => by
  unfold softName
  refine Keeps.bind ok_liftS (fun n => Keeps.of_soft fun s a s' e => ?_)
  cases e; rfl

end Formalization.SkaModel.SR
