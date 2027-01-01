import proofs.Sound.Interpreter.PairOf
import proofs.Total.StraightMap
import proofs.Sound.Compile.FinHop

/-! # `+to-straight` keeps the bracket of the hints

`+to-straight` moves the entry block to the label 0, drops the blocks that only hop, renames the registers and
sends every jump past the dropped blocks (`+chase`).  A dropped block has no op, so the stack of open hints at a
jump is the stack at the block where the chase lands.

* `Rch`, `safe_noLoop`: a block that is safe is not reached from its own successors (`Safe` is an inductive
  predicate, so the part of the graph below a safe block has no cycle).
* `safe_move`: the block graph with the entry at 0 is safe at 0 where the entry was safe, when no block was at 0.
* `safe_chases`: where a block is safe, the block where a chase from it lands is safe in the new graph.
* `toStraightF_safe`: the straight of `+to-straight` is safe at 0 with no hint open, when the entry was. -/

namespace Formalization.SkaModel.HK

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.Total
open Formalization.SkaModel.Opt (getJmps)

set_option linter.unusedVariables false

/-- A renaming of the registers does not change what an op does to the open hints. -/
theorem evalPairN_ren (ren : Nat → Nat) (p : Pole) (h : List Hin) : evalPairN (renPole ren p) h = evalPairN p h := by
  cases p <;> rfl

theorem stepHin_ren (ren : Nat → Nat) : ∀ (l : List Pole) (h : List Hin),
    stepHin (l.map (renPole ren)) h = stepHin l h
  | [], _ => rfl
  | p :: l, h => by
    simp only [List.map_cons, stepHin, evalPairN_ren]
    cases evalPairN p h with
    | none => rfl
    | some h1 => simp only [Option.bind_some]; exact stepHin_ren ren l h1

/-- `+chase-fin` keeps the kind of the terminator. -/
theorem chaseFin_ends {bs : TM Blob} {ρ : Nat → Nat} {fin fin' : Termin} (hc : chaseFin bs ρ fin = some fin') :
    endsAct fin' = endsAct fin := by
  cases fin with
  | dox v n =>
    cases v with
    | nil => cases hc
    | cons r v => cases hc; rfl
  | bom x =>
    cases x with
    | none => cases hc; rfl
    | some x =>
      simp only [chaseFin, Option.bind_eq_some_iff, Option.some.injEq] at hc
      obtain ⟨_, _, rfl⟩ := hc; rfl
  | lti _ _ _ _ => cases hc
  | hop t =>
    simp only [chaseFin, Option.bind_eq_some_iff, Option.some.injEq] at hc
    obtain ⟨_, _, rfl⟩ := hc; rfl
  | clq _ _ _ =>
    simp only [chaseFin, Option.bind_eq_some_iff, Option.some.injEq] at hc
    obtain ⟨_, _, _, _, rfl⟩ := hc; rfl
  | eqq _ _ _ _ =>
    simp only [chaseFin, Option.bind_eq_some_iff, Option.some.injEq] at hc
    obtain ⟨_, _, _, _, rfl⟩ := hc; rfl
  | brn _ _ _ =>
    simp only [chaseFin, Option.bind_eq_some_iff, Option.some.injEq] at hc
    obtain ⟨_, _, _, _, rfl⟩ := hc; rfl
  | brz _ _ _ =>
    simp only [chaseFin, Option.bind_eq_some_iff, Option.some.injEq] at hc
    obtain ⟨_, _, _, _, rfl⟩ := hc; rfl
  | _ => cases hc; rfl

/-! ## The entry at the label 0 -/

/-- The block `z` is reached from the block `k`. -/
inductive Rch (bl : TM Blob) : Nat → Nat → Prop
  | refl (k : Nat) : Rch bl k k
  | step {k z : Nat} {b : Blob} {j : Jmp} : HoonMap.get bl k = some b → j ∈ getJmps b.fin → Rch bl j.there z →
      Rch bl k z

theorem Rch.tail {bl : TM Blob} {k z : Nat} (h : Rch bl k z) {b : Blob} {j : Jmp} (hb : HoonMap.get bl z = some b)
    (hj : j ∈ getJmps b.fin) : Rch bl k j.there := by
  induction h with
  | refl k => exact Rch.step hb hj (Rch.refl _)
  | step hb' hj' _ ih => exact Rch.step hb' hj' (ih hb)

/-- **A safe block is not reached from its successors.** -/
theorem safe_noLoop {bl : TM Blob} {k : Nat} {h : List Hin} (hs : SkaModel.Safe bl k h) :
    ∀ b j, HoonMap.get bl k = some b → j ∈ getJmps b.fin → ¬ Rch bl j.there k := by
  induction hs with
  | mk hb h1 h2 h3 ih =>
    intro b0 j0 hb0 hj0 hr
    rw [hb] at hb0; cases hb0
    cases hr with
    | refl _ => exact ih j0 hj0 _ j0 (by assumption) hj0 (Rch.refl _)
    | step hb1 hj1 hr1 => exact ih j0 hj0 _ _ hb1 hj1 (hr1.tail hb hj0)

/-- A block from which the entry is not reached is safe in the graph with the entry at 0. -/
theorem safe_off {bl : TM Blob} {o : Nat} {start : Blob} (hz : HoonMap.get bl 0 = none) {k : Nat} {h : List Hin}
    (hs : SkaModel.Safe bl k h) :
    ¬ Rch bl k o → SkaModel.Safe (HoonMap.put (HoonMap.del bl o) 0 start) k h := by
  induction hs with
  | mk hb h1 h2 h3 ih =>
    rename_i k b h h'
    intro hn
    have hko : k ≠ o := fun e => hn (e ▸ Rch.refl _)
    have hk0 : k ≠ 0 := fun e => by rw [e, hz] at hb; cases hb
    refine SkaModel.Safe.mk (b := b) ?_ h1 h2 (fun j hj => ih j hj (fun hr => hn (Rch.step hb hj hr)))
    rw [HoonMap.get_put, ite_eq_right hk0, HoonMap.get_del, ite_eq_right hko]; exact hb

/-- **The graph with the entry at 0 is safe at 0** where the entry was safe. -/
theorem safe_move {bl : TM Blob} {o : Nat} {start : Blob} (hz : HoonMap.get bl 0 = none)
    (hst : HoonMap.get bl o = some start) {h : List Hin} (hs : SkaModel.Safe bl o h) :
    SkaModel.Safe (HoonMap.put (HoonMap.del bl o) 0 start) 0 h := by
  have hno := safe_noLoop hs start
  cases hs with
  | mk hb h1 h2 h3 =>
    rw [hst] at hb; cases hb
    refine SkaModel.Safe.mk (b := start) ?_ h1 h2 (fun j hj => safe_off hz (h3 j hj) (hno j hst hj))
    rw [HoonMap.get_put, ite_eq_left rfl]

/-! ## The chase -/

/-- What the new graph `Rc` holds for a kept block of `bl`: the same steps of the open hints, the same kind of
terminator, and every jump the chase of a jump of the old block. -/
def KeptOK (bl Rc : TM Blob) : Prop :=
  ∀ k b, HoonMap.get bl k = some b → (k = 0 ∨ bypassable true b = false) →
    ∃ b', HoonMap.get Rc k = some b' ∧ (∀ h, stepHin b'.body h = stepHin b.body h) ∧
      endsAct b'.fin = endsAct b.fin ∧
      ∀ j' ∈ getJmps b'.fin, ∃ j ∈ getJmps b.fin, ∃ br jc, chase bl br j = some jc ∧ j'.there = jc.there

/-- A kept block is safe in the new graph, given that the landing blocks of the chases from its successors are. -/
theorem kept_safe {bl Rc : TM Blob} (hK : KeptOK bl Rc) {k : Nat} {b : Blob} {h h' : List Hin}
    (hb : HoonMap.get bl k = some b) (hk : k = 0 ∨ bypassable true b = false)
    (h1 : stepHin b.body h = some h') (h2 : endsAct b.fin = true → h' = [])
    (h3 : ∀ j ∈ getJmps b.fin, ∀ br jc, chase bl br j = some jc → SkaModel.Safe Rc jc.there h') :
    SkaModel.Safe Rc k h := by
  obtain ⟨b', hb', hs, he, hj⟩ := hK k b hb hk
  refine SkaModel.Safe.mk hb' ((hs h).trans h1) (fun e => h2 (he ▸ e)) (fun j' hj' => ?_)
  obtain ⟨j, hjm, br, jc, hc, ht⟩ := hj j' hj'
  rw [ht]; exact h3 j hjm br jc hc

/-- **Where a block is safe, the block where a chase from it lands is safe in the new graph.** -/
theorem safe_chases {bl Rc : TM Blob} (hK : KeptOK bl Rc) {k : Nat} {h : List Hin} (hs : SkaModel.Safe bl k h) :
    ∀ (j jc : Jmp) (br : Bool), j.there = k → Chases bl br j jc → SkaModel.Safe Rc jc.there h := by
  induction hs with
  | mk hb h1 h2 h3 ih =>
    rename_i k b h h'
    intro j jc br hjk hch
    cases hch with
    | stop hb0 hbyp =>
      rw [hjk, hb] at hb0; cases hb0
      rw [hjk]
      exact kept_safe hK hb (Or.inr (bypassable_false hbyp)) h1 h2
        (fun j0 hj0 br0 jc0 hc0 => ih j0 hj0 j0 jc0 br0 rfl (chase_chases bl br0 j0 jc0 hc0))
    | step hb0 hbyp ha hrest =>
      rename_i t
      rw [hjk, hb] at hb0; cases hb0
      have e : h' = h := by
        have h1' : some h = some h' := h1
        cases h1'; rfl
      subst e
      exact ih t (by simp [getJmps]) t jc br rfl hrest

/-- **The new graph is safe at 0** where the old one, with its entry at 0, is. -/
theorem safe_kept {bl Rc : TM Blob} (hK : KeptOK bl Rc) {h : List Hin} (hs : SkaModel.Safe bl 0 h) :
    SkaModel.Safe Rc 0 h := by
  cases hs with
  | mk hb h1 h2 h3 =>
    exact kept_safe hK hb (Or.inl rfl) h1 h2
      (fun j0 hj0 br0 jc0 hc0 => safe_chases hK (h3 j0 hj0) j0 jc0 br0 rfl (chase_chases bl br0 j0 jc0 hc0))

/-- The fold of the renaming path gives `KeptOK`. -/
theorem keptOK_rename {bs new : TM Blob} {ren : Nat → Nat} (h : renameBlocks bs ren = some new) : KeptOK bs new := by
  intro k b hb hk
  obtain ⟨kb, hkb, hg⟩ := (renameBlocks_get h k).2 b hb
  unfold keepBlock at hkb
  split at hkb
  · rename_i hc
    rcases hk with hk | hk
    · exact absurd hk hc.1
    · rw [hk] at hc; exact absurd hc.2 (by simp)
  · obtain ⟨fin', hf, e⟩ := Option.map_eq_some_iff.mp hkb
    subst e
    obtain ⟨-, s2, -, -⟩ := chaseFin_shape hf
    refine ⟨_, hg, fun h => stepHin_ren ren b.body h, chaseFin_ends hf, fun j' hj' => ?_⟩
    obtain ⟨j, hj, jc, hc, e⟩ := s2 j' hj'
    exact ⟨j, hj, _, jc, hc, by rw [e]; rfl⟩

/-- **`+to-straight` keeps the bracket**: the straight is safe at 0 with the stack at which the entry was safe. -/
theorem toStraightF_safe {cond : TM (Nat × List Nat)} {blocks : TM Blob} {ned : Need} {o : Nat} {str : Straight TM}
    (hc : ∀ r ∈ flattenNeed ned, HoonMap.get cond r = none) (h : toStraightF cond blocks ned o = some str)
    (hz : HoonMap.get blocks 0 = none) {st : List Hin} (hs : SkaModel.Safe blocks o st) :
    SkaModel.Safe str.blocks 0 st := by
  obtain ⟨start, ρ, hst, -, -, hren⟩ := toStraightF_specN hc h
  exact safe_kept (keptOK_rename hren) (safe_move hz hst hs)

end Formalization.SkaModel.HK
