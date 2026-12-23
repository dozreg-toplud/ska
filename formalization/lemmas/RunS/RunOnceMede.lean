import lemmas.RunS.RunMedeSoft
import lemmas.RunS.RunOnceOps

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # (ONCE) of the gate of `+mede` reading `sofp.gen` (track W, run two, 2026-12-23)

The gate of `+mede` at a soft label puts immediates in front of two blocks: the block of the bond of the call
(into registers of the need) and the head of the call (the atoms that `+crash-need` asks for, into new
registers).  `medeGateS_once`: `FrontO` of `RunOnceOps.lean` across the gate, at a block or at a soft label.
`wkM_label` of `RunMedeWalk.lean` reads its clause (ONCE) from it through the `Prep` of `GateS`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

/-- `+soft-ask` leaves the code. -/
theorem softAsk_g {l src : Nat} {ned : Need} {x : Nat} {s s' : GenSf TM} {u : Unit}
    (h : softAsk l src ned x s = some (u, s')) : s'.g = s.g := by
  unfold softAsk at h
  split at h
  · cases h; rfl
  · cases hp : HoonMap.get s.sofp l with
    | none => rw [hp] at h; exact absurd h (by simp)
    | some p =>
      rw [hp] at h
      simp only [Option.bind_some] at h
      cases hr : softRel p.node p.pre x with
      | none => rw [hr] at h; exact absurd h (by simp)
      | some np =>
        obtain ⟨node, pre⟩ := np
        rw [hr] at h
        simp only [Option.bind_some] at h
        cases hc : HoonMap.get s.soft p.o with
        | none => rw [hc] at h; exact absurd h (by simp)
        | some c =>
          rw [hc] at h
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          rw [← h.2]

/-- **`+crash-need` for an atom, at a block or at a soft label**: one immediate into a new register (and, at a
block, zeros into the registers of the need). -/
theorem crashNeedS_once {o n x : Nat} {ned : Need} {s s' : GenSf TM}
    (h : crashNeedS o (Sum.inl n) ned x s = some ((), s')) (hnd : (flattenNeed ned).Nodup)
    (hlt : ∀ y ∈ flattenNeed ned, y < s.g.re) :
    FrontO (fun d => d ∈ flattenNeed ned ∨ (s.g.re ≤ d ∧ d < s'.g.re)) s.g s'.g ∧ s.g.re ≤ s'.g.re := by
  unfold crashNeedS at h
  obtain ⟨sof, s1, h0, h⟩ := bind_some h
  have h0' : some (HoonMap.get s.sofp o, s) = some (sof, s1) := h0
  cases h0'
  obtain ⟨r, s2, h1, h⟩ := bind_some h
  obtain ⟨g2, h1', rfl⟩ := liftS_some h1
  have h1'' : some (s.g.re, ({ s.g with re := s.g.re + 1 } : Gen TM)) = some (r, g2) := h1'
  cases h1''
  cases hs : HoonMap.get s.sofp o with
  | none =>
    rw [hs] at h
    obtain ⟨g3, h3, rfl⟩ := liftS_some h
    have hre : g3.re = s.g.re + 1 := addOps_reO h3
    have hds : opDsts (Pole.imm (A n) s.g.re :: Pole.cel s.g.re :: (flattenNeed ned).map fun y => Pole.imm (A 0) y) =
        s.g.re :: flattenNeed ned := congrArg (fun l => s.g.re :: l) (opDsts_imms (fun _ => A 0) (flattenNeed ned))
    have key : FrontO (fun d => d ∈ flattenNeed ned ∨ (s.g.re ≤ d ∧ d < g3.re)) s.g g3 ∧ s.g.re ≤ g3.re := by
      refine ⟨(frontO_addOps (D := fun d => d ∈ flattenNeed ned ∨ (s.g.re ≤ d ∧ d < g3.re)) h3 ?_ ?_).congr rfl rfl,
        by omega⟩
      · rw [hds]
        exact List.nodup_cons.2 ⟨fun hm => Nat.lt_irrefl _ (hlt _ hm), hnd⟩
      · intro d hd
        rw [hds] at hd
        rcases List.mem_cons.1 hd with hd | hd
        · exact Or.inr ⟨by omega, by omega⟩
        · exact Or.inl hd
    exact key
  | some sp =>
    rw [hs] at h
    obtain ⟨hh, s3, h2, h⟩ := bind_some h
    have h2' : (HoonMap.get s.soft sp.o).map (fun c => (c.head, (⟨{ s.g with re := s.g.re + 1 }, s.soft, s.sofp⟩ :
        GenSf TM))) = some (hh, s3) := h2
    cases hc : HoonMap.get s.soft sp.o with
    | none => rw [hc] at h2'; cases h2'
    | some c =>
      rw [hc] at h2'
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h2'
      obtain ⟨rfl, rfl⟩ := h2'
      obtain ⟨u, s4, h3, h⟩ := bind_some h
      obtain ⟨g4, h3', rfl⟩ := liftS_some h3
      have e5 := softAsk_g h
      rw [e5]
      have hre : g4.re = s.g.re + 1 := addOps_reO h3'
      have key : FrontO (fun d => d ∈ flattenNeed ned ∨ (s.g.re ≤ d ∧ d < g4.re)) s.g g4 ∧ s.g.re ≤ g4.re := by
        refine ⟨(frontO_addOps (D := fun d => d ∈ flattenNeed ned ∨ (s.g.re ≤ d ∧ d < g4.re)) h3'
          (nodup_one s.g.re) (fun d hd => ?_)).congr rfl rfl, by omega⟩
        have hd' : d ∈ [s.g.re] := hd
        rw [List.mem_singleton] at hd'
        exact Or.inr ⟨by omega, by omega⟩
      exact key

/-- **The loop of `+mede` reading `sofp.gen`**: the destinations of its ops are distinct, registers of the need
or new ones. -/
theorem medeLoopS_once (o blk : Nat) (soft : Bool) : ∀ (som : Noun) (ned : Need) (x : Nat) (s s' : GenSf TM),
    medeLoopS o blk soft som ned x s = some ((), s') → (flattenNeed ned).Nodup →
    (∀ y ∈ flattenNeed ned, y < s.g.re) →
    FrontO (fun d => d ∈ flattenNeed ned ∨ (s.g.re ≤ d ∧ d < s'.g.re)) s.g s'.g ∧ s.g.re ≤ s'.g.re
  | som, Need.none, x, s, s', h, _, _ => by
    simp only [medeLoopS] at h
    have h' : some ((), s) = some ((), s') := h
    cases h'
    exact ⟨FrontO.refl _ _, Nat.le_refl _⟩
  | som, Need.this r, x, s, s', h, _, _ => by
    simp only [medeLoopS] at h
    obtain ⟨g1, h1, rfl⟩ := liftS_some h
    exact ⟨frontO_addOps_in h1 (nodup_one r) (fun d hd => hd), Nat.le_of_eq (addOps_reO h1).symm⟩
  | som, Need.lax gg r hh t, x, s, s', h, hnd, _ => by
    simp only [medeLoopS] at h
    obtain ⟨g1, h1, rfl⟩ := liftS_some h
    have hds : opDsts (Pole.imm som r :: (laxWholeOps r gg r hh t).tail) =
        r :: gg :: (flattenNeed hh ++ flattenNeed t) :=
      congrArg (fun l => r :: gg :: l) (opDsts_imms (fun _ => A 0) (flattenNeed hh ++ flattenNeed t))
    exact ⟨frontO_addOps_in h1 (by rw [hds]; exact nodup_laxDst hnd) (fun d hd => by
      rw [hds] at hd; exact laxDst_flat hd), Nat.le_of_eq (addOps_reO h1).symm⟩
  | Noun.atom n, Need.pair p q, x, s, s', h, hnd, hlt => by
    simp only [medeLoopS] at h
    exact crashNeedS_once h hnd hlt
  | Noun.cell a b, Need.pair p q, x, s, s', h, hnd, hlt => by
    simp only [medeLoopS] at h
    obtain ⟨u, s1, h1, h2⟩ := bind_some h
    simp only [flattenNeed] at hnd hlt ⊢
    obtain ⟨np, nq, dpq⟩ := List.nodup_append.1 hnd
    obtain ⟨F1, le1⟩ := medeLoopS_once o blk soft a p _ s s1 h1 np (fun y hy => hlt y (List.mem_append_left _ hy))
    obtain ⟨F2, le2⟩ := medeLoopS_once o blk soft b q _ s1 s' h2 nq (fun y hy => by
      have := hlt y (List.mem_append_right _ hy); omega)
    exact ⟨F1.seq F2 (fun y hy hy' => dpq y hy y hy' rfl)
      (fun y hy => by have := hlt y (List.mem_append_left _ hy); omega)
      (fun y hy => hlt y (List.mem_append_right _ hy)) le1 le2, by omega⟩
  | Noun.atom n, Need.both r hh t, x, s, s', h, hnd, hlt => by
    simp only [medeLoopS] at h
    exact crashNeedS_once h hnd hlt
  | Noun.cell a b, Need.both r hh t, x, s, s', h, hnd, hlt => by
    simp only [medeLoopS] at h
    obtain ⟨u, s0, h0, h⟩ := bind_some h
    obtain ⟨g0, h0', rfl⟩ := liftS_some h0
    obtain ⟨u1, s1, h1, h2⟩ := bind_some h
    simp only [flattenNeed, List.nodup_cons, List.mem_append, not_or] at hnd
    simp only [flattenNeed, List.mem_cons] at hlt
    obtain ⟨⟨hrh, hrt⟩, hnd2⟩ := hnd
    obtain ⟨np, nq, dpq⟩ := List.nodup_append.1 hnd2
    have e0 : g0.re = s.g.re := addOps_reO h0'
    have F0 : FrontO (fun d => d ∈ [r] ∨ (s.g.re ≤ d ∧ d < g0.re)) s.g g0 :=
      frontO_addOps_in h0' (nodup_one r) (fun d hd => hd)
    obtain ⟨F1, le1⟩ := medeLoopS_once o blk soft a hh _ ⟨g0, s.soft, s.sofp⟩ s1 h1 np (fun y hy => by
      have := hlt y (Or.inr (List.mem_append_left _ hy))
      show y < g0.re
      omega)
    have le1' : g0.re ≤ s1.g.re := le1
    obtain ⟨F2, le2⟩ := medeLoopS_once o blk soft b t _ s1 s' h2 nq (fun y hy => by
      have := hlt y (Or.inr (List.mem_append_right _ hy)); omega)
    have F1' : FrontO (fun d => d ∈ flattenNeed hh ∨ (g0.re ≤ d ∧ d < s1.g.re)) g0 s1.g := F1
    have F01 := F0.seq F1' (fun y hy hy' => by rw [List.mem_singleton.1 hy] at hy'; exact hrh hy')
      (fun y hy => by rw [List.mem_singleton.1 hy]; have := hlt r (Or.inl rfl); omega)
      (fun y hy => hlt y (Or.inr (List.mem_append_left _ hy))) (by omega) le1'
    have F012 := F01.seq F2 (fun y hy hy' => by
        rcases List.mem_append.1 hy with hy | hy
        · rw [List.mem_singleton.1 hy] at hy'; exact hrt hy'
        · exact dpq y hy y hy' rfl)
      (fun y hy => by
        rcases List.mem_append.1 hy with hy | hy
        · rw [List.mem_singleton.1 hy]; have := hlt r (Or.inl rfl); omega
        · have := hlt y (Or.inr (List.mem_append_left _ hy)); omega)
      (fun y hy => hlt y (Or.inr (List.mem_append_right _ hy))) (by omega) le2
    exact ⟨F012.mono (fun d hd => hd.imp (fun h' => by
      simp only [flattenNeed, List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at h' ⊢
      rcases h' with (h' | h') | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr h')) id), by omega⟩

/-- **The gate of `+mede`, at a block or at a soft label**: the destinations of the ops of the looks and of the
immediates of the loop are distinct, inside a block and across blocks, registers of the need or new ones. -/
theorem medeGateS_once {som : Noun} {o : Nat} {su : Sure LS} {s s' : GenSf TM}
    (h : medeGateS som o su s = some ((), s')) (hnd : (flattenNeed su.ned).Nodup)
    (hlt : ∀ y ∈ flattenNeed su.ned, y < s.g.re) :
    FrontO (fun d => d ∈ flattenNeed su.ned ∨ (s.g.re ≤ d ∧ d < s'.g.re)) s.g s'.g := by
  unfold medeGateS at h
  obtain ⟨sof, s1, h0, h⟩ := bind_some h
  have h0' : some (HoonMap.get s.sofp o, s) = some (sof, s1) := h0
  cases h0'
  obtain ⟨u, s2, hl, h⟩ := bind_some h
  have hs2 : s2 = s := by
    cases hp : HoonMap.get s.sofp o with
    | none =>
      rw [hp] at hl
      have hl' : some ((), s) = some (u, s2) := hl
      cases hl'; rfl
    | some sp => rw [hp] at hl; exact (softLookA_some hl).2
  subst hs2
  obtain ⟨⟨ned', lop⟩, s3, h3, h⟩ := bind_some h
  obtain ⟨g1, h3', rfl⟩ := liftS_some h3
  dsimp only at h
  obtain ⟨_, hre1, hnd', hreg', _⟩ := sureRequireLook_sem su s2.g g1 ned' lop h3' hnd hlt
  split at h
  · cases h
  · obtain ⟨u1, s4, h4, h⟩ := bind_some h
    obtain ⟨g4, h4', rfl⟩ := liftS_some h4
    obtain ⟨u2, s5, h5, h⟩ := bind_some h
    have e4 : g4.re = g1.re := addOps_reO h4'
    obtain ⟨F5, le5⟩ := medeLoopS_once _ _ _ _ _ _ _ _ h5 hnd' (fun y hy => by
      show y < g4.re
      rcases hreg' y hy with h' | h'
      · have := hlt y h'; omega
      · omega)
    have le5' : g4.re ≤ s5.g.re := le5
    have F5' : FrontO (fun d => d ∈ flattenNeed ned' ∨ (g4.re ≤ d ∧ d < s5.g.re)) g4 s5.g := F5
    have e6 : s'.g = s5.g := by
      cases hp : HoonMap.get s2.sofp o with
      | none =>
        rw [hp] at h
        have h' : some ((), s5) = some ((), s') := h
        cases h'; rfl
      | some sp =>
        rw [hp] at h
        rw [softEnd_some h]
    rw [e6]
    exact frontO_look h3' hnd hlt h4' rfl (Nat.le_refl _) le5' F5'

end Formalization.SkaModel.RunSpec

#print axioms Formalization.SkaModel.RunSpec.medeGateS_once
