import lemmas.RunS.RunFrontVSite
import lemmas.RunS.RunMedeWalk

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-!
# The gate facts of `+mede` at entries at soft labels, for the view (track W, run six, 2026-12-24)

The gate of `+mede` at an entry at a soft label (Hoon lines 6062..6093, `sof ≠ ~`) puts immediates in front of
the block of the BOND of the call (for the registers of the entry that the constant fills) and files records at
the call for the others (`+crash-need`, an atom where a cell is wanted; the source of a record is a new register
that gets its immediate in front of the HEAD of the call).  So the registers of the entry split in two: `B`, the
ones defined in front of the bond's block, and the rest, which are in the needs of the new records.

1. `medeGateS_soft_fw`: `FrontW` of the gate at one entry at a soft label, with the registers `B` read as
   requests AT the bond's block and the others as requests at the label (the statement of VL 1 in
   `STOPS-2212-23.md`, with `B` a set of registers: an entry's registers are at one call).

`#print axioms` at the end.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {gul : Noun}

/-! ## 1. `FrontW` of the gate at one entry at a soft label -/

/-- The destinations of a list of immediates. -/
theorem mem_dst_immOps {L : List (Nat × Noun)} {ρ : Nat} :
    ρ ∈ (immOps L).filterMap Opt.aliasDst ↔ ∃ q ∈ L, q.1 = ρ := by
  simp [immOps, List.mem_filterMap, Opt.aliasDst]

set_option maxHeartbeats 1600000 in
/-- **`FrontW` of the gate of `+mede` at one entry at a soft label**: no source; the registers `B` of the entry
(those that get an immediate in front of the block of the bond) are requests at that block, the others are
requests at the label, covered by the new records; the label is retired, the others stay. -/
theorem medeGateS_soft_fw {N : Nat} (k : Noun) {l : Nat} {su : Sure LS} {s s' : GenSf TM} {sp : SoftPart}
    {c : SoftCall} (h : medeGateS k l su s = some ((), s')) (hw : WalkPre N s.g [⟨l, su, k, whole⟩])
    (hp : HoonMap.get s.sofp l = some sp) (hc : HoonMap.get s.soft sp.o = some c) (hne : c.head ≠ sp.o)
    (hnl : noLax su.ned = true) (hlab : HoonMap.get s.g.blocks l = none)
    (hbh : ∃ b, HoonMap.get s.g.blocks c.head = some b) :
    ∃ B : Nat → Prop, (∀ ρ, B ρ → ρ ∈ flattenNeed su.ned) ∧
      Total.FrontW (fun _ => False)
        (fun x ρ => Total.FrC l su x ρ ∨ (Total.FrD s.sofp l su x ρ ∧ B ρ))
        (fun c0 ρ => Total.FrD s.sofp l su c0 ρ ∧ ¬ B ρ) s s' ∧
      ∀ x, x ≠ l → HoonMap.get s'.sofp x = HoonMap.get s.sofp x := by
  have hnd : (flattenNeed su.ned).Nodup := by simpa [regsOf] using hw.nodup
  have hin : ∀ x ∈ flattenNeed su.ned, x ∈ regsOf [(⟨l, su, k, whole⟩ : Req)] := fun x hx => by
    simp [regsOf, hx]
  have hlt : ∀ x ∈ flattenNeed su.ned, x < s.g.re := fun x hx =>
    Nat.lt_of_lt_of_le (hw.lt x (hin x hx)) hw.re
  obtain ⟨KB, KH, R, g, ned', g1, h3, _, _, _, hcv⟩ := medeGate_soft [] c.sur c.b.less h hw.drop hp hc hne hnl
    hnd hlt (fun r hr => by cases hr)
  obtain ⟨_, hcov, _, _⟩ := Total.sureRequireLook_rd h3
  have hcond : s'.g.cond = s.g.cond := by
    have e := congrArg Gen.cond g.prep.rest
    exact e
  have hre := g.prep.re_le
  have hDlt : ∀ x, (x ∈ flattenNeed su.ned ∨ (s.g.re ≤ x ∧ x < s'.g.re)) →
      x < s'.g.re ∧ HoonMap.get s'.g.cond x = none := by
    intro x hx
    rw [hcond]
    rcases hx with h' | h'
    · exact ⟨Nat.lt_of_lt_of_le (hlt x h') hre, hw.nc x (hin x h')⟩
    · refine ⟨h'.2, ?_⟩
      cases hk : HoonMap.get s.g.cond x with
      | none => rfl
      | some e => have := hw.ck x e hk; omega
  -- the fronts
  obtain ⟨Kq, hKq⟩ : ∃ Kq : Nat → List (Nat × Noun),
      ∀ y, Kq y = if y = sp.o then KB else if y = c.head then KH else [] := ⟨_, fun _ => rfl⟩
  have hblk : ∀ x, HoonMap.get s'.g.blocks x =
      (HoonMap.get s.g.blocks x).map fun b => (⟨b.par, immOps (Kq x) ++ b.body, b.fin⟩ : Blob) := by
    intro x
    rw [g.prep.blocks x, hKq]
    by_cases h1 : x = sp.o
    · simp only [if_pos h1]
    · by_cases h2 : x = c.head
      · simp only [if_neg h1, if_pos h2]
      · simp only [if_neg h1, if_neg h2]; rfl
  have eK : ∀ x b K', HoonMap.get s.g.blocks x = some b →
      HoonMap.get s'.g.blocks x = some ⟨b.par, K' ++ b.body, b.fin⟩ → K' = immOps (Kq x) :=
    fun x b K' h0 h1 => Total.front_inj h1 (by rw [hblk, h0]; rfl)
  have hKqD : ∀ x, ∀ q ∈ Kq x, q.1 ∈ flattenNeed su.ned ∨ (s.g.re ≤ q.1 ∧ q.1 < s'.g.re) := by
    intro x q hq
    rw [hKq] at hq
    by_cases h1 : x = sp.o
    · rw [if_pos h1] at hq; exact g.kb q hq
    · rw [if_neg h1] at hq
      by_cases h2 : x = c.head
      · rw [if_pos h2] at hq; exact Or.inr (g.kh q hq)
      · rw [if_neg h2] at hq; cases hq
  -- the records
  obtain ⟨Rq, hRq⟩ : ∃ Rq : Nat → List Rec, ∀ y, Rq y = if y = sp.o then R else [] := ⟨_, fun _ => rfl⟩
  have hsoft : ∀ c0, HoonMap.get s'.soft c0 =
      (HoonMap.get s.soft c0).map fun e => { e with req := Rq c0 ++ e.req } := by
    intro c0
    rw [g.soft, hRq]
    by_cases h1 : c0 = sp.o
    · subst h1; rw [if_pos rfl, if_pos rfl, hc]; rfl
    · rw [if_neg h1, if_neg h1]; cases HoonMap.get s.soft c0 <;> rfl
  have eR : ∀ c0 e R', HoonMap.get s.soft c0 = some e →
      HoonMap.get s'.soft c0 = some { e with req := R' ++ e.req } → R' = Rq c0 :=
    fun c0 e R' h0 h1 => Total.recs_inj h1 (by rw [hsoft, h0]; rfl)
  have hRin : ∀ c0, ∀ y ∈ Rq c0, c0 = sp.o ∧ y ∈ R := by
    intro c0 y hy
    rw [hRq] at hy
    by_cases h1 : c0 = sp.o
    · rw [if_pos h1] at hy; exact ⟨h1, hy⟩
    · rw [if_neg h1] at hy; cases hy
  refine ⟨fun ρ => ρ ∈ flattenNeed su.ned ∧ ∃ q ∈ KB, q.1 = ρ, fun ρ hρ => hρ.1,
    ⟨⟨fun x b hb => ?_, fun x hx => by rw [hblk, hx]; rfl, fun o e he => ?_⟩,
      ⟨fun x b K' h0 h1 d hd => ?_, fun c0 e R' h0 h1 y hy ρ hρ => ?_⟩, hre, fun k _ => by rw [hcond],
      fun x b K' h0 h1 p hp' r hr => ?_, fun x b K' h0 h1 d hd => ?_, fun c0 e R' h0 h1 y hy => ?_,
      fun c0 e R' h0 h1 y hy ρ hρ => ?_, fun c0 h0 => by rw [hsoft, h0]; rfl⟩, fun x hx => ?_⟩
  · -- (READ) and (COVER) at a block
    refine ⟨immOps (Kq x), by rw [hblk, hb]; rfl, Total.RdOps.of_noReads (fun op hop => ?_),
      fun ρ hρ => Or.inr ?_⟩
    · obtain ⟨op0, h0, rfl⟩ := List.mem_map.1 hop
      obtain ⟨q, _, rfl⟩ := mem_immOps h0
      exact Total.rdImm _ _
    · rcases hρ with ⟨hx, _⟩ | ⟨⟨p0, hp0, hpo, _⟩, _, q, hq, e⟩
      · rw [hx, hlab] at hb; cases hb
      · rw [hp] at hp0; cases hp0
        exact mem_dst_immOps.2 ⟨q, by rw [hKq, if_pos hpo.symm]; exact hq, e⟩
  · -- the records: their sources are defined in front of the head, they cover the registers not in `B`
    refine ⟨Rq o, by rw [hsoft, he]; rfl, fun y hy => Or.inr ?_, fun ρ hρ => Or.inr ?_⟩
    · obtain ⟨ho, hyR⟩ := hRin o y hy
      subst ho
      rw [hc] at he; cases he
      obtain ⟨b, hb⟩ := hbh
      obtain ⟨⟨q, hq, e⟩, _⟩ := g.recs y hyR
      exact ⟨b, immOps (Kq c.head), hb, by rw [hblk, hb]; rfl,
        mem_dst_immOps.2 ⟨q, by rw [hKq, if_neg hne, if_pos rfl]; exact hq, e⟩⟩
    · obtain ⟨⟨p0, hp0, hpo, hr⟩, hnB⟩ := hρ
      rw [hp] at hp0; cases hp0
      rcases hcov ρ hr with h' | h'
      · rcases hcv ρ h' with ⟨q, hq, e⟩ | ⟨z, hz, hz'⟩
        · exact absurd ⟨hr, q, hq, e⟩ hnB
        · exact ⟨z, by rw [hRq, if_pos hpo.symm]; exact hz, hz'⟩
      · simp [opDsts] at h'
  · -- (DEFS-AT) at a block
    rw [eK x b K' h0 h1] at hd
    obtain ⟨q, hq, rfl⟩ := mem_dst_immOps.1 hd
    rw [hKq] at hq
    by_cases hx1 : x = sp.o
    · rw [if_pos hx1] at hq
      rcases g.kb q hq with h' | h'
      · exact Or.inr (Or.inr ⟨⟨sp, hp, hx1.symm, h'⟩, h', q, hq, rfl⟩)
      · exact Or.inl h'.1
    · rw [if_neg hx1] at hq
      by_cases hx2 : x = c.head
      · rw [if_pos hx2] at hq; exact Or.inl (g.kh q hq).1
      · rw [if_neg hx2] at hq; cases hq
  · -- (DEFS-AT) of the records
    rw [eR c0 e R' h0 h1] at hy
    obtain ⟨ho, hyR⟩ := hRin c0 y hy
    rcases (g.recs y hyR).2 ρ hρ with h' | h'
    · exact Or.inr ⟨⟨sp, hp, ho.symm, h'⟩, fun hB => by
        obtain ⟨_, q, hq, e⟩ := hB
        exact g.apart q hq y hyR (by rw [e]; exact hρ)⟩
    · exact Or.inl h'.1
  · rw [eK x b K' h0 h1] at hp'
    obtain ⟨q, hq, rfl⟩ := mem_immOps hp'
    have e : r = q.1 := by simpa [Opt.poleRegs] using hr
    rw [e]; exact (hDlt _ (hKqD x q hq)).1
  · rw [eK x b K' h0 h1] at hd
    obtain ⟨q, hq, rfl⟩ := mem_dst_immOps.1 hd
    exact (hDlt _ (hKqD x q hq)).2
  · rw [eR c0 e R' h0 h1] at hy
    obtain ⟨_, hyR⟩ := hRin c0 y hy
    obtain ⟨⟨q, hq, e⟩, hr⟩ := g.recs y hyR
    exact ⟨by rw [← e]; exact (g.kh q hq).2, fun ρ hρ => (hDlt ρ (hr ρ hρ)).1⟩
  · rw [eR c0 e R' h0 h1] at hy
    obtain ⟨_, hyR⟩ := hRin c0 y hy
    exact (hDlt ρ ((g.recs y hyR).2 ρ hρ)).2
  · rw [g.sofp, HoonMap.get_del, if_neg hx]

end Formalization.SkaModel.RunSpec

#print axioms Formalization.SkaModel.RunSpec.medeGateS_soft_fw
