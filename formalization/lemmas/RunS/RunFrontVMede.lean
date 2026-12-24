import lemmas.RunS.RunFrontVSite
import lemmas.RunS.RunFrontVColl
import lemmas.RunS.RunVwSplit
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

/-! ## 2. The walk: a fold of gates that split the registers of an entry -/

/-- **The `roll` of `+walk-lazy` over entries at blocks or at soft labels, when the gate at a soft label reads a
part `B` of the registers of its entry as requests at the block of the bond** (`medeGateS_soft_fw`): no two
entries at one label, no register in two entries.  The parts add up. -/
theorem _root_.Formalization.SkaModel.Total.walkEntsS_fwB {f : Nat → Sure LS → CMS TM Unit}
    (I : List (LazyEnt LS) → GenSf TM → Prop)
    (step : ∀ e rest s s1, I (e :: rest) s → f e.o e.sure s = some ((), s1) →
      I rest s1 ∧ (∃ B : Nat → Prop, (∀ ρ, B ρ → ρ ∈ flattenNeed e.sure.ned) ∧
        Total.FrontW (fun _ => False)
          (fun x ρ => Total.FrC e.o e.sure x ρ ∨ (Total.FrD s.sofp e.o e.sure x ρ ∧ B ρ))
          (fun c ρ => Total.FrD s.sofp e.o e.sure c ρ ∧ ¬ B ρ) s s1) ∧
        ∀ l, l ≠ e.o → HoonMap.get s1.sofp l = HoonMap.get s.sofp l) :
    ∀ (es : List (LazyEnt LS)) (s s' : GenSf TM), walkEntsS f es s = some ((), s') → I es s →
      (es.map (·.o)).Nodup →
      es.Pairwise (fun a b => ∀ r ∈ flattenNeed a.sure.ned, r ∉ flattenNeed b.sure.ned) →
      I [] s' ∧ ∃ B : Nat → Prop, (∀ ρ, B ρ → ∃ e ∈ es, ρ ∈ flattenNeed e.sure.ned) ∧
        Total.FrontW (fun _ => False) (fun x ρ => Total.FrCs es x ρ ∨ (Total.FrDs s.sofp es x ρ ∧ B ρ))
          (fun c ρ => Total.FrDs s.sofp es c ρ ∧ ¬ B ρ) s s'
  | [], s, s', h, hI, _, _ => by
    have h' : some ((), s) = some ((), s') := h
    cases h'
    refine ⟨hI, fun _ => False, fun ρ h => h.elim, ?_⟩
    exact (Total.FrontW.same (fun _ => False) rfl rfl rfl (Nat.le_refl _)).congr
      (fun x ρ => ⟨fun h => h.elim (fun ⟨e, he, _⟩ => absurd he (by simp)) (fun h => h.2), False.elim⟩)
      (fun c ρ => ⟨fun h => (by obtain ⟨⟨e, he, _⟩, _⟩ := h; exact absurd he (by simp)), False.elim⟩)
  | e :: rest, s, s', h, hI, hnd, hpw => by
    simp only [walkEntsS] at h
    obtain ⟨u1, s1, h1, h2⟩ := Total.bindS_someW h
    obtain ⟨hI1, ⟨B1, hB1, fw1⟩, hsp⟩ := step e rest s s1 hI h1
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hpe, hpr⟩ := List.pairwise_cons.1 hpw
    obtain ⟨hI', B2, hB2, fw2⟩ := Total.walkEntsS_fwB I step rest s1 s' h2 hI1 hnd.2 hpr
    have hne : ∀ e' ∈ rest, e'.o ≠ e.o := fun e' he' h' => hnd.1 (h' ▸ List.mem_map_of_mem he')
    have hDs : ∀ c ρ, Total.FrDs s.sofp (e :: rest) c ρ ↔
        (Total.FrD s.sofp e.o e.sure c ρ ∨ Total.FrDs s1.sofp rest c ρ) := by
      intro c ρ
      constructor
      · rintro ⟨e', he', p, hp, hc, hρ⟩
        rcases List.mem_cons.1 he' with h' | he'
        · subst h'; exact Or.inl ⟨p, hp, hc, hρ⟩
        · exact Or.inr ⟨e', he', p, by rw [hsp _ (hne e' he')]; exact hp, hc, hρ⟩
      · rintro (⟨p, hp, hc, hρ⟩ | ⟨e', he', p, hp, hc, hρ⟩)
        · exact ⟨e, List.mem_cons_self, p, hp, hc, hρ⟩
        · exact ⟨e', List.mem_cons_of_mem _ he', p, by rw [← hsp _ (hne e' he')]; exact hp, hc, hρ⟩
    have d1 : ∀ c ρ, Total.FrD s.sofp e.o e.sure c ρ → ¬ B2 ρ := fun c ρ hd hb => by
      obtain ⟨_, _, _, hρ⟩ := hd
      obtain ⟨e', he', hρ'⟩ := hB2 ρ hb
      exact hpe e' he' ρ hρ hρ'
    have d2 : ∀ c ρ, Total.FrDs s1.sofp rest c ρ → ¬ B1 ρ := fun c ρ hd hb => by
      obtain ⟨e', he', _, _, _, hρ'⟩ := hd
      exact hpe e' he' ρ (hB1 ρ hb) hρ'
    refine ⟨hI', fun ρ => B1 ρ ∨ B2 ρ, fun ρ hρ => ?_, (fw1.append fw2).congr (fun x ρ => ?_) (fun c ρ => ?_)⟩
    · rcases hρ with hb | hb
      · exact ⟨e, List.mem_cons_self, hB1 ρ hb⟩
      · obtain ⟨e', he', hρ'⟩ := hB2 ρ hb
        exact ⟨e', List.mem_cons_of_mem _ he', hρ'⟩
    · constructor
      · rintro (h0 | ⟨h0, hB⟩)
        · exact ((Total.FrCs_cons e rest x ρ).1 h0).elim (fun h3 => Or.inl (Or.inl h3)) (fun h3 => Or.inr (Or.inl h3))
        · rcases (hDs x ρ).1 h0 with h3 | h3
          · rcases hB with hB | hB
            · exact Or.inl (Or.inr ⟨h3, hB⟩)
            · exact absurd hB (d1 x ρ h3)
          · rcases hB with hB | hB
            · exact absurd hB (d2 x ρ h3)
            · exact Or.inr (Or.inr ⟨h3, hB⟩)
      · rintro ((h0 | ⟨h0, hB⟩) | (h0 | ⟨h0, hB⟩))
        · exact Or.inl ((Total.FrCs_cons e rest x ρ).2 (Or.inl h0))
        · exact Or.inr ⟨(hDs x ρ).2 (Or.inl h0), Or.inl hB⟩
        · exact Or.inl ((Total.FrCs_cons e rest x ρ).2 (Or.inr h0))
        · exact Or.inr ⟨(hDs x ρ).2 (Or.inr h0), Or.inr hB⟩
    · constructor
      · rintro ⟨h0, hn⟩
        rcases (hDs c ρ).1 h0 with h3 | h3
        · exact Or.inl ⟨h3, fun hB => hn (Or.inl hB)⟩
        · exact Or.inr ⟨h3, fun hB => hn (Or.inr hB)⟩
      · rintro (⟨h0, hn⟩ | ⟨h0, hn⟩)
        · exact ⟨(hDs c ρ).2 (Or.inl h0), fun hB => hB.elim hn (d1 c ρ h0)⟩
        · exact ⟨(hDs c ρ).2 (Or.inr h0), fun hB => hB.elim (d2 c ρ h0) hn⟩

set_option maxHeartbeats 1600000 in
/-- **`FrontW` of `+walk-lazy` with the gate of `+mede`, the entries at blocks or at soft labels** (the
hypotheses of `walkM`): no source; the requests are the sure part at `o`, the entries at their blocks, and at
the block of a bond the registers `B` of the entries at its soft labels; the other registers of those entries
are covered by the new records of the call. -/
theorem medeWalkS_fw {N : Nat} (k : Noun) (o : Nat) (l : Lazy LS) (s s' : GenSf TM)
    (h : walkLazyS (medeGateS k) o l s = some ((), s')) (hok : StOK s) (hw : WalkPre N s.g (about k o l whole))
    (hE : ∀ q ∈ about k o l whole, EntM s q) (hnd : ((about k o l whole).map (·.o)).Nodup)
    (hpl : ∀ q ∈ about k o l whole, ∀ o' c, HoonMap.get s.soft o' = some c → c.plain ≠ q.o ∧ c.last ≠ q.o)
    (hno : HoonMap.get s.sofp o = none) :
    ∃ B : Nat → Prop, (∀ ρ, B ρ → ∃ e ∈ l.ents, ρ ∈ flattenNeed e.sure.ned) ∧
      Total.FrontW (fun _ => False) (fun x ρ => Total.FrCL o l x ρ ∨ (Total.FrDs s.sofp l.ents x ρ ∧ B ρ))
        (fun c ρ => Total.FrDs s.sofp l.ents c ρ ∧ ¬ B ρ) s s' := by
  haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
  have h' : walkEntsS (medeGateS k) (⟨o, [], l.sure⟩ :: l.ents) s = some ((), s') := h
  have eL : about k o l whole =
      ((⟨o, [], l.sure⟩ : LazyEnt LS) :: l.ents).map fun e => (⟨e.o, e.sure, k, whole⟩ : Req) := rfl
  have hpw : ((⟨o, [], l.sure⟩ : LazyEnt LS) :: l.ents).Pairwise
      (fun a b => ∀ r ∈ flattenNeed a.sure.ned, r ∉ flattenNeed b.sure.ned) := by
    have h0 := hw.nodup
    rw [eL] at h0
    unfold regsOf at h0
    rw [List.flatMap_map] at h0
    exact (Total.nodup_flatMap_pwV _ _ h0).2
  have hnd' : (((⟨o, [], l.sure⟩ : LazyEnt LS) :: l.ents).map (·.o)).Nodup := by
    rw [eL, List.map_map] at hnd
    exact hnd
  obtain ⟨_, B, hB, fw⟩ := Total.walkEntsS_fwB (f := medeGateS k)
    (fun es s => StOK s ∧ WalkPre N s.g (es.map fun e => (⟨e.o, e.sure, k, whole⟩ : Req)) ∧
      (∀ e ∈ es, EntM s ⟨e.o, e.sure, k, whole⟩) ∧ (es.map (·.o)).Nodup ∧
      ∀ e ∈ es, ∀ o' c, HoonMap.get s.soft o' = some c → c.plain ≠ e.o ∧ c.last ≠ e.o)
    (fun e rest s s1 hI h1 => by
      obtain ⟨hok, hw, hE, hnd, hpl⟩ := hI
      have hw' : WalkPre N s.g ([(⟨e.o, e.sure, k, whole⟩ : Req)] ++
          rest.map fun e => (⟨e.o, e.sure, k, whole⟩ : Req)) := hw
      obtain ⟨K1, H1, KB1, R1, w1⟩ := wkM_gate k h1 hok hw'.left (hE e List.mem_cons_self)
      rw [List.map_cons, List.nodup_cons] at hnd
      have hno : ∀ q ∈ rest.map (fun e => (⟨e.o, e.sure, k, whole⟩ : Req)),
          q.o ∉ [(⟨e.o, e.sure, k, whole⟩ : Req)].map (·.o) := by
        intro q hq hm
        obtain ⟨e', he', rfl⟩ := List.mem_map.1 hq
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at hm
        exact hnd.1 (by rw [← hm]; exact List.mem_map_of_mem he')
      refine ⟨⟨w1.ok hok (w1.noPl hok (fun q hq => by
            cases List.mem_singleton.1 hq; exact hpl e List.mem_cons_self)), hw'.nextM w1,
          fun e' he' => (hE e' (List.mem_cons_of_mem _ he')).next w1 (hno _ (List.mem_map_of_mem he')), hnd.2,
          fun e' he' => w1.plain_next (hpl e' (List.mem_cons_of_mem _ he'))⟩, ?_⟩
      rcases hE e List.mem_cons_self with ⟨hp0, hs0⟩ | ⟨sp, c, hp, hc, hne, _, hnl⟩
      · -- an entry at a block
        obtain ⟨e1, e2, h0⟩ := twin_medeGate (D := fun y => y = e.o) k e.o e.sure rfl s () s1 h1
          (fun o ho => by rw [ho]; exact hp0)
        have es : s1 = ⟨s1.g, s.soft, s.sofp⟩ := by
          cases s1; simp only at e1 e2; subst e1; subst e2; rfl
        obtain ⟨fw, _⟩ := Total.medeGate_fw (libS := Formalization.SkaModel.Comp.libRow) N k s.soft s.sofp h0
          hw'.left
        refine ⟨⟨fun _ => False, fun ρ h => h.elim, ?_⟩, fun l _ => by rw [e2]⟩
        rw [es]
        exact fw.congr (fun x ρ => ⟨fun h => h.elim id (fun h => h.2.elim), Or.inl⟩)
          (fun c ρ => ⟨fun h => (by obtain ⟨⟨p, hp', _⟩, _⟩ := h; rw [hp0] at hp'; cases hp'), False.elim⟩)
      · -- an entry at a soft label
        obtain ⟨B, hB, fw, hsp⟩ := medeGateS_soft_fw k h1 hw'.left hp hc hne hnl (hok.soft.lab e.o sp hp).2
          (by obtain ⟨b, hb, _⟩ := (hok.dom.shape sp.o c hc).head; exact ⟨b, hb⟩)
        exact ⟨⟨B, hB, fw⟩, hsp⟩)
    _ s s' h' ⟨hok, by rw [← eL]; exact hw, fun e he => hE _ (by rw [eL]; exact List.mem_map_of_mem he), hnd',
      fun e he => hpl _ (by rw [eL]; exact List.mem_map_of_mem he)⟩ hnd' hpw
  have hDs0 : ∀ c ρ, Total.FrDs s.sofp ((⟨o, [], l.sure⟩ : LazyEnt LS) :: l.ents) c ρ ↔
      Total.FrDs s.sofp l.ents c ρ := by
    intro c ρ
    constructor
    · rintro ⟨e', he', p, hp, hc, hρ⟩
      rcases List.mem_cons.1 he' with h0 | he'
      · subst h0
        have hp' : HoonMap.get s.sofp o = some p := hp
        rw [hno] at hp'; cases hp'
      · exact ⟨e', he', p, hp, hc, hρ⟩
    · rintro ⟨e', he', p, hp, hc, hρ⟩
      exact ⟨e', List.mem_cons_of_mem _ he', p, hp, hc, hρ⟩
  refine ⟨fun ρ => B ρ ∧ ∃ e ∈ l.ents, ρ ∈ flattenNeed e.sure.ned, fun ρ hρ => hρ.2,
    fw.congr (fun x ρ => ?_) (fun c ρ => ?_)⟩
  · constructor
    · rintro (h0 | ⟨h0, hb, _⟩)
      · exact Or.inl ((Total.FrCL_iff o l x ρ).1 h0)
      · exact Or.inr ⟨(hDs0 x ρ).2 h0, hb⟩
    · rintro (h0 | ⟨h0, hb⟩)
      · exact Or.inl ((Total.FrCL_iff o l x ρ).2 h0)
      · have h2 := (hDs0 x ρ).1 h0
        obtain ⟨e', he', _, _, _, hρ⟩ := h2
        exact Or.inr ⟨(hDs0 x ρ).1 h0, hb, e', he', hρ⟩
  · constructor
    · rintro ⟨h0, hn⟩
      refine ⟨(hDs0 c ρ).2 h0, fun hb => hn ⟨hb, ?_⟩⟩
      obtain ⟨e', he', _, _, _, hρ⟩ := h0
      exact ⟨e', he', hρ⟩
    · rintro ⟨h0, hn⟩
      exact ⟨(hDs0 c ρ).1 h0, fun hb => hn hb.1⟩

end Formalization.SkaModel.RunSpec

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs)
open Lazy

/-! ## 3. The view move of a part of the registers of an entry at a soft label

The gate of `+mede` fills a part `B` of the registers of an entry at a soft label in front of the block of the
BOND; the view before fills all of them at the end of the HEAD of the call.  So the entry is read as two: `splB`
at the block of the bond with the registers of `B`, `splR` at the label with the others (the view reads an entry
only through its label and the registers of its need).  `MvG.oneEnt` is the move of one entry, `mvChain` the
moves of a list, one entry at a time: the halves `splB` go to the front of the list, so that their fills stand in
front of the bond's block. -/

/-- A need with the given registers. -/
def needOfL : List Nat → Need
  | [] => Need.none
  | r :: l => Need.pair (Need.this r) (needOfL l)

theorem flatten_needOfL : ∀ l : List Nat, flattenNeed (needOfL l) = l
  | [] => rfl
  | r :: l => by
    show flattenNeed (Need.this r) ++ flattenNeed (needOfL l) = r :: l
    rw [flatten_needOfL l]; rfl

open Classical in
/-- The half of an entry that is read at the block `k`: its registers of `B`. -/
noncomputable def splB (B : Nat → Prop) (k : Nat) (e : LazyEnt LS) : LazyEnt LS :=
  ⟨k, e.way, ⟨needOfL ((flattenNeed e.sure.ned).filter fun r => decide (B r)), e.sure.lok⟩⟩

open Classical in
/-- The half of an entry that stays at its label: its registers that are not of `B`. -/
noncomputable def splR (B : Nat → Prop) (e : LazyEnt LS) : LazyEnt LS :=
  ⟨e.o, e.way, ⟨needOfL ((flattenNeed e.sure.ned).filter fun r => !decide (B r)), e.sure.lok⟩⟩

theorem mem_splB {B : Nat → Prop} {k : Nat} {e : LazyEnt LS} {r : Nat} :
    r ∈ flattenNeed (splB B k e).sure.ned ↔ r ∈ flattenNeed e.sure.ned ∧ B r := by
  simp [splB, flatten_needOfL, List.mem_filter]

theorem mem_splR {B : Nat → Prop} {e : LazyEnt LS} {r : Nat} :
    r ∈ flattenNeed (splR B e).sure.ned ↔ r ∈ flattenNeed e.sure.ned ∧ ¬ B r := by
  simp [splR, flatten_needOfL, List.mem_filter]

/-- The halves at the blocks of the bonds, of the entries at soft labels. -/
noncomputable def splBs (s : GenSf TM) (B : Nat → Prop) (E : List (LazyEnt LS)) : List (LazyEnt LS) :=
  E.filterMap fun e => (HoonMap.get s.sofp e.o).map fun p => splB B p.o e

/-- The entries, those at soft labels cut down to their registers that are not of `B`. -/
noncomputable def splRs (s : GenSf TM) (B : Nat → Prop) (E : List (LazyEnt LS)) : List (LazyEnt LS) :=
  E.map fun e => if (HoonMap.get s.sofp e.o).isSome = true then splR B e else e

theorem mem_splBs {s : GenSf TM} {B : Nat → Prop} {E : List (LazyEnt LS)} {x : LazyEnt LS} :
    x ∈ splBs s B E ↔ ∃ e ∈ E, ∃ p, HoonMap.get s.sofp e.o = some p ∧ x = splB B p.o e := by
  unfold splBs
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨e, he, h⟩
    have h' : (HoonMap.get s.sofp e.o).map (fun p => splB B p.o e) = some x := h
    cases hp : HoonMap.get s.sofp e.o with
    | none => rw [hp] at h'; cases h'
    | some p => rw [hp] at h'; exact ⟨e, he, p, hp, (Option.some.inj h').symm⟩
  · rintro ⟨e, he, p, hp, rfl⟩
    refine ⟨e, he, ?_⟩
    show (HoonMap.get s.sofp e.o).map (fun p => splB B p.o e) = some (splB B p.o e)
    rw [hp]; rfl

theorem mem_splRs {s : GenSf TM} {B : Nat → Prop} {E : List (LazyEnt LS)} {x : LazyEnt LS} :
    x ∈ splRs s B E ↔ ∃ e ∈ E, (HoonMap.get s.sofp e.o = none ∧ x = e) ∨
      (∃ p, HoonMap.get s.sofp e.o = some p) ∧ x = splR B e := by
  unfold splRs
  rw [List.mem_map]
  constructor
  · rintro ⟨e, he, h⟩
    have h' : (if (HoonMap.get s.sofp e.o).isSome = true then splR B e else e) = x := h
    cases hp : HoonMap.get s.sofp e.o with
    | none => rw [hp] at h'; exact ⟨e, he, Or.inl ⟨hp, h'.symm⟩⟩
    | some p => rw [hp] at h'; exact ⟨e, he, Or.inr ⟨⟨p, hp⟩, h'.symm⟩⟩
  · rintro ⟨e, he, ⟨hp, rfl⟩ | ⟨⟨p, hp⟩, rfl⟩⟩
    · refine ⟨x, he, ?_⟩
      show (if (HoonMap.get s.sofp x.o).isSome = true then splR B x else x) = x
      rw [hp]; rfl
    · refine ⟨e, he, ?_⟩
      show (if (HoonMap.get s.sofp e.o).isSome = true then splR B e else e) = splR B e
      rw [hp]; rfl

/-- The block of the bond of the call of a soft label is no soft label. -/
theorem sofp_bond_none {s : GenSf TM} (hok : StOK s) {l : Nat} {p : SoftPart}
    (hp : HoonMap.get s.sofp l = some p) : HoonMap.get s.sofp p.o = none := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (hok.sofp l p hp)
  obtain ⟨bk, hbk, _, _⟩ := (hok.dom.shape p.o c hc).bond
  cases hq : HoonMap.get s.sofp p.o with
  | none => rfl
  | some q => have := (hok.soft.lab p.o q hq).2; rw [hbk] at this; cases this

theorem entOwnL_one_nil {s : GenSf TM} {a : LazyEnt LS} {x : Nat} (h : softHome s a.o ≠ none ∨ a.o ≠ x) :
    entOwnL [a] s x = [] :=
  List.eq_nil_iff_forall_not_mem.2 (fun r hr => by
    obtain ⟨e', he', h1, h2, _⟩ := mem_entOwnL.1 hr
    rw [List.mem_singleton.1 he'] at h1 h2
    exact h.elim (fun h' => h' h1) (fun h' => h' h2))

theorem entSoftL_one_nil {s : GenSf TM} {a : LazyEnt LS} {x : Nat} (h : softHome s a.o ≠ some x) :
    entSoftL [a] s x = [] :=
  List.eq_nil_iff_forall_not_mem.2 (fun r hr => by
    obtain ⟨e', he', h1, _⟩ := mem_entSoftL.1 hr
    rw [List.mem_singleton.1 he'] at h1
    exact h h1)

theorem entOwnL_one {s : GenSf TM} {a : LazyEnt LS} (h : softHome s a.o = none) :
    entOwnL [a] s a.o = flattenNeed a.sure.ned := by
  show ([a].filter fun e => softHome s e.o == Option.none && e.o == a.o).flatMap
      (fun e => flattenNeed e.sure.ned) = _
  simp [h]

theorem entSoftL_one {s : GenSf TM} {a : LazyEnt LS} {x : Nat} (h : softHome s a.o = some x) :
    entSoftL [a] s x = flattenNeed a.sure.ned := by
  show ([a].filter fun e => softHome s e.o == some x).flatMap (fun e => flattenNeed e.sure.ned) = _
  simp [h]

set_option maxHeartbeats 1600000 in
/-- **Two views of one state that differ by where the registers `Rl` are filled**: the entries `E` fill them at
the end of the block `h` (entries at soft labels of the call whose head is `h`), the entries `E'` in front of the
block `k` of its bond (entries at `k`, in front of the others there).  The form of `MvG.ofView` on the lists of
registers of the two views. -/
theorem MvG.ofViewSplit {s : GenSf TM} {E E' : List (LazyEnt LS)} {h k : Nat} {Rl : List Nat}
    (hO : ∀ x, x ≠ k → entOwnL E' s x = entOwnL E s x)
    (hOk : entOwnL E' s k = Rl ++ entOwnL E s k)
    (hS : ∀ x, x ≠ h → entSoftL E' s x = entSoftL E s x)
    (hSh : ∀ r, r ∈ entSoftL E s h ↔ (r ∈ entSoftL E' s h ∨ r ∈ Rl))
    (hne : h ≠ k) (hh0 : h ≠ 0) (hk0 : k ≠ 0)
    (hhd : ∃ b, HoonMap.get s.g.blocks h = some b ∧ b.fin = Termin.hop (jmp0 k))
    (hbk : ∃ b, HoonMap.get s.g.blocks k = some b)
    (hpred : ∀ x b, HoonMap.get s.g.blocks x = some b → k ∈ finTargets b.fin → x = h) :
    MvG (viewE E s) (viewE E' s) h k (fun r => r ∈ Rl) := by
  refine ⟨hne, fun x hxh hxk => ?_, ?_, ?_, ?_⟩
  · by_cases hx : x = 0
    · rw [hx, viewE_zero, viewE_zero]
    · rw [viewE_ne _ _ hx, viewE_ne _ _ hx, hO x hxk, hS x hxh]
  · obtain ⟨b, hb0, hfin⟩ := hhd
    refine ⟨b.par.map (unproxy s.g.cond),
      fillOps (entOwnL E s h) ++ (b.body ++ reqOps s.soft h).map (renPole (unproxy s.g.cond)),
      fillOps (entSoftL E s h), fillOps (entSoftL E' s h), ?_, ?_,
      fun op h1 => fillOps_reads h1, fun op h1 => fillOps_reads h1, fun r => ?_⟩
    · rw [viewE_ne _ _ hh0, hb0]
      simp only [Option.map_some]
      rw [hfin]; rfl
    · rw [viewE_ne _ _ hh0, hb0, hO h hne]
      simp only [Option.map_some]
      rw [hfin]; rfl
    · rw [fillOps_dst, fillOps_dst]
      exact hSh r
  · obtain ⟨b, hb0⟩ := hbk
    refine ⟨b.par.map (unproxy s.g.cond), fillOps Rl,
      fillOps (entOwnL E s k) ++ (b.body ++ reqOps s.soft k).map (renPole (unproxy s.g.cond)) ++
        fillOps (entSoftL E s k),
      renFin (unproxy s.g.cond) b.fin, ?_, ?_, fun op h1 => fillOps_reads h1, fun r => ?_⟩
    · rw [viewE_ne _ _ hk0, hb0]; rfl
    · rw [viewE_ne _ _ hk0, hb0, hOk, hS k (Ne.symm hne), fillOps_appV]
      simp only [Option.map_some, List.append_assoc]
    · rw [fillOps_dst]
  · intro x b j hbx hj hjk
    have hx0 : x ≠ 0 := fun h0 => by rw [h0, viewE_zero] at hbx; cases hbx
    rw [viewE_ne _ _ hx0] at hbx
    cases hraw : HoonMap.get s.g.blocks x with
    | none => rw [hraw] at hbx; cases hbx
    | some b0 =>
      rw [hraw] at hbx
      have eb := Option.some.inj hbx
      subst eb
      have ht : j.there ∈ finTargets b0.fin := renFin_tgt hj
      rw [hjk] at ht
      exact hpred x b0 hraw ht

set_option maxHeartbeats 1600000 in
/-- **The move of one entry at a soft label**: among any entries in front (`A`) and behind (`Z`), the entry `e`
at a soft label of the call `c` against its two halves, `splB` at the block of the bond in front of all and
`splR` in the place of `e`. -/
theorem MvG.oneEnt {s : GenSf TM} (hok : StOK s) (B : Nat → Prop) {e : LazyEnt LS} {p : SoftPart} {c : SoftCall}
    (hp : HoonMap.get s.sofp e.o = some p) (hc : HoonMap.get s.soft p.o = some c) (A Z : List (LazyEnt LS)) :
    MvG (viewE (A ++ e :: Z) s) (viewE (splB B p.o e :: (A ++ splR B e :: Z)) s) c.head p.o
      (fun r => r ∈ flattenNeed (splB B p.o e).sure.ned) := by
  have sh := hok.dom.shape p.o c hc
  obtain ⟨bh, hbh, _, hfin⟩ := sh.head
  obtain ⟨bk, hbk, _, _⟩ := sh.bond
  have hne : c.head ≠ p.o := by have := sh.pos; omega
  have hk0 : p.o ≠ 0 := by have := sh.pos; omega
  have hh0 : c.head ≠ 0 := by have := sh.pos; omega
  have hlk : softHome s p.o = none := softHome_noneV (sofp_bond_none hok hp)
  have hhe : softHome s e.o = some c.head := softHome_ofV hp hc
  have hhR : softHome s (splR B e).o = some c.head := hhe
  have hkB : softHome s (splB B p.o e).o = none := hlk
  -- the own registers
  have o1 : ∀ x, entOwnL [e] s x = [] := fun x => entOwnL_one_nil (Or.inl (by rw [hhe]; simp))
  have o2 : ∀ x, entOwnL [splR B e] s x = [] := fun x => entOwnL_one_nil (Or.inl (by rw [hhR]; simp))
  have o3 : ∀ x, x ≠ p.o → entOwnL [splB B p.o e] s x = [] := fun x hx =>
    entOwnL_one_nil (Or.inr (fun h' => hx h'.symm))
  have o4 : entOwnL [splB B p.o e] s p.o = flattenNeed (splB B p.o e).sure.ned := entOwnL_one hkB
  have keyO : ∀ x, entOwnL (splB B p.o e :: (A ++ splR B e :: Z)) s x =
      entOwnL [splB B p.o e] s x ++ entOwnL (A ++ e :: Z) s x := by
    intro x
    show entOwnL ([splB B p.o e] ++ (A ++ ([splR B e] ++ Z))) s x =
      entOwnL [splB B p.o e] s x ++ entOwnL (A ++ ([e] ++ Z)) s x
    simp only [entOwnL_appV, o1 x, o2 x]
  -- the registers at soft labels
  have s1 : ∀ x, entSoftL [splB B p.o e] s x = [] := fun x => entSoftL_one_nil (by rw [hkB]; simp)
  have s2 : ∀ x, x ≠ c.head → entSoftL [e] s x = [] := fun x hx =>
    entSoftL_one_nil (by rw [hhe]; exact fun h' => hx (Option.some.inj h').symm)
  have s3 : ∀ x, x ≠ c.head → entSoftL [splR B e] s x = [] := fun x hx =>
    entSoftL_one_nil (by rw [hhR]; exact fun h' => hx (Option.some.inj h').symm)
  have s4 : entSoftL [e] s c.head = flattenNeed e.sure.ned := entSoftL_one hhe
  have s5 : entSoftL [splR B e] s c.head = flattenNeed (splR B e).sure.ned := entSoftL_one hhR
  have keyS : ∀ x, entSoftL (splB B p.o e :: (A ++ splR B e :: Z)) s x =
      entSoftL A s x ++ (entSoftL [splR B e] s x ++ entSoftL Z s x) := by
    intro x
    show entSoftL ([splB B p.o e] ++ (A ++ ([splR B e] ++ Z))) s x = _
    simp only [entSoftL_appV, s1 x, List.nil_append]
  have keyS0 : ∀ x, entSoftL (A ++ e :: Z) s x = entSoftL A s x ++ (entSoftL [e] s x ++ entSoftL Z s x) := by
    intro x
    show entSoftL (A ++ ([e] ++ Z)) s x = _
    simp only [entSoftL_appV]
  refine MvG.ofViewSplit (fun x hx => ?_) ?_ (fun x hx => ?_) (fun r => ?_) hne hh0 hk0 ⟨bh, hbh, hfin⟩
    ⟨bk, hbk⟩ (fun x b hb hin => ((hok.dom.pred x b hb p.o hin c hc).1).symm)
  · rw [keyO x, o3 x hx]; rfl
  · rw [keyO p.o, o4]
  · rw [keyS x, keyS0 x, s2 x hx, s3 x hx]
  · rw [keyS c.head, keyS0 c.head, s4, s5]
    simp only [List.mem_append, mem_splR, mem_splB]
    constructor
    · rintro (h1 | h1 | h1)
      · exact Or.inl (Or.inl h1)
      · by_cases hB : B r
        · exact Or.inr ⟨h1, hB⟩
        · exact Or.inl (Or.inr (Or.inl ⟨h1, hB⟩))
      · exact Or.inl (Or.inr (Or.inr h1))
    · rintro ((h1 | ⟨h1, _⟩ | h1) | ⟨h1, _⟩)
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h1)
      · exact Or.inr (Or.inl h1)

set_option maxHeartbeats 1600000 in
/-- **The moves of a list of entries**, one entry at a time (`MvG.oneEnt`), among any entries `P` in front and
`F` behind: what the four transfers of `MvG` give, from the view of the entries to the view of their halves.
The fourth (the source clause) reads the first conjunct of (SRC-AP) over the entries that are moved. -/
theorem mvChain {s : GenSf TM} (hok : StOK s) (B : Nat → Prop) (F : List (LazyEnt LS)) :
    ∀ (E P : List (LazyEnt LS)),
      (∀ x r, Live (viewE (splBs s B E ++ (P ++ (splRs s B E ++ F))) s) x r →
        Live (viewE (P ++ (E ++ F)) s) x r) ∧
      (ArgND (viewE (P ++ (E ++ F)) s) → ArgND (viewE (splBs s B E ++ (P ++ (splRs s B E ++ F))) s)) ∧
      (∀ t X, ArgNS (viewE (P ++ (E ++ F)) s) t X →
        ArgNS (viewE (splBs s B E ++ (P ++ (splRs s B E ++ F))) s) t X) ∧
      ((∀ o c, HoonMap.get s.soft o = some c → ∀ q ∈ c.req, ∀ e ∈ E, softHome s e.o = some c.head →
          unproxy s.g.cond q.1 ∉ flattenNeed e.sure.ned) →
        SrcNDv (viewE (P ++ (E ++ F)) s) s →
        SrcNDv (viewE (splBs s B E ++ (P ++ (splRs s B E ++ F))) s) s)
  | [], P => ⟨fun x r h => h, fun h => h, fun t X h => h, fun _ h => h⟩
  | e :: E, P => by
    obtain ⟨i1, i2, i3, i4⟩ := mvChain hok B F E (P ++ [e])
    have eL : (P ++ [e]) ++ (E ++ F) = P ++ ((e :: E) ++ F) := by simp
    rw [eL] at i1 i2 i3 i4
    cases hp : HoonMap.get s.sofp e.o with
    | none =>
      have eB : splBs s B (e :: E) = splBs s B E := by simp [splBs, hp]
      have eR : splRs s B (e :: E) = e :: splRs s B E := by simp [splRs, hp]
      have eM : splBs s B E ++ ((P ++ [e]) ++ (splRs s B E ++ F)) =
          splBs s B (e :: E) ++ (P ++ (splRs s B (e :: E) ++ F)) := by rw [eB, eR]; simp
      rw [eM] at i1 i2 i3 i4
      exact ⟨i1, i2, i3, fun H h0 =>
        i4 (fun o c hc q hq e' he' => H o c hc q hq e' (List.mem_cons_of_mem _ he')) h0⟩
    | some p =>
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (hok.sofp e.o p hp)
      have M := MvG.oneEnt hok B hp hc (splBs s B E ++ P) (splRs s B E ++ F)
      have eB : splBs s B (e :: E) = splB B p.o e :: splBs s B E := by simp [splBs, hp]
      have eR : splRs s B (e :: E) = splR B e :: splRs s B E := by simp [splRs, hp]
      have e1 : (splBs s B E ++ P) ++ e :: (splRs s B E ++ F) =
          splBs s B E ++ ((P ++ [e]) ++ (splRs s B E ++ F)) := by simp
      have e2 : splB B p.o e :: ((splBs s B E ++ P) ++ splR B e :: (splRs s B E ++ F)) =
          splBs s B (e :: E) ++ (P ++ (splRs s B (e :: E) ++ F)) := by rw [eB, eR]; simp
      rw [e1, e2] at M
      refine ⟨fun x r h => i1 x r (M.liveB h), fun h => M.argF (i2 h), fun t X h => M.nsF (i3 t X h),
        fun H h0 => M.srcF (i4 (fun o c hc q hq e' he' => H o c hc q hq e' (List.mem_cons_of_mem _ he')) h0)
          (fun c' hc' q hq hR => ?_)⟩
      rw [hc] at hc'
      cases hc'
      have hR' : unproxy s.g.cond q.1 ∈ flattenNeed (splB B p.o e).sure.ned := hR
      exact H p.o c hc q hq e List.mem_cons_self (softHome_ofV hp hc) (mem_splB.1 hR').1

end Formalization.SkaModel.Total

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs)
open Lazy

/-! ## 4. The consumer of the soft gate of `+mede` -/

set_option maxHeartbeats 3200000 in
/-- **The three clauses of a gate that fills a part `B` of the registers of the entries at soft labels in front
of the blocks of the bonds and files records for the others** (the gate of `+mede`, Hoon 6062..6093, at
`sof ≠ ~`; the statement of VL 1 in `STOPS-2212-23.md` with `B` a set of registers).  The gate meets the entries
`ents` and the sure registers `gs` at `o` out of no register and hands back nothing; nothing jumps to `o`, and
`o` is no block of a bond.

`hsrcN` is the gate's own fact about the source of a record that it files (`+crash-need`, Hoon 6196..6199): a
new register, no proxy, defined by the front of the HEAD of the call only, and in the need of no new record.
With it the clause `hmede` of `srcOfFront` holds for riders whose registers are old: the block of the bond does
not reach the head of its call (`StOK.acyc`).  (`hmede` in the text of `VwG.ofFront`, over all riders, is not
provable here: a rider naming the new register at a block below the bond refutes it.)

Route: the entries are read as their halves (`splBs`, `splRs`; `mvChain`), then the components of
`VwG.ofFront` at the halves.  `hhome` is from `FlightApart` of the entries as they are. -/
theorem VwG.ofFrontMS {s s' : GenSf TM} {ents : List (LazyEnt LS)} {o : Nat} {gs sr : List Nat} (B : Nat → Prop)
    (fw : FrontW (· ∈ sr)
      (fun x ρ => ((x = o ∧ ρ ∈ gs) ∨ ∃ e ∈ ents, e.o = x ∧ ρ ∈ flattenNeed e.sure.ned) ∨
        (FrDs s.sofp ents x ρ ∧ B ρ))
      (fun c ρ => FrDs s.sofp ents c ρ ∧ ¬ B ρ) s s')
    (hok : StOK s)
    (hsp : ∀ l, HoonMap.get s'.sofp l = HoonMap.get s.sofp l ∨
      (HoonMap.get s'.sofp l = none ∧ ∃ q ∈ ents, q.o = l))
    (hso : HoonMap.get s.soft o = none)
    (hnj : ∀ k b, HoonMap.get s.g.blocks k = some b → o ∉ finTargets b.fin)
    (hsrcN : ∀ c e R y, HoonMap.get s.soft c = some e →
      HoonMap.get s'.soft c = some { e with req := R ++ e.req } → y ∈ R →
      s.g.re ≤ y.1 ∧ HoonMap.get s'.g.cond y.1 = none ∧
      (∀ x b K, HoonMap.get s.g.blocks x = some b →
        HoonMap.get s'.g.blocks x = some ⟨b.par, K ++ b.body, b.fin⟩ → y.1 ∈ K.filterMap aliasDst →
        x = e.head) ∧
      ∀ c2 e2 R2 y2, HoonMap.get s.soft c2 = some e2 →
        HoonMap.get s'.soft c2 = some { e2 with req := R2 ++ e2.req } → y2 ∈ R2 →
        y.1 ∉ flattenNeed y2.2.1)
    (hsr : ∀ r ∈ sr, r ∈ gs)
    (hnd : ∀ x b K, HoonMap.get s.g.blocks x = some b →
      HoonMap.get s'.g.blocks x = some ⟨b.par, K ++ b.body, b.fin⟩ →
      ∀ d ∈ K.filterMap aliasDst, d ∉ sr)
    (hndR : ∀ c e R, HoonMap.get s.soft c = some e →
      HoonMap.get s'.soft c = some { e with req := R ++ e.req } →
      ∀ y ∈ R, ∀ ρ ∈ flattenNeed y.2.1, ρ ∉ sr)
    (hsrD : ∀ r ∈ sr, NoDB s.g r ∧
      (∀ c e, HoonMap.get s.soft c = some e → ∀ q ∈ e.req, ∀ z ∈ flattenNeed q.2.1,
        unproxy s.g.cond z ≠ r) ∧
      ∀ e ∈ ents, r ∉ flattenNeed e.sure.ned) :
    VwG s s' ents o gs [] o sr := by
  classical
  obtain ⟨Es, hEs⟩ : ∃ Es, Es = splBs s B ents ++ splRs s B ents := ⟨_, rfl⟩
  have hnl : ∀ k b, HoonMap.get s.g.blocks k = some b → HoonMap.get s.sofp k = none := fun k b hb => by
    cases hp : HoonMap.get s.sofp k with
    | none => rfl
    | some p => rw [(hok.soft.lab k p hp).2] at hb; cases hb
  -- the halves
  have hmem : ∀ x, x ∈ Es → (∃ e ∈ ents, ∃ p, HoonMap.get s.sofp e.o = some p ∧ x = splB B p.o e) ∨
      (∃ e ∈ ents, HoonMap.get s.sofp e.o = none ∧ x = e) ∨
      (∃ e ∈ ents, (∃ p, HoonMap.get s.sofp e.o = some p) ∧ x = splR B e) := by
    intro x hx
    rw [hEs] at hx
    rcases List.mem_append.1 hx with h | h
    · exact Or.inl (mem_splBs.1 h)
    · obtain ⟨e, he, h1 | h1⟩ := mem_splRs.1 h
      · exact Or.inr (Or.inl ⟨e, he, h1⟩)
      · exact Or.inr (Or.inr ⟨e, he, h1⟩)
  have hinB : ∀ e ∈ ents, ∀ p, HoonMap.get s.sofp e.o = some p → splB B p.o e ∈ Es := fun e he p hp => by
    rw [hEs]; exact List.mem_append_left _ (mem_splBs.2 ⟨e, he, p, hp, rfl⟩)
  have hinP : ∀ e ∈ ents, HoonMap.get s.sofp e.o = none → e ∈ Es := fun e he hp => by
    rw [hEs]; exact List.mem_append_right _ (mem_splRs.2 ⟨e, he, Or.inl ⟨hp, rfl⟩⟩)
  have hinR : ∀ e ∈ ents, ∀ p, HoonMap.get s.sofp e.o = some p → splR B e ∈ Es := fun e he p hp => by
    rw [hEs]; exact List.mem_append_right _ (mem_splRs.2 ⟨e, he, Or.inr ⟨⟨p, hp⟩, rfl⟩⟩)
  have hsub : ∀ x ∈ Es, ∀ r ∈ flattenNeed x.sure.ned, ∃ e ∈ ents, r ∈ flattenNeed e.sure.ned := by
    intro x hx r hr
    rcases hmem x hx with ⟨e, he, p, _, ex⟩ | ⟨e, he, _, ex⟩ | ⟨e, he, _, ex⟩
    · rw [ex] at hr; exact ⟨e, he, (mem_splB.1 hr).1⟩
    · rw [ex] at hr; exact ⟨e, he, hr⟩
    · rw [ex] at hr; exact ⟨e, he, (mem_splR.1 hr).1⟩
  -- the requests of the halves are the requests that the gate meets
  have hCto : ∀ x ρ, ((x = o ∧ ρ ∈ gs) ∨ ∃ e ∈ Es, e.o = x ∧ ρ ∈ flattenNeed e.sure.ned) →
      (((x = o ∧ ρ ∈ gs) ∨ ∃ e ∈ ents, e.o = x ∧ ρ ∈ flattenNeed e.sure.ned) ∨
        (FrDs s.sofp ents x ρ ∧ B ρ)) := by
    rintro x ρ (h | ⟨e', he', heo, hρ⟩)
    · exact Or.inl (Or.inl h)
    · rcases hmem e' he' with ⟨e, he, p, hp, ex⟩ | ⟨e, he, _, ex⟩ | ⟨e, he, _, ex⟩
      · rw [ex] at heo hρ
        obtain ⟨h1, h2⟩ := mem_splB.1 hρ
        exact Or.inr ⟨⟨e, he, p, hp, heo, h1⟩, h2⟩
      · rw [ex] at heo hρ
        exact Or.inl (Or.inr ⟨e, he, heo, hρ⟩)
      · rw [ex] at heo hρ
        exact Or.inl (Or.inr ⟨e, he, heo, (mem_splR.1 hρ).1⟩)
  have hCfrom : ∀ x b, HoonMap.get s.g.blocks x = some b → ∀ ρ,
      (((x = o ∧ ρ ∈ gs) ∨ ∃ e ∈ ents, e.o = x ∧ ρ ∈ flattenNeed e.sure.ned) ∨
        (FrDs s.sofp ents x ρ ∧ B ρ)) →
      ((x = o ∧ ρ ∈ gs) ∨ ∃ e ∈ Es, e.o = x ∧ ρ ∈ flattenNeed e.sure.ned) := by
    rintro x b hb ρ ((h | ⟨e, he, heo, hρ⟩) | ⟨⟨e, he, p, hp, hpo, hρ⟩, hB⟩)
    · exact Or.inl h
    · exact Or.inr ⟨e, hinP e he (by rw [heo]; exact hnl x b hb), heo, hρ⟩
    · exact Or.inr ⟨splB B p.o e, hinB e he p hp, hpo, mem_splB.2 ⟨hρ, hB⟩⟩
  have hD : ∀ c ρ,
      (∃ e ∈ Es, ∃ p, HoonMap.get s.sofp e.o = some p ∧ p.o = c ∧ ρ ∈ flattenNeed e.sure.ned) ↔
      (FrDs s.sofp ents c ρ ∧ ¬ B ρ) := by
    intro c ρ
    constructor
    · rintro ⟨e', he', p', hp', hc', hρ⟩
      rcases hmem e' he' with ⟨e, he, p, hp, ex⟩ | ⟨e, he, hp, ex⟩ | ⟨e, he, _, ex⟩
      · rw [ex] at hp'
        have h1 : HoonMap.get s.sofp p.o = some p' := hp'
        rw [sofp_bond_none hok hp] at h1; cases h1
      · rw [ex, hp] at hp'; cases hp'
      · rw [ex] at hp' hρ
        obtain ⟨h1, h2⟩ := mem_splR.1 hρ
        exact ⟨⟨e, he, p', hp', hc', h1⟩, h2⟩
    · rintro ⟨⟨e, he, p, hp, hpo, hρ⟩, hnB⟩
      exact ⟨splR B e, hinR e he p hp, p, hp, hpo, mem_splR.2 ⟨hρ, hnB⟩⟩
  have fv : FrontV (· ∈ sr)
      (fun x ρ => (x = o ∧ ρ ∈ gs) ∨ ∃ e ∈ Es, e.o = x ∧ ρ ∈ flattenNeed e.sure.ned)
      (fun c ρ => ∃ e ∈ Es, ∃ p, HoonMap.get s.sofp e.o = some p ∧ p.o = c ∧ ρ ∈ flattenNeed e.sure.ned)
      s s' := fw.fv.mono hCto (fun c ρ => (hD c ρ).1)
  have fa : FrontAt
      (fun x ρ => (x = o ∧ ρ ∈ gs) ∨ ∃ e ∈ Es, e.o = x ∧ ρ ∈ flattenNeed e.sure.ned)
      (fun c ρ => ∃ e ∈ Es, ∃ p, HoonMap.get s.sofp e.o = some p ∧ p.o = c ∧ ρ ∈ flattenNeed e.sure.ned)
      s s' :=
    ⟨fun x b K hb hb' d hd => (fw.fa.blk x b K hb hb' d hd).imp id (hCfrom x b hb d),
      fun c e R he he' y hy ρ hρ => (fw.fa.req c e R he he' y hy ρ hρ).imp id (hD c ρ).2⟩
  have hhome := fw.hhome hsp
  have hargsV : ∀ F y b j r, viewE (Es ++ F) s y = some b → j ∈ getJmps b.fin → some r ∈ j.args →
      r < s.g.re := by
    intro F y b j r hb hj hr
    by_cases hy : y = 0
    · rw [hy, viewE_zero] at hb; cases hb
    · rw [viewE_ne _ _ hy] at hb
      cases hraw : HoonMap.get s.g.blocks y with
      | none => rw [hraw] at hb; cases hb
      | some b0 =>
        rw [hraw] at hb
        have eb := Option.some.inj hb
        subst eb
        exact hargs_ok hok y b0 hraw j hj r hr
  have hnj' : ∀ y b0, HoonMap.get s'.g.blocks y = some b0 → o ∉ finTargets b0.fin := fun y b0 hb0 => by
    cases hr : HoonMap.get s.g.blocks y with
    | none => rw [fw.fv.new y hr] at hb0; cases hb0
    | some b1 =>
      obtain ⟨K, hK, _⟩ := fw.fv.blk y b1 hr
      rw [hK] at hb0
      cases hb0
      exact hnj y b1 hr
  -- the view of the entries against the view of their halves
  have ch : ∀ F : List (LazyEnt LS),
      (∀ x r, Live (viewE (Es ++ F) s) x r → Live (viewE (ents ++ F) s) x r) ∧
      (ArgND (viewE (ents ++ F) s) → ArgND (viewE (Es ++ F) s)) ∧
      (∀ t X, ArgNS (viewE (ents ++ F) s) t X → ArgNS (viewE (Es ++ F) s) t X) ∧
      ((∀ o c, HoonMap.get s.soft o = some c → ∀ q ∈ c.req, ∀ e ∈ ents, softHome s e.o = some c.head →
          unproxy s.g.cond q.1 ∉ flattenNeed e.sure.ned) →
        SrcNDv (viewE (ents ++ F) s) s → SrcNDv (viewE (Es ++ F) s) s) := by
    intro F
    have h0 := mvChain hok B F ents []
    have eA : splBs s B ents ++ ([] ++ (splRs s B ents ++ F)) = Es ++ F := by rw [hEs]; simp
    rw [eA] at h0
    simpa only [List.nil_append] using h0
  refine ⟨fun F hFo hFa => ?_, fun F X hFo hFa hFr hX hND hNS => ?_, fun F X hFo hFa hFr hX h0 => ?_⟩
  · -- (LIVE-REL)
    intro h' hh' r hr
    rcases LiveRel.ofFront fv fw.hsn (fw.hu hok) fw.hnpK fw.hnpR (hhome F hFo hFa) h' hh' r hr with
      h1 | ⟨h1, t, ht, h2⟩
    · exact Or.inl h1
    · exact Or.inr ⟨h1, t, ht, (ch F).1 t r h2⟩
  · -- (ARG-ND), (ARG-NS)
    exact argOfFront fv fa fw.hsn (fw.hu hok) fw.hnpK fw.hnpR (hhome F hFo hFa) hnl (hargsV F)
      (fun r hr => Or.inr (hsr r hr)) ((ch F).2.1 hND) ((ch F).2.2.1 o (gs ++ X) hNS)
  · -- (SRC-ND), (SRC-AP); the new half is free behind: nothing jumps to `o`, no block of a bond
    have hFr1 : ∀ e ∈ F, ∀ r ∈ flattenNeed e.sure.ned, r < s.g.re := fun e he r hr => (hFr e he r hr).1
    have hFr' : ∀ e ∈ F, ∀ r ∈ flattenNeed e.sure.ned, r < s.g.re ∧ r ∉ sideRegs Es gs :=
      fun e he r hr => ⟨(hFr e he r hr).1, fun hm => (hFr e he r hr).2 (by
        rcases mem_sideRegs.1 hm with h | ⟨q, hq, h⟩
        · exact mem_sideRegs.2 (Or.inl h)
        · exact mem_sideRegs.2 (Or.inr (hsub q hq r h)))⟩
    have S1 : SrcNDv (viewE (Es ++ F) s) s :=
      (ch F).2.2.2 (fun o' c hc q hq e he => h0.1.2.1 o' c hc q hq e (List.mem_append_left _ he)) h0.1.1
    have Sa1 : SrcAp (Es ++ F) s := by
      refine ⟨fun o' c hc q hq e' he' hh' hm => ?_, h0.1.2.2⟩
      rcases List.mem_append.1 he' with h1 | h1
      · rcases hmem e' h1 with ⟨e, he, p, hp, ex⟩ | ⟨e, he, _, ex⟩ | ⟨e, he, _, ex⟩
        · rw [ex] at hh'
          have h2 : softHome s p.o = some c.head := hh'
          rw [softHome_noneV (sofp_bond_none hok hp)] at h2; cases h2
        · rw [ex] at hh' hm
          exact h0.1.2.1 o' c hc q hq e (List.mem_append_left _ he) hh' hm
        · rw [ex] at hh' hm
          exact h0.1.2.1 o' c hc q hq e (List.mem_append_left _ he) hh' (mem_splR.1 hm).1
      · exact h0.1.2.1 o' c hc q hq e' (List.mem_append_right _ h1) hh' hm
    -- the source of a new record is defined by nothing at or below the block of its bond
    have hmedeF : ∀ c e R y, HoonMap.get s.soft c = some e →
        HoonMap.get s'.soft c = some { e with req := R ++ e.req } → y ∈ R →
        unproxy s'.g.cond y.1 ∉ sr → ¬ DefB (viewE F s') c (unproxy s'.g.cond y.1) := by
      intro c e R y hc hc' hy _ hd
      obtain ⟨hge, hnc, honce, hnr⟩ := hsrcN c e R y hc hc' hy
      rw [unproxy_fix hnc] at hd
      obtain ⟨z, bz, hg, hz, hdz⟩ := hd
      obtain ⟨rank, hrank, _⟩ := hok.acyc
      have hrk : ∀ o1 b1 j, viewE F s' o1 = some b1 → j ∈ getJmps b1.fin → rank j.there < rank o1 := by
        intro o1 b1 j hb1 hj
        have h0' : o1 ≠ 0 := fun h0' => by rw [h0', viewE_zero] at hb1; cases hb1
        rw [viewE_ne _ _ h0'] at hb1
        cases hraw : HoonMap.get s.g.blocks o1 with
        | none => rw [fw.fv.new o1 hraw] at hb1; cases hb1
        | some b0 =>
          obtain ⟨K, hK, _⟩ := fw.fv.blk o1 b0 hraw
          rw [hK] at hb1
          simp only [Option.map_some, Option.some.injEq] at hb1
          subst hb1
          exact hrank o1 b0 hraw _ (renFin_tgt hj)
      have rk : ∀ x1 z1, GFrom (viewE F s') x1 z1 → rank z1 ≤ rank x1 := by
        intro x1 z1 hgg
        induction hgg with
        | refl x => exact Nat.le_refl _
        | step hb hj _ ih => exact Nat.le_of_lt (Nat.lt_of_le_of_lt ih (hrk _ _ _ hb hj))
      have hle := rk c z hg
      obtain ⟨bh, hbh, _, hfin⟩ := (hok.dom.shape c e hc).head
      have hlt : rank c < rank e.head := hrank e.head bh hbh c (by rw [hfin]; simp [finTargets, jmp0])
      have hz0 : z ≠ 0 := fun h0' => by rw [h0', viewE_zero] at hz; cases hz
      rw [viewE_ne _ _ hz0] at hz
      cases hraw : HoonMap.get s.g.blocks z with
      | none => rw [fw.fv.new z hraw] at hz; cases hz
      | some b0 =>
        obtain ⟨K, hK, _⟩ := fw.fv.blk z b0 hraw
        rw [hK] at hz
        simp only [Option.map_some, Option.some.injEq] at hz
        subst hz
        simp only [blockDefs, List.mem_append, List.filterMap_append, fillOps_dst] at hdz
        rcases hdz with h | (h | h) | h
        · obtain ⟨x, hx, e0⟩ := List.mem_map.1 h
          have h1 := hok.defs z b0 hraw x (List.mem_append_left _ hx)
          have h2 := unproxy_lt hok h1
          rw [fw.old h1] at e0
          omega
        · obtain ⟨e1, he1, _, _, hx⟩ := mem_entOwnL.1 h
          have := hFr1 e1 he1 _ hx
          omega
        · obtain ⟨p, hp, hd⟩ := List.mem_filterMap.1 h
          obtain ⟨p0, hp0, rfl⟩ := List.mem_map.1 hp
          rw [aliasDst_renV] at hd
          cases hd0 : aliasDst p0 with
          | none => rw [hd0] at hd; cases hd
          | some d =>
            rw [hd0] at hd
            have e0 : unproxy s'.g.cond d = y.1 := Option.some.inj hd
            rcases List.mem_append.1 hp0 with h1 | h1
            · rcases List.mem_append.1 h1 with h2 | h2
              · have hdK : d ∈ K.filterMap aliasDst := List.mem_filterMap.2 ⟨p0, h2, hd0⟩
                rw [fw.hnpK z b0 K hraw hK d hdK] at e0
                have ez := honce z b0 K hraw hK (by rw [← e0]; exact hdK)
                rw [ez] at hle
                omega
              · have h3 := hok.defs z b0 hraw d (List.mem_append_right _ (by
                  simp only [blockDefs, List.mem_append]
                  exact Or.inr (List.mem_filterMap.2 ⟨p0, h2, hd0⟩)))
                have h4 := unproxy_lt hok h3
                rw [fw.old h3] at e0
                omega
            · rw [reqOps_eq] at h1
              rcases List.mem_append.1 h1 with h1 | h1
              · obtain ⟨c2, e2, y2, _, _, _, rfl⟩ := mem_vwCels.1 h1
                cases hd0
              · obtain ⟨c2, e2', y2, ρ, hc2', _, hy2, hρ, rfl⟩ := mem_vwFills.1 h1
                have ez : ρ = d := Option.some.inj hd0
                subst ez
                cases hs2 : HoonMap.get s.soft c2 with
                | none => rw [fw.soft_new c2 hs2] at hc2'; cases hc2'
                | some e2 =>
                  obtain ⟨R2, hR2, _, _⟩ := fw.fv.req c2 e2 hs2
                  rw [hR2] at hc2'
                  cases hc2'
                  have hy2' : y2 ∈ R2 ++ e2.req := hy2
                  rcases List.mem_append.1 hy2' with h4 | h4
                  · rw [fw.hnpR c2 e2 R2 hs2 hR2 y2 h4 ρ hρ] at e0
                    exact hnr c2 e2 R2 y2 hs2 hR2 h4 (by rw [← e0]; exact hρ)
                  · have h5 := (hok.soft.req c2 e2 hs2 y2 h4).2 ρ hρ
                    have h6 := unproxy_lt hok h5
                    rw [fw.old h5] at e0
                    omega
        · obtain ⟨e1, he1, _, hx⟩ := mem_entSoftL.1 h
          have := hFr1 e1 he1 _ hx
          omega
    -- a kept source is defined by no block of the view: nothing of the state defines it, no entry names it
    have hsrDF : ∀ r ∈ sr, ∀ c, (HoonMap.get s.soft c).isSome = true → ¬ DefB (viewE (Es ++ F) s) c r := by
      intro r hr c _ hd
      obtain ⟨z, bz, _, hz, hd⟩ := hd
      obtain ⟨h1, h2, h3⟩ := hsrD r hr
      exact viewE_defs_noDef h1 h2 (fun e he => (List.mem_append.1 he).elim
        (fun h hm => by
          obtain ⟨e0, he0, hm0⟩ := hsub e h r hm
          exact h3 e0 he0 hm0)
        (fun h hm => (hFr e h r hm).2 (mem_sideRegs.2 (Or.inl (hsr r hr))))) hz hd
    exact ⟨⟨srcOfFront fv fa fw.hsn (fw.hu hok) fw.hnpK fw.hnpR (hhome F hFo hFa) hnl
        hnd hndR
        (fun c e y hc hy => fw.old (hok.soft.req c e hc y hy).1)
        (fun c e y hc hy => unproxy_lt hok (hok.soft.req c e hc y hy).1)
        (fun c e y hc _ _ _ => noReach_fresh (fun h => by rw [h, hso] at hc; cases hc) hnj)
        hsrDF hmedeF S1,
      srcApOfFront fv fa fw.hsn fw.hnpK (hhome F hFo hFa) (fun r hr => Or.inr (hsr r hr))
        (fun c e y hc hy => fw.old (hok.soft.req c e hc y hy).1) hFr' Sa1 (fw.reqNP hok)⟩,
      SrcNS.of_noJmp hnj' (fw.soft_new o hso) _, EntFar.nil _ _ _⟩

/-- **The consumer of the soft gate of `+mede`**: `VwG.ofFrontMS` with no source (nothing is handed back). -/
theorem VwG.ofFrontM {s s' : GenSf TM} {ents : List (LazyEnt LS)} {o : Nat} {gs : List Nat} (B : Nat → Prop)
    (fw : FrontW (fun _ => False)
      (fun x ρ => ((x = o ∧ ρ ∈ gs) ∨ ∃ e ∈ ents, e.o = x ∧ ρ ∈ flattenNeed e.sure.ned) ∨
        (FrDs s.sofp ents x ρ ∧ B ρ))
      (fun c ρ => FrDs s.sofp ents c ρ ∧ ¬ B ρ) s s')
    (hok : StOK s)
    (hsp : ∀ l, HoonMap.get s'.sofp l = HoonMap.get s.sofp l ∨
      (HoonMap.get s'.sofp l = none ∧ ∃ q ∈ ents, q.o = l))
    (hso : HoonMap.get s.soft o = none)
    (hnj : ∀ k b, HoonMap.get s.g.blocks k = some b → o ∉ finTargets b.fin)
    (hsrcN : ∀ c e R y, HoonMap.get s.soft c = some e →
      HoonMap.get s'.soft c = some { e with req := R ++ e.req } → y ∈ R →
      s.g.re ≤ y.1 ∧ HoonMap.get s'.g.cond y.1 = none ∧
      (∀ x b K, HoonMap.get s.g.blocks x = some b →
        HoonMap.get s'.g.blocks x = some ⟨b.par, K ++ b.body, b.fin⟩ → y.1 ∈ K.filterMap aliasDst →
        x = e.head) ∧
      ∀ c2 e2 R2 y2, HoonMap.get s.soft c2 = some e2 →
        HoonMap.get s'.soft c2 = some { e2 with req := R2 ++ e2.req } → y2 ∈ R2 →
        y.1 ∉ flattenNeed y2.2.1) :
    VwG s s' ents o gs [] o [] :=
  VwG.ofFrontMS B (fw.monoS (S' := fun ρ => ρ ∈ ([] : List Nat)) (fun _ h => h.elim)) hok hsp hso hnj hsrcN
    (fun r hr => by cases hr) (fun _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ _ h => by cases h)
    (fun r hr => by cases hr)

end Formalization.SkaModel.Total

#print axioms Formalization.SkaModel.RunSpec.medeGateS_soft_fw
#print axioms Formalization.SkaModel.Total.walkEntsS_fwB
#print axioms Formalization.SkaModel.RunSpec.medeWalkS_fw
#print axioms Formalization.SkaModel.Total.MvG.oneEnt
#print axioms Formalization.SkaModel.Total.mvChain
#print axioms Formalization.SkaModel.Total.VwG.ofFrontMS
#print axioms Formalization.SkaModel.Total.VwG.ofFrontM
