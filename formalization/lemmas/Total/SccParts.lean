import lemmas.Fin.FinShapeStart
import lemmas.Total.DrvFinal

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# What one compile of an SCC does to the cache (track TOT, run twenty-five, the lift)

Facts about `Drv.compileScc` alone, for the agreement of two runs (`RunAgree`, `NeedKeeps.lean`):

* `compileScc_sureOut`: the compile writes `sure.cache` only at the members of the SCC;
* `compileScc_fin`: of an SCC that the cache does not hold whole, the `nary.cache` behind the compile is the table
  of the straights made in front of the old one; the table has a straight for every member and for no other bell;
* `members_none`: under `Whole` and `SureDom`, an SCC that the cache does not hold whole has no straight and no sure
  need in it;
* `compileScc_whole`, `compileScc_sureDom`: the compile keeps `Whole` (of an SCC that is the compiled one or shares
  no bell with it) and `SureDom`.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)

/-- **(SURE-DOM)**: a bell with a sure need in the cache has a straight in it.  (A clause of the invariant `InvXW`,
`StartWhole.lean`; the definition stands here, below the invariants, since run twenty-five.) -/
def SureDom (c : Drv.Cache) : Prop :=
  ∀ b, (Drv.get c.sure b).isSome = true → (Drv.get c.nary b).isSome = true

/-- The sure needs outside the SCC are those of `c0`. -/
def SureOut (scc : List Bell) (c0 c : Drv.Cache) : Prop :=
  ∀ k, k ∉ scc → Drv.get c.sure k = Drv.get c0.sure k

theorem SureOut.refl (scc : List Bell) (c : Drv.Cache) : SureOut scc c c := fun _ _ => rfl

theorem sweepMember_sureOut {T : Drv.Tab} {scc : List Bell} {must keep : Bool} {top : Drv.Tbl NeedOrd} {b : Bell}
    {ml : Drv.Tbl NeedOrd} {c : Drv.Cache} {r : SweepOut × Drv.Tbl NeedOrd × Drv.Cache} (hb : b ∈ scc)
    (h : Drv.sweepMember T scc must keep top b ml c = some r) : SureOut scc c r.2.2 := by
  unfold Drv.sweepMember at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨nm, -, o, -, rfl⟩ := h
  intro k hk
  show Drv.get (Drv.put c.sure b o.sur) k = Drv.get c.sure k
  have hne : ¬ b = k := by
    intro e
    subst e
    exact hk hb
  rw [Drv.get_put, if_neg hne]

theorem doneMember_sureOut {T : Drv.Tab} {scc : List Bell} {keep : Bool} {b : Bell}
    {ml : Drv.Tbl NeedOrd} {c : Drv.Cache} {r : MemOut TM × Drv.Tbl NeedOrd × Drv.Cache} (hb : b ∈ scc)
    (h : Drv.doneMember T scc keep b ml c = some r) : SureOut scc c r.2.2 := by
  unfold Drv.doneMember at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨nm, -, o, -, rfl⟩ := h
  intro k hk
  show Drv.get (Drv.put c.sure b o.sur) k = Drv.get c.sure k
  have hne : ¬ b = k := by
    intro e
    subst e
    exact hk hb
  rw [Drv.get_put, if_neg hne]

theorem mayOne_sureOut {T : Drv.Tab} {scc : List Bell} {c0 : Drv.Cache} (x : Drv.SwSt) (b : Bell) (x' : Drv.SwSt)
    (hb : b ∈ scc) (hx : SureOut scc c0 x.2.1) (h : Drv.mayOne T scc x b = some x') : SureOut scc c0 x'.2.1 := by
  unfold Drv.mayOne at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨⟨o, ml', c'⟩, hs, rfl⟩ := h
  intro k hk
  exact (sweepMember_sureOut hb hs k hk).trans (hx k hk)

theorem sweepOne_sureOut {T : Drv.Tab} {scc : List Bell} {top : Drv.Tbl NeedOrd} {c0 : Drv.Cache}
    (x : Drv.Tick × Drv.SwSt) (b : Bell) (x' : Drv.Tick × Drv.SwSt) (hb : b ∈ scc) (hx : SureOut scc c0 x.2.2.1)
    (h : Drv.sweepOne T scc top x b = some x') : SureOut scc c0 x'.2.2.1 := by
  unfold Drv.sweepOne at h
  cases hr : Drv.get x.1.ran b with
  | none =>
    simp only [hr, Bool.not_true, Bool.false_eq_true, if_false] at h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨⟨o, ml', c'⟩, hs, rfl⟩ := h
    intro k hk
    exact (sweepMember_sureOut hb hs k hk).trans (hx k hk)
  | some r =>
    cases hd : ((Drv.kids T scc b).any fun k => decide (r ≤ (Drv.get x.1.chg k).getD 0)) with
    | false => simp only [hr, hd, Bool.not_false, if_true] at h; cases h; exact hx
    | true =>
      simp only [hr, hd, Bool.not_true, Bool.false_eq_true, if_false] at h
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨o, ml', c'⟩, hs, rfl⟩ := h
      intro k hk
      exact (sweepMember_sureOut hb hs k hk).trans (hx k hk)

theorem sweepLoop_sureOut {T : Drv.Tab} {scc order : List Bell} {top : Drv.Tbl NeedOrd} {c0 : Drv.Cache}
    (hord : ∀ b ∈ order, b ∈ scc) :
    ∀ (k : Nat) (st : Drv.Tick) (x x' : Drv.SwSt), SureOut scc c0 x.2.1 →
      Drv.sweepLoop T scc order top k st x = some x' → SureOut scc c0 x'.2.1
  | 0, _, _, _, _, h => by cases h
  | k + 1, st, x, x', hx, h => by
    simp only [Drv.sweepLoop, Option.bind_eq_some_iff] at h
    obtain ⟨r, hr, h⟩ := h
    have hr' : SureOut scc c0 r.2.2.1 :=
      Drv.foldlM_inv_mem (Drv.sweepOne T scc top) (fun y => SureOut scc c0 y.2.2.1) order (st, x) r
        (fun s a s' ha hs hh => sweepOne_sureOut s a s' (hord a ha) hs hh) hx hr
    by_cases ha : (!r.1.any) = true
    · rw [if_pos ha] at h; cases h; exact hx
    · rw [if_neg ha] at h; exact sweepLoop_sureOut hord k _ r.2 x' hr' h

theorem final_sureOut {T : Drv.Tab} {scc : List Bell} {keep : Bool} {ml : Drv.Tbl NeedOrd} {c : Drv.Cache}
    {log : List Drv.Ev} {r : Drv.Tbl (Straight TM) × Drv.Cache × List Drv.Ev}
    (h : Drv.final T scc keep ml c log = some r) : SureOut scc c r.2.1 := by
  unfold Drv.final at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨⟨ml', fin, c', log'⟩, hf, rfl⟩ := h
  have hP : SureOut scc c c' :=
    Drv.foldlM_inv_mem (Drv.finalOne T scc keep) (fun y : Drv.FinSt => SureOut scc c y.2.2.1) scc (ml, [], c, log)
      (ml', fin, c', log')
      (fun s a s' ha hs hh => by
        unfold Drv.finalOne at hh
        simp only [Option.map_eq_some_iff] at hh
        obtain ⟨⟨o, ml2, c2⟩, hd, rfl⟩ := hh
        intro k hk
        exact (doneMember_sureOut ha hd k hk).trans (hs k hk))
      (SureOut.refl scc c) hf
  exact hP

/-- **A compile of an SCC writes `sure.cache` only at its members.** -/
theorem compileScc_sureOut {T : Drv.Tab} {fuel : Nat} {scc order : List Bell} {c : Drv.Cache} {log : List Drv.Ev}
    {r : Drv.Tbl (Straight TM) × Drv.Cache × List Drv.Ev} (hord : ∀ b ∈ order, b ∈ scc)
    (h : Drv.compileScc T fuel scc order c log = some r) : SureOut scc c r.2.1 := by
  unfold Drv.compileScc at h
  by_cases hall : (scc.all fun b => (Drv.get c.nary b).isSome) = true
  · rw [if_pos hall] at h
    cases h
    exact SureOut.refl scc c
  · rw [if_neg hall] at h
    by_cases hal : Drv.alone T scc = true
    · rw [if_pos hal] at h
      exact final_sureOut h
    · rw [if_neg hal] at h
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨m, hm, x, hx, hf⟩ := h
      have k1 : SureOut scc c m.2.1 :=
        Drv.foldlM_inv_mem (Drv.mayOne T scc) (fun y : Drv.SwSt => SureOut scc c y.2.1) order ([], c, log) m
          (fun s a s' ha hs hh => mayOne_sureOut s a s' (hord a ha) hs hh) (SureOut.refl scc c) hm
      have k2 : SureOut scc c x.2.1 := sweepLoop_sureOut hord fuel _ ([], m.2.1, m.2.2) x k1 hx
      intro k hk
      exact (final_sureOut hf k hk).trans (k2 k hk)

/-- **The `nary.cache` behind the compile of an SCC that the cache does not hold whole.** -/
theorem compileScc_fin {T : Drv.Tab} {fuel : Nat} {scc order : List Bell} {c : Drv.Cache} {log : List Drv.Ev}
    {fin : Drv.Tbl (Straight TM)} {c' : Drv.Cache} {log' : List Drv.Ev}
    (hnot : (scc.all fun b => (Drv.get c.nary b).isSome) = false)
    (h : Drv.compileScc T fuel scc order c log = some (fin, c', log')) :
    c'.nary = fin ++ c.nary ∧ (∀ a s, Drv.get fin a = some s → a ∈ scc) ∧
      ∀ a ∈ scc, (Drv.get fin a).isSome = true := by
  unfold Drv.compileScc at h
  rw [if_neg (by rw [hnot]; exact Bool.false_ne_true)] at h
  by_cases hal : Drv.alone T scc = true
  · rw [if_pos hal] at h
    obtain ⟨h1, h2, h3, -⟩ := Drv.final_parts h
    exact ⟨h1, h2, h3⟩
  · rw [if_neg hal] at h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨m, hm, x, hx, hf⟩ := h
    have k1 : Drv.SwKeep c log m := Drv.foldlM_inv (Drv.mayOne T scc) (Drv.SwKeep c log)
      (fun s a s' hs hh => Drv.mayOne_keep s a s' hs hh) order _ m ⟨rfl, fun e he => Or.inl he⟩ hm
    have k2 : Drv.SwKeep c log x := Drv.sweepLoop_keep fuel _ ([], m.2.1, m.2.2) x ⟨k1.1, k1.2⟩ hx
    obtain ⟨h1, h2, h3, -⟩ := Drv.final_parts hf
    exact ⟨by rw [h1, k2.1], h2, h3⟩

/-- **An SCC that the cache does not hold whole has no straight in it** (`Whole`) **and no sure need**
(`SureDom`). -/
theorem members_none {scc : List Bell} {c : Drv.Cache} (hw : Drv.Whole c scc)
    (hnot : (scc.all fun b => (Drv.get c.nary b).isSome) = false) :
    (∀ a ∈ scc, Drv.get c.nary a = Option.none) ∧ (SureDom c → ∀ a ∈ scc, Drv.get c.sure a = Option.none) := by
  have h1 : ∀ a ∈ scc, Drv.get c.nary a = Option.none := by
    intro a ha
    cases hg : Drv.get c.nary a with
    | none => rfl
    | some s =>
      exfalso
      have : (scc.all fun b => (Drv.get c.nary b).isSome) = true :=
        List.all_eq_true.mpr fun k hk => hw a ha (by rw [hg]; rfl) k hk
      rw [hnot] at this
      cases this
  refine ⟨h1, fun hd a ha => ?_⟩
  cases hg : Drv.get c.sure a with
  | none => rfl
  | some nd =>
    exfalso
    have := hd a (by rw [hg]; rfl)
    rw [h1 a ha] at this
    cases this

/-- **A compile of an SCC keeps `Whole`** of an SCC that has its members or shares no bell with it. -/
theorem compileScc_whole {T : Drv.Tab} {fuel : Nat} {scc order : List Bell} {c : Drv.Cache} {log : List Drv.Ev}
    {r : Drv.Tbl (Straight TM) × Drv.Cache × List Drv.Ev}
    (h : Drv.compileScc T fuel scc order c log = some r) {scc' : List Bell} (hw' : Drv.Whole c scc')
    (hpart : ∀ a, a ∈ scc → a ∈ scc' → ∀ k ∈ scc', k ∈ scc) : Drv.Whole r.2.1 scc' := by
  by_cases hall : (scc.all fun b => (Drv.get c.nary b).isSome) = true
  · unfold Drv.compileScc at h
    rw [if_pos hall] at h
    cases h
    exact hw'
  · have hnot : (scc.all fun b => (Drv.get c.nary b).isSome) = false := by
      cases hx : (scc.all fun b => (Drv.get c.nary b).isSome) with
      | false => rfl
      | true => exact absurd hx hall
    obtain ⟨fin, c', log'⟩ := r
    obtain ⟨h1, h2, h3⟩ := compileScc_fin hnot h
    intro a ha hsa k hk
    show (Drv.get c'.nary k).isSome = true
    have hsa' : (Drv.get c'.nary a).isSome = true := hsa
    rw [h1, get_append] at hsa' ⊢
    cases hf : Drv.get fin a with
    | some v =>
      have hk' := h3 k (hpart a (h2 a v hf) ha k hk)
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hk'
      rw [hw]
      rfl
    | none =>
      rw [hf] at hsa'
      have hc : (Drv.get c.nary a).isSome = true := hsa'
      have hck := hw' a ha hc k hk
      cases hfk : Drv.get fin k with
      | some w => rfl
      | none => exact hck

/-- **A compile of an SCC keeps `SureDom`.** -/
theorem compileScc_sureDom {T : Drv.Tab} {fuel : Nat} {scc order : List Bell} {c : Drv.Cache} {log : List Drv.Ev}
    {r : Drv.Tbl (Straight TM) × Drv.Cache × List Drv.Ev} (hord : ∀ b ∈ order, b ∈ scc)
    (h : Drv.compileScc T fuel scc order c log = some r) (hd : SureDom c) : SureDom r.2.1 := by
  have hso := compileScc_sureOut hord h
  by_cases hall : (scc.all fun b => (Drv.get c.nary b).isSome) = true
  · unfold Drv.compileScc at h
    rw [if_pos hall] at h
    cases h
    exact hd
  · have hnot : (scc.all fun b => (Drv.get c.nary b).isSome) = false := by
      cases hx : (scc.all fun b => (Drv.get c.nary b).isSome) with
      | false => rfl
      | true => exact absurd hx hall
    obtain ⟨fin, c', log'⟩ := r
    obtain ⟨h1, h2, h3⟩ := compileScc_fin hnot h
    intro b hb
    show (Drv.get c'.nary b).isSome = true
    rw [h1, get_append]
    by_cases hbs : b ∈ scc
    · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (h3 b hbs)
      rw [hw]
      rfl
    · have hb' : (Drv.get c.sure b).isSome = true := by
        have := hso b hbs
        have hb2 : (Drv.get c'.sure b).isSome = true := hb
        rw [this] at hb2
        exact hb2
      have := hd b hb'
      cases hfk : Drv.get fin b with
      | some w => rfl
      | none => exact this

end Formalization.SkaModel.Total

#print axioms Formalization.SkaModel.Total.compileScc_fin
#print axioms Formalization.SkaModel.Total.compileScc_whole
#print axioms Formalization.SkaModel.Total.compileScc_sureDom
