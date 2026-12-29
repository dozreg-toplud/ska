import proofs.Link.Entries.Cold

namespace Formalization.Link.Entries.Cold
open Nock SkaModel SkaModel.Comp Compiler SkaModel.Total SkaModel.Ana SkaModel.Bake
open SkaModel.Raw SkaModel.Raw.RawStGenCheck SkaModel.RunSpec SkaModel.PokeM Tarjan Hoon

variable {T : Drv.Tab} {S : Bell → List Bell × List Bell} {K : Bell → Prop}
  {find : Find} {hot : Bell → Bool} {calls : Bell → List Bell} {P : CacheX → Prop}

/-- A lookup may fill the SCC cache even if the call is ultimately left in place. -/
theorem walk_spec (hhot : ∀ x, hot x = (T.hot x).isSome) (hcalls : ∀ x, calls x = T.calls x)
    {n : Nat} {rec : Bell → CacheX → Option (Nomm × CacheX)}
    (hsc : ∀ x, K x → ∀ c, P c → ∃ s w, find x c.sccs = some (s,w) ∧
      (S x).1 = tapKeys s ∧ P (update c w))
    (hrec : ∀ x, K x → ∀ c m, P c → inlinedM T S n x = some m →
      ∃ d, rec x c = some (m,d) ∧ P d) :
    ∀ (nm r : Nomm) (I : CacheX), (∀ x, x ∈ infoB nm → K x) → P I →
      inlWalk T S (inlinedM T S n) nm = some r →
      ∃ J, coldWalk find hot calls rec nm I = some (r,J) ∧ P J := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro r I hK hI h
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, d, hd, rfl⟩ := h
    obtain ⟨J1, w1, i1⟩ := ihp a I (fun x hx => hK x (List.mem_append_left _ hx)) hI ha
    obtain ⟨J2, w2, i2⟩ := ihq d J1 (fun x hx => hK x (List.mem_append_right _ hx)) i1 hd
    refine ⟨J2, ?_, i2⟩
    · simp only [coldWalk, w1, Option.bind_some, w2, Option.map_some]
  | n0 a =>
    intro r I hK hI h
    simp only [inlWalk] at h
    cases h
    exact ⟨I, rfl, hI⟩
  | n1 x =>
    intro r I hK hI h
    simp only [inlWalk] at h
    cases h
    exact ⟨I, rfl, hI⟩
  | n2 p q info ihp ihq =>
    intro r I hK hI h
    cases info with
    | none =>
      simp only [inlWalk, Option.bind_eq_some_iff] at h
      obtain ⟨a, ha, d, hd, h⟩ := h
      cases h
      obtain ⟨J1, w1, i1⟩ := ihp a I (fun x hx => hK x (List.mem_append_left _ hx)) hI ha
      obtain ⟨J2, w2, i2⟩ := ihq d J1 (fun x hx => hK x (List.mem_append_right _ hx)) i1 hd
      refine ⟨J2, ?_, i2⟩
      · simp only [coldWalk, w1, Option.bind_some, w2]

    | some ck =>
      obtain ⟨cb, k, ka⟩ := ck
      simp only [inlWalk, Option.bind_eq_some_iff] at h
      obtain ⟨a, ha, d, hd, h⟩ := h
      have hKc : K cb := hK cb (by simp [infoB])
      obtain ⟨J1, w1, i1⟩ :=
        ihp a I (fun x hx => hK x (List.mem_cons_of_mem _ (List.mem_append_left _ hx))) hI ha
      obtain ⟨J2, w2, i2⟩ :=
        ihq d J1 (fun x hx => hK x (List.mem_cons_of_mem _ (List.mem_append_right _ hx))) i1 hd
      obtain ⟨s, w, hs, hSs, hw⟩ := hsc cb hKc J2 i2
      by_cases ht : inlTry T S q cb k = true
      · rw [ite_eq_left ht] at h
        obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨J3, w3, i3⟩ := hrec cb hKc _ m hw hm
        have ht' := ht
        unfold inlTry at ht'
        rw [inlCand_eq, hSs] at ht'
        simp only [Bool.and_eq_true] at ht'
        obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := ht'
        have c1 : (k.isNone && safeFolFol q && !hot cb) = true := by
          rw [hhot, cold_eq, h1, h2, h3]
          rfl
        have c2 : (oneB s && !((calls cb).contains cb)) = true := by
          rw [hcalls, show oneB s = oneL (tapKeys s) from rfl, h4, h5]
          rfl
        refine ⟨J3, ?_, i3⟩
        · simp only [coldWalk, w1, Option.bind_some, w2, ite_eq_left c1, hs, ite_eq_left c2, w3,
            Option.map_some]

      · rw [ite_eq_right ht] at h
        cases h
        by_cases c1 : (k.isNone && safeFolFol q && !hot cb) = true
        · have c2 : ¬ (oneB s && !((calls cb).contains cb)) = true := by
            intro c2
            apply ht
            unfold inlTry
            rw [inlCand_eq, hSs]
            rw [hhot, cold_eq] at c1
            rw [hcalls] at c2
            simp only [Bool.and_eq_true] at c1 c2 ⊢
            exact ⟨c1.1, ⟨c1.2, c2.1⟩, c2.2⟩
          refine ⟨_, ?_, hw⟩
          simp only [coldWalk, w1, Option.bind_some, w2, ite_eq_left c1, hs, ite_eq_right c2]
        · refine ⟨J2, ?_, i2⟩
          simp only [coldWalk, w1, Option.bind_some, w2, ite_eq_right c1]
  | n3 p ihp =>
    intro r I hK hI h
    simp only [inlWalk, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, rfl⟩ := h
    obtain ⟨J1, w1, i1⟩ := ihp a I hK hI ha
    refine ⟨J1, ?_, i1⟩
    simp only [coldWalk, w1, Option.map_some]
  | n4 p ihp =>
    intro r I hK hI h
    simp only [inlWalk, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, rfl⟩ := h
    obtain ⟨J1, w1, i1⟩ := ihp a I hK hI ha
    refine ⟨J1, ?_, i1⟩
    simp only [coldWalk, w1, Option.map_some]
  | n5 p q ihp ihq =>
    intro r I hK hI h
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, d, hd, rfl⟩ := h
    obtain ⟨J1, w1, i1⟩ := ihp a I (fun x hx => hK x (List.mem_append_left _ hx)) hI ha
    obtain ⟨J2, w2, i2⟩ := ihq d J1 (fun x hx => hK x (List.mem_append_right _ hx)) i1 hd
    refine ⟨J2, ?_, i2⟩
    · simp only [coldWalk, w1, Option.bind_some, w2, Option.map_some]
  | n6 p q t ihp ihq iht =>
    intro r I hK hI h
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, d, hd, e, he, rfl⟩ := h
    obtain ⟨J1, w1, i1⟩ := ihp a I (fun x hx => hK x (List.mem_append_left _ hx)) hI ha
    obtain ⟨J2, w2, i2⟩ :=
      ihq d J1 (fun x hx => hK x (List.mem_append_right _ (List.mem_append_left _ hx))) i1 hd
    obtain ⟨J3, w3, i3⟩ :=
      iht e J2 (fun x hx => hK x (List.mem_append_right _ (List.mem_append_right _ hx))) i2 he
    refine ⟨J3, ?_, i3⟩
    · simp only [coldWalk, w1, Option.bind_some, w2, w3, Option.map_some]
  | n7 p q ihp ihq =>
    intro r I hK hI h
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, d, hd, rfl⟩ := h
    obtain ⟨J1, w1, i1⟩ := ihp a I (fun x hx => hK x (List.mem_append_left _ hx)) hI ha
    obtain ⟨J2, w2, i2⟩ := ihq d J1 (fun x hx => hK x (List.mem_append_right _ hx)) i1 hd
    refine ⟨J2, ?_, i2⟩
    · simp only [coldWalk, w1, Option.bind_some, w2, Option.map_some]
  | n10 ax v q ihv ihq =>
    intro r I hK hI h
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, d, hd, rfl⟩ := h
    obtain ⟨J1, w1, i1⟩ := ihv a I (fun x hx => hK x (List.mem_append_left _ hx)) hI ha
    obtain ⟨J2, w2, i2⟩ := ihq d J1 (fun x hx => hK x (List.mem_append_right _ hx)) i1 hd
    refine ⟨J2, ?_, i2⟩
    · simp only [coldWalk, w1, Option.bind_some, w2, Option.map_some]
  | n11s tag q body ihq =>
    intro r I hK hI h
    simp only [inlWalk, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, rfl⟩ := h
    obtain ⟨J1, w1, i1⟩ := ihq a I hK hI ha
    refine ⟨J1, ?_, i1⟩
    simp only [coldWalk, w1, Option.map_some]
  | n11d tag hh q body ihh ihq =>
    intro r I hK hI h
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, d, hd, rfl⟩ := h
    obtain ⟨J1, w1, i1⟩ := ihh a I (fun x hx => hK x (List.mem_append_left _ hx)) hI ha
    obtain ⟨J2, w2, i2⟩ := ihq d J1 (fun x hx => hK x (List.mem_append_right _ hx)) i1 hd
    refine ⟨J2, ?_, i2⟩
    · simp only [coldWalk, w1, Option.bind_some, w2, Option.map_some]
  | n12 p q ihp ihq =>
    intro r I hK hI h
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, d, hd, rfl⟩ := h
    obtain ⟨J1, w1, i1⟩ := ihp a I (fun x hx => hK x (List.mem_append_left _ hx)) hI ha
    obtain ⟨J2, w2, i2⟩ := ihq d J1 (fun x hx => hK x (List.mem_append_right _ hx)) i1 hd
    refine ⟨J2, ?_, i2⟩
    · simp only [coldWalk, w1, Option.bind_some, w2, Option.map_some]
  | mean p b q body k ihp ihq =>
    intro r I hK hI h
    simp only [inlWalk, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, d, hd, rfl⟩ := h
    obtain ⟨J1, w1, i1⟩ := ihp a I (fun x hx => hK x (List.mem_append_left _ hx)) hI ha
    obtain ⟨J2, w2, i2⟩ := ihq d J1 (fun x hx => hK x (List.mem_append_right _ hx)) i1 hd
    refine ⟨J2, ?_, i2⟩
    · simp only [coldWalk, w1, Option.bind_some, w2, Option.map_some]


end Formalization.Link.Entries.Cold
