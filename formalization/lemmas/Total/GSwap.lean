import lemmas.Total.PesMidProof

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The path clauses when the ops at the end of ONE block are exchanged (track TOT, run twenty-three, task 2)

The view of a state with open soft calls has, at the end of the head block of a call, the ops of its requests
(`reqOps`: a cell test of every source, a fill of every register of a need).  `+soft-emit` of a call without a try
puts the real ops there (`+soft-cut`: the fetches, the moves).  `gInv_swap`: the four path clauses pass from a graph
`G` to a graph `G'` that differs from it at one block `h` only, where the ops `A` behind `body` are exchanged for
`B`, when

* every register that `A` defines `B` defines (`hsub`), and `B` defines a register once (`hnd`);
* a register that `B` defines and `A` does not is new to `G`: no block of `G` defines it or reads it (`hnew`);
* an op of `B` reads a register that an earlier op of `B` defines, or a register that `B` does not define and an
  op of `A` reads (`hread`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs poleRegs)
open Formalization.SkaModel.TotOpt.Opt (ReadAt)

/-- Two ops of a list whose destinations are distinct define a register at one index. -/
theorem nodup_fm_idx {f : Pole → Option Nat} : ∀ {l : List Pole}, (l.filterMap f).Nodup →
    ∀ (i j : Nat) (a b : Pole) (r : Nat), l[i]? = some a → f a = some r → l[j]? = some b → f b = some r → i = j := by
  intro l
  induction l with
  | nil => intro _ i j a b r hi; simp at hi
  | cons c rest ih =>
    intro hnd i j a b r hi ha hj hb
    have htl : (rest.filterMap f).Nodup := by
      rw [List.filterMap_cons] at hnd
      split at hnd
      · exact hnd
      · exact (List.nodup_cons.1 hnd).2
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        simp only [List.getElem?_cons_succ] at hj
        subst hi
        rw [List.filterMap_cons, ha] at hnd
        exact absurd (List.mem_filterMap.2 ⟨b, List.mem_of_getElem? hj, hb⟩) (List.nodup_cons.1 hnd).1
    | succ i =>
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
        simp only [List.getElem?_cons_succ] at hi
        subst hj
        rw [List.filterMap_cons, hb] at hnd
        exact absurd (List.mem_filterMap.2 ⟨a, List.mem_of_getElem? hi, ha⟩) (List.nodup_cons.1 hnd).1
      | succ j =>
        simp only [List.getElem?_cons_succ] at hi hj
        rw [ih htl i j a b r hi ha hj hb]

section swap

variable {G G' : BG} {e h : Nat} {par : List Nat} {body A B : List Pole} {fin : Termin}

theorem swap_blk (hh : G h = some ⟨par, body ++ A, fin⟩) (hh' : G' h = some ⟨par, body ++ B, fin⟩)
    (hoth : ∀ k, k ≠ h → G' k = G k) {k : Nat} {b' : Blob} (hb' : G' k = some b') :
    ∃ b, G k = some b ∧ b.fin = b'.fin ∧ b.par = b'.par ∧ (k ≠ h → b = b') := by
  by_cases hk : k = h
  · subst hk
    rw [hh'] at hb'
    cases hb'
    exact ⟨_, hh, rfl, rfl, fun h => absurd rfl h⟩
  · rw [hoth k hk] at hb'
    exact ⟨b', hb', rfl, rfl, fun _ => rfl⟩

theorem swap_from (hh : G h = some ⟨par, body ++ A, fin⟩) (hh' : G' h = some ⟨par, body ++ B, fin⟩)
    (hoth : ∀ k, k ≠ h → G' k = G k) {x z : Nat} (hf : GFrom G' x z) : GFrom G x z := by
  induction hf with
  | refl x => exact GFrom.refl x
  | step hb hj _ ih =>
    obtain ⟨b, hb0, hfin, _⟩ := swap_blk hh hh' hoth hb
    exact GFrom.step hb0 (by rw [hfin]; exact hj) ih

theorem swap_path (hh : G h = some ⟨par, body ++ A, fin⟩) (hh' : G' h = some ⟨par, body ++ B, fin⟩)
    (hoth : ∀ k, k ≠ h → G' k = G k) {l : List Nat} (hp : GPath G' e l) : GPath G e l := by
  induction hp with
  | start => exact GPath.start
  | step _ hb hj ih =>
    obtain ⟨b, hb0, hfin, _⟩ := swap_blk hh hh' hoth hb
    exact GPath.step ih hb0 (by rw [hfin]; exact hj)

/-- What a block of `G` defines, its block of `G'` defines. -/
theorem swap_defs_old (hh : G h = some ⟨par, body ++ A, fin⟩) (hh' : G' h = some ⟨par, body ++ B, fin⟩)
    (hoth : ∀ k, k ≠ h → G' k = G k) (hsub : ∀ r ∈ A.filterMap aliasDst, r ∈ B.filterMap aliasDst)
    {k : Nat} {b : Blob} (hb : G k = some b) : ∃ b', G' k = some b' ∧ ∀ r ∈ blockDefs b, r ∈ blockDefs b' := by
  by_cases hk : k = h
  · subst hk
    rw [hh] at hb
    cases hb
    refine ⟨_, hh', fun r hr => ?_⟩
    have hr : r ∈ par ++ (body ++ A).filterMap aliasDst := hr
    show r ∈ par ++ (body ++ B).filterMap aliasDst
    rw [List.filterMap_append] at hr ⊢
    rcases List.mem_append.1 hr with c | c
    · exact List.mem_append_left _ c
    · rcases List.mem_append.1 c with c | c
      · exact List.mem_append_right _ (List.mem_append_left _ c)
      · exact List.mem_append_right _ (List.mem_append_right _ (hsub r c))
  · exact ⟨b, by rw [hoth k hk]; exact hb, fun r hr => hr⟩

theorem swap_defd_old (hh : G h = some ⟨par, body ++ A, fin⟩) (hh' : G' h = some ⟨par, body ++ B, fin⟩)
    (hoth : ∀ k, k ≠ h → G' k = G k) (hsub : ∀ r ∈ A.filterMap aliasDst, r ∈ B.filterMap aliasDst)
    {r : Nat} (hd : GDefd G r) : GDefd G' r := by
  obtain ⟨k, b, hb, hr⟩ := hd
  obtain ⟨b', hb', hall⟩ := swap_defs_old hh hh' hoth hsub hb
  exact ⟨k, b', hb', hall r hr⟩

/-- A register with a definition in `G'` has one in `G`, or it is new: `B` defines it and `A` does not. -/
theorem swap_defd_new (hh : G h = some ⟨par, body ++ A, fin⟩) (hh' : G' h = some ⟨par, body ++ B, fin⟩)
    (hoth : ∀ k, k ≠ h → G' k = G k) {r : Nat} (hd : GDefd G' r) :
    GDefd G r ∨ (r ∈ B.filterMap aliasDst ∧ r ∉ A.filterMap aliasDst) := by
  obtain ⟨k, b', hb', hr⟩ := hd
  by_cases hk : k = h
  · subst hk
    rw [hh'] at hb'
    cases hb'
    have hr : r ∈ par ++ (body ++ B).filterMap aliasDst := hr
    rw [List.filterMap_append] at hr
    have hold : ∀ {x : Nat}, x ∈ par ++ (body.filterMap aliasDst ++ A.filterMap aliasDst) → GDefd G x := fun hx =>
      ⟨k, _, hh, by
        show _ ∈ par ++ (body ++ A).filterMap aliasDst
        rw [List.filterMap_append]; exact hx⟩
    rcases List.mem_append.1 hr with c | c
    · exact Or.inl (hold (List.mem_append_left _ c))
    · rcases List.mem_append.1 c with c | c
      · exact Or.inl (hold (List.mem_append_right _ (List.mem_append_left _ c)))
      · by_cases hA : r ∈ A.filterMap aliasDst
        · exact Or.inl (hold (List.mem_append_right _ (List.mem_append_right _ hA)))
        · exact Or.inr ⟨c, hA⟩
  · rw [hoth k hk] at hb'
    exact Or.inl ⟨k, b', hb', hr⟩

/-- **The four path clauses when the ops at the end of one block are exchanged.** -/
theorem gInv_swap (hG : GInv (fun _ => False) G e)
    (hh : G h = some ⟨par, body ++ A, fin⟩) (hh' : G' h = some ⟨par, body ++ B, fin⟩)
    (hoth : ∀ k, k ≠ h → G' k = G k)
    (hsub : ∀ r ∈ A.filterMap aliasDst, r ∈ B.filterMap aliasDst)
    (hnd : (B.filterMap aliasDst).Nodup)
    (hnew : ∀ r ∈ B.filterMap aliasDst, r ∉ A.filterMap aliasDst →
      ¬ GDefd G r ∧ ∀ k b i, G k = some b → ¬ ReadAt b i r)
    (hread : ∀ (i : Nat) (op : Pole) (r : Nat), B[i]? = some op → r ∈ aliasReads op → r ∈ (B.take i).filterMap aliasDst ∨
      (r ∉ B.filterMap aliasDst ∧ ∃ (i' : Nat) (op' : Pole), A[i']? = some op' ∧ r ∈ aliasReads op')) :
    GInv (fun _ => False) G' e := by
  -- a register that a block of `G` reads and that has a definition in `G'` has one in `G`
  have hdG : ∀ {k : Nat} {b : Blob} {i r : Nat}, G k = some b → ReadAt b i r → GDefd G' r → GDefd G r := by
    intro k b i r hb hr hd
    rcases swap_defd_new hh hh' hoth hd with c | c
    · exact c
    · exact absurd hr ((hnew r c.1 c.2).2 k b i hb)
  -- the third alternative of `first` passes to `G'`
  have hpath : ∀ {p : List Nat} {r : Nat}, (∃ o' ∈ p, ∃ b', G o' = some b' ∧ r ∈ blockDefs b') →
      ∃ o' ∈ p, ∃ b', G' o' = some b' ∧ r ∈ blockDefs b' := by
    intro p r ⟨o', ho', b0, hb0, hr⟩
    obtain ⟨b', hb', hall⟩ := swap_defs_old hh hh' hoth hsub hb0
    exact ⟨o', ho', b', hb', hall r hr⟩
  have hGh : ∀ {i : Nat} {op : Pole}, (body ++ A)[i]? = some op → ∀ {r : Nat}, r ∈ aliasReads op →
      ReadAt (⟨par, body ++ A, fin⟩ : Blob) i r := fun hop _ hr => readAt_body hop hr
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y b j hb hj r hr z bz hz hbz
    obtain ⟨b0, hb0, hfin, _⟩ := swap_blk hh hh' hoth hb
    obtain ⟨bz0, hbz0, _, hpar, _⟩ := swap_blk hh hh' hoth hbz
    rw [← hpar]
    exact hG.down y b0 j hb0 (by rw [hfin]; exact hj) r hr z bz0 (swap_from hh hh' hoth hz) hbz0
  · intro o p b hp hb i r hr hd
    have hp0 := swap_path hh hh' hoth hp
    by_cases ho : o = h
    · subst ho
      rw [hh'] at hb
      cases hb
      rcases readAt_inv hr with ⟨op, hop, hrd⟩ | ⟨hi, hrf⟩
      · have hop : (body ++ B)[i]? = some op := hop
        by_cases hlt : i < body.length
        · rw [List.getElem?_append_left hlt] at hop
          have hR : ReadAt (⟨par, body ++ A, fin⟩ : Blob) i r :=
            hGh (by rw [List.getElem?_append_left hlt]; exact hop) hrd
          rcases hG.first o p _ hp0 hh i r hR (hdG hh hR hd) with c | c | c
          · exact Or.inl c
          · refine Or.inr (Or.inl ?_)
            have c : r ∈ ((body ++ A).take i).filterMap aliasDst := c
            show r ∈ ((body ++ B).take i).filterMap aliasDst
            rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at c ⊢
            exact c
          · exact Or.inr (Or.inr (hpath c))
        · have hge : body.length ≤ i := Nat.le_of_not_lt hlt
          rw [List.getElem?_append_right hge] at hop
          rcases hread (i - body.length) op r hop hrd with c | ⟨hnB, i', op', hop', hrd'⟩
          · refine Or.inr (Or.inl ?_)
            show r ∈ ((body ++ B).take i).filterMap aliasDst
            rw [List.take_append, List.filterMap_append]
            exact List.mem_append_right _ c
          · have hR : ReadAt (⟨par, body ++ A, fin⟩ : Blob) (body.length + i') r :=
              hGh (by rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; exact hop')
                hrd'
            rcases hG.first o p _ hp0 hh _ r hR (hdG hh hR hd) with c | c | c
            · exact Or.inl c
            · have c : r ∈ ((body ++ A).take (body.length + i')).filterMap aliasDst := c
              rw [List.take_append, List.filterMap_append, Nat.add_sub_cancel_left] at c
              rcases List.mem_append.1 c with c | c
              · refine Or.inr (Or.inl ?_)
                show r ∈ ((body ++ B).take i).filterMap aliasDst
                rw [List.take_append, List.filterMap_append]
                refine List.mem_append_left _ ?_
                rw [List.take_of_length_le hge]
                obtain ⟨x, hx, hxd⟩ := List.mem_filterMap.1 c
                exact List.mem_filterMap.2 ⟨x, List.mem_of_mem_take hx, hxd⟩
              · obtain ⟨x, hx, hxd⟩ := List.mem_filterMap.1 c
                exact absurd (hsub r (List.mem_filterMap.2 ⟨x, List.mem_of_mem_take hx, hxd⟩)) hnB
            · exact Or.inr (Or.inr (hpath c))
      · have hi : i = (body ++ B).length := hi
        have hrf : r ∈ finRegs fin := hrf
        have hR : ReadAt (⟨par, body ++ A, fin⟩ : Blob) (body ++ A).length r := Or.inr ⟨rfl, hrf⟩
        rcases hG.first o p _ hp0 hh _ r hR (hdG hh hR hd) with c | c | c
        · exact Or.inl c
        · refine Or.inr (Or.inl ?_)
          have c : r ∈ ((body ++ A).take (body ++ A).length).filterMap aliasDst := c
          show r ∈ ((body ++ B).take i).filterMap aliasDst
          rw [hi, List.take_length, List.filterMap_append] at *
          rcases List.mem_append.1 c with c | c
          · exact List.mem_append_left _ c
          · exact List.mem_append_right _ (hsub r c)
        · exact Or.inr (Or.inr (hpath c))
    · have hb0 : G o = some b := by rw [← hoth o ho]; exact hb
      rcases hG.first o p b hp0 hb0 i r hr (hdG hb0 hr hd) with c | c | c
      · exact Or.inl c
      · exact Or.inr (Or.inl c)
      · exact Or.inr (Or.inr (hpath c))
  · -- a site of `G'` is a site of `G` outside the exchanged ops, or an op of `B`
    have hsite : ∀ {r : Nat} {s : Nat × Option Nat}, GDefSite G' r s →
        (GDefSite G r s ∧ (s.1 = h → s.2 = none ∨ ∃ i, i < body.length ∧ s.2 = some i)) ∨
        ∃ i op, s = (h, some (body.length + i)) ∧ B[i]? = some op ∧ aliasDst op = some r := by
      intro r s hs
      obtain ⟨k, i⟩ := s
      cases i with
      | none =>
        obtain ⟨b', hb', hr⟩ := hs
        obtain ⟨b, hb, _, hpar, _⟩ := swap_blk hh hh' hoth hb'
        exact Or.inl ⟨⟨b, hb, by rw [hpar]; exact hr⟩, fun _ => Or.inl rfl⟩
      | some i =>
        obtain ⟨b', op, hb', hop, hd⟩ := hs
        by_cases hk : k = h
        · subst hk
          rw [hh'] at hb'
          cases hb'
          have hop : (body ++ B)[i]? = some op := hop
          by_cases hlt : i < body.length
          · rw [List.getElem?_append_left hlt] at hop
            exact Or.inl ⟨⟨_, op, hh, by
              show (body ++ A)[i]? = some op
              rw [List.getElem?_append_left hlt]; exact hop, hd⟩, fun _ => Or.inr ⟨i, hlt, rfl⟩⟩
          · have hge : body.length ≤ i := Nat.le_of_not_lt hlt
            rw [List.getElem?_append_right hge] at hop
            exact Or.inr ⟨i - body.length, op, by rw [Nat.add_sub_cancel' hge], hop, hd⟩
        · rw [hoth k hk] at hb'
          exact Or.inl ⟨⟨b', op, hb', hop, hd⟩, fun h => absurd h hk⟩
    -- an old site and an op of `B` do not define the same register
    have hmix : ∀ {r : Nat} {s : Nat × Option Nat} {i : Nat} {op : Pole}, GFrom G e s.1 → GDefSite G r s →
        (s.1 = h → s.2 = none ∨ ∃ i, i < body.length ∧ s.2 = some i) → GFrom G e h → B[i]? = some op →
        aliasDst op = some r → False := by
      intro r s i op hs hsd hform hhr hop hd
      have hrB : r ∈ B.filterMap aliasDst := List.mem_filterMap.2 ⟨op, List.mem_of_getElem? hop, hd⟩
      by_cases hA : r ∈ A.filterMap aliasDst
      · obtain ⟨x, hx, hxd⟩ := List.mem_filterMap.1 hA
        obtain ⟨iA, hiA⟩ := List.getElem?_of_mem hx
        have hsA : GDefSite G r (h, some (body.length + iA)) := ⟨_, x, hh, by
          show (body ++ A)[body.length + iA]? = some x
          rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; exact hiA, hxd⟩
        have := hG.once r s (h, some (body.length + iA)) hs hsd hhr hsA
        rw [this] at hform
        rcases hform rfl with c | ⟨i0, hi0, c⟩
        · cases c
        · simp only [Option.some.injEq] at c
          omega
      · obtain ⟨⟨k, o'⟩, hsd'⟩ : ∃ s0, s0 = s := ⟨s, rfl⟩
        obtain ⟨b, hb, hr⟩ := site_defs (G0 := G) (r := r) (x := s.1) (k := s.2) hsd
        exact (hnew r hrB hA).1 ⟨s.1, b, hb, hr⟩
    intro r s s' hs hsd hs' hsd'
    have hs0 := swap_from hh hh' hoth hs
    have hs0' := swap_from hh hh' hoth hs'
    rcases hsite hsd with ⟨c, cf⟩ | ⟨i, op, rfl, hop, hd⟩
    · rcases hsite hsd' with ⟨c', _⟩ | ⟨i', op', rfl, hop', hd'⟩
      · exact hG.once r s s' hs0 c hs0' c'
      · exact (hmix hs0 c cf hs0' hop' hd').elim
    · rcases hsite hsd' with ⟨c', cf'⟩ | ⟨i', op', rfl, hop', hd'⟩
      · exact (hmix hs0' c' cf' hs0 hop hd).elim
      · rw [nodup_fm_idx hnd i i' op op' r hop hd hop' hd']
  · intro o b i r ho hb hr
    left
    have ho0 := swap_from hh hh' hoth ho
    have hold : ∀ {b0 : Blob} {i0 : Nat}, G o = some b0 → ReadAt b0 i0 r → GDefd G' r := fun hb0 hr0 =>
      swap_defd_old hh hh' hoth hsub ((hG.reads o _ _ r ho0 hb0 hr0).resolve_right fun f => f)
    by_cases hoh : o = h
    · subst hoh
      rw [hh'] at hb
      cases hb
      rcases readAt_inv hr with ⟨op, hop, hrd⟩ | ⟨hi, hrf⟩
      · have hop : (body ++ B)[i]? = some op := hop
        by_cases hlt : i < body.length
        · rw [List.getElem?_append_left hlt] at hop
          exact hold hh (hGh (by rw [List.getElem?_append_left hlt]; exact hop) hrd)
        · have hge : body.length ≤ i := Nat.le_of_not_lt hlt
          rw [List.getElem?_append_right hge] at hop
          rcases hread (i - body.length) op r hop hrd with c | ⟨_, i', op', hop', hrd'⟩
          · obtain ⟨x, hx, hxd⟩ := List.mem_filterMap.1 c
            refine ⟨o, _, hh', ?_⟩
            show r ∈ par ++ (body ++ B).filterMap aliasDst
            rw [List.filterMap_append]
            exact List.mem_append_right _ (List.mem_append_right _
              (List.mem_filterMap.2 ⟨x, List.mem_of_mem_take hx, hxd⟩))
          · exact hold hh (hGh (i := body.length + i')
              (by rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; exact hop') hrd')
      · exact hold hh (Or.inr ⟨rfl, hrf⟩)
    · exact hold (by rw [← hoth o hoh]; exact hb) hr

end swap

end Formalization.SkaModel.Total
