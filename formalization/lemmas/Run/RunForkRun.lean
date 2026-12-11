import lemmas.Run.RunForkCode

/-! # The law of `+fork` for `Run` (track RN1, 2026-12-11)

`+fork` (Hoon line 6087) forks the goal's lazy need on the register `rc`.  The run from the block of a copy, when
`rc` holds a noun, is the run of the state before from the goal's target under the goal's need.

1. `runFrom_avoid`: a run that keeps out of a set of blocks does not see them.  `Taken`, `taken_applyLinks`: in
   the linked code the only jumps into the kids of the side not taken are the untaken sides of the branches.
2. Requests up to order: `fills_perm`.  The requests of the links against the requests of the entries:
   `todo_frel`.
3. `ForkedL.run_side`, `ForkedL.run0`, `ForkedL.run1`: the law.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. A run that keeps out of a set of blocks -/

/-- A block `[~ ~ %brz r z o]` that goes on: `r` holds a noun in the store it leaves, and the jump is the side
that noun takes. -/
theorem blockStep_brz {O : Oracle σ} {scry : Noun} {r : Nat} {z o : Jmp} {rqs : List Req} {st : σ} {m : Regs}
    {tr : Trace} {j : Jmp} {st' : σ} {m' : Regs} {tr' : Trace} {j' : Jmp}
    (h : blockStep O scry ⟨[], [], Termin.brz r z o⟩ rqs st m tr j = some (.inr (st', m', tr', j'))) :
    ∃ v, read r m' = some v ∧ j' = if v = A 0 then z else o := by
  unfold blockStep at h
  cases h1 : evalPass j.args ([] : List Nat) m with
  | none => rw [h1] at h; cases h
  | some m1 =>
    rw [h1] at h
    simp only [Option.bind_some] at h
    cases h2 : List.foldlM fillReq m1 rqs with
    | none => rw [h2] at h; simp at h
    | some m2 =>
      rw [h2] at h
      simp only [runOps, Option.bind_some, finStep] at h
      cases hr : read r m2 with
      | none => rw [hr] at h; cases h
      | some v =>
        rw [hr] at h
        simp only [Option.bind_some, Option.some.injEq, Sum.inr.injEq, Prod.mk.injEq] at h
        obtain ⟨_, rfl, _, rfl⟩ := h
        exact ⟨v, hr, rfl⟩

/-- **A run that keeps out of a set of blocks does not see them.**  `V` is a set of labels on which the codes
`bl` and `bl'` agree and their requests do the same.  No block of `V` defines `rc`, no request at it names `rc`,
and `rc` holds `c`.  Every block of `V` jumps into `V`, or is a branch on `rc` whose side taken when `rc` holds
`c` is in `V`.  Then the two runs from a label of `V` are the same. -/
theorem runFrom_avoid {rc : Nat} (c : Noun) (V : Nat → Prop) {O : Oracle σ} {scry : Noun} {bl bl' : TM Blob}
    {rq rq' : List Req}
    (hbl : ∀ o, V o → HoonMap.get bl' o = HoonMap.get bl o)
    (hrq : ∀ o, V o → ∀ m, fills m (rq'.filter (·.o == o)) = fills m (rq.filter (·.o == o)))
    (hkeep : ∀ o b, V o → HoonMap.get bl o = some b → Keeps rc b)
    (hrqk : ∀ q ∈ rq, V q.o → rc ∉ flattenNeed q.sur.ned)
    (hcl : ∀ o b, V o → HoonMap.get bl o = some b → (∀ t ∈ finTargets b.fin, V t) ∨
      ∃ z o', b = ⟨[], [], Termin.brz rc z o'⟩ ∧ V (if c = A 0 then z else o').there)
    (st : σ) (m : Regs) (tr : Trace) (j : Jmp) (hj : V j.there) (hm : HoonMap.get m rc = some (some c)) :
    runFrom O bl' rq' scry st m tr j = runFrom O bl rq scry st m tr j := by
  symm
  refine runFrom_sim (fun j => V j.there) (fun a a' => a' = a ∧ HoonMap.get a rc = some (some c)) ?_ st m m tr j hj
    ⟨rfl, hm⟩
  intro j hV st m m' tr hR
  obtain ⟨e, hm⟩ := hR
  subst e
  rw [hbl _ hV]
  cases hb : HoonMap.get bl j.there with
  | none => exact True.intro
  | some b =>
    simp only [Option.bind_some]
    rw [blockStep_congr (hrq _ hV)]
    cases hx : blockStep O scry b (rq.filter (·.o == j.there)) st m' tr j with
    | none => exact True.intro
    | some x =>
      cases x with
      | inl r => exact rfl
      | inr y =>
        obtain ⟨st', m1, tr', j'⟩ := y
        have hk : HoonMap.get m1 rc = HoonMap.get m' rc :=
          blockStep_keep (hkeep _ _ hV hb) (fun q hq => by
            have hqo : q.o = j.there := by simpa using (List.mem_filter.1 hq).2
            exact hrqk q (List.mem_filter.1 hq).1 (by rw [hqo]; exact hV)) hx
        refine ⟨rfl, rfl, rfl, ⟨rfl, by rw [hk]; exact hm⟩, ?_⟩
        rcases hcl _ _ hV hb with h | ⟨z, o', rfl, h⟩
        · exact h _ (blockStep_target hx)
        · obtain ⟨v, hv, rfl⟩ := blockStep_brz hx
          have hv' : read rc m1 = some c := by unfold read; rw [hk, hm]
          rw [hv'] at hv
          cases hv
          exact h

/-- Out of the set `D` of labels, every block jumps out of `D`, or is a branch on `rc` whose side taken when `rc`
holds `c` is out of `D`. -/
def Taken (rc : Nat) (c : Noun) (D : Nat → Prop) (bl : TM Blob) : Prop :=
  ∀ x b, HoonMap.get bl x = some b → ¬ D x → (∀ t ∈ finTargets b.fin, ¬ D t) ∨
    ∃ z o, b = ⟨[], [], Termin.brz rc z o⟩ ∧ ¬ D (if c = A 0 then z else o).there

/-- The kid that is not taken when the register branched on holds `c`. -/
def LinkD.other (c : Noun) (d : LinkD) : Nat := if c = A 0 then d.k1 else d.k0

theorem other_mem_news (c : Noun) (d : LinkD) : d.other c ∈ d.news := by
  unfold LinkD.other LinkD.news
  split <;> simp

theorem isSome_applyLink_news {bl : TM Blob} {d : LinkD} {b : Blob} (hob : HoonMap.get bl d.ob = some b) {x : Nat}
    (hx : x ∈ d.news) : (HoonMap.get (applyLink bl d) x).isSome = true := by
  rw [get_applyLink hob]
  simp only [LinkD.news, List.mem_cons, List.not_mem_nil, or_false] at hx
  repeat' split
  all_goals first | rfl | omega

theorem finTargets_brz_mem (r : Nat) (c : Noun) (z o : Jmp) :
    (if c = A 0 then z else o).there ∈ finTargets (Termin.brz r z o) := by
  simp only [finTargets]
  split <;> simp

/-- **In the linked code the kids of the side not taken are entered by no jump that is taken.**  `D` is a set of
labels from `B` on that are blocks of the code before; the code before keeps out of `D` as `Taken` says.  Then
the code after the links keeps out of `D` and of the kids not taken. -/
theorem taken_applyLinks {rc B : Nat} (c : Noun) : ∀ (L : List LinkD) (bl : TM Blob) (D : Nat → Prop),
    Valid bl L → (∀ d ∈ L, d.Lab B ∧ d.p = rc) →
    (∀ x, D x → B ≤ x ∧ (HoonMap.get bl x).isSome = true) → Taken rc c D bl →
    Taken rc c (fun x => D x ∨ ∃ d ∈ L, x = d.other c) (applyLinks bl L)
  | [], bl, D, _, _, _, h => fun x b hb hD => by
    rcases h x b hb (fun h => hD (Or.inl h)) with h1 | ⟨z, o, e, h1⟩
    · refine Or.inl (fun t ht hd => ?_)
      rcases hd with hd | ⟨d, hd, _⟩
      · exact h1 t ht hd
      · cases hd
    · refine Or.inr ⟨z, o, e, fun hd => ?_⟩
      rcases hd with hd | ⟨d, hd, _⟩
      · exact h1 hd
      · cases hd
  | d :: L, bl, D, hV, hL, hD, h => by
    obtain ⟨⟨body, fin, hob⟩, hF, hV'⟩ := hV
    obtain ⟨hl, hp⟩ := hL d (by simp)
    obtain ⟨a1, a2, a3, a4, b1, b2, b3, c1, c2, d1, e1, e2, e3, e4, e5⟩ := hl.ne
    have hoth : d.other c ∈ d.news := other_mem_news c d
    have hnD : ∀ x ∈ d.news, ¬ D x := fun x hx hd => by
      have := (hD x hd).2; rw [(hF x hx).1] at this; cases this
    have hnT : ∀ o b, HoonMap.get bl o = some b → ∀ t ∈ finTargets b.fin, t ≠ d.other c :=
      fun o b hb t ht e => (hF _ hoth).2 o b hb (e ▸ ht)
    have hobD : ¬ D d.ob := fun hd => by have := (hD _ hd).1; have := hl.ob; omega
    have hop : ∀ (t : Nat), t ∈ d.news → t ≠ d.other c → ∀ (args : List (Option Nat)) (t' : Nat),
        t' ∈ finTargets (Termin.hop ⟨args, t⟩) → ¬ (D t' ∨ t' = d.other c) := by
      intro t ht hne args t' ht' hd
      simp only [finTargets, List.mem_singleton] at ht'
      subst ht'
      rcases hd with hd | hd
      · exact hnD _ ht hd
      · exact hne hd
    have step : Taken rc c (fun x => D x ∨ x = d.other c) (applyLink bl d) := by
      intro x b hb hDx
      have hDx1 : ¬ D x := fun h => hDx (Or.inl h)
      rcases applyLink_cases hob hl hb with ⟨_, _, h3⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases h x b h3 hDx1 with h1 | ⟨z, o, e, h1⟩
        · exact Or.inl (fun t ht hd => hd.elim (h1 t ht) (hnT x b h3 t ht))
        · refine Or.inr ⟨z, o, e, fun hd => hd.elim h1 (hnT x b h3 _ ?_)⟩
          rw [e]; exact finTargets_brz_mem rc c z o
      · refine Or.inl (hop d.oi1 (by simp [LinkD.news]) ?_ [])
        unfold LinkD.other; split <;> omega
      · rcases h d.ob _ hob hobD with h1 | ⟨z, o, e, h1⟩
        · exact Or.inl (fun t ht hd => hd.elim (h1 t ht) (hnT d.ob _ hob t ht))
        · cases e
          refine Or.inr ⟨z, o, rfl, fun hd => hd.elim h1 (hnT d.ob _ hob _ ?_)⟩
          exact finTargets_brz_mem rc c z o
      · refine Or.inr ⟨⟨[], d.k0⟩, ⟨[], d.k1⟩, by rw [hp], fun hd => ?_⟩
        have e : (if c = A 0 then (⟨[], d.k0⟩ : Jmp) else ⟨[], d.k1⟩).there = d.kid c := by
          unfold LinkD.kid; split <;> rfl
        rw [e] at hd
        rcases hd with hd | hd
        · exact hnD _ (kid_mem_news c d) hd
        · unfold LinkD.kid LinkD.other at hd; split at hd <;> omega
      · refine Or.inl (hop d.barg (by simp [LinkD.news]) ?_ _)
        unfold LinkD.other; split <;> omega
      · refine Or.inl (hop d.barg (by simp [LinkD.news]) ?_ _)
        unfold LinkD.other; split <;> omega
      · refine Or.inl (hop d.oi2 (by simp [LinkD.news]) ?_ [])
        unfold LinkD.other; split <;> omega
    have ih := taken_applyLinks c L (applyLink bl d) (fun x => D x ∨ x = d.other c) hV'
      (fun d' hd' => hL d' (by simp [hd']))
      (fun x hx => by
        rcases hx with hx | hx
        · exact ⟨(hD x hx).1, isSome_applyLink (hD x hx).2⟩
        · rw [hx]; exact ⟨hl.ge _ hoth, isSome_applyLink_news hob hoth⟩) step
    have conv : ∀ x, (D x ∨ ∃ d' ∈ d :: L, x = d'.other c) →
        ((D x ∨ x = d.other c) ∨ ∃ d' ∈ L, x = d'.other c) := by
      intro x hx
      rcases hx with hx | ⟨d', hd', hx⟩
      · exact Or.inl (Or.inl hx)
      · rcases List.mem_cons.1 hd' with e | hd'
        · exact Or.inl (Or.inr (e ▸ hx))
        · exact Or.inr ⟨d', hd', hx⟩
    intro x b hb hDx
    rw [applyLinks_cons] at hb
    have hDx' : ¬ ((D x ∨ x = d.other c) ∨ ∃ d' ∈ L, x = d'.other c) := by
      intro hx
      rcases hx with (hx | hx) | ⟨d', hd', hx⟩
      · exact hDx (Or.inl hx)
      · exact hDx (Or.inr ⟨d, by simp, hx⟩)
      · exact hDx (Or.inr ⟨d', by simp [hd'], hx⟩)
    rcases ih x b hb hDx' with h1 | ⟨z, o, e, h1⟩
    · exact Or.inl (fun t ht hd => h1 t ht (conv t hd))
    · exact Or.inr ⟨z, o, e, fun hd => h1 (conv _ hd)⟩

/-! ## 2. Requests up to order -/

/-- Two requests name no register in common. -/
def ApartR (q e : Req) : Prop := ∀ r ∈ flattenNeed q.sur.ned, r ∉ flattenNeed e.sur.ned

theorem ApartR.symm {q e : Req} (h : ApartR q e) : ApartR e q := fun r hr hr' => h r hr' hr

/-- Requests whose registers are all different are apart pairwise. -/
theorem pairwise_of_nodup : ∀ {L : List Req}, (regsOf L).Nodup → L.Pairwise ApartR
  | [], _ => List.Pairwise.nil
  | q :: L, h => by
    have h' : (flattenNeed q.sur.ned ++ regsOf L).Nodup := h
    obtain ⟨_, h2, h3⟩ := List.nodup_append.1 h'
    exact List.Pairwise.cons (fun e he r hr hr' => h3 r hr r (List.mem_flatMap.2 ⟨e, he, hr'⟩) rfl)
      (pairwise_of_nodup h2)

/-- **Requests apart pairwise are honoured alike in any order.** -/
theorem fills_perm {L1 L2 : List Req} (h : L1.Perm L2) : L1.Pairwise ApartR → ∀ m, fills m L1 = fills m L2 := by
  induction h with
  | nil => intro _ _; rfl
  | cons q _ ih =>
    intro hp m
    rw [fills_cons, fills_cons]
    congr 1; funext m1
    exact ih (List.pairwise_cons.1 hp).2 m1
  | swap x y l =>
    intro hp m
    obtain ⟨h1, _⟩ := List.pairwise_cons.1 hp
    have e := fills_swap [y] [x] m (fun q hq e he => by
      simp only [List.mem_singleton] at hq he
      subst hq; subst he
      exact h1 _ (by simp))
    have e1 : ∀ (a b : Req), fills m (a :: b :: l) = (fills m ([a] ++ [b])).bind (fills · l) := fun a b => by
      rw [← fills_append]; rfl
    rw [e1, e1, e]
  | trans h1 _ ih1 ih2 =>
    intro hp m
    rw [ih1 hp m]
    exact ih2 ((h1.pairwise_iff (fun h => ApartR.symm h)).1 hp) m

/-- Two lists of requests, one a reordering of the other, whose registers are all different, do the same at
every block. -/
theorem reqEq_of_perm {L1 L2 : List Req} (h : L1.Perm L2) (hp : L1.Pairwise ApartR) : ReqEq L1 L2 :=
  fun x m => fills_perm (h.filter _) (hp.filter _) m

theorem FRel.bind2 {N : Nat} {x y : Option Regs} {f g : Regs → Option Regs} (h : FRel N x y)
    (hf : ∀ a a', Agree N a a' → FRel N (f a) (g a')) : FRel N (x.bind f) (y.bind g) := by
  cases x <;> cases y <;> first | trivial | exact h.elim | exact hf _ _ h

/-- **The request of a copy and then the request of the need, against the request of the need alone**, on stores
that agree below `N`: the same up to the registers from `N` on, where the copy's are. -/
theorem copy_then_need {N : Nat} {n0 ned : Need} (hs : Shape n0 ned) (h0 : ∀ x ∈ flattenNeed n0, N ≤ x) (lok : LS)
    (v : Noun) (o : Nat) (a a' : Regs) (hA : Agree N a a') :
    FRel N (fillReq a ⟨o, ⟨ned, lok⟩, v⟩)
      ((fillReq a' ⟨o, ⟨n0, lok⟩, v⟩).bind fun a1 => fillReq a1 ⟨o, ⟨ned, lok⟩, v⟩) := by
  by_cases hc : (HoonSet.toList lok).all (fun x => (slot? x v).isSome) = true
  · have eR : ∀ (mm : Regs) (n : Need), fillReq mm ⟨o, ⟨n, lok⟩, v⟩ = fillNeed n v mm := fun mm n => by
      unfold fillReq; rw [if_pos hc]
    rw [eR a ned, eR a' n0]
    cases eA : fillNeed n0 v a' with
    | none =>
      have := shape_isSome hs v a' a
      rw [eA] at this
      cases e : fillNeed ned v a with
      | none => exact True.intro
      | some y => rw [e] at this; cases this
    | some a1 =>
      show FRel N (fillNeed ned v a) (fillReq a1 ⟨o, ⟨ned, lok⟩, v⟩)
      rw [eR a1 ned]
      exact FRel.fillNeed ned v (Agree.trans hA (fillNeed_above n0 v a' a1 eA h0))
  · have eR : ∀ (mm : Regs) (n : Need), fillReq mm ⟨o, ⟨n, lok⟩, v⟩ = none := fun mm n => by
      unfold fillReq; rw [if_neg hc]
    rw [eR a ned, eR a' n0]
    exact True.intro

/-- **The requests of the links at the blocks of the entries, against the requests of the entries**: at every
block, on stores that agree below `N`, the same up to the registers from `N` on. -/
theorem todo_frel (c v : Noun) {N : Nat} : ∀ (L : List LinkD),
    (∀ d ∈ L, Shape (d.cop c) d.ned ∧ ∀ x ∈ flattenNeed (d.cop c), N ≤ x) →
    ∀ (x : Nat) (a a' : Regs), Agree N a a' →
      FRel N (fills a ((oldReqs v L).filter (·.o == x))) (fills a' ((todoReqs c v L).filter (·.o == x)))
  | [], _, _, _, _, hA => hA
  | d :: L, h, x, a, a', hA => by
    have ih := todo_frel c v L (fun d' hd' => h d' (by simp [hd'])) x
    obtain ⟨hs, h0⟩ := h d (by simp)
    rw [todoReqs_cons]
    show FRel N (fills a ((⟨d.ob, ⟨d.ned, d.lok⟩, v⟩ :: oldReqs v L).filter (·.o == x))) _
    by_cases hx : d.ob = x
    · subst hx
      rw [filter_cons_eq (⟨d.ob, ⟨d.ned, d.lok⟩, v⟩ : Req), filter_cons_eq (⟨d.ob, ⟨d.cop c, d.lok⟩, v⟩ : Req),
        filter_cons_eq (⟨d.ob, ⟨d.ned, d.lok⟩, v⟩ : Req)]
      have e : ∀ (R' : List Req), fills a' (⟨d.ob, ⟨d.cop c, d.lok⟩, v⟩ :: ⟨d.ob, ⟨d.ned, d.lok⟩, v⟩ :: R') =
          ((fillReq a' ⟨d.ob, ⟨d.cop c, d.lok⟩, v⟩).bind fun a1 => fillReq a1 ⟨d.ob, ⟨d.ned, d.lok⟩, v⟩).bind
            (fills · R') := by
        intro R'
        rw [fills_cons, Option.bind_assoc]
        rfl
      rw [fills_cons, e]
      exact FRel.bind2 (copy_then_need hs h0 d.lok v d.ob a a' hA) ih
    · rw [filter_cons_ne (q := (⟨d.ob, ⟨d.ned, d.lok⟩, v⟩ : Req)) hx,
        filter_cons_ne (q := (⟨d.ob, ⟨d.cop c, d.lok⟩, v⟩ : Req)) hx,
        filter_cons_ne (q := (⟨d.ob, ⟨d.ned, d.lok⟩, v⟩ : Req)) hx]
      exact ih a a' hA

theorem perm_flatMap_append {α β : Type} (f g : α → List β) : ∀ (L : List α),
    (L.flatMap fun d => f d ++ g d).Perm (L.flatMap f ++ L.flatMap g)
  | [] => List.Perm.refl _
  | d :: L => by
    rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.append_assoc, List.append_assoc]
    exact ((perm_flatMap_append f g L).append_left (g d)).trans (List.perm_append_comm_assoc _ _ _) |>.append_left (f d)

end Formalization.SkaModel.RunSpec
