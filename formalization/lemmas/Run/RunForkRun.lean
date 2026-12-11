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

/-- A run does not tell apart two lists of requests that do the same at every block. -/
theorem runFrom_reqEq {O : Oracle σ} {scry : Noun} (bl : TM Blob) {R R' : List Req} (h : ReqEq R' R) (st : σ)
    (m : Regs) (tr : Trace) (j : Jmp) : runFrom O bl R' scry st m tr j = runFrom O bl R scry st m tr j :=
  runFrom_frame (fun _ => True) (fun _ _ => rfl) (fun o _ m => h o m) (fun _ _ _ _ _ _ => trivial) _ _ _ _ trivial

theorem doneReqs_ren (c v : Noun) (rc : Nat) (L : List LinkD) :
    doneReqs c v (L.map fun d => { d with p := rc }) = doneReqs c v L := by
  unfold doneReqs
  rw [List.map_map]
  rfl

theorem todoReqs_ren (c v : Noun) (rc : Nat) (L : List LinkD) :
    todoReqs c v (L.map fun d => { d with p := rc }) = todoReqs c v L := by
  unfold todoReqs
  rw [List.flatMap_map]
  rfl

theorem mem_todoReqs {c v : Noun} {L : List LinkD} {q : Req} (h : q ∈ todoReqs c v L) :
    ∃ d ∈ L, q = ⟨d.ob, ⟨d.cop c, d.lok⟩, v⟩ ∨ q = ⟨d.ob, ⟨d.ned, d.lok⟩, v⟩ := by
  simp only [todoReqs, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at h
  exact h

theorem regsOf_todo (c v : Noun) : ∀ (L : List LinkD),
    regsOf (todoReqs c v L) = L.flatMap fun d => flattenNeed (d.cop c) ++ flattenNeed d.ned
  | [] => rfl
  | d :: L => by
    rw [todoReqs_cons, List.flatMap_cons, ← regsOf_todo c v L, List.append_assoc]
    rfl

/-- The requests of the entries of a need whose registers are all different are apart pairwise. -/
theorem entries_pairwise {l : Lazy LS} (h : (lazyRegs l).Nodup) (v : Noun) :
    (regsOf (entries v l)).Nodup ∧ (entries v l).Pairwise ApartR := by
  have h1 : (regsOf (about v 0 l)).Nodup := by rw [regsOf_about]; exact h
  rw [about_eq] at h1
  have h2 := (List.nodup_append.1 (h1 : (flattenNeed l.sure.ned ++ regsOf (entries v l)).Nodup)).2.1
  exact ⟨h2, pairwise_of_nodup h2⟩

/-- A request of a rider is at `t` or at a block of `s`, on registers of the rider. -/
theorem riders_mem {s : GenSf TM} {rs : List (Lazy LS × Noun)} (hok : StOK s) (hN : NeedsOK s (rs.map (·.1)))
    {t : Nat} {q : Req} (hq : q ∈ riders t rs) :
    (q.o = t ∨ q.o < s.g.bo) ∧ ∃ r ∈ rs, ∀ x ∈ flattenNeed q.sur.ned, x ∈ lazyRegs r.1 := by
  simp only [riders, List.mem_flatMap] at hq
  obtain ⟨r, hr, hq⟩ := hq
  refine ⟨?_, r, hr, about_regs hq⟩
  rw [about_eq] at hq
  rcases List.mem_cons.1 hq with e | hq
  · exact Or.inl (by rw [e])
  · obtain ⟨q', hq', ho, _⟩ := entries_o hq
    have := (hN r.1 (List.mem_map.2 ⟨r, hr, rfl⟩)).2 q' hq'
    rw [ho] at this
    exact Or.inr (unpM_lt hok this)

/-! ## 3. The law -/

section law

variable {s : GenSf TM} {gF : Gen TM} {laz : Lazy LS} {th : Jmp} {l0 l1 : Lazy LS} {n0 n1 : Need} {gm : Gen TM}
  {L : List LinkD}

/-- **The law of `+fork` for `Run`, one side.**  `rc`, the register `re-gen` of `s`, holds `c`; `lc` is the copy
of the need that `c` takes, at the block `oc`, its entries at the kids taken.  The state `s'` has the open code
of the state after `+fork` except at the kids not taken and at later blocks, and `E` are requests at those.  The
run of `s'` from `oc` under the requests of `lc` is the run of `s` from the goal's target under the requests of
the goal's need. -/
theorem ForkedL.run_side (F : ForkedL s gF laz th l0 l1 n0 n1 gm L) (hsf : softFree s = true) (hok : StOK s)
    (hG : GoalN s laz th) (c : Noun) (lc : Lazy LS) (nc : Need) (oc : Nat)
    (hsure : lc.sure = ⟨nc, laz.sure.lok⟩) (hents : ∀ v, (entries v lc).Perm (doneReqs c v L))
    (hsh : Shape nc laz.sure.ned) (hnd : (flattenNeed nc).Nodup)
    (hnr : ∀ x ∈ flattenNeed nc, s.g.re + 1 ≤ x ∧ x < gm.re)
    (hoc : oc = s.g.bo ∨ oc = s.g.bo + 1)
    (hb : HoonMap.get (unpM gm) oc = some ⟨[], [], Termin.hop ⟨(flattenNeed nc).map some, s.g.bo + 2⟩⟩)
    {s' : GenSf TM} (hsf' : softFree s' = true)
    (hfr : ∀ o, o < gF.bo → (∀ d ∈ L, o ≠ d.other c) → HoonMap.get (unpM s'.g) o = HoonMap.get (unpM gF) o)
    (w : World σ) (E : List Req) (hE : ∀ q ∈ E, gF.bo ≤ q.o ∨ ∃ d ∈ L, q.o = d.other c)
    (v : Noun) (rs : List (Lazy LS × Noun))
    (hWf : ∀ q ∈ w.frames, q.o < s.g.bo ∧ ∀ r ∈ flattenNeed q.sur.ned, r < s.g.re ∧ r ∉ lazyRegs laz)
    (hN : NeedsOK s (rs.map (·.1))) (hRA : RidersApart ((laz, A 0) :: rs))
    (hm : HoonMap.get w.store s.g.re = some (some c)) :
    Run { w with frames := E ++ w.frames } s' (jmp0 oc) (about v oc lc ++ riders oc rs) =
      Run w s th (about v th.there laz ++ riders th.there rs) := by
  have hS := F.spun
  have hokm : StOK (⟨gm, s.soft⟩ : GenSf TM) := F.forked.ok
  have hokF := F.ok hG
  have hsfm : softFree (⟨gm, s.soft⟩ : GenSf TM) = true := hsf
  obtain ⟨hcode, hV⟩ := F.code hG
  obtain ⟨hRh, hRt⟩ := List.pairwise_cons.1 hRA
  have hbm : gm.bo = s.g.bo + 3 := F.forked.bo
  have hbF := hS.bo_le
  have hrm := F.re_lt
  have hrF := hS.re_le
  have hb0 : HoonMap.get (unpM gm) s.g.bo = some _ := F.forked.b0
  have hb1 : HoonMap.get (unpM gm) (s.g.bo + 1) = some _ := F.forked.b1
  have hbj : HoonMap.get (unpM gm) (s.g.bo + 2) = some _ := F.forked.bj
  have hfrm : ∀ o, o < s.g.bo → HoonMap.get (unpM gm) o = HoonMap.get (unpM s.g) o := F.forked.frame
  -- the registers
  have hcopS : ∀ d : LinkD, (flattenNeed (d.cop c)).Sublist d.fresh := fun d => by
    unfold LinkD.cop LinkD.fresh
    split
    · exact (List.sublist_append_left _ _).trans (List.sublist_cons_self _ _)
    · exact (List.sublist_append_right _ _).trans (List.sublist_cons_self _ _)
  have hcopR : ∀ d ∈ L, ∀ x ∈ flattenNeed (d.cop c), gm.re ≤ x := fun d hd x hx =>
    (hS.regs d hd x ((hcopS d).subset hx)).1
  have hnedR : ∀ d ∈ L, ∀ x ∈ flattenNeed d.ned, x ∈ lazyRegs laz ∧ x < s.g.re := fun d hd x hx =>
    ⟨F.ned_regs hd x hx, hG.regs x (F.ned_regs hd x hx)⟩
  have hShape : ∀ d ∈ L, Shape (d.cop c) d.ned := fun d hd => by
    have := hS.shape d hd
    unfold LinkD.cop
    split
    · exact this.1
    · exact this.2
  have hlcR : ∀ q ∈ about v oc lc, ∀ x ∈ flattenNeed q.sur.ned, s.g.re + 1 ≤ x := by
    intro q hq x hx
    rw [about_eq] at hq
    rcases List.mem_cons.1 hq with e | hq
    · rw [e, hsure] at hx; exact (hnr x hx).1
    · obtain ⟨d, hd, e⟩ := List.mem_map.1 ((hents v).mem_iff.1 hq)
      rw [← e] at hx
      have := hcopR d hd x hx
      omega
  have hriR : ∀ q ∈ riders oc rs, (q.o = oc ∨ q.o < s.g.bo) ∧
      ∀ x ∈ flattenNeed q.sur.ned, x < s.g.re ∧ x ∉ lazyRegs laz := by
    intro q hq
    obtain ⟨ho, r, hr, hreg⟩ := riders_mem hok hN hq
    exact ⟨ho, fun x hx => ⟨(hN r.1 (List.mem_map.2 ⟨r, hr, rfl⟩)).1 x (hreg x hx),
      fun hl => hRh r hr x hl (hreg x hx)⟩⟩
  have hTR : ∀ q ∈ riders oc rs ++ w.frames, ∀ x ∈ flattenNeed q.sur.ned, x < s.g.re ∧ x ∉ lazyRegs laz := by
    intro q hq
    rcases List.mem_append.1 hq with hq | hq
    · exact (hriR q hq).2
    · exact (hWf q hq).2
  have hdoneR : ∀ q ∈ doneReqs c v L, ∀ x ∈ flattenNeed q.sur.ned, gm.re ≤ x := by
    intro q hq x hx
    obtain ⟨d, hd, e⟩ := List.mem_map.1 hq
    rw [← e] at hx
    exact hcopR d hd x hx
  -- the goal toward the copy
  have hGc : GoalN (⟨gF, s.soft⟩ : GenSf TM) lc (jmp0 oc) :=
    F.goal hok hG lc nc oc (LinkD.kid c) (LinkD.cop c) hsure (hents (A 0)) (kid_mem_news c)
      (fun d => by
        unfold LinkD.cop
        split
        · exact List.sublist_append_left _ _
        · exact List.sublist_append_right _ _) hnd hnr hoc hb
  -- no block defines `rc`
  have hKs : ∀ o b, HoonMap.get (unpM s.g) o = some b → Keeps s.g.re b := fun o b hb => by
    have R := unpM_regs hok hb
    exact ⟨fun h => Nat.lt_irrefl _ (R.par _ h), fun p hp r hr => R.body p hp r hr⟩
  have hKm : ∀ o b, HoonMap.get (unpM gm) o = some b → Keeps s.g.re b := by
    intro o b hb
    by_cases ho : o < s.g.bo
    · rw [hfrm o ho] at hb; exact hKs o b hb
    · have hlt : o < gm.bo := unpM_lt hokm (by rw [hb]; rfl)
      have hcase : o = s.g.bo ∨ o = s.g.bo + 1 ∨ o = s.g.bo + 2 := by omega
      rcases hcase with e | e | e
      · rw [e, hb0] at hb; cases hb; exact ⟨by simp, fun p hp => by cases hp⟩
      · rw [e, hb1] at hb; cases hb; exact ⟨by simp, fun p hp => by cases hp⟩
      · rw [e, hbj] at hb; cases hb
        exact ⟨fun h => Nat.lt_irrefl _ (hG.regs _ (mem_lazyRegs.2 (Or.inl h))), fun p hp => by cases hp⟩
  have hLab' : ∀ d' ∈ (L.map fun d => ({ d with p := s.g.re } : LinkD)),
      d'.Lab s.g.bo ∧ d'.p = s.g.re ∧ Shape (d'.cop c) d'.ned := by
    intro d' hd'
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hd'
    have hl := (F.lab hd).1
    exact ⟨⟨hl.ob, hl.ge, hl.nd⟩, rfl, hShape d hd⟩
  have hKF : ∀ o b, HoonMap.get (unpM gF) o = some b → Keeps s.g.re b := by
    intro o b hb
    rw [hcode] at hb
    refine all_applyLinks (B := s.g.bo) (Keeps s.g.re) _ _ hV ?_ hKm o b hb
    intro d' hd'
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hd'
    have hl := (F.lab hd).1
    refine ⟨⟨hl.ob, hl.ge, hl.nd⟩, ?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨by simp, fun p hp => by cases hp⟩
    · exact ⟨by simp, fun p hp => by cases hp⟩
    · exact ⟨by simp, fun p hp => by cases hp⟩
    · exact ⟨by simp, fun p hp => by cases hp⟩
    · exact ⟨fun h => Nat.lt_irrefl _ (hnedR d hd _ h).2, fun p hp => by cases hp⟩
  -- the join, from the state after `+fork-sure`, with the requests of the links at the blocks of the entries
  have hX : ∀ x, x < s.g.bo → ∀ a a', Agree s.g.re a a' →
      FRel s.g.re (fills a ((entries v laz).filter (·.o == x)))
        (fills a' ((todoReqs c v L).filter (·.o == x))) := by
    intro x _ a a' hA
    rw [fills_perm ((F.ents v).old.filter _) ((entries_pairwise hG.nodup v).2.filter _) a]
    exact todo_frel c v L (fun d hd => ⟨hShape d hd, fun y hy => by have := hcopR d hd y hy; omega⟩) x a a' hA
  have J : Run w ⟨gm, s.soft⟩ (jmp0 oc)
        ((about v oc (ofSure ⟨nc, laz.sure.lok⟩) ++ todoReqs c v L) ++ riders oc rs) =
      Run w s th (about v th.there laz ++ riders th.there rs) :=
    Run_joinX (s' := ⟨gm, s.soft⟩) hsf hsfm hok F.forked.frame oc (s.g.bo + 2) ⟨nc, laz.sure.lok⟩ laz th rfl hb
      F.forked.bj (by omega) (by omega) (by omega) hsh hnd (fun x hx => by have := (hnr x hx).1; omega) hG w []
      (fun q hq => by cases hq) v rs (todoReqs c v L)
      (fun q hq => by obtain ⟨d, hd, e⟩ := todoReqs_o hq; rw [e]; exact (F.lab hd).1.ob) hX
      (fun q hq => (hWf q hq).1) hN hRA
  rw [← J, Run_softFree _ _ _ _ hsf', Run_softFree _ _ _ _ hsfm]
  congr 1
  show runFrom w.O (unpM s'.g) ((about v oc lc ++ riders oc rs) ++ (E ++ w.frames)) (A 0) w.st w.store w.trace
      (jmp0 oc) =
    runFrom w.O (unpM gm) (((about v oc (ofSure ⟨nc, laz.sure.lok⟩) ++ todoReqs c v L) ++ riders oc rs) ++
      w.frames) (A 0) w.st w.store w.trace (jmp0 oc)
  -- 1. out of the kids not taken: the code after `+fork`, without `E`
  have hocV : oc < gF.bo ∧ ∀ d ∈ L, oc ≠ d.other c :=
    ⟨by omega, fun d hd e => by have := ((F.lab hd).2 _ (other_mem_news c d)).1; omega⟩
  have s1 : runFrom w.O (unpM s'.g) ((about v oc lc ++ riders oc rs) ++ (E ++ w.frames)) (A 0) w.st w.store
        w.trace (jmp0 oc) =
      runFrom w.O (unpM gF) ((about v oc lc ++ riders oc rs) ++ w.frames) (A 0) w.st w.store w.trace
        (jmp0 oc) := by
    refine runFrom_avoid (rc := s.g.re) c (fun x => x < gF.bo ∧ ∀ d ∈ L, x ≠ d.other c)
      (fun o ho => hfr o ho.1 ho.2) ?_ (fun o b _ hb => hKF o b hb) ?_ ?_ _ _ _ _ hocV hm
    · intro o ho m
      have z : E.filter (·.o == o) = [] := filter_o_nil (fun q hq e => by
        rcases hE q hq with h | ⟨d, hd, h⟩
        · have := ho.1; omega
        · exact ho.2 d hd (e ▸ h))
      rw [List.filter_append, List.filter_append (l₁ := E), z, List.nil_append, ← List.filter_append]
    · intro q hq _ hx
      rcases List.mem_append.1 hq with hq | hq
      · rcases List.mem_append.1 hq with hq | hq
        · have := hlcR q hq _ hx; omega
        · have := ((hriR q hq).2 _ hx).1; omega
      · have := ((hWf q hq).2 _ hx).1; omega
    · intro o b ho hb
      have hT := taken_applyLinks (rc := s.g.re) (B := s.g.bo) c _ (unpM gm) (fun _ => False) hV
        (fun d' hd' => ⟨(hLab' d' hd').1, (hLab' d' hd').2.1⟩) (fun x hx => hx.elim)
        (fun x b _ _ => Or.inl (fun t _ h => h))
      rw [← hcode] at hT
      obtain ⟨rank, hrank⟩ := hokF.acyc
      have htl := unpM_targets hokF rank hrank hb
      have hnotD : ∀ x, (∀ d ∈ L, x ≠ d.other c) →
          ¬ (False ∨ ∃ d' ∈ (L.map fun d => ({ d with p := s.g.re } : LinkD)), x = d'.other c) := by
        intro x hx h
        rcases h with h | ⟨d', hd', h⟩
        · exact h
        · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hd'
          exact hx d hd h
      have hD : ∀ x, ¬ (False ∨ ∃ d' ∈ (L.map fun d => ({ d with p := s.g.re } : LinkD)), x = d'.other c) →
          ∀ d ∈ L, x ≠ d.other c :=
        fun x hx d hd e => hx (Or.inr ⟨_, List.mem_map.2 ⟨d, hd, rfl⟩, e⟩)
      rcases hT o b hb (hnotD o ho.2) with h | ⟨z, o', e, h⟩
      · exact Or.inl (fun t ht => ⟨(htl.2 t ht).1, hD t (h t ht)⟩)
      · refine Or.inr ⟨z, o', e, ⟨?_, hD _ h⟩⟩
        exact (htl.2 _ (by rw [e]; exact finTargets_brz_mem _ c z o')).1
  -- 2. the requests of the copy's entries last
  have eabout : about v oc lc = ⟨oc, ⟨nc, laz.sure.lok⟩, v⟩ :: entries v lc := by rw [about_eq, hsure]
  have eabout' : about v oc (ofSure ⟨nc, laz.sure.lok⟩) = [⟨oc, ⟨nc, laz.sure.lok⟩, v⟩] := by
    rw [about_eq, entries_ofSure]; rfl
  have r2 : ReqEq ((about v oc lc ++ riders oc rs) ++ w.frames)
      ((⟨oc, ⟨nc, laz.sure.lok⟩, v⟩ :: (riders oc rs ++ w.frames)) ++ doneReqs c v L) := by
    have e1 : (about v oc lc ++ riders oc rs) ++ w.frames =
        [⟨oc, ⟨nc, laz.sure.lok⟩, v⟩] ++ (entries v lc ++ (riders oc rs ++ w.frames)) := by
      rw [eabout]; simp [List.append_assoc]
    have e2 : (⟨oc, ⟨nc, laz.sure.lok⟩, v⟩ :: (riders oc rs ++ w.frames)) ++ doneReqs c v L =
        [(⟨oc, ⟨nc, laz.sure.lok⟩, v⟩ : Req)] ++ ((riders oc rs ++ w.frames) ++ doneReqs c v L) := rfl
    rw [e1, e2]
    refine ReqEq.append (ReqEq.refl _) (ReqEq.trans (ReqEq.append
      (reqEq_of_perm (hents v) (entries_pairwise hGc.nodup v).2) (ReqEq.refl _)) (ReqEq.swap ?_))
    intro q hq e he r hr hr'
    have := hdoneR q hq r hr
    have := (hTR e he r hr').1
    omega
  -- 3. across the links
  have hZ : ∀ q ∈ (⟨oc, ⟨nc, laz.sure.lok⟩, v⟩ :: (riders oc rs ++ w.frames) : List Req),
      (q.o < s.g.bo ∨ (HoonMap.get (unpM gm) q.o).isSome = true) ∧ s.g.re ∉ flattenNeed q.sur.ned := by
    intro q hq
    rcases List.mem_cons.1 hq with e | hq
    · rw [e]
      exact ⟨Or.inr (by show (HoonMap.get (unpM gm) oc).isSome = true; rw [hb]; rfl),
        fun h => by have := (hnr _ h).1; omega⟩
    · refine ⟨?_, fun h => by have := (hTR q hq _ h).1; omega⟩
      rcases List.mem_append.1 hq with hq | hq
      · rcases (hriR q hq).1 with e | e
        · exact Or.inr (by rw [e, hb]; rfl)
        · exact Or.inl e
      · exact Or.inl (hWf q hq).1
  have hndT : (regsOf (todoReqs c v L)).Nodup := by
    rw [regsOf_todo, (perm_flatMap_append _ _ L).nodup_iff]
    refine List.nodup_append.2 ⟨List.Nodup.sublist (sublist_flatMap L (fun d _ => hcopS d)) hS.nodup, ?_, ?_⟩
    · have hp : (regsOf (entries v laz)).Perm (L.flatMap fun d => flattenNeed d.ned) := by
        have := (F.ents v).old.flatMap_right (fun q : Req => flattenNeed q.sur.ned)
        unfold oldReqs at this
        rw [List.flatMap_map] at this
        exact this
      rw [← hp.nodup_iff]
      exact (entries_pairwise hG.nodup v).1
    · intro a ha b hb' e
      subst e
      obtain ⟨d, hd, h1⟩ := List.mem_flatMap.1 ha
      obtain ⟨d', hd', h2⟩ := List.mem_flatMap.1 hb'
      have := hcopR d hd a h1
      have := (hnedR d' hd' a h2).2
      omega
  have hrcT : s.g.re ∉ regsOf (todoReqs c v L) := by
    intro h
    obtain ⟨q, hq, hx⟩ := List.mem_flatMap.1 h
    obtain ⟨d, hd, e | e⟩ := mem_todoReqs hq
    · rw [e] at hx; have := hcopR d hd _ hx; omega
    · rw [e] at hx; have := (hnedR d hd _ hx).2; omega
  obtain ⟨rkm, hrkm⟩ := hokm.acyc
  have s3 := runFrom_links (rc := s.g.re) (B := s.g.bo) (O := w.O) (scry := A 0) v c
    (L.map fun d => ({ d with p := s.g.re } : LinkD)) (unpM gm)
    (⟨oc, ⟨nc, laz.sure.lok⟩, v⟩ :: (riders oc rs ++ w.frames)) hV
    ⟨rkm, fun o b hb t ht => ((unpM_targets hokm rkm hrkm hb).2 t ht).2⟩ hKm hLab' hZ
    (by rw [todoReqs_ren]; exact hndT) (by rw [todoReqs_ren]; exact hrcT) (jmp0 oc) w.st w.store w.trace
    (Or.inr (by show (HoonMap.get (unpM gm) oc).isSome = true; rw [hb]; rfl)) hm
  rw [todoReqs_ren, doneReqs_ren, ← hcode] at s3
  -- 4. the requests of the links after the copy's
  have r4 : ReqEq ((⟨oc, ⟨nc, laz.sure.lok⟩, v⟩ :: (riders oc rs ++ w.frames)) ++ todoReqs c v L)
      (((about v oc (ofSure ⟨nc, laz.sure.lok⟩) ++ todoReqs c v L) ++ riders oc rs) ++ w.frames) := by
    have e1 : (⟨oc, ⟨nc, laz.sure.lok⟩, v⟩ :: (riders oc rs ++ w.frames)) ++ todoReqs c v L =
        [(⟨oc, ⟨nc, laz.sure.lok⟩, v⟩ : Req)] ++ ((riders oc rs ++ w.frames) ++ todoReqs c v L) := rfl
    have e2 : ((about v oc (ofSure ⟨nc, laz.sure.lok⟩) ++ todoReqs c v L) ++ riders oc rs) ++ w.frames =
        [(⟨oc, ⟨nc, laz.sure.lok⟩, v⟩ : Req)] ++ (todoReqs c v L ++ (riders oc rs ++ w.frames)) := by
      rw [eabout']; simp [List.append_assoc]
    rw [e1, e2]
    refine ReqEq.append (ReqEq.refl _) (ReqEq.swap ?_)
    intro q hq e he r hr hr'
    obtain ⟨hlt, hnl⟩ := hTR q hq r hr
    obtain ⟨d, hd, e' | e'⟩ := mem_todoReqs he
    · rw [e'] at hr'; have := hcopR d hd r hr'; omega
    · rw [e'] at hr'; exact hnl (hnedR d hd r hr').1
  rw [s1, runFrom_reqEq _ r2, ← s3]
  exact runFrom_reqEq _ r4 _ _ _ _

/-- **The law of `+fork` for `Run`, the yes side**: `rc` holds `0`.  The state `s'` has the open code of the state
after `+fork` except at the blocks of the entries of the no copy and at later blocks (what a call toward the no
copy changes), and `E` are requests at those.  The run of `s'` from the block of the yes copy under its requests
is the run of `s` from the goal's target under the requests of the goal's need. -/
theorem ForkedL.run0 (F : ForkedL s gF laz th l0 l1 n0 n1 gm L) (hsf : softFree s = true) (hok : StOK s)
    (hG : GoalN s laz th) {s' : GenSf TM} (hsf' : softFree s' = true)
    (hfr : ∀ o, o < gF.bo → (∀ q ∈ entries (A 0) l1, q.o ≠ o) →
      HoonMap.get (unpM s'.g) o = HoonMap.get (unpM gF) o)
    (w : World σ) (E : List Req) (hE : ∀ q ∈ E, gF.bo ≤ q.o ∨ ∃ e ∈ entries (A 0) l1, e.o = q.o)
    (v : Noun) (rs : List (Lazy LS × Noun))
    (hWf : ∀ q ∈ w.frames, q.o < s.g.bo ∧ ∀ r ∈ flattenNeed q.sur.ned, r < s.g.re ∧ r ∉ lazyRegs laz)
    (hN : NeedsOK s (rs.map (·.1))) (hRA : RidersApart ((laz, A 0) :: rs))
    (hm : HoonMap.get w.store s.g.re = some (some (A 0))) :
    Run { w with frames := E ++ w.frames } s' (jmp0 s.g.bo) (about v s.g.bo l0 ++ riders s.g.bo rs) =
      Run w s th (about v th.there laz ++ riders th.there rs) := by
  have hoth : ∀ d : LinkD, d.other (A 0) = d.k1 := fun d => by simp [LinkD.other]
  have hmem : ∀ q, q ∈ entries (A 0) l1 → ∃ d ∈ L, q.o = d.k1 := fun q hq => by
    obtain ⟨d, hd, e⟩ := List.mem_map.1 ((F.ents (A 0)).new1.mem_iff.1 hq)
    exact ⟨d, hd, by rw [← e]⟩
  refine F.run_side hsf hok hG (A 0) l0 n0 s.g.bo F.sure0
    (fun v => by simpa [doneReqs, LinkD.kid, LinkD.cop] using (F.ents v).new0) F.forked.sh0 F.forked.nd0
    (fun x hx => ⟨F.above x (Or.inl hx), (F.forked.fresh x (Or.inl hx)).2⟩) (Or.inl rfl) F.forked.b0 hsf'
    (fun o ho hd => hfr o ho (fun q hq e => ?_)) w E (fun q hq => (hE q hq).imp id ?_) v rs hWf hN hRA hm
  · obtain ⟨d, hdL, e'⟩ := hmem q hq
    exact hd d hdL (by rw [hoth, ← e, e'])
  · rintro ⟨e, he, heo⟩
    obtain ⟨d, hdL, e'⟩ := hmem e he
    exact ⟨d, hdL, by rw [hoth, ← heo, e']⟩

/-- **The law of `+fork` for `Run`, the no side**: `rc` holds a noun that is not `0`.  The state `s'` has the open
code of the state after `+fork` except at the blocks of the entries of the yes copy and at later blocks, and `E`
are requests at those.  The run of `s'` from the block of the no copy under its requests is the run of `s` from
the goal's target under the requests of the goal's need. -/
theorem ForkedL.run1 (F : ForkedL s gF laz th l0 l1 n0 n1 gm L) (hsf : softFree s = true) (hok : StOK s)
    (hG : GoalN s laz th) {s' : GenSf TM} (hsf' : softFree s' = true)
    (hfr : ∀ o, o < gF.bo → (∀ q ∈ entries (A 0) l0, q.o ≠ o) →
      HoonMap.get (unpM s'.g) o = HoonMap.get (unpM gF) o)
    (w : World σ) (E : List Req) (hE : ∀ q ∈ E, gF.bo ≤ q.o ∨ ∃ e ∈ entries (A 0) l0, e.o = q.o)
    (v : Noun) (rs : List (Lazy LS × Noun))
    (hWf : ∀ q ∈ w.frames, q.o < s.g.bo ∧ ∀ r ∈ flattenNeed q.sur.ned, r < s.g.re ∧ r ∉ lazyRegs laz)
    (hN : NeedsOK s (rs.map (·.1))) (hRA : RidersApart ((laz, A 0) :: rs))
    (c : Noun) (hc : c ≠ A 0) (hm : HoonMap.get w.store s.g.re = some (some c)) :
    Run { w with frames := E ++ w.frames } s' (jmp0 (s.g.bo + 1)) (about v (s.g.bo + 1) l1 ++
        riders (s.g.bo + 1) rs) =
      Run w s th (about v th.there laz ++ riders th.there rs) := by
  have hoth : ∀ d : LinkD, d.other c = d.k0 := fun d => by simp [LinkD.other, hc]
  have hmem : ∀ q, q ∈ entries (A 0) l0 → ∃ d ∈ L, q.o = d.k0 := fun q hq => by
    obtain ⟨d, hd, e⟩ := List.mem_map.1 ((F.ents (A 0)).new0.mem_iff.1 hq)
    exact ⟨d, hd, by rw [← e]⟩
  refine F.run_side hsf hok hG c l1 n1 (s.g.bo + 1) F.sure1
    (fun v => by simpa [doneReqs, LinkD.kid, LinkD.cop, hc] using (F.ents v).new1) F.forked.sh1 F.forked.nd1
    (fun x hx => ⟨F.above x (Or.inr hx), (F.forked.fresh x (Or.inr hx)).2⟩) (Or.inr rfl) F.forked.b1 hsf'
    (fun o ho hd => hfr o ho (fun q hq e => ?_)) w E (fun q hq => (hE q hq).imp id ?_) v rs hWf hN hRA hm
  · obtain ⟨d, hdL, e'⟩ := hmem q hq
    exact hd d hdL (by rw [hoth, ← e, e'])
  · rintro ⟨e, he, heo⟩
    obtain ⟨d, hdL, e'⟩ := hmem e he
    exact ⟨d, hdL, by rw [hoth, ← heo, e']⟩

end law

end Formalization.SkaModel.RunSpec
