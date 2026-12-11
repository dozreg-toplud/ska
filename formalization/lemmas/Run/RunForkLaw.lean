import lemmas.Run.RunLinks

/-! # The law of `+fork` on the state (track RN1, 2026-12-11)

`+fork` (Hoon line 6087; the model is `forkL` with `forkLoop`, `forkForks`, `forkBonds`) forks the goal's lazy
need on a register `rc`.  This file states what its spin over the fork and bond entries leaves, as a list of links
(`lemmas/Run/RunLinks.lean`) in the order they are made, and proves it by the recursion of the model.

1. The steps of the model on the state: `+copy-tag`, `+proxy`, `+emit`, `+insert-hop`, `+fork-sure`.
2. Labels below a bound; puts under links.
3. `Spun rc B g g' L`: what the spin leaves, from `g` to `g'`, with the links `L`.  `Spun.trans` (one spin after
   another), `Spun.rebase` (a spin seen from a state before blocks were put at other labels), `Spun.snoc` (one
   more link).
4. The spin over one bond entry (`spun_bond`).
5. The spin over one fork entry (`spun_fork`).
6. `+fork-sure` on the state (`SureF`) and the recursion of the model: `forkLoop_spun`, `forkForks_spun`,
   `forkBonds_spun`, with the requests of the links as the entries of the need and of its two copies (`Ents`).
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. The steps of the model on the state -/

theorem copyTag_some {frm : Nat} {tos : List Nat} {g g' : Gen TM} (hd : g.drop = false)
    (h : copyTag frm tos g = some ((), g')) :
    ∃ t, HoonMap.get g.tags frm = some t ∧
      g' = { g with tags := tos.foldl (fun m o => HoonMap.put m o t) g.tags } := by
  obtain ⟨re, bo, id, drop, blocks, tags, cond⟩ := g
  simp only at hd
  subst hd
  unfold copyTag at h
  simp only [Bool.false_eq_true, if_false] at h
  cases e : HoonMap.get tags frm with
  | none => rw [e] at h; cases h
  | some t =>
    rw [e] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and] at h
    exact ⟨t, rfl, h.symm⟩

theorem proxy_some {r o p : Nat} {g g' : Gen TM} (hd : g.drop = false) (h : proxy r o g = some (p, g')) :
    p = g.re ∧ ∃ t, HoonMap.get g.tags o = some t ∧
      g' = { g with re := g.re + 1, cond := HoonMap.put g.cond g.re (r, t) } := by
  obtain ⟨re, bo, id, drop, blocks, tags, cond⟩ := g
  simp only at hd
  subst hd
  unfold proxy at h
  simp only [Bool.false_eq_true, if_false] at h
  cases e : HoonMap.get tags o with
  | none => rw [e] at h; cases h
  | some t =>
    rw [e] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨h.1.symm, t, rfl, h.2.symm⟩

theorem emit_some {b : Blob} {g g' : Gen TM} {o : Nat} (hd : g.drop = false) (h : emit b g = some (o, g')) :
    o = g.bo ∧ g' = { g with bo := g.bo + 1, blocks := HoonMap.put g.blocks g.bo b } := by
  have h' : some (g.bo, ({ g with bo := g.bo + 1, blocks := HoonMap.put g.blocks g.bo b } : Gen TM)) =
      some (o, g') := by
    rw [← h]
    simp [emit, oo, emir, bind, StateT.bind, pure, StateT.pure, hd]
  cases h'
  exact ⟨rfl, rfl⟩

theorem oo_some {g g' : Gen TM} {o : Nat} (h : (oo : CM TM Nat) g = some (o, g')) :
    o = g.bo ∧ g' = { g with bo := g.bo + 1 } := by
  have h' : some (g.bo, ({ g with bo := g.bo + 1 } : Gen TM)) = some (o, g') := h
  cases h'
  exact ⟨rfl, rfl⟩

theorem insertHop_some {a o1 o2 : Nat} {g g' : Gen TM} (hd : g.drop = false)
    (h : insertHop a o1 o2 g = some ((), g')) :
    ∃ body fin, HoonMap.get g.blocks a = some ⟨[], body, fin⟩ ∧
      g' = { g with blocks := (HoonMap.put (HoonMap.put g.blocks o2 ⟨[], body, fin⟩) a
        ⟨[], [], Termin.hop ⟨[], o1⟩⟩) } := by
  obtain ⟨re, bo, id, drop, blocks, tags, cond⟩ := g
  simp only at hd
  subst hd
  unfold insertHop at h
  simp only [Bool.false_eq_true, if_false] at h
  cases e : HoonMap.get blocks a with
  | none => rw [e] at h; cases h
  | some b =>
    rw [e] at h
    obtain ⟨par, body, fin⟩ := b
    simp only [Option.bind_some] at h
    cases fin with
    | hop t =>
      simp only at h
      by_cases hp : par = []
      · subst hp
        simp only [ne_eq, not_true_eq_false, if_false, Option.some.injEq, Prod.mk.injEq, true_and] at h
        exact ⟨body, Termin.hop t, rfl, h.symm⟩
      · simp only [ne_eq, hp, not_false_eq_true, if_true] at h
        cases h
    | _ => cases h

theorem forkSure_some {sur : Sure LS} {o o0 o1 : Nat} {g g' : Gen TM} {s0 s1 : Sure LS} (hd : g.drop = false)
    (h : forkSure sur o o0 o1 g = some ((s0, s1), g')) :
    ∃ n0 n1, s0 = ⟨n0, sur.lok⟩ ∧ s1 = ⟨n1, sur.lok⟩ ∧ g.re ≤ g'.re ∧
      g' = { g with re := g'.re, bo := g.bo + 1, blocks := (HoonMap.put (HoonMap.put (HoonMap.put g.blocks
        g.bo ⟨flattenNeed sur.ned, [], Termin.hop ⟨[], o⟩⟩) o0
        ⟨[], [], Termin.hop ⟨(flattenNeed n0).map some, g.bo⟩⟩) o1
        ⟨[], [], Termin.hop ⟨(flattenNeed n1).map some, g.bo⟩⟩) } ∧
      Shape n0 sur.ned ∧ Shape n1 sur.ned ∧ (flattenNeed n0).Nodup ∧ (flattenNeed n1).Nodup ∧
      (∀ x ∈ flattenNeed n0, x ∉ flattenNeed n1) ∧
      ∀ x, x ∈ flattenNeed n0 ∨ x ∈ flattenNeed n1 → g.re ≤ x ∧ x < g'.re := by
  unfold forkSure at h
  obtain ⟨⟨n0, n1⟩, g1, a1, a2⟩ := bindC_some h
  have a2' : some (((⟨n0, sur.lok⟩ : Sure LS), (⟨n1, sur.lok⟩ : Sure LS)), g1) = some ((s0, s1), g') := a2
  cases a2'
  unfold forkNeed at a1
  obtain ⟨⟨m0, m1⟩, g2, b1, b2⟩ := bindC_some a1
  obtain ⟨hg2, hre2, sh0, sh1, nd0, nd1, hap, hfresh⟩ := forkNeedGo_sem _ _ _ _ _ b1
  have hdr2 : g2.drop = false := by rw [hg2]; exact hd
  have b2' : some ((m0, m1), ({ g2 with bo := g2.bo + 1, blocks := (HoonMap.put (HoonMap.put (HoonMap.put g2.blocks
      g2.bo ⟨flattenNeed sur.ned, [], Termin.hop (jmp0 o)⟩) o0
      ⟨[], [], Termin.hop ⟨(flattenNeed m0).map some, g2.bo⟩⟩) o1
      ⟨[], [], Termin.hop ⟨(flattenNeed m1).map some, g2.bo⟩⟩) } : Gen TM)) = some ((n0, n1), g') := by
    rw [← b2]
    simp [emit, oo, emir, bind, StateT.bind, pure, StateT.pure, hdr2]
  cases b2'
  refine ⟨n0, n1, rfl, rfl, hre2, ?_, sh0, sh1, nd0, nd1, hap, hfresh⟩
  have e3 : ({ g2 with bo := g2.bo + 1, blocks := (HoonMap.put (HoonMap.put (HoonMap.put g2.blocks
      g2.bo ⟨flattenNeed sur.ned, [], Termin.hop (jmp0 o)⟩) o0
      ⟨[], [], Termin.hop ⟨(flattenNeed n0).map some, g2.bo⟩⟩) o1
      ⟨[], [], Termin.hop ⟨(flattenNeed n1).map some, g2.bo⟩⟩) } : Gen TM) =
      { g with re := g2.re, bo := g.bo + 1, blocks := (HoonMap.put (HoonMap.put (HoonMap.put g.blocks
      g.bo ⟨flattenNeed sur.ned, [], Termin.hop (jmp0 o)⟩) o0
      ⟨[], [], Termin.hop ⟨(flattenNeed n0).map some, g.bo⟩⟩) o1
      ⟨[], [], Termin.hop ⟨(flattenNeed n1).map some, g.bo⟩⟩) } := by
    conv => lhs; rw [hg2]
  rw [e3]
  rfl

/-! ## 2. Labels below a bound; puts under links -/

/-- Every label and every jump target of the code is below `n`. -/
def Below (n : Nat) (bl : TM Blob) : Prop :=
  ∀ o b, HoonMap.get bl o = some b → o < n ∧ ∀ t ∈ finTargets b.fin, t < n

theorem Below.fresh {n : Nat} {bl : TM Blob} (h : Below n bl) {x : Nat} (hx : n ≤ x) : Fresh bl x := by
  refine ⟨?_, fun o b hb ht => ?_⟩
  · cases e : HoonMap.get bl x with
    | none => rfl
    | some b => have := (h x b e).1; omega
  · have := (h o b hb).2 x ht; omega

theorem Below.mono {n n' : Nat} {bl : TM Blob} (h : Below n bl) (hn : n ≤ n') : Below n' bl := fun o b hb =>
  ⟨by have := (h o b hb).1; omega, fun t ht => by have := (h o b hb).2 t ht; omega⟩

/-- A label not used before the links, and none of theirs, is not used after them. -/
theorem fresh_applyLinks {B : Nat} {x : Nat} : ∀ (L : List LinkD) (bl : TM Blob), Fresh bl x → Valid bl L →
    (∀ d ∈ L, d.Lab B ∧ x ≠ d.ob ∧ x ∉ d.news) → Fresh (applyLinks bl L) x
  | [], _, h, _, _ => h
  | d :: L, bl, h, hV, hL => by
    obtain ⟨⟨body, fin, hob⟩, _, hV'⟩ := hV
    obtain ⟨hl, ho, hn⟩ := hL d (by simp)
    exact fresh_applyLinks L _ (fresh_applyLink hob hl h hn ho) hV' (fun d' hd' => hL d' (by simp [hd']))

/-- The linked code is below a bound that holds the code before and the labels of the links. -/
theorem below_applyLinks {B n : Nat} : ∀ (L : List LinkD) (bl : TM Blob), Below n bl → Valid bl L →
    (∀ d ∈ L, d.Lab B ∧ ∀ x ∈ d.news, x < n) → Below n (applyLinks bl L)
  | [], _, h, _, _ => h
  | d :: L, bl, h, hV, hL => by
    obtain ⟨⟨body, fin, hob⟩, _, hV'⟩ := hV
    obtain ⟨hl, hn⟩ := hL d (by simp)
    refine below_applyLinks L _ ?_ hV' (fun d' hd' => hL d' (by simp [hd']))
    have hn' := hn
    simp only [LinkD.news, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hn'
    obtain ⟨n1, n2, n3, n4, n5⟩ := hn'
    have hbb := h _ _ hob
    intro o bo hbo
    rcases applyLink_cases hob hl hbo with ⟨_, _, h3⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h o bo h3
    · exact ⟨hbb.1, by simp [finTargets]; exact n4⟩
    · exact ⟨n5, hbb.2⟩
    · exact ⟨n4, by simp [finTargets]; exact ⟨n2, n3⟩⟩
    · exact ⟨n3, by simp [finTargets]; exact n1⟩
    · exact ⟨n2, by simp [finTargets]; exact n1⟩
    · exact ⟨n1, by simp [finTargets]; exact n5⟩

theorem fresh_unput {bl : TM Blob} {k x : Nat} {v : Blob} (hk : HoonMap.get bl k = none)
    (h : Fresh (HoonMap.put bl k v) x) : Fresh bl x := by
  refine ⟨?_, fun o b hb ht => ?_⟩
  · have h1 := h.1
    rw [HoonMap.get_put] at h1
    split at h1
    · cases h1
    · exact h1
  · have ho : o ≠ k := fun e => by rw [e, hk] at hb; cases hb
    exact h.2 o b (by rw [HoonMap.get_put, if_neg ho]; exact hb) ht

/-- Links that are valid on a code with one more block, at a label that they do not touch and that was not a
block, are valid without it. -/
theorem valid_unput {k : Nat} {v : Blob} : ∀ (L : List LinkD) (bl : TM Blob), HoonMap.get bl k = none →
    (∀ d ∈ L, k ≠ d.ob ∧ k ∉ d.news) → Valid (HoonMap.put bl k v) L → Valid bl L
  | [], _, _, _, _ => trivial
  | d :: L, bl, hk, hL, hV => by
    obtain ⟨hko, hkn⟩ := hL d (by simp)
    obtain ⟨⟨body, fin, hob⟩, hF, hV'⟩ := hV
    rw [HoonMap.get_put, if_neg (Ne.symm hko)] at hob
    refine ⟨⟨body, fin, hob⟩, fun x hx => fresh_unput hk (hF x hx), ?_⟩
    rw [applyLink_put hko hkn] at hV'
    refine valid_unput L _ ?_ (fun d' hd' => hL d' (by simp [hd'])) hV'
    have hkn' := hkn
    simp only [LinkD.news, List.mem_cons, List.not_mem_nil, or_false, not_or] at hkn'
    rw [get_applyLink hob, if_neg hko, if_neg hkn'.2.2.2.2, if_neg hkn'.2.2.2.1, if_neg hkn'.2.2.1,
      if_neg hkn'.2.1, if_neg hkn'.1]
    exact hk

/-! ## 3. What the spin leaves -/

/-- The registers a link makes: the proxy and the registers of the two copies. -/
def LinkD.fresh (d : LinkD) : List Nat := d.p :: (flattenNeed d.n0 ++ flattenNeed d.n1)

/-- **What the spin of `+fork` leaves**, from the state `g` to `g'`, with the links `L` in the order they are
made, on the register `rc`, for entries at blocks below `B`.  The blocks after are the linked code.  The labels
and the registers of the links are new, and no register is made twice.  A new proxy is the proxy of a link, reads
`rc`, and has the tag of the block of the entry; the two kids of a link have that tag too.  `id-gen` stays, and a
new tag is at a new label and is a tag of before. -/
structure Spun (rc B : Nat) (g g' : Gen TM) (L : List LinkD) : Prop where
  drop : g'.drop = false
  bo_le : g.bo ≤ g'.bo
  re_le : g.re ≤ g'.re
  blocks : g'.blocks = applyLinks g.blocks L
  valid : Valid g.blocks L
  lab : ∀ d ∈ L, d.Lab B ∧ ∀ x ∈ d.news, g.bo ≤ x ∧ x < g'.bo
  shape : ∀ d ∈ L, Shape d.n0 d.ned ∧ Shape d.n1 d.ned
  regs : ∀ d ∈ L, ∀ x ∈ d.fresh, g.re ≤ x ∧ x < g'.re
  nodup : (L.flatMap LinkD.fresh).Nodup
  cond_old : ∀ k, k < g.re → HoonMap.get g'.cond k = HoonMap.get g.cond k
  cond_new : ∀ k e, HoonMap.get g'.cond k = some e → HoonMap.get g.cond k = some e ∨
    ∃ d ∈ L, d.p = k ∧ e.1 = rc ∧ HoonMap.get g.tags d.ob = some e.2
  cond_p : ∀ d ∈ L, ∃ t, HoonMap.get g'.cond d.p = some (rc, t)
  tags_old : ∀ o, o < g.bo → HoonMap.get g'.tags o = HoonMap.get g.tags o
  tags_kid : ∀ d ∈ L, ∃ t, HoonMap.get g.tags d.ob = some t ∧ HoonMap.get g'.tags d.k0 = some t ∧
    HoonMap.get g'.tags d.k1 = some t
  id_eq : g'.id = g.id
  tags_new : ∀ o t, HoonMap.get g'.tags o = some t →
    HoonMap.get g.tags o = some t ∨ (g.bo ≤ o ∧ o < g'.bo ∧ ∃ o', HoonMap.get g.tags o' = some t)

theorem Spun.refl (rc B : Nat) (g : Gen TM) (hd : g.drop = false) : Spun rc B g g [] :=
  ⟨hd, Nat.le_refl _, Nat.le_refl _, rfl, trivial, fun _ h => (by cases h), fun _ h => (by cases h),
    fun _ h => (by cases h), List.nodup_nil, fun _ _ => rfl, fun _ _ h => Or.inl h, fun _ h => (by cases h),
    fun _ _ => rfl, fun _ h => (by cases h), rfl, fun _ _ h => Or.inl h⟩

/-- One spin after another. -/
theorem Spun.trans {rc B : Nat} {g g1 g2 : Gen TM} {L1 L2 : List LinkD} (hB : B ≤ g.bo) (h1 : Spun rc B g g1 L1)
    (h2 : Spun rc B g1 g2 L2) : Spun rc B g g2 (L1 ++ L2) := by
  have hb1 := h1.bo_le
  have hb2 := h2.bo_le
  have hr1 := h1.re_le
  have hr2 := h2.re_le
  have hob2 : ∀ d ∈ L2, d.ob < g.bo := fun d hd => by have := (h2.lab d hd).1.ob; omega
  refine ⟨h2.drop, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [h2.id_eq, h1.id_eq],
    fun o t ht => ?_⟩
  rotate_right
  · rcases h2.tags_new o t ht with h | ⟨a, b, o', ho'⟩
    · rcases h1.tags_new o t h with h | ⟨a, b, c⟩
      · exact Or.inl h
      · exact Or.inr ⟨a, by omega, c⟩
    · rcases h1.tags_new o' t ho' with h | ⟨_, _, c⟩
      · exact Or.inr ⟨by omega, b, o', h⟩
      · exact Or.inr ⟨by omega, b, c⟩
  · rw [h2.blocks, h1.blocks, applyLinks_append]
  · exact Valid.append h1.valid (by rw [← h1.blocks]; exact h2.valid)
  · intro d hd
    rcases List.mem_append.1 hd with hd | hd
    · exact ⟨(h1.lab d hd).1, fun x hx => by have := (h1.lab d hd).2 x hx; omega⟩
    · exact ⟨(h2.lab d hd).1, fun x hx => by have := (h2.lab d hd).2 x hx; omega⟩
  · intro d hd
    rcases List.mem_append.1 hd with hd | hd
    · exact h1.shape d hd
    · exact h2.shape d hd
  · intro d hd x hx
    rcases List.mem_append.1 hd with hd | hd
    · have := h1.regs d hd x hx; omega
    · have := h2.regs d hd x hx; omega
  · rw [List.flatMap_append]
    refine List.nodup_append.2 ⟨h1.nodup, h2.nodup, fun a ha b hb e => ?_⟩
    obtain ⟨d1, hd1, ha'⟩ := List.mem_flatMap.1 ha
    obtain ⟨d2, hd2, hb'⟩ := List.mem_flatMap.1 hb
    have := h1.regs d1 hd1 a ha'
    have := h2.regs d2 hd2 b hb'
    omega
  · intro k hk
    rw [h2.cond_old k (by omega), h1.cond_old k hk]
  · intro k e hk
    rcases h2.cond_new k e hk with h | ⟨d, hd, hp, he, ht⟩
    · rcases h1.cond_new k e h with h | ⟨d, hd, hp, he, ht⟩
      · exact Or.inl h
      · exact Or.inr ⟨d, List.mem_append_left _ hd, hp, he, ht⟩
    · refine Or.inr ⟨d, List.mem_append_right _ hd, hp, he, ?_⟩
      rw [← h1.tags_old d.ob (hob2 d hd)]
      exact ht
  · intro d hd
    rcases List.mem_append.1 hd with hd | hd
    · obtain ⟨t, ht⟩ := h1.cond_p d hd
      exact ⟨t, by rw [h2.cond_old d.p (h1.regs d hd d.p (by simp [LinkD.fresh])).2]; exact ht⟩
    · exact h2.cond_p d hd
  · intro o ho
    rw [h2.tags_old o (by omega), h1.tags_old o ho]
  · intro d hd
    rcases List.mem_append.1 hd with hd | hd
    · obtain ⟨t, a, b, c⟩ := h1.tags_kid d hd
      have hk := (h1.lab d hd).2
      refine ⟨t, a, ?_, ?_⟩
      · rw [h2.tags_old d.k0 (hk d.k0 (by simp [LinkD.news])).2]; exact b
      · rw [h2.tags_old d.k1 (hk d.k1 (by simp [LinkD.news])).2]; exact c
    · obtain ⟨t, a, b, c⟩ := h2.tags_kid d hd
      exact ⟨t, by rw [← h1.tags_old d.ob (hob2 d hd)]; exact a, b, c⟩

/-- A spin from `gm` seen from a state `g` before it: the same proxies, the same tags below `bo-gen`, smaller
counters, and blocks on which the links are valid.  The state after is taken with the links on the blocks of
`g`. -/
theorem Spun.rebase {rc B : Nat} {g gm gB : Gen TM} {L : List LinkD} (h : Spun rc B gm gB L) (hB : B ≤ g.bo)
    (hbo : g.bo ≤ gm.bo) (hre : g.re ≤ gm.re) (hcond : gm.cond = g.cond)
    (htags : ∀ o, o < g.bo → HoonMap.get gm.tags o = HoonMap.get g.tags o) (hid : gm.id = g.id)
    (htn : ∀ o t, HoonMap.get gm.tags o = some t →
      HoonMap.get g.tags o = some t ∨ (g.bo ≤ o ∧ o < gm.bo ∧ ∃ o', HoonMap.get g.tags o' = some t))
    (hV : Valid g.blocks L) :
    Spun rc B g { gB with blocks := applyLinks g.blocks L } L := by
  have hb := h.bo_le
  have hr := h.re_le
  have hob : ∀ d ∈ L, d.ob < g.bo := fun d hd => by have := (h.lab d hd).1.ob; omega
  refine ⟨h.drop, by show g.bo ≤ gB.bo; omega, by show g.re ≤ gB.re; omega, rfl, hV, ?_, h.shape, ?_, h.nodup, ?_,
    ?_, h.cond_p, ?_, ?_, by show gB.id = g.id; rw [h.id_eq, hid], fun o t ht => ?_⟩
  rotate_right
  · have ht' : HoonMap.get gB.tags o = some t := ht
    show HoonMap.get g.tags o = some t ∨ (g.bo ≤ o ∧ o < gB.bo ∧ ∃ o', HoonMap.get g.tags o' = some t)
    rcases h.tags_new o t ht' with h1 | ⟨a, b, o', ho'⟩
    · rcases htn o t h1 with h2 | ⟨a, b, c⟩
      · exact Or.inl h2
      · exact Or.inr ⟨a, by omega, c⟩
    · rcases htn o' t ho' with h2 | ⟨_, _, c⟩
      · exact Or.inr ⟨by omega, b, o', h2⟩
      · exact Or.inr ⟨by omega, b, c⟩
  · intro d hd
    exact ⟨(h.lab d hd).1, fun x hx => by have := (h.lab d hd).2 x hx; exact ⟨by omega, this.2⟩⟩
  · intro d hd x hx
    have := h.regs d hd x hx
    exact ⟨by omega, this.2⟩
  · intro k hk
    show HoonMap.get gB.cond k = _
    rw [h.cond_old k (by omega), hcond]
  · intro k e hk
    rcases h.cond_new k e hk with h1 | ⟨d, hd, hp, he, ht⟩
    · exact Or.inl (by rw [← hcond]; exact h1)
    · exact Or.inr ⟨d, hd, hp, he, by rw [← htags d.ob (hob d hd)]; exact ht⟩
  · intro o ho
    show HoonMap.get gB.tags o = _
    rw [h.tags_old o (by omega), htags o ho]
  · intro d hd
    obtain ⟨t, a, b, c⟩ := h.tags_kid d hd
    exact ⟨t, by rw [← htags d.ob (hob d hd)]; exact a, b, c⟩

/-- One more link after a spin: the state `g'` has the blocks of `gX` with the link `d`, whose labels and
registers are new and not those of the links before, the proxy of `d` in `cond` with the tag of its block, and the
tags of `gX`, where the kids of `d` have that tag. -/
theorem Spun.snoc {rc B : Nat} {g gX g' : Gen TM} {L : List LinkD} (d : LinkD) {t : List Nat}
    {body : List Pole} {fin : Termin} (hB : B ≤ g.bo) (h : Spun rc B g gX L)
    (hdrop : g'.drop = false) (hbo : gX.bo ≤ g'.bo) (hre : gX.re ≤ g'.re)
    (hbl : g'.blocks = applyLink gX.blocks d)
    (hob : HoonMap.get gX.blocks d.ob = some ⟨[], body, fin⟩)
    (hlab : d.Lab B) (hnews : ∀ x ∈ d.news, g.bo ≤ x ∧ x < g'.bo) (hfresh : ∀ x ∈ d.news, Fresh gX.blocks x)
    (hsh : Shape d.n0 d.ned ∧ Shape d.n1 d.ned)
    (hregs : ∀ x ∈ d.fresh, g.re ≤ x ∧ x < g'.re) (hnd : d.fresh.Nodup)
    (hapart : ∀ x ∈ d.fresh, ∀ d' ∈ L, x ∉ d'.fresh) (hp : gX.re ≤ d.p)
    (hcond : g'.cond = HoonMap.put gX.cond d.p (rc, t))
    (htag : HoonMap.get g.tags d.ob = some t) (htags : g'.tags = gX.tags)
    (hk0 : HoonMap.get gX.tags d.k0 = some t) (hk1 : HoonMap.get gX.tags d.k1 = some t)
    (hid : g'.id = gX.id) :
    Spun rc B g g' (L ++ [d]) := by
  have hb := h.bo_le
  have hr := h.re_le
  refine ⟨hdrop, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [hid, h.id_eq],
    fun o t' ht => ?_⟩
  rotate_right
  · rw [htags] at ht
    rcases h.tags_new o t' ht with h1 | ⟨a, b, c⟩
    · exact Or.inl h1
    · exact Or.inr ⟨a, by omega, c⟩
  · rw [hbl, h.blocks, applyLinks_append]; rfl
  · refine Valid.append h.valid ?_
    rw [← h.blocks]
    exact ⟨⟨body, fin, hob⟩, hfresh, trivial⟩
  · intro d' hd'
    rcases List.mem_append.1 hd' with hd' | hd'
    · exact ⟨(h.lab d' hd').1, fun x hx => by have := (h.lab d' hd').2 x hx; omega⟩
    · simp only [List.mem_singleton] at hd'; subst hd'; exact ⟨hlab, hnews⟩
  · intro d' hd'
    rcases List.mem_append.1 hd' with hd' | hd'
    · exact h.shape d' hd'
    · simp only [List.mem_singleton] at hd'; subst hd'; exact hsh
  · intro d' hd' x hx
    rcases List.mem_append.1 hd' with hd' | hd'
    · have := h.regs d' hd' x hx; omega
    · simp only [List.mem_singleton] at hd'; subst hd'; exact hregs x hx
  · rw [List.flatMap_append]
    refine List.nodup_append.2 ⟨h.nodup, by simpa using hnd, fun a ha b hb' e => ?_⟩
    obtain ⟨d1, hd1, ha'⟩ := List.mem_flatMap.1 ha
    have hb'' : b ∈ d.fresh := by simpa using hb'
    exact hapart b hb'' d1 hd1 (by rw [← e]; exact ha')
  · intro k hk
    rw [hcond, HoonMap.get_put, if_neg (by omega), h.cond_old k hk]
  · intro k e hk
    rw [hcond, HoonMap.get_put] at hk
    split at hk
    · rename_i hkp
      cases hk
      exact Or.inr ⟨d, by simp, hkp.symm, rfl, htag⟩
    · rcases h.cond_new k e hk with h1 | ⟨d', hd', hp', he, ht⟩
      · exact Or.inl h1
      · exact Or.inr ⟨d', List.mem_append_left _ hd', hp', he, ht⟩
  · intro d' hd'
    rcases List.mem_append.1 hd' with hd' | hd'
    · obtain ⟨t', ht'⟩ := h.cond_p d' hd'
      refine ⟨t', ?_⟩
      have hne : d'.p ≠ d.p := fun e => hapart d.p (by simp [LinkD.fresh]) d' hd' (by rw [← e]; simp [LinkD.fresh])
      rw [hcond, HoonMap.get_put, if_neg hne]
      exact ht'
    · simp only [List.mem_singleton] at hd'
      subst hd'
      exact ⟨t, by rw [hcond, HoonMap.get_put, if_pos rfl]⟩
  · intro o ho
    rw [htags, h.tags_old o ho]
  · intro d' hd'
    rcases List.mem_append.1 hd' with hd' | hd'
    · obtain ⟨t', a, b, c⟩ := h.tags_kid d' hd'
      exact ⟨t', a, by rw [htags]; exact b, by rw [htags]; exact c⟩
    · simp only [List.mem_singleton] at hd'
      subst hd'
      exact ⟨t, htag, by rw [htags]; exact hk0, by rw [htags]; exact hk1⟩

/-! ## 4. One entry: the bond -/

/-- Blocks put in order. -/
def putAll (bl : TM Blob) (ps : List (Nat × Blob)) : TM Blob := ps.foldl (fun m kv => HoonMap.put m kv.1 kv.2) bl

theorem applyLinks_putAll {L : List LinkD} : ∀ (ps : List (Nat × Blob)) (bl : TM Blob),
    (∀ kv ∈ ps, ∀ d ∈ L, kv.1 ≠ d.ob ∧ kv.1 ∉ d.news) →
    applyLinks (putAll bl ps) L = putAll (applyLinks bl L) ps
  | [], _, _ => rfl
  | kv :: ps, bl, h => by
    show applyLinks (putAll (HoonMap.put bl kv.1 kv.2) ps) L = putAll (HoonMap.put (applyLinks bl L) kv.1 kv.2) ps
    rw [applyLinks_putAll ps _ (fun kv' hkv' => h kv' (by simp [hkv'])), applyLinks_put _ _ L _ (h kv (by simp))]

theorem get_putAll {k : Nat} : ∀ (ps : List (Nat × Blob)) (bl : TM Blob), (∀ kv ∈ ps, kv.1 ≠ k) →
    HoonMap.get (putAll bl ps) k = HoonMap.get bl k
  | [], _, _ => rfl
  | kv :: ps, bl, h => by
    show HoonMap.get (putAll (HoonMap.put bl kv.1 kv.2) ps) k = _
    rw [get_putAll ps _ (fun kv' hkv' => h kv' (by simp [hkv'])), HoonMap.get_put,
      if_neg (Ne.symm (h kv (by simp)))]

/-- Links that are valid on a code with more blocks, at labels that they do not touch and that were not blocks,
are valid without them. -/
theorem valid_unputAll {L : List LinkD} : ∀ (ps : List (Nat × Blob)) (bl : TM Blob), (ps.map (·.1)).Nodup →
    (∀ kv ∈ ps, HoonMap.get bl kv.1 = none) → (∀ kv ∈ ps, ∀ d ∈ L, kv.1 ≠ d.ob ∧ kv.1 ∉ d.news) →
    Valid (putAll bl ps) L → Valid bl L
  | [], _, _, _, _, h => h
  | kv :: ps, bl, hnd, hnone, hL, h => by
    obtain ⟨hk, hnd'⟩ := List.nodup_cons.1 hnd
    refine valid_unput (v := kv.2) L bl (hnone kv (by simp)) (hL kv (by simp)) ?_
    refine valid_unputAll ps _ hnd' (fun kv' hkv' => ?_) (fun kv' hkv' => hL kv' (by simp [hkv'])) h
    have hne : kv'.1 ≠ kv.1 := fun e => hk (by show kv.1 ∈ _; rw [← e]; exact List.mem_map_of_mem hkv')
    rw [HoonMap.get_put, if_neg hne]
    exact hnone kv' (by simp [hkv'])

theorem applyLink_some {bl : TM Blob} {d : LinkD} {b : Blob} (hb : HoonMap.get bl d.ob = some b) :
    applyLink bl d = HoonMap.put (HoonMap.put (HoonMap.put (HoonMap.put (HoonMap.put (HoonMap.put bl
      d.barg ⟨flattenNeed d.ned, [], Termin.hop ⟨[], d.oi2⟩⟩)
      d.k0 ⟨[], [], Termin.hop ⟨(flattenNeed d.n0).map some, d.barg⟩⟩)
      d.k1 ⟨[], [], Termin.hop ⟨(flattenNeed d.n1).map some, d.barg⟩⟩)
      d.oi1 ⟨[], [], Termin.brz d.p ⟨[], d.k0⟩ ⟨[], d.k1⟩⟩)
      d.oi2 ⟨[], b.body, b.fin⟩)
      d.ob ⟨[], [], Termin.hop ⟨[], d.oi1⟩⟩ := by
  unfold applyLink
  rw [hb]

/-- **The spin over one bond entry** at the block `ob`, whose sure part is `[ned lok]` (the steps of
`forkBonds` before the rest): three labels, the tags of the kids, `+fork-sure` (the state `gm`), the spin over
the entries of the entry's need (`gB`, the links `L`), the proxy, the branch, `+insert-hop`. -/
theorem spun_bond {rc B : Nat} {g gm gB : Gen TM} {L : List LinkD} {ob : Nat} {ned n0 n1 : Need} (lok : LS)
    {t : List Nat} {body : List Pole} {fin : Termin}
    (hB : B ≤ g.bo) (hbel : Below g.bo g.blocks) (hob : ob < B)
    (ht : HoonMap.get g.tags ob = some t)
    (hgm : gm = { g with re := gm.re, bo := g.bo + 4,
                         tags := (HoonMap.put (HoonMap.put g.tags g.bo t) (g.bo + 1) t),
                         blocks := (putAll g.blocks [(g.bo + 3, ⟨flattenNeed ned, [], Termin.hop ⟨[], g.bo + 2⟩⟩),
        (g.bo, ⟨[], [], Termin.hop ⟨(flattenNeed n0).map some, g.bo + 3⟩⟩),
        (g.bo + 1, ⟨[], [], Termin.hop ⟨(flattenNeed n1).map some, g.bo + 3⟩⟩)]) })
    (hre : g.re ≤ gm.re) (sh0 : Shape n0 ned) (sh1 : Shape n1 ned) (nd0 : (flattenNeed n0).Nodup)
    (nd1 : (flattenNeed n1).Nodup) (hap : ∀ x ∈ flattenNeed n0, x ∉ flattenNeed n1)
    (hfr : ∀ x, x ∈ flattenNeed n0 ∨ x ∈ flattenNeed n1 → g.re ≤ x ∧ x < gm.re)
    (hS : Spun rc B gm gB L)
    (hbody : HoonMap.get gB.blocks ob = some ⟨[], body, fin⟩) :
    Spun rc B g { gB with re := gB.re + 1, bo := gB.bo + 1, cond := (HoonMap.put gB.cond gB.re (rc, t)),
                          blocks := (HoonMap.put (HoonMap.put (HoonMap.put gB.blocks gB.bo
          ⟨[], [], Termin.brz gB.re ⟨[], g.bo⟩ ⟨[], g.bo + 1⟩⟩) (g.bo + 2) ⟨[], body, fin⟩) ob
          ⟨[], [], Termin.hop ⟨[], gB.bo⟩⟩) }
      (L ++ [⟨ob, g.bo, g.bo + 1, gB.bo, g.bo + 3, g.bo + 2, gB.re, ned, n0, n1, lok⟩]) := by
  have e_bo : gm.bo = g.bo + 4 := by rw [hgm]
  have e_cond : gm.cond = g.cond := by rw [hgm]
  have e_tags : gm.tags = HoonMap.put (HoonMap.put g.tags g.bo t) (g.bo + 1) t := by rw [hgm]
  have e_bl : gm.blocks = putAll g.blocks [(g.bo + 3, ⟨flattenNeed ned, [], Termin.hop ⟨[], g.bo + 2⟩⟩),
        (g.bo, ⟨[], [], Termin.hop ⟨(flattenNeed n0).map some, g.bo + 3⟩⟩),
        (g.bo + 1, ⟨[], [], Termin.hop ⟨(flattenNeed n1).map some, g.bo + 3⟩⟩)] := by rw [hgm]
  have hb := hS.bo_le
  have hr := hS.re_le
  have hlabL : ∀ d' ∈ L, d'.ob < g.bo ∧ ∀ x ∈ d'.news, g.bo + 4 ≤ x ∧ x < gB.bo := fun d' hd' =>
    ⟨by have := (hS.lab d' hd').1.ob; omega, fun x hx => by have := (hS.lab d' hd').2 x hx; omega⟩
  have hk : ∀ k, g.bo ≤ k → (k < g.bo + 4 ∨ gB.bo ≤ k) → ∀ d' ∈ L, k ≠ d'.ob ∧ k ∉ d'.news :=
    fun k h1 h2 d' hd' =>
      ⟨by have := (hlabL d' hd').1; omega, fun hn => by have := (hlabL d' hd').2 k hn; omega⟩
  have hpre : ∀ kv ∈ [(g.bo + 3, (⟨flattenNeed ned, [], Termin.hop ⟨[], g.bo + 2⟩⟩ : Blob)),
        (g.bo, ⟨[], [], Termin.hop ⟨(flattenNeed n0).map some, g.bo + 3⟩⟩),
        (g.bo + 1, ⟨[], [], Termin.hop ⟨(flattenNeed n1).map some, g.bo + 3⟩⟩)],
      g.bo ≤ kv.1 ∧ kv.1 < g.bo + 4 := by
    intro kv hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩
  have hV : Valid g.blocks L := by
    have v0 := hS.valid
    rw [e_bl] at v0
    exact valid_unputAll _ _ (by simp) (fun kv hkv => (hbel.fresh (hpre kv hkv).1).1)
      (fun kv hkv => hk kv.1 (hpre kv hkv).1 (Or.inl (hpre kv hkv).2)) v0
  have hYB : gB.blocks = putAll (applyLinks g.blocks L) [(g.bo + 3, ⟨flattenNeed ned, [], Termin.hop ⟨[], g.bo + 2⟩⟩),
        (g.bo, ⟨[], [], Termin.hop ⟨(flattenNeed n0).map some, g.bo + 3⟩⟩),
        (g.bo + 1, ⟨[], [], Termin.hop ⟨(flattenNeed n1).map some, g.bo + 3⟩⟩)] := by
    rw [hS.blocks, e_bl, applyLinks_putAll _ _ (fun kv hkv => hk kv.1 (hpre kv hkv).1 (Or.inl (hpre kv hkv).2))]
  have hYob : HoonMap.get (applyLinks g.blocks L) ob = some ⟨[], body, fin⟩ := by
    rw [hYB, get_putAll _ _ (fun kv hkv e => by have := (hpre kv hkv).1; omega)] at hbody
    exact hbody
  have hX := hS.rebase hB (by omega) hre e_cond (fun o ho => by
    rw [e_tags, HoonMap.get_put, if_neg (by omega), HoonMap.get_put, if_neg (by omega)]) (by rw [hgm])
    (fun o t' ht' => by
      rw [e_tags] at ht'
      simp only [HoonMap.get_put] at ht'
      repeat' split at ht'
      all_goals first
        | exact Or.inl ht'
        | (cases ht'; exact Or.inr ⟨by omega, by omega, ob, ht⟩)) hV
  have hkid : ∀ o, o = g.bo ∨ o = g.bo + 1 → HoonMap.get gB.tags o = some t := by
    intro o ho
    rw [hS.tags_old o (by omega), e_tags]
    rcases ho with rfl | rfl
    · rw [HoonMap.get_put, if_neg (by omega), HoonMap.get_put, if_pos rfl]
    · rw [HoonMap.get_put, if_pos rfl]
  refine Spun.snoc (t := t) (body := body) (fin := fin)
    ⟨ob, g.bo, g.bo + 1, gB.bo, g.bo + 3, g.bo + 2, gB.re, ned, n0, n1, lok⟩ hB hX hS.drop
    (by show gB.bo ≤ gB.bo + 1; omega) (by show gB.re ≤ gB.re + 1; omega) ?_ hYob ?_ ?_ ?_ ⟨sh0, sh1⟩ ?_ ?_ ?_
    (Nat.le_refl _) rfl ht rfl (hkid _ (Or.inl rfl)) (hkid _ (Or.inr rfl)) rfl
  · show HoonMap.put (HoonMap.put (HoonMap.put gB.blocks _ _) _ _) _ _ = applyLink (applyLinks g.blocks L) _
    rw [applyLink_some hYob, hYB]
    rfl
  · exact ⟨hob, fun x hx => by simp only [LinkD.news, List.mem_cons, List.not_mem_nil, or_false] at hx; omega,
      by
        simp only [LinkD.news, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, and_true, not_false_eq_true]
        refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> omega⟩
  · intro x hx
    simp only [LinkD.news, List.mem_cons, List.not_mem_nil, or_false] at hx
    show g.bo ≤ x ∧ x < gB.bo + 1
    omega
  · intro x hx
    have hx' : g.bo ≤ x ∧ (x < g.bo + 4 ∨ gB.bo ≤ x) := by
      simp only [LinkD.news, List.mem_cons, List.not_mem_nil, or_false] at hx; omega
    exact fresh_applyLinks L g.blocks (hbel.fresh hx'.1) hV (fun d' hd' =>
      ⟨(hS.lab d' hd').1, (hk x hx'.1 hx'.2 d' hd').1, (hk x hx'.1 hx'.2 d' hd').2⟩)
  · intro x hx
    simp only [LinkD.fresh, List.mem_cons, List.mem_append] at hx
    show g.re ≤ x ∧ x < gB.re + 1
    rcases hx with rfl | hx | hx
    · omega
    · have := hfr x (Or.inl hx); omega
    · have := hfr x (Or.inr hx); omega
  · refine List.nodup_cons.2 ⟨fun hx => ?_, List.nodup_append.2 ⟨nd0, nd1, fun a ha b hb' e => hap a ha (e ▸ hb')⟩⟩
    have := hfr gB.re (List.mem_append.1 hx)
    omega
  · intro x hx d' hd' hx'
    have h2 := hS.regs d' hd' x hx'
    simp only [LinkD.fresh, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | hx | hx
    · omega
    · have := hfr x (Or.inl hx); omega
    · have := hfr x (Or.inr hx); omega

/-! ## 5. One entry: the fork -/

/-- The twelve puts of a fork entry, in the order of the model and in the order of two links. -/
theorem fork_puts (Y : TM Blob) {a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 : Nat}
    (A1 A2 A3 A4 A5 A6 B1 B2 B3 B4 B5 B6 : Blob)
    (h : b1 ≠ a4 ∧ b1 ≠ a5 ∧ b1 ≠ a6 ∧ b2 ≠ a4 ∧ b2 ≠ a5 ∧ b2 ≠ a6 ∧ b3 ≠ a4 ∧ b3 ≠ a5 ∧ b3 ≠ a6 ∧ b4 ≠ a5 ∧
      b4 ≠ a6) :
    HoonMap.put (HoonMap.put (HoonMap.put (HoonMap.put (HoonMap.put (HoonMap.put
      (putAll Y [(a1, A1), (a2, A2), (a3, A3), (b1, B1), (b2, B2), (b3, B3)]) a4 A4) b4 B4) a5 A5) a6 A6) b5 B5)
      b6 B6 =
    putAll Y [(a1, A1), (a2, A2), (a3, A3), (a4, A4), (a5, A5), (a6, A6), (b1, B1), (b2, B2), (b3, B3), (b4, B4),
      (b5, B5), (b6, B6)] := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  have e : ∀ (m : TM Blob) k, TreapMap.get m k = HoonMap.get m k := fun _ _ => rfl
  apply TreapMap.ext
  intro x
  rw [e, e]
  simp only [putAll, List.foldl, HoonMap.get_put]
  by_cases c1 : x = b1
  · subst c1; simp [h1, h2, h3]
  by_cases c2 : x = b2
  · subst c2; simp [h4, h5, h6]
  by_cases c3 : x = b3
  · subst c3; simp [h7, h8, h9]
  by_cases c4 : x = b4
  · subst c4; simp [h10, h11]
  simp [c1, c2, c3, c4]

/-- **The spin over one fork entry** at the blocks `oy` and `on` (the steps of `forkForks` before the rest): six
labels, the tags of the kids, `+fork-sure` and the spin for the yes side (`gmy`, `gBy`, `Ly`), the same for the no
side (`gmn`, `gBn`, `Ln`), the two proxies, the two branches, the two `+insert-hop`s.  The two links are made
after the links of both sides, the yes one first. -/
theorem spun_fork {rc B : Nat} {g gmy gBy gmn gBn : Gen TM} {Ly Ln : List LinkD} {oy on : Nat}
    {nedy n0y n1y nedn n0n n1n : Need} (loky lokn : LS) {ty tn : List Nat}
    {bodyy bodyn : List Pole} {finy finn : Termin}
    (hB : B ≤ g.bo) (hbel : Below g.bo g.blocks) (hoy : oy < B) (hon : on < B)
    (hty : HoonMap.get g.tags oy = some ty) (htn : HoonMap.get g.tags on = some tn)
    (hgmy : gmy = { g with
                          re := gmy.re, bo := g.bo + 7,
                          tags := (HoonMap.put (HoonMap.put (HoonMap.put (HoonMap.put g.tags g.bo ty) (g.bo + 1) ty)
                            (g.bo + 2) tn) (g.bo + 3) tn),
                          blocks := (putAll g.blocks [(g.bo + 6, ⟨flattenNeed nedy, [], Termin.hop ⟨[], g.bo + 4⟩⟩),
                            (g.bo, ⟨[], [], Termin.hop ⟨(flattenNeed n0y).map some, g.bo + 6⟩⟩),
                            (g.bo + 1, ⟨[], [], Termin.hop ⟨(flattenNeed n1y).map some, g.bo + 6⟩⟩)]) })
    (hrey : g.re ≤ gmy.re) (shy0 : Shape n0y nedy) (shy1 : Shape n1y nedy) (ndy0 : (flattenNeed n0y).Nodup)
    (ndy1 : (flattenNeed n1y).Nodup) (hapy : ∀ x ∈ flattenNeed n0y, x ∉ flattenNeed n1y)
    (hfry : ∀ x, x ∈ flattenNeed n0y ∨ x ∈ flattenNeed n1y → g.re ≤ x ∧ x < gmy.re)
    (hSy : Spun rc B gmy gBy Ly)
    (hgmn : gmn = { gBy with
                          re := gmn.re, bo := gBy.bo + 1,
                          blocks := (putAll gBy.blocks [(gBy.bo, ⟨flattenNeed nedn, [], Termin.hop ⟨[], g.bo + 5⟩⟩),
                             (g.bo + 2, ⟨[], [], Termin.hop ⟨(flattenNeed n0n).map some, gBy.bo⟩⟩),
                             (g.bo + 3, ⟨[], [], Termin.hop ⟨(flattenNeed n1n).map some, gBy.bo⟩⟩)]) })
    (hren : gBy.re ≤ gmn.re) (shn0 : Shape n0n nedn) (shn1 : Shape n1n nedn) (ndn0 : (flattenNeed n0n).Nodup)
    (ndn1 : (flattenNeed n1n).Nodup) (hapn : ∀ x ∈ flattenNeed n0n, x ∉ flattenNeed n1n)
    (hfrn : ∀ x, x ∈ flattenNeed n0n ∨ x ∈ flattenNeed n1n → gBy.re ≤ x ∧ x < gmn.re)
    (hSn : Spun rc B gmn gBn Ln)
    (hbodyy : HoonMap.get (HoonMap.put (HoonMap.put gBn.blocks gBn.bo
      ⟨[], [], Termin.brz gBn.re ⟨[], g.bo⟩ ⟨[], g.bo + 1⟩⟩) (gBn.bo + 1)
      ⟨[], [], Termin.brz (gBn.re + 1) ⟨[], g.bo + 2⟩ ⟨[], g.bo + 3⟩⟩) oy = some ⟨[], bodyy, finy⟩)
    (hbodyn : HoonMap.get (HoonMap.put (HoonMap.put (HoonMap.put (HoonMap.put gBn.blocks gBn.bo
      ⟨[], [], Termin.brz gBn.re ⟨[], g.bo⟩ ⟨[], g.bo + 1⟩⟩) (gBn.bo + 1)
      ⟨[], [], Termin.brz (gBn.re + 1) ⟨[], g.bo + 2⟩ ⟨[], g.bo + 3⟩⟩) (g.bo + 4) ⟨[], bodyy, finy⟩) oy
      ⟨[], [], Termin.hop ⟨[], gBn.bo⟩⟩) on = some ⟨[], bodyn, finn⟩) :
    Spun rc B g { gBn with
                          re := gBn.re + 2, bo := gBn.bo + 2,
                          cond := (HoonMap.put (HoonMap.put gBn.cond gBn.re (rc, ty)) (gBn.re + 1) (rc, tn)),
                          blocks := (HoonMap.put (HoonMap.put (HoonMap.put (HoonMap.put (HoonMap.put (HoonMap.put
                             gBn.blocks gBn.bo ⟨[], [], Termin.brz gBn.re ⟨[], g.bo⟩ ⟨[], g.bo + 1⟩⟩)
                             (gBn.bo + 1) ⟨[], [], Termin.brz (gBn.re + 1) ⟨[], g.bo + 2⟩ ⟨[], g.bo + 3⟩⟩)
                             (g.bo + 4) ⟨[], bodyy, finy⟩) oy ⟨[], [], Termin.hop ⟨[], gBn.bo⟩⟩)
                             (g.bo + 5) ⟨[], bodyn, finn⟩) on ⟨[], [], Termin.hop ⟨[], gBn.bo + 1⟩⟩) }
      (Ly ++ Ln ++ [⟨oy, g.bo, g.bo + 1, gBn.bo, g.bo + 6, g.bo + 4, gBn.re, nedy, n0y, n1y, loky⟩,
        ⟨on, g.bo + 2, g.bo + 3, gBn.bo + 1, gBy.bo, g.bo + 5, gBn.re + 1, nedn, n0n, n1n, lokn⟩]) := by
  have e_boy : gmy.bo = g.bo + 7 := by rw [hgmy]
  have e_condy : gmy.cond = g.cond := by rw [hgmy]
  have e_tagsy : gmy.tags = HoonMap.put (HoonMap.put (HoonMap.put (HoonMap.put g.tags g.bo ty) (g.bo + 1) ty)
      (g.bo + 2) tn) (g.bo + 3) tn := by rw [hgmy]
  have e_bly : gmy.blocks = putAll g.blocks [(g.bo + 6, ⟨flattenNeed nedy, [], Termin.hop ⟨[], g.bo + 4⟩⟩),
      (g.bo, ⟨[], [], Termin.hop ⟨(flattenNeed n0y).map some, g.bo + 6⟩⟩),
      (g.bo + 1, ⟨[], [], Termin.hop ⟨(flattenNeed n1y).map some, g.bo + 6⟩⟩)] := by rw [hgmy]
  have e_bon : gmn.bo = gBy.bo + 1 := by rw [hgmn]
  have e_condn : gmn.cond = gBy.cond := by rw [hgmn]
  have e_tagsn : gmn.tags = gBy.tags := by rw [hgmn]
  have e_bln : gmn.blocks = putAll gBy.blocks [(gBy.bo, ⟨flattenNeed nedn, [], Termin.hop ⟨[], g.bo + 5⟩⟩),
      (g.bo + 2, ⟨[], [], Termin.hop ⟨(flattenNeed n0n).map some, gBy.bo⟩⟩),
      (g.bo + 3, ⟨[], [], Termin.hop ⟨(flattenNeed n1n).map some, gBy.bo⟩⟩)] := by rw [hgmn]
  have hby := hSy.bo_le
  have hbn := hSn.bo_le
  have hry := hSy.re_le
  have hrn := hSn.re_le
  have hlabY : ∀ d' ∈ Ly, d'.ob < g.bo ∧ ∀ x ∈ d'.news, g.bo + 7 ≤ x ∧ x < gBy.bo := fun d' hd' =>
    ⟨by have := (hSy.lab d' hd').1.ob; omega, fun x hx => by have := (hSy.lab d' hd').2 x hx; omega⟩
  have hlabN : ∀ d' ∈ Ln, d'.ob < g.bo ∧ ∀ x ∈ d'.news, gBy.bo + 1 ≤ x ∧ x < gBn.bo := fun d' hd' =>
    ⟨by have := (hSn.lab d' hd').1.ob; omega, fun x hx => by have := (hSn.lab d' hd').2 x hx; omega⟩
  have hkY : ∀ k, g.bo ≤ k → (k < g.bo + 7 ∨ gBy.bo ≤ k) → ∀ d' ∈ Ly, k ≠ d'.ob ∧ k ∉ d'.news :=
    fun k h1 h2 d' hd' =>
      ⟨by have := (hlabY d' hd').1; omega, fun hn => by have := (hlabY d' hd').2 k hn; omega⟩
  have hkN : ∀ k, g.bo ≤ k → (k ≤ gBy.bo ∨ gBn.bo ≤ k) → ∀ d' ∈ Ln, k ≠ d'.ob ∧ k ∉ d'.news :=
    fun k h1 h2 d' hd' =>
      ⟨by have := (hlabN d' hd').1; omega, fun hn => by have := (hlabN d' hd').2 k hn; omega⟩
  have hpy : ∀ kv ∈ [(g.bo + 6, (⟨flattenNeed nedy, [], Termin.hop ⟨[], g.bo + 4⟩⟩ : Blob)),
        (g.bo, ⟨[], [], Termin.hop ⟨(flattenNeed n0y).map some, g.bo + 6⟩⟩),
        (g.bo + 1, ⟨[], [], Termin.hop ⟨(flattenNeed n1y).map some, g.bo + 6⟩⟩)],
      kv.1 = g.bo + 6 ∨ kv.1 = g.bo ∨ kv.1 = g.bo + 1 := by
    intro kv hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;> simp
  have hpn : ∀ kv ∈ [(gBy.bo, (⟨flattenNeed nedn, [], Termin.hop ⟨[], g.bo + 5⟩⟩ : Blob)),
        (g.bo + 2, ⟨[], [], Termin.hop ⟨(flattenNeed n0n).map some, gBy.bo⟩⟩),
        (g.bo + 3, ⟨[], [], Termin.hop ⟨(flattenNeed n1n).map some, gBy.bo⟩⟩)],
      kv.1 = gBy.bo ∨ kv.1 = g.bo + 2 ∨ kv.1 = g.bo + 3 := by
    intro kv hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;> simp
  -- the yes side, seen from `g`
  have hVy : Valid g.blocks Ly := by
    have v0 := hSy.valid
    rw [e_bly] at v0
    exact valid_unputAll _ _ (by simp) (fun kv hkv => (hbel.fresh (by have := hpy kv hkv; omega)).1)
      (fun kv hkv => hkY kv.1 (by have := hpy kv hkv; omega) (Or.inl (by have := hpy kv hkv; omega))) v0
  have hXy := hSy.rebase hB (by omega) hrey e_condy (fun o ho => by
    rw [e_tagsy, HoonMap.get_put, if_neg (by omega), HoonMap.get_put, if_neg (by omega), HoonMap.get_put,
      if_neg (by omega), HoonMap.get_put, if_neg (by omega)]) (by rw [hgmy])
    (fun o t' ht' => by
      rw [e_tagsy] at ht'
      simp only [HoonMap.get_put] at ht'
      repeat' split at ht'
      all_goals first
        | exact Or.inl ht'
        | (cases ht'; exact Or.inr ⟨by omega, by omega, oy, hty⟩)
        | (cases ht'; exact Or.inr ⟨by omega, by omega, on, htn⟩)) hVy
  have hYBy : gBy.blocks = putAll (applyLinks g.blocks Ly) [(g.bo + 6, ⟨flattenNeed nedy, [], Termin.hop ⟨[], g.bo + 4⟩⟩),
      (g.bo, ⟨[], [], Termin.hop ⟨(flattenNeed n0y).map some, g.bo + 6⟩⟩),
      (g.bo + 1, ⟨[], [], Termin.hop ⟨(flattenNeed n1y).map some, g.bo + 6⟩⟩)] := by
    rw [hSy.blocks, e_bly, applyLinks_putAll _ _ (fun kv hkv =>
      hkY kv.1 (by have := hpy kv hkv; omega) (Or.inl (by have := hpy kv hkv; omega)))]
  have hfY1 : ∀ k, g.bo ≤ k → (k < g.bo + 7 ∨ gBy.bo ≤ k) → Fresh (applyLinks g.blocks Ly) k := fun k h1 h2 =>
    fresh_applyLinks Ly g.blocks (hbel.fresh h1) hVy (fun d' hd' =>
      ⟨(hSy.lab d' hd').1, (hkY k h1 h2 d' hd').1, (hkY k h1 h2 d' hd').2⟩)
  -- the no side, seen from the yes side without its three blocks
  have hVn : Valid (applyLinks g.blocks Ly) Ln := by
    have v0 := hSn.valid
    rw [e_bln, hYBy] at v0
    have v1 := valid_unputAll _ _ (by simp; omega) (fun kv hkv => by
        rw [get_putAll _ _ (fun kv' hkv' e => by have := hpy kv' hkv'; have := hpn kv hkv; omega)]
        exact (hfY1 kv.1 (by have := hpn kv hkv; omega) (by have := hpn kv hkv; omega)).1)
      (fun kv hkv => hkN kv.1 (by have := hpn kv hkv; omega) (Or.inl (by have := hpn kv hkv; omega))) v0
    exact valid_unputAll _ _ (by simp) (fun kv hkv =>
        (hfY1 kv.1 (by have := hpy kv hkv; omega) (Or.inl (by have := hpy kv hkv; omega))).1)
      (fun kv hkv => hkN kv.1 (by have := hpy kv hkv; omega) (Or.inl (by have := hpy kv hkv; omega))) v1
  have hXn := hSn.rebase (g := { gBy with blocks := applyLinks g.blocks Ly }) (by show B ≤ gBy.bo; omega)
    (by show gBy.bo ≤ gmn.bo; omega) hren e_condn (fun o _ => by rw [e_tagsn]) (by rw [hgmn])
    (fun o t' ht' => Or.inl (by rw [← e_tagsn]; exact ht')) hVn
  have hX := Spun.trans hB hXy hXn
  have hYBn : gBn.blocks = putAll (applyLinks (applyLinks g.blocks Ly) Ln)
      [(g.bo + 6, ⟨flattenNeed nedy, [], Termin.hop ⟨[], g.bo + 4⟩⟩),
      (g.bo, ⟨[], [], Termin.hop ⟨(flattenNeed n0y).map some, g.bo + 6⟩⟩),
      (g.bo + 1, ⟨[], [], Termin.hop ⟨(flattenNeed n1y).map some, g.bo + 6⟩⟩),
      (gBy.bo, ⟨flattenNeed nedn, [], Termin.hop ⟨[], g.bo + 5⟩⟩),
      (g.bo + 2, ⟨[], [], Termin.hop ⟨(flattenNeed n0n).map some, gBy.bo⟩⟩),
      (g.bo + 3, ⟨[], [], Termin.hop ⟨(flattenNeed n1n).map some, gBy.bo⟩⟩)] := by
    rw [hSn.blocks, e_bln, hYBy, applyLinks_putAll _ _ (fun kv hkv =>
        hkN kv.1 (by have := hpn kv hkv; omega) (Or.inl (by have := hpn kv hkv; omega))),
      applyLinks_putAll _ _ (fun kv hkv =>
        hkN kv.1 (by have := hpy kv hkv; omega) (Or.inl (by have := hpy kv hkv; omega)))]
    rfl
  have hfY2 : ∀ k, g.bo ≤ k → (k < g.bo + 7 ∨ k = gBy.bo ∨ gBn.bo ≤ k) →
      Fresh (applyLinks (applyLinks g.blocks Ly) Ln) k := fun k h1 h2 =>
    fresh_applyLinks Ln _ (hfY1 k h1 (by omega)) hVn (fun d' hd' =>
      ⟨(hSn.lab d' hd').1, (hkN k h1 (by omega) d' hd').1, (hkN k h1 (by omega) d' hd').2⟩)
  have hk6 : ∀ kv ∈ [(g.bo + 6, (⟨flattenNeed nedy, [], Termin.hop ⟨[], g.bo + 4⟩⟩ : Blob)),
      (g.bo, ⟨[], [], Termin.hop ⟨(flattenNeed n0y).map some, g.bo + 6⟩⟩),
      (g.bo + 1, ⟨[], [], Termin.hop ⟨(flattenNeed n1y).map some, g.bo + 6⟩⟩),
      (gBy.bo, ⟨flattenNeed nedn, [], Termin.hop ⟨[], g.bo + 5⟩⟩),
      (g.bo + 2, ⟨[], [], Termin.hop ⟨(flattenNeed n0n).map some, gBy.bo⟩⟩),
      (g.bo + 3, ⟨[], [], Termin.hop ⟨(flattenNeed n1n).map some, gBy.bo⟩⟩)], g.bo ≤ kv.1 := by
    intro kv hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega
  -- what the two `+insert-hop`s read
  have hYoy : HoonMap.get (applyLinks (applyLinks g.blocks Ly) Ln) oy = some ⟨[], bodyy, finy⟩ := by
    rw [HoonMap.get_put, if_neg (by omega), HoonMap.get_put, if_neg (by omega), hYBn,
      get_putAll _ _ (fun kv hkv e => by have := hk6 kv hkv; omega)] at hbodyy
    exact hbodyy
  have hlaby : (⟨oy, g.bo, g.bo + 1, gBn.bo, g.bo + 6, g.bo + 4, gBn.re, nedy, n0y, n1y, loky⟩ : LinkD).Lab B :=
    ⟨hoy, fun x hx => by simp only [LinkD.news, List.mem_cons, List.not_mem_nil, or_false] at hx; omega,
      by
        simp only [LinkD.news, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, and_true, not_false_eq_true]
        refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> omega⟩
  have hYon : HoonMap.get (applyLink (applyLinks (applyLinks g.blocks Ly) Ln)
      ⟨oy, g.bo, g.bo + 1, gBn.bo, g.bo + 6, g.bo + 4, gBn.re, nedy, n0y, n1y, loky⟩) on =
      some ⟨[], bodyn, finn⟩ := by
    rw [get_applyLink hYoy]
    rw [HoonMap.get_put] at hbodyn
    by_cases hoo : on = oy
    · rw [if_pos hoo] at hbodyn
      rw [if_pos hoo]
      exact hbodyn
    · rw [if_neg hoo, HoonMap.get_put, if_neg (by omega), HoonMap.get_put, if_neg (by omega), HoonMap.get_put,
        if_neg (by omega), hYBn, get_putAll _ _ (fun kv hkv e => by have := hk6 kv hkv; omega)] at hbodyn
      rw [if_neg hoo, if_neg (by show ¬ on = g.bo + 4; omega), if_neg (by show ¬ on = gBn.bo; omega),
        if_neg (by show ¬ on = g.bo + 1; omega), if_neg (by show ¬ on = g.bo; omega),
        if_neg (by show ¬ on = g.bo + 6; omega)]
      exact hbodyn
  have htagk : ∀ o, g.bo ≤ o → o < g.bo + 4 → HoonMap.get gBn.tags o =
      HoonMap.get (HoonMap.put (HoonMap.put (HoonMap.put (HoonMap.put g.tags g.bo ty) (g.bo + 1) ty)
        (g.bo + 2) tn) (g.bo + 3) tn) o := fun o h1 h2 => by
    rw [hSn.tags_old o (by omega), e_tagsn, hSy.tags_old o (by omega), e_tagsy]
  -- the yes link
  have hV1 : Spun rc B g { gBn with
                          re := gBn.re + 1, bo := gBn.bo + 2,
                          cond := (HoonMap.put gBn.cond gBn.re (rc, ty)),
                          blocks := (applyLink (applyLinks (applyLinks g.blocks Ly) Ln)
                                    ⟨oy, g.bo, g.bo + 1, gBn.bo, g.bo + 6, g.bo + 4, gBn.re, nedy, n0y, n1y,
                                      loky⟩) }
      (Ly ++ Ln ++ [⟨oy, g.bo, g.bo + 1, gBn.bo, g.bo + 6, g.bo + 4, gBn.re, nedy, n0y, n1y, loky⟩]) := by
    refine Spun.snoc (t := ty) (body := bodyy) (fin := finy) _ hB hX hSn.drop
      (by show gBn.bo ≤ gBn.bo + 2; omega) (by show gBn.re ≤ gBn.re + 1; omega) rfl hYoy hlaby ?_ ?_
      ⟨shy0, shy1⟩ ?_ ?_ ?_ (Nat.le_refl _) rfl hty rfl ?_ ?_ rfl
    · intro x hx
      simp only [LinkD.news, List.mem_cons, List.not_mem_nil, or_false] at hx
      show g.bo ≤ x ∧ x < gBn.bo + 2
      omega
    · intro x hx
      simp only [LinkD.news, List.mem_cons, List.not_mem_nil, or_false] at hx
      exact hfY2 x (by omega) (by omega)
    · intro x hx
      simp only [LinkD.fresh, List.mem_cons, List.mem_append] at hx
      show g.re ≤ x ∧ x < gBn.re + 1
      rcases hx with rfl | hx | hx
      · omega
      · have := hfry x (Or.inl hx); omega
      · have := hfry x (Or.inr hx); omega
    · refine List.nodup_cons.2 ⟨fun hx => ?_,
        List.nodup_append.2 ⟨ndy0, ndy1, fun a ha b hb' e => hapy a ha (e ▸ hb')⟩⟩
      have := hfry gBn.re (List.mem_append.1 hx)
      omega
    · intro x hx d' hd' hx'
      have hx2 : x = gBn.re ∨ x < gmy.re := by
        simp only [LinkD.fresh, List.mem_cons, List.mem_append] at hx
        rcases hx with rfl | hx | hx
        · exact Or.inl rfl
        · exact Or.inr (hfry x (Or.inl hx)).2
        · exact Or.inr (hfry x (Or.inr hx)).2
      rcases List.mem_append.1 hd' with hd' | hd'
      · have := hSy.regs d' hd' x hx'; omega
      · have := hSn.regs d' hd' x hx'; omega
    · show HoonMap.get gBn.tags g.bo = some ty
      rw [htagk _ (by omega) (by omega), HoonMap.get_put, if_neg (by omega), HoonMap.get_put, if_neg (by omega),
        HoonMap.get_put, if_neg (by omega), HoonMap.get_put, if_pos rfl]
    · show HoonMap.get gBn.tags (g.bo + 1) = some ty
      rw [htagk _ (by omega) (by omega), HoonMap.get_put, if_neg (by omega), HoonMap.get_put, if_neg (by omega),
        HoonMap.get_put, if_pos rfl]
  -- the no link
  have hL : Ly ++ Ln ++ [(⟨oy, g.bo, g.bo + 1, gBn.bo, g.bo + 6, g.bo + 4, gBn.re, nedy, n0y, n1y, loky⟩ : LinkD),
      ⟨on, g.bo + 2, g.bo + 3, gBn.bo + 1, gBy.bo, g.bo + 5, gBn.re + 1, nedn, n0n, n1n, lokn⟩] =
      (Ly ++ Ln ++ [⟨oy, g.bo, g.bo + 1, gBn.bo, g.bo + 6, g.bo + 4, gBn.re, nedy, n0y, n1y, loky⟩]) ++
        [⟨on, g.bo + 2, g.bo + 3, gBn.bo + 1, gBy.bo, g.bo + 5, gBn.re + 1, nedn, n0n, n1n, lokn⟩] := by simp
  rw [hL]
  refine Spun.snoc (t := tn) (body := bodyn) (fin := finn) _ hB hV1 hSn.drop
    (by show gBn.bo + 2 ≤ gBn.bo + 2; omega) (by show gBn.re + 1 ≤ gBn.re + 2; omega) ?_ hYon ?_ ?_ ?_
    ⟨shn0, shn1⟩ ?_ ?_ ?_ (Nat.le_refl _) rfl htn rfl ?_ ?_ rfl
  · show HoonMap.put (HoonMap.put (HoonMap.put (HoonMap.put (HoonMap.put (HoonMap.put gBn.blocks _ _) _ _) _ _)
      _ _) _ _) _ _ = applyLink (applyLink (applyLinks (applyLinks g.blocks Ly) Ln) _) _
    rw [applyLink_some hYon, applyLink_some hYoy, hYBn]
    exact fork_puts _ _ _ _ _ _ _ _ _ _ _ _ _ (by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega)
  · exact ⟨hon, fun x hx => by simp only [LinkD.news, List.mem_cons, List.not_mem_nil, or_false] at hx; omega,
      by
        simp only [LinkD.news, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, and_true, not_false_eq_true]
        refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> omega⟩
  · intro x hx
    simp only [LinkD.news, List.mem_cons, List.not_mem_nil, or_false] at hx
    show g.bo ≤ x ∧ x < gBn.bo + 2
    omega
  · intro x hx
    simp only [LinkD.news, List.mem_cons, List.not_mem_nil, or_false] at hx
    refine fresh_applyLink hYoy hlaby (hfY2 x (by omega) (by omega)) ?_ (by show x ≠ oy; omega)
    simp only [LinkD.news, List.mem_cons, List.not_mem_nil, or_false, not_or]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · intro x hx
    simp only [LinkD.fresh, List.mem_cons, List.mem_append] at hx
    show g.re ≤ x ∧ x < gBn.re + 2
    rcases hx with rfl | hx | hx
    · omega
    · have := hfrn x (Or.inl hx); omega
    · have := hfrn x (Or.inr hx); omega
  · refine List.nodup_cons.2 ⟨fun hx => ?_,
      List.nodup_append.2 ⟨ndn0, ndn1, fun a ha b hb' e => hapn a ha (e ▸ hb')⟩⟩
    have := hfrn (gBn.re + 1) (List.mem_append.1 hx)
    omega
  · intro x hx d' hd' hx'
    have hx2 : x = gBn.re + 1 ∨ (gBy.re ≤ x ∧ x < gmn.re) := by
      simp only [LinkD.fresh, List.mem_cons, List.mem_append] at hx
      rcases hx with rfl | hx | hx
      · exact Or.inl rfl
      · exact Or.inr (hfrn x (Or.inl hx))
      · exact Or.inr (hfrn x (Or.inr hx))
    rcases List.mem_append.1 hd' with hd' | hd'
    · rcases List.mem_append.1 hd' with hd' | hd'
      · have := hSy.regs d' hd' x hx'; omega
      · have := hSn.regs d' hd' x hx'; omega
    · simp only [List.mem_singleton] at hd'
      subst hd'
      simp only [LinkD.fresh, List.mem_cons, List.mem_append] at hx'
      rcases hx' with rfl | hx' | hx'
      · omega
      · have := hfry x (Or.inl hx'); omega
      · have := hfry x (Or.inr hx'); omega
  · show HoonMap.get gBn.tags (g.bo + 2) = some tn
    rw [htagk _ (by omega) (by omega), HoonMap.get_put, if_neg (by omega), HoonMap.get_put, if_pos rfl]
  · show HoonMap.get gBn.tags (g.bo + 3) = some tn
    rw [htagk _ (by omega) (by omega), HoonMap.get_put, if_pos rfl]

/-! ## 6. The spin, by the recursion of the model -/

theorem Spun.below {rc B : Nat} {g g' : Gen TM} {L : List LinkD} (h : Spun rc B g g' L)
    (hb : Below g.bo g.blocks) : Below g'.bo g'.blocks := by
  rw [h.blocks]
  exact below_applyLinks L _ (hb.mono h.bo_le) h.valid
    (fun d hd => ⟨(h.lab d hd).1, fun x hx => ((h.lab d hd).2 x hx).2⟩)

/-- The requests of the entries before, read off the links. -/
def oldReqs (v : Noun) (L : List LinkD) : List Req := L.map fun d => ⟨d.ob, ⟨d.ned, d.lok⟩, v⟩

/-- The requests of the entries of a need (`old`) and of its two copies are, up to order, the requests of the
links: at the block of the entry, at the yes kid, at the no kid. -/
structure Ents (v : Noun) (old new0 new1 : List Req) (L : List LinkD) : Prop where
  old : old.Perm (oldReqs v L)
  new0 : new0.Perm (L.map fun d => ⟨d.k0, ⟨d.n0, d.lok⟩, v⟩)
  new1 : new1.Perm (L.map fun d => ⟨d.k1, ⟨d.n1, d.lok⟩, v⟩)

theorem Ents.nil (v : Noun) : Ents v [] [] [] [] := ⟨List.Perm.refl _, List.Perm.refl _, List.Perm.refl _⟩

theorem Ents.append {v : Noun} {a b c a' b' c' : List Req} {L1 L2 : List LinkD} (h1 : Ents v a b c L1)
    (h2 : Ents v a' b' c' L2) : Ents v (a ++ a') (b ++ b') (c ++ c') (L1 ++ L2) :=
  ⟨by unfold oldReqs; rw [List.map_append]; exact h1.old.append h2.old,
    by rw [List.map_append]; exact h1.new0.append h2.new0,
    by rw [List.map_append]; exact h1.new1.append h2.new1⟩

theorem perm_snoc {α : Type} (a : α) {A M : List α} (h : A.Perm M) : (a :: A).Perm (M ++ [a]) :=
  (List.Perm.cons a h).trans (List.perm_append_comm (l₁ := [a]) (l₂ := M))

theorem perm_two {α : Type} (a b : α) {A B' M N : List α} (hA : A.Perm M) (hB : B'.Perm N) :
    ((a :: A) ++ (b :: B')).Perm (M ++ N ++ [a, b]) := by
  have h1 : ((a :: A) ++ (b :: B')).Perm (a :: b :: (A ++ B')) := List.Perm.cons a List.perm_middle
  have h2 : (a :: b :: (A ++ B')).Perm (a :: b :: (M ++ N)) := ((hA.append hB).cons b).cons a
  exact (h1.trans h2).trans (List.perm_append_comm (l₁ := [a, b]) (l₂ := M ++ N))

/-- The entry of a bond: the link after the links of its need. -/
theorem Ents.bond {v : Noun} {E E0 E1 : List Req} {L : List LinkD} (d : LinkD) (h : Ents v E E0 E1 L) :
    Ents v (⟨d.ob, ⟨d.ned, d.lok⟩, v⟩ :: E) (⟨d.k0, ⟨d.n0, d.lok⟩, v⟩ :: E0) (⟨d.k1, ⟨d.n1, d.lok⟩, v⟩ :: E1)
      (L ++ [d]) :=
  ⟨by unfold oldReqs; rw [List.map_append]; exact perm_snoc _ h.old,
    by rw [List.map_append]; exact perm_snoc _ h.new0,
    by rw [List.map_append]; exact perm_snoc _ h.new1⟩

/-- The entry of a fork: the two links after the links of both sides. -/
theorem Ents.fork {v : Noun} {Ey Ey0 Ey1 En En0 En1 : List Req} {Ly Ln : List LinkD} (dy dn : LinkD)
    (hy : Ents v Ey Ey0 Ey1 Ly) (hn : Ents v En En0 En1 Ln) :
    Ents v ((⟨dy.ob, ⟨dy.ned, dy.lok⟩, v⟩ :: Ey) ++ (⟨dn.ob, ⟨dn.ned, dn.lok⟩, v⟩ :: En))
      ((⟨dy.k0, ⟨dy.n0, dy.lok⟩, v⟩ :: Ey0) ++ (⟨dn.k0, ⟨dn.n0, dn.lok⟩, v⟩ :: En0))
      ((⟨dy.k1, ⟨dy.n1, dy.lok⟩, v⟩ :: Ey1) ++ (⟨dn.k1, ⟨dn.n1, dn.lok⟩, v⟩ :: En1))
      (Ly ++ Ln ++ [dy, dn]) :=
  ⟨by unfold oldReqs; rw [List.map_append, List.map_append]; exact perm_two _ _ hy.old hn.old,
    by rw [List.map_append, List.map_append]; exact perm_two _ _ hy.new0 hn.new0,
    by rw [List.map_append, List.map_append]; exact perm_two _ _ hy.new1 hn.new1⟩

/-- What `+fork-sure` leaves, from `g` to `gm`: the join at the new label, whose parameters are the registers of
`ned` and which hops to `o`, and the copies `n0` at `o0` and `n1` at `o1`, of the shape of `ned`, on new
registers, none twice. -/
structure SureF (g gm : Gen TM) (ned : Need) (o o0 o1 : Nat) (n0 n1 : Need) : Prop where
  eq : gm = { g with
                re := gm.re, bo := g.bo + 1,
                blocks := (putAll g.blocks [(g.bo, ⟨flattenNeed ned, [], Termin.hop ⟨[], o⟩⟩),
                  (o0, ⟨[], [], Termin.hop ⟨(flattenNeed n0).map some, g.bo⟩⟩),
                  (o1, ⟨[], [], Termin.hop ⟨(flattenNeed n1).map some, g.bo⟩⟩)]) }
  re_le : g.re ≤ gm.re
  sh0 : Shape n0 ned
  sh1 : Shape n1 ned
  nd0 : (flattenNeed n0).Nodup
  nd1 : (flattenNeed n1).Nodup
  apart : ∀ x ∈ flattenNeed n0, x ∉ flattenNeed n1
  fresh : ∀ x, x ∈ flattenNeed n0 ∨ x ∈ flattenNeed n1 → g.re ≤ x ∧ x < gm.re

theorem SureF.below {g gm : Gen TM} {ned : Need} {o o0 o1 : Nat} {n0 n1 : Need} (h : SureF g gm ned o o0 o1 n0 n1)
    (hbel : Below g.bo g.blocks) (ho : o < g.bo) (h0 : o0 < g.bo) (h1 : o1 < g.bo) : Below gm.bo gm.blocks := by
  rw [h.eq]
  show Below (g.bo + 1) (HoonMap.put (HoonMap.put (HoonMap.put g.blocks _ _) _ _) _ _)
  intro x b hb
  rw [HoonMap.get_put] at hb
  split at hb
  · cases hb; subst_vars; exact ⟨by omega, by simp [finTargets]⟩
  rw [HoonMap.get_put] at hb
  split at hb
  · cases hb; subst_vars; exact ⟨by omega, by simp [finTargets]⟩
  rw [HoonMap.get_put] at hb
  split at hb
  · cases hb; subst_vars; exact ⟨by omega, by simp [finTargets]; omega⟩
  · exact ⟨by have := (hbel x b hb).1; omega, fun t ht => by have := (hbel x b hb).2 t ht; omega⟩

theorem about_o {v : Noun} {o : Nat} {l : Lazy LS} : (⟨o, l.sure, v⟩ : Req) ∈ about v o l := by
  rw [about_eq]; simp

set_option maxHeartbeats 3200000 in
mutual
/-- **The spin of `+fork`** (the model's `forkLoop`): after `+fork-sure` (`SureF`, the state `gm`), the spin over
the fork and bond entries leaves `Spun` with links whose requests are the entries of the need and of the two
copies. -/
theorem forkLoop_spun (rc B : Nat) : ∀ (laz : Lazy LS) (o o0 o1 : Nat) (g g' : Gen TM) (l0 l1 : Lazy LS),
    forkLoop rc laz o o0 o1 g = some ((l0, l1), g') → g.drop = false → B ≤ g.bo → Below g.bo g.blocks →
    o < g.bo → o0 < g.bo → o1 < g.bo → (∀ q ∈ entries (A 0) laz, q.o < B) →
    ∃ n0 n1 gm L, l0.sure = ⟨n0, laz.sure.lok⟩ ∧ l1.sure = ⟨n1, laz.sure.lok⟩ ∧
      SureF g gm laz.sure.ned o o0 o1 n0 n1 ∧ Spun rc B gm g' L ∧
      ∀ v, Ents v (entries v laz) (entries v l0) (entries v l1) L
  | mk sur fk bd, o, o0, o1, g, g', l0, l1, h, hd, hB, hbel, ho, ho0, ho1, hE => by
    unfold forkLoop at h
    obtain ⟨⟨s0, s1⟩, gm, e1, h⟩ := bindC_some h
    obtain ⟨⟨f0, f1⟩, g2, e2, h⟩ := bindC_some h
    obtain ⟨⟨b0, b1⟩, g3, e3, h⟩ := bindC_some h
    have h' : some ((mk s0 f0 b0, mk s1 f1 b1), g3) = some ((l0, l1), g') := h
    cases h'
    obtain ⟨n0, n1, rfl, rfl, hre, hgm, sh0, sh1, nd0, nd1, hap, hfr⟩ := forkSure_some hd e1
    have hSF : SureF g gm sur.ned o o0 o1 n0 n1 := ⟨hgm, hre, sh0, sh1, nd0, nd1, hap, hfr⟩
    have hdm : gm.drop = false := by rw [hgm]; exact hd
    have hbm : gm.bo = g.bo + 1 := by rw [hgm]
    have hbelm := hSF.below hbel ho ho0 ho1
    obtain ⟨Lf, hSf, hEf⟩ := forkForks_spun rc B fk gm g2 f0 f1 e2 hdm (by omega) hbelm
      (fun q hq => hE q (List.mem_append_left _ hq))
    have hb2 := hSf.bo_le
    obtain ⟨Lb, hSb, hEb⟩ := forkBonds_spun rc B bd g2 _ b0 b1 e3 hSf.drop (by omega) (hSf.below hbelm)
      (fun q hq => hE q (List.mem_append_right _ hq))
    exact ⟨n0, n1, gm, Lf ++ Lb, rfl, rfl, hSF, Spun.trans (by omega) hSf hSb, fun v => (hEf v).append (hEb v)⟩
/-- The spin over the forks. -/
theorem forkForks_spun (rc B : Nat) : ∀ (fk : List ((Nat × Lazy LS) × (Nat × Lazy LS))) (g g' : Gen TM)
    (r0 r1 : List ((Nat × Lazy LS) × (Nat × Lazy LS))),
    forkForks rc fk g = some ((r0, r1), g') → g.drop = false → B ≤ g.bo → Below g.bo g.blocks →
    (∀ q ∈ aboutForks (A 0) fk, q.o < B) →
    ∃ L, Spun rc B g g' L ∧ ∀ v, Ents v (aboutForks v fk) (aboutForks v r0) (aboutForks v r1) L
  | [], g, g', r0, r1, h, hd, _, _, _ => by
    have h' : some ((([] : List ((Nat × Lazy LS) × (Nat × Lazy LS))), ([] : List ((Nat × Lazy LS) × (Nat × Lazy LS)))), g) =
        some ((r0, r1), g') := h
    cases h'
    exact ⟨[], Spun.refl rc B g hd, fun v => Ents.nil v⟩
  | ((oy, y), (on, n)) :: rest, g, g', R0, R1, h, hd, hB, hbel, hE => by
    unfold forkForks at h
    obtain ⟨k0y, ga, e, h⟩ := bindC_some h; obtain ⟨rfl, rfl⟩ := oo_some e
    obtain ⟨k1y, ga, e, h⟩ := bindC_some h; obtain ⟨rfl, rfl⟩ := oo_some e
    obtain ⟨k0n, ga, e, h⟩ := bindC_some h; obtain ⟨rfl, rfl⟩ := oo_some e
    obtain ⟨k1n, ga, e, h⟩ := bindC_some h; obtain ⟨rfl, rfl⟩ := oo_some e
    obtain ⟨oi2y, ga, e, h⟩ := bindC_some h; obtain ⟨rfl, rfl⟩ := oo_some e
    obtain ⟨oi2n, ga, e, h⟩ := bindC_some h; obtain ⟨rfl, rfl⟩ := oo_some e
    obtain ⟨⟨⟩, ga, e, h⟩ := bindC_some h
    obtain ⟨ty, hty, rfl⟩ := copyTag_some (by exact hd) e
    obtain ⟨⟨⟩, gA, e, h⟩ := bindC_some h
    obtain ⟨tn, htn, rfl⟩ := copyTag_some (by exact hd) e
    obtain ⟨⟨ly0, ly1⟩, gBy, ey, h⟩ := bindC_some h
    obtain ⟨⟨ln0, ln1⟩, gBn, en, h⟩ := bindC_some h
    obtain ⟨py, gP, e6, h⟩ := bindC_some h
    obtain ⟨pn, gP2, e7, h⟩ := bindC_some h
    obtain ⟨oi1y, gE, e8, h⟩ := bindC_some h
    obtain ⟨oi1n, gE2, e9, h⟩ := bindC_some h
    obtain ⟨⟨⟩, gH, e10, h⟩ := bindC_some h
    obtain ⟨⟨⟩, gC, e11, h⟩ := bindC_some h
    obtain ⟨⟨r0, r1⟩, gR, e12, h⟩ := bindC_some h
    have h' : some ((((g.bo, ly0), (g.bo + 2, ln0)) :: r0, ((g.bo + 1, ly1), (g.bo + 3, ln1)) :: r1), gR) =
        some ((R0, R1), g') := h
    cases h'
    have hoy : oy < B := hE _ (by
      show _ ∈ about (A 0) oy y ++ about (A 0) on n ++ aboutForks (A 0) rest
      exact List.mem_append_left _ (List.mem_append_left _ about_o))
    have hon : on < B := hE _ (by
      show _ ∈ about (A 0) oy y ++ about (A 0) on n ++ aboutForks (A 0) rest
      exact List.mem_append_left _ (List.mem_append_right _ about_o))
    have htn' : HoonMap.get g.tags on = some tn := by
      have h1 : HoonMap.get (HoonMap.put (HoonMap.put g.tags g.bo ty) (g.bo + 1) ty) on = some tn := htn
      rw [HoonMap.get_put, if_neg (by omega), HoonMap.get_put, if_neg (by omega)] at h1
      exact h1
    -- the yes side
    obtain ⟨n0y, n1y, gmy, Ly, hsy0, hsy1, hFy, hSy, hEy⟩ := forkLoop_spun rc B y (g.bo + 4) g.bo (g.bo + 1) _ gBy
      ly0 ly1 ey hd (by show B ≤ g.bo + 6; omega) (by show Below (g.bo + 6) g.blocks; exact hbel.mono (by omega))
      (by show g.bo + 4 < g.bo + 6; omega) (by show g.bo < g.bo + 6; omega) (by show g.bo + 1 < g.bo + 6; omega)
      (fun q hq => hE q (by
        show q ∈ about (A 0) oy y ++ about (A 0) on n ++ aboutForks (A 0) rest
        rw [about_eq]
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ hq))))
    have hbelmy : Below gmy.bo gmy.blocks := hFy.below (g := _)
      (by show Below (g.bo + 6) g.blocks; exact hbel.mono (by omega))
      (by show g.bo + 4 < g.bo + 6; omega) (by show g.bo < g.bo + 6; omega) (by show g.bo + 1 < g.bo + 6; omega)
    have hbmy : gmy.bo = g.bo + 7 := by rw [hFy.eq]
    have hby := hSy.bo_le
    -- the no side
    obtain ⟨n0n, n1n, gmn, Ln, hsn0, hsn1, hFn, hSn, hEn⟩ := forkLoop_spun rc B n (g.bo + 5) (g.bo + 2) (g.bo + 3)
      gBy gBn ln0 ln1 en hSy.drop (by omega) (hSy.below hbelmy) (by omega) (by omega) (by omega)
      (fun q hq => hE q (by
        show q ∈ about (A 0) oy y ++ about (A 0) on n ++ aboutForks (A 0) rest
        rw [about_eq (o := on)]
        exact List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ hq))))
    have hbmn : gmn.bo = gBy.bo + 1 := by rw [hFn.eq]
    have hbn := hSn.bo_le
    -- the tags of the two blocks, in the state after both sides
    have htag : ∀ o, o < g.bo → HoonMap.get gBn.tags o = HoonMap.get g.tags o := by
      intro o ho
      have e1 : gmn.tags = gBy.tags := by rw [hFn.eq]
      have e2 : gmy.tags = HoonMap.put (HoonMap.put (HoonMap.put (HoonMap.put g.tags g.bo ty) (g.bo + 1) ty)
          (g.bo + 2) tn) (g.bo + 3) tn := by rw [hFy.eq]; rfl
      rw [hSn.tags_old o (by omega), e1, hSy.tags_old o (by omega), e2, HoonMap.get_put, if_neg (by omega),
        HoonMap.get_put, if_neg (by omega), HoonMap.get_put, if_neg (by omega), HoonMap.get_put, if_neg (by omega)]
    -- the proxies, the branches, the two `+insert-hop`s
    obtain ⟨rfl, ty', hty', rfl⟩ := proxy_some (by exact hSn.drop) e6
    rw [htag oy (by omega), hty] at hty'
    cases hty'
    obtain ⟨rfl, tn', htn'', rfl⟩ := proxy_some (by exact hSn.drop) e7
    have htn3 : HoonMap.get gBn.tags on = some tn' := htn''
    rw [htag on (by omega), htn'] at htn3
    cases htn3
    obtain ⟨rfl, rfl⟩ := emit_some (by exact hSn.drop) e8
    obtain ⟨rfl, rfl⟩ := emit_some (by exact hSn.drop) e9
    obtain ⟨bodyy, finy, hry, rfl⟩ := insertHop_some (by exact hSn.drop) e10
    obtain ⟨bodyn, finn, hrn, rfl⟩ := insertHop_some (by exact hSn.drop) e11
    cases y with
    | mk sury fky bdy =>
    cases n with
    | mk surn fkn bdn =>
    have hS1 := spun_fork (rc := rc) (B := B) sury.lok surn.lok hB hbel hoy hon hty htn' hFy.eq hFy.re_le hFy.sh0
      hFy.sh1 hFy.nd0 hFy.nd1 hFy.apart hFy.fresh hSy hFn.eq hFn.re_le hFn.sh0 hFn.sh1 hFn.nd0 hFn.nd1 hFn.apart
      hFn.fresh hSn hry hrn
    obtain ⟨Lr, hSr, hEr⟩ := forkForks_spun rc B rest _ _ r0 r1 e12 hS1.drop
      (Nat.le_trans hB hS1.bo_le) (hS1.below hbel)
      (fun q hq => hE q (by
        show q ∈ about (A 0) oy _ ++ about (A 0) on _ ++ aboutForks (A 0) rest
        exact List.mem_append_right _ hq))
    refine ⟨_, Spun.trans hB hS1 hSr, fun v => ?_⟩
    have hent := Ents.fork (v := v)
      ⟨oy, g.bo, g.bo + 1, gBn.bo, g.bo + 6, g.bo + 4, gBn.re, sury.ned, n0y, n1y, sury.lok⟩
      ⟨on, g.bo + 2, g.bo + 3, gBn.bo + 1, gBy.bo, g.bo + 5, gBn.re + 1, surn.ned, n0n, n1n, surn.lok⟩
      (hEy v) (hEn v)
    have hall := hent.append (hEr v)
    have ea : aboutForks v (((oy, mk sury fky bdy), (on, mk surn fkn bdn)) :: rest) =
        ((⟨oy, ⟨sury.ned, sury.lok⟩, v⟩ :: entries v (mk sury fky bdy)) ++
          (⟨on, ⟨surn.ned, surn.lok⟩, v⟩ :: entries v (mk surn fkn bdn))) ++ aboutForks v rest := rfl
    have eb : aboutForks v (((g.bo, ly0), (g.bo + 2, ln0)) :: r0) =
        ((⟨g.bo, ⟨n0y, sury.lok⟩, v⟩ :: entries v ly0) ++ (⟨g.bo + 2, ⟨n0n, surn.lok⟩, v⟩ :: entries v ln0)) ++
          aboutForks v r0 := by
      show about v g.bo ly0 ++ about v (g.bo + 2) ln0 ++ aboutForks v r0 = _
      rw [about_eq, about_eq, hsy0, hsn0]
      rfl
    have ec : aboutForks v (((g.bo + 1, ly1), (g.bo + 3, ln1)) :: r1) =
        ((⟨g.bo + 1, ⟨n1y, sury.lok⟩, v⟩ :: entries v ly1) ++ (⟨g.bo + 3, ⟨n1n, surn.lok⟩, v⟩ :: entries v ln1)) ++
          aboutForks v r1 := by
      show about v (g.bo + 1) ly1 ++ about v (g.bo + 3) ln1 ++ aboutForks v r1 = _
      rw [about_eq, about_eq, hsy1, hsn1]
      rfl
    rw [ea, eb, ec]
    exact hall
/-- The spin over the bonds. -/
theorem forkBonds_spun (rc B : Nat) : ∀ (bd : List (Nat × Lazy LS)) (g g' : Gen TM) (r0 r1 : List (Nat × Lazy LS)),
    forkBonds rc bd g = some ((r0, r1), g') → g.drop = false → B ≤ g.bo → Below g.bo g.blocks →
    (∀ q ∈ aboutBonds (A 0) bd, q.o < B) →
    ∃ L, Spun rc B g g' L ∧ ∀ v, Ents v (aboutBonds v bd) (aboutBonds v r0) (aboutBonds v r1) L
  | [], g, g', r0, r1, h, hd, _, _, _ => by
    have h' : some ((([] : List (Nat × Lazy LS)), ([] : List (Nat × Lazy LS))), g) = some ((r0, r1), g') := h
    cases h'
    exact ⟨[], Spun.refl rc B g hd, fun v => Ents.nil v⟩
  | (ob, lb) :: rest, g, g', R0, R1, h, hd, hB, hbel, hE => by
    unfold forkBonds at h
    obtain ⟨k0, ga, e, h⟩ := bindC_some h; obtain ⟨rfl, rfl⟩ := oo_some e
    obtain ⟨k1, ga, e, h⟩ := bindC_some h; obtain ⟨rfl, rfl⟩ := oo_some e
    obtain ⟨oi2, ga, e, h⟩ := bindC_some h; obtain ⟨rfl, rfl⟩ := oo_some e
    obtain ⟨⟨⟩, gA, e, h⟩ := bindC_some h
    obtain ⟨t, ht, rfl⟩ := copyTag_some (by exact hd) e
    obtain ⟨⟨l0, l1⟩, gB, e5, h⟩ := bindC_some h
    obtain ⟨p, gP, e6, h⟩ := bindC_some h
    obtain ⟨oi1, gE, e7, h⟩ := bindC_some h
    obtain ⟨⟨⟩, gC, e8, h⟩ := bindC_some h
    obtain ⟨⟨r0, r1⟩, gR, e9, h⟩ := bindC_some h
    have h' : some (((g.bo, l0) :: r0, (g.bo + 1, l1) :: r1), gR) = some ((R0, R1), g') := h
    cases h'
    have hob : ob < B := hE _ (by
      show _ ∈ about (A 0) ob lb ++ aboutBonds (A 0) rest
      exact List.mem_append_left _ about_o)
    obtain ⟨n0, n1, gm, Lin, hs0, hs1, hF, hSin, hEin⟩ := forkLoop_spun rc B lb (g.bo + 2) g.bo (g.bo + 1) _ gB
      l0 l1 e5 hd (by show B ≤ g.bo + 3; omega) (by show Below (g.bo + 3) g.blocks; exact hbel.mono (by omega))
      (by show g.bo + 2 < g.bo + 3; omega) (by show g.bo < g.bo + 3; omega) (by show g.bo + 1 < g.bo + 3; omega)
      (fun q hq => hE q (by
        show q ∈ about (A 0) ob lb ++ aboutBonds (A 0) rest
        rw [about_eq]
        exact List.mem_append_left _ (List.mem_cons_of_mem _ hq)))
    have hbm : gm.bo = g.bo + 4 := by rw [hF.eq]
    have hbB := hSin.bo_le
    have htag : ∀ o, o < g.bo → HoonMap.get gB.tags o = HoonMap.get g.tags o := by
      intro o ho
      have e2 : gm.tags = HoonMap.put (HoonMap.put g.tags g.bo t) (g.bo + 1) t := by rw [hF.eq]; rfl
      rw [hSin.tags_old o (by omega), e2, HoonMap.get_put, if_neg (by omega), HoonMap.get_put, if_neg (by omega)]
    obtain ⟨rfl, t', ht', rfl⟩ := proxy_some (by exact hSin.drop) e6
    rw [htag ob (by omega), ht] at ht'
    cases ht'
    obtain ⟨rfl, rfl⟩ := emit_some (by exact hSin.drop) e7
    obtain ⟨body, fin, hr, rfl⟩ := insertHop_some (by exact hSin.drop) e8
    have hr' : HoonMap.get gB.blocks ob = some ⟨[], body, fin⟩ := by
      have h1 : HoonMap.get (HoonMap.put gB.blocks gB.bo
          ⟨[], [], Termin.brz gB.re (jmp0 g.bo) (jmp0 (g.bo + 1))⟩) ob = some ⟨[], body, fin⟩ := hr
      rw [HoonMap.get_put, if_neg (by omega)] at h1
      exact h1
    cases lb with
    | mk sur fk bd =>
    have hS1 := spun_bond (rc := rc) (B := B) sur.lok hB hbel hob ht hF.eq hF.re_le hF.sh0 hF.sh1 hF.nd0 hF.nd1
      hF.apart hF.fresh hSin hr'
    obtain ⟨Lr, hSr, hEr⟩ := forkBonds_spun rc B rest _ _ r0 r1 e9 hS1.drop
      (Nat.le_trans hB hS1.bo_le) (hS1.below hbel)
      (fun q hq => hE q (by
        show q ∈ about (A 0) ob _ ++ aboutBonds (A 0) rest
        exact List.mem_append_right _ hq))
    refine ⟨_, Spun.trans hB hS1 hSr, fun v => ?_⟩
    have hent := Ents.bond (v := v)
      ⟨ob, g.bo, g.bo + 1, gB.bo, g.bo + 3, g.bo + 2, gB.re, sur.ned, n0, n1, sur.lok⟩ (hEin v)
    have hall := hent.append (hEr v)
    have ea : aboutBonds v ((ob, mk sur fk bd) :: rest) =
        (⟨ob, ⟨sur.ned, sur.lok⟩, v⟩ :: entries v (mk sur fk bd)) ++ aboutBonds v rest := rfl
    have eb : aboutBonds v ((g.bo, l0) :: r0) = (⟨g.bo, ⟨n0, sur.lok⟩, v⟩ :: entries v l0) ++ aboutBonds v r0 := by
      show about v g.bo l0 ++ aboutBonds v r0 = _
      rw [about_eq, hs0]
      rfl
    have ec : aboutBonds v ((g.bo + 1, l1) :: r1) =
        (⟨g.bo + 1, ⟨n1, sur.lok⟩, v⟩ :: entries v l1) ++ aboutBonds v r1 := by
      show about v (g.bo + 1) l1 ++ aboutBonds v r1 = _
      rw [about_eq, hs1]
      rfl
    rw [ea, eb, ec]
    exact hall
end

end Formalization.SkaModel.RunSpec
