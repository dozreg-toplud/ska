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
`rc`, and has the tag of the block of the entry; the two kids of a link have that tag too. -/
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

theorem Spun.refl (rc B : Nat) (g : Gen TM) (hd : g.drop = false) : Spun rc B g g [] :=
  ⟨hd, Nat.le_refl _, Nat.le_refl _, rfl, trivial, fun _ h => (by cases h), fun _ h => (by cases h),
    fun _ h => (by cases h), List.nodup_nil, fun _ _ => rfl, fun _ _ h => Or.inl h, fun _ h => (by cases h),
    fun _ _ => rfl, fun _ h => (by cases h)⟩

/-- One spin after another. -/
theorem Spun.trans {rc B : Nat} {g g1 g2 : Gen TM} {L1 L2 : List LinkD} (hB : B ≤ g.bo) (h1 : Spun rc B g g1 L1)
    (h2 : Spun rc B g1 g2 L2) : Spun rc B g g2 (L1 ++ L2) := by
  have hb1 := h1.bo_le
  have hb2 := h2.bo_le
  have hr1 := h1.re_le
  have hr2 := h2.re_le
  have hob2 : ∀ d ∈ L2, d.ob < g.bo := fun d hd => by have := (h2.lab d hd).1.ob; omega
  refine ⟨h2.drop, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
    (htags : ∀ o, o < g.bo → HoonMap.get gm.tags o = HoonMap.get g.tags o) (hV : Valid g.blocks L) :
    Spun rc B g { gB with blocks := applyLinks g.blocks L } L := by
  have hb := h.bo_le
  have hr := h.re_le
  have hob : ∀ d ∈ L, d.ob < g.bo := fun d hd => by have := (h.lab d hd).1.ob; omega
  refine ⟨h.drop, by show g.bo ≤ gB.bo; omega, by show g.re ≤ gB.re; omega, rfl, hV, ?_, h.shape, ?_, h.nodup, ?_,
    ?_, h.cond_p, ?_, ?_⟩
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
    (hk0 : HoonMap.get gX.tags d.k0 = some t) (hk1 : HoonMap.get gX.tags d.k1 = some t) :
    Spun rc B g g' (L ++ [d]) := by
  have hb := h.bo_le
  have hr := h.re_le
  refine ⟨hdrop, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
    rw [e_tags, HoonMap.get_put, if_neg (by omega), HoonMap.get_put, if_neg (by omega)]) hV
  have hkid : ∀ o, o = g.bo ∨ o = g.bo + 1 → HoonMap.get gB.tags o = some t := by
    intro o ho
    rw [hS.tags_old o (by omega), e_tags]
    rcases ho with rfl | rfl
    · rw [HoonMap.get_put, if_neg (by omega), HoonMap.get_put, if_pos rfl]
    · rw [HoonMap.get_put, if_pos rfl]
  refine Spun.snoc (t := t) (body := body) (fin := fin)
    ⟨ob, g.bo, g.bo + 1, gB.bo, g.bo + 3, g.bo + 2, gB.re, ned, n0, n1, lok⟩ hB hX hS.drop
    (by show gB.bo ≤ gB.bo + 1; omega) (by show gB.re ≤ gB.re + 1; omega) ?_ hYob ?_ ?_ ?_ ⟨sh0, sh1⟩ ?_ ?_ ?_
    (Nat.le_refl _) rfl ht rfl (hkid _ (Or.inl rfl)) (hkid _ (Or.inr rfl))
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

end Formalization.SkaModel.RunSpec
