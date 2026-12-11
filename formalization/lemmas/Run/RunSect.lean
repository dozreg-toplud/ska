import lemmas.Run.RunThread
import lemmas.Run.RunStruct
import lemmas.Run.RunForkRun

/-! # The threading of `+sect`, on the state (track RN1, 2026-12-11)

What `+sect` (Hoon line 5812) does when a branch of a `%6` made proxies for blocks outside the region of the
branches (`sectThread` of the model; `sect_plain` of `RunSixNext.lean` is the case where there is none).

The two `rep`s walk the proxies that the yes branch made and then those that the no branch made.  For a proxy
`k -> [df tag]` whose tag does not hold the id of the region: the first time `df` is met, a new register `tn`
becomes a parameter of the join, the end block of the branch passes `df` to it and the end block of the other
branch passes nothing; `cond` becomes `k -> [tn tag]`.

1. `SectInv`: what a part of the two walks leaves, with the list `W` of the new parameters, each with its `def`
   and its branch (newest first).  `sectStep_inv` (one proxy), `SectInv.trans` (two parts), `sectFold_inv`.
2. `SectOut`, `sectThread_law`: **the state after the threading**: the three blocks, `re-gen`, `cond`.
3. `thread_state`: **the run of the open code of the threaded state from the spine of a branch is the run of the
   open code of the state before** (`runFrom_thread` read on two states): what is asked of the spine, of the
   blocks after the join and of the proxies is asked of the raw blocks and of `cond`.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. The two walks -/

/-- What the end block of the branch `side` (`true`: yes) passes to a new parameter of the join: the `def`, when
the parameter was made for a proxy of that branch, and else nothing. -/
def wArg (side : Bool) (e : Nat × Bool × Nat) : Option Nat := if e.2.1 = side then some e.1 else none

/-- **What a part of the walks of `+sect` leaves**, from `acc` and `g` to `acc'` and `g'`, over the proxies `l`
(each with its branch), `Made y` being the proxies that the branch `y` made.  `W` lists the new parameters. -/
structure SectInv (rid : Nat) (Made : Bool → TM (Nat × List Nat)) (l : List (Bool × Nat)) (acc : SectAcc TM)
    (g : Gen TM) (acc' : SectAcc TM) (g' : Gen TM) (W : List (Nat × Bool × Nat)) : Prop where
  a0 : acc'.2.1 = W.map (wArg true) ++ acc.2.1
  a1 : acc'.2.2.1 = W.map (wArg false) ++ acc.2.2.1
  par : acc'.2.2.2 = W.map (·.2.2) ++ acc.2.2.2
  re : g'.re = g.re + W.length
  bo : g'.bo = g.bo
  blocks : g'.blocks = g.blocks
  tags : g'.tags = g.tags
  drop : g'.drop = g.drop
  id_eq : g'.id = g.id
  w : ∀ e ∈ W, g.re ≤ e.2.2 ∧ e.2.2 < g'.re ∧ HoonMap.get acc.1 e.1 = none ∧
    ∃ k tag, (e.2.1, k) ∈ l ∧ HoonMap.get (Made e.2.1) k = some (e.1, tag) ∧ tag.any (· == rid) = false
  nd : (W.map (·.2.2)).Nodup
  tars_keep : ∀ d t, HoonMap.get acc.1 d = some t → HoonMap.get acc'.1 d = some t
  tars_new : ∀ d t, HoonMap.get acc'.1 d = some t → HoonMap.get acc.1 d = some t ∨ ∃ y, (d, y, t) ∈ W
  cond_in : ∀ y k d tag, (y, k) ∈ l → HoonMap.get (Made y) k = some (d, tag) → tag.any (· == rid) = false →
    ∃ t, HoonMap.get acc'.1 d = some t ∧ HoonMap.get g'.cond k = some (t, tag)
  cond_out : ∀ k, (∀ y d tag, (y, k) ∈ l → HoonMap.get (Made y) k = some (d, tag) → tag.any (· == rid) = true) →
    HoonMap.get g'.cond k = HoonMap.get g.cond k

theorem SectInv.nil (rid : Nat) (Made : Bool → TM (Nat × List Nat)) (acc : SectAcc TM) (g : Gen TM) :
    SectInv rid Made [] acc g acc g [] where
  a0 := rfl
  a1 := rfl
  par := rfl
  re := rfl
  bo := rfl
  blocks := rfl
  tags := rfl
  drop := rfl
  id_eq := rfl
  w := fun e he => by cases he
  nd := List.nodup_nil
  tars_keep := fun _ _ h => h
  tars_new := fun _ _ h => Or.inl h
  cond_in := fun _ _ _ _ h => by cases h
  cond_out := fun _ _ => rfl

/-- A part that makes no parameter: only `cond` changes. -/
theorem SectInv.stay (rid : Nat) (Made : Bool → TM (Nat × List Nat)) (l : List (Bool × Nat)) (acc : SectAcc TM)
    (g : Gen TM) (c : TM (Nat × List Nat))
    (hin : ∀ y k d tag, (y, k) ∈ l → HoonMap.get (Made y) k = some (d, tag) → tag.any (· == rid) = false →
      ∃ t, HoonMap.get acc.1 d = some t ∧ HoonMap.get c k = some (t, tag))
    (hout : ∀ k, (∀ y d tag, (y, k) ∈ l → HoonMap.get (Made y) k = some (d, tag) → tag.any (· == rid) = true) →
      HoonMap.get c k = HoonMap.get g.cond k) :
    SectInv rid Made l acc g acc { g with cond := c } [] where
  a0 := rfl
  a1 := rfl
  par := rfl
  re := rfl
  bo := rfl
  blocks := rfl
  tags := rfl
  drop := rfl
  id_eq := rfl
  w := fun e he => by cases he
  nd := List.nodup_nil
  tars_keep := fun _ _ h => h
  tars_new := fun _ _ h => Or.inl h
  cond_in := hin
  cond_out := hout

/-- **One proxy.** -/
theorem sectStep_inv (rid : Nat) (Made : Bool → TM (Nat × List Nat)) (y : Bool) (k : Nat) (acc acc' : SectAcc TM)
    (g g' : Gen TM) (h : sectStep rid y (Made y) acc k g = some (acc', g')) :
    ∃ W, SectInv rid Made [(y, k)] acc g acc' g' W := by
  have hmem : ∀ {y' k'}, (y', k') ∈ [(y, k)] → y = y' ∧ k = k' := by
    intro y' k' hm
    have e : y' = y ∧ k' = k := by simpa using hm
    exact ⟨e.1.symm, e.2.symm⟩
  unfold sectStep at h
  cases em : HoonMap.get (Made y) k with
  | none =>
    rw [em] at h
    cases h
    refine ⟨[], SectInv.stay rid Made _ acc g g.cond ?_ (fun _ _ => rfl)⟩
    intro y' k' d tag hm hg _
    obtain ⟨rfl, rfl⟩ := hmem hm
    rw [em] at hg; cases hg
  | some e =>
    obtain ⟨df, tag⟩ := e
    rw [em] at h
    simp only at h
    by_cases hin : tag.any (· == rid) = true
    · rw [if_pos hin] at h
      cases h
      refine ⟨[], SectInv.stay rid Made _ acc g g.cond ?_ (fun _ _ => rfl)⟩
      intro y' k' d tag' hm hg ho
      obtain ⟨rfl, rfl⟩ := hmem hm
      rw [em] at hg
      obtain ⟨rfl, rfl⟩ : df = d ∧ tag = tag' := by simpa using hg
      rw [hin] at ho; cases ho
    · rw [if_neg hin] at h
      have hout : tag.any (· == rid) = false := Bool.eq_false_iff.2 hin
      cases et : HoonMap.get acc.1 df with
      | some t =>
        rw [et] at h
        cases h
        refine ⟨[], SectInv.stay rid Made _ acc g (HoonMap.put g.cond k (t, tag)) ?_ ?_⟩
        · intro y' k' d tag' hm hg _
          obtain ⟨rfl, rfl⟩ := hmem hm
          rw [em] at hg
          obtain ⟨rfl, rfl⟩ : df = d ∧ tag = tag' := by simpa using hg
          exact ⟨t, et, by rw [HoonMap.get_put, if_pos rfl]⟩
        · intro k' hk'
          rw [HoonMap.get_put]
          split
          · rename_i e
            subst e
            have := hk' y df tag (by simp) em
            rw [hout] at this; cases this
          · rfl
      | none =>
        rw [et] at h
        simp only at h
        cases h
        refine ⟨[(df, y, g.re)], ?_⟩
        refine
          { a0 := by cases y <;> rfl
            a1 := by cases y <;> rfl
            par := by cases y <;> rfl
            re := rfl
            bo := rfl
            blocks := rfl
            tags := rfl
            drop := rfl
            id_eq := rfl
            w := ?_
            nd := by simp
            tars_keep := ?_
            tars_new := ?_
            cond_in := ?_
            cond_out := ?_ }
        · intro e he
          have e' : e = (df, y, g.re) := by simpa using he
          subst e'
          exact ⟨Nat.le_refl _, Nat.lt_succ_self _, et, k, tag, by simp, em, hout⟩
        · intro d t hd
          have hne : d ≠ df := fun e => by rw [e, et] at hd; cases hd
          cases y <;> (show HoonMap.get (HoonMap.put acc.1 df g.re) d = some t; rw [HoonMap.get_put, if_neg hne]; exact hd)
        · intro d t hd
          have hd' : HoonMap.get (HoonMap.put acc.1 df g.re) d = some t := by cases y <;> exact hd
          rw [HoonMap.get_put] at hd'
          split at hd'
          · rename_i e
            subst e
            cases hd'
            exact Or.inr ⟨y, by simp⟩
          · exact Or.inl hd'
        · intro y' k' d tag' hm hg _
          obtain ⟨rfl, rfl⟩ := hmem hm
          rw [em] at hg
          obtain ⟨rfl, rfl⟩ : df = d ∧ tag = tag' := by simpa using hg
          refine ⟨g.re, ?_, ?_⟩
          · cases y <;> (show HoonMap.get (HoonMap.put acc.1 df g.re) df = some g.re; rw [HoonMap.get_put, if_pos rfl])
          · show HoonMap.get (HoonMap.put g.cond k (g.re, tag)) k = _
            rw [HoonMap.get_put, if_pos rfl]
        · intro k' hk'
          show HoonMap.get (HoonMap.put g.cond k (g.re, tag)) k' = _
          rw [HoonMap.get_put]
          split
          · rename_i e
            subst e
            have := hk' y df tag (by simp) em
            rw [hout] at this; cases this
          · rfl

/-- **Two parts of the walks.**  A proxy is made by one branch only. -/
theorem SectInv.trans {rid : Nat} {Made : Bool → TM (Nat × List Nat)}
    (hkey : ∀ k e e', HoonMap.get (Made true) k = some e → HoonMap.get (Made false) k = some e' → False)
    {l1 l2 : List (Bool × Nat)} {acc acc1 acc2 : SectAcc TM} {g g1 g2 : Gen TM} {W1 W2 : List (Nat × Bool × Nat)}
    (h1 : SectInv rid Made l1 acc g acc1 g1 W1) (h2 : SectInv rid Made l2 acc1 g1 acc2 g2 W2) :
    SectInv rid Made (l1 ++ l2) acc g acc2 g2 (W2 ++ W1) where
  a0 := by rw [h2.a0, h1.a0, List.map_append, List.append_assoc]
  a1 := by rw [h2.a1, h1.a1, List.map_append, List.append_assoc]
  par := by rw [h2.par, h1.par, List.map_append, List.append_assoc]
  re := by rw [h2.re, h1.re, List.length_append]; omega
  bo := by rw [h2.bo, h1.bo]
  blocks := by rw [h2.blocks, h1.blocks]
  tags := by rw [h2.tags, h1.tags]
  drop := by rw [h2.drop, h1.drop]
  id_eq := by rw [h2.id_eq, h1.id_eq]
  w := fun e he => by
    have hre1 := h1.re
    have hre2 := h2.re
    rcases List.mem_append.1 he with he | he
    · obtain ⟨b1, b2, b3, k, tag, hk, hm, ho⟩ := h2.w e he
      refine ⟨by omega, b2, ?_, k, tag, List.mem_append_right _ hk, hm, ho⟩
      cases ea : HoonMap.get acc.1 e.1 with
      | none => rfl
      | some t => rw [h1.tars_keep _ _ ea] at b3; cases b3
    · obtain ⟨b1, b2, b3, k, tag, hk, hm, ho⟩ := h1.w e he
      exact ⟨b1, by omega, b3, k, tag, List.mem_append_left _ hk, hm, ho⟩
  nd := by
    rw [List.map_append]
    refine List.nodup_append.2 ⟨h2.nd, h1.nd, ?_⟩
    intro a ha b hb e
    subst e
    obtain ⟨e2, he2, rfl⟩ := List.mem_map.1 ha
    obtain ⟨e1, he1, hee⟩ := List.mem_map.1 hb
    have := (h2.w e2 he2).1
    have := (h1.w e1 he1).2.1
    omega
  tars_keep := fun d t hd => h2.tars_keep d t (h1.tars_keep d t hd)
  tars_new := fun d t hd => by
    rcases h2.tars_new d t hd with hd | ⟨y, hy⟩
    · rcases h1.tars_new d t hd with hd | ⟨y, hy⟩
      · exact Or.inl hd
      · exact Or.inr ⟨y, List.mem_append_right _ hy⟩
    · exact Or.inr ⟨y, List.mem_append_left _ hy⟩
  cond_in := fun y k d tag hm hg ho => by
    by_cases hm2 : (y, k) ∈ l2
    · exact h2.cond_in y k d tag hm2 hg ho
    · have hm1 : (y, k) ∈ l1 := by
        rcases List.mem_append.1 hm with h | h
        · exact h
        · exact absurd h hm2
      obtain ⟨t, ht, hc⟩ := h1.cond_in y k d tag hm1 hg ho
      refine ⟨t, h2.tars_keep d t ht, ?_⟩
      rw [h2.cond_out k (fun y' d' tag' hm' hg' => by
        by_cases hy : y' = y
        · subst hy; exact absurd hm' hm2
        · exfalso
          cases y <;> cases y'
          · exact hy rfl
          · exact hkey k _ _ hg' hg
          · exact hkey k _ _ hg hg'
          · exact hy rfl)]
      exact hc
  cond_out := fun k hk => by
    rw [h2.cond_out k (fun y d tag hm => hk y d tag (List.mem_append_right _ hm)),
      h1.cond_out k (fun y d tag hm => hk y d tag (List.mem_append_left _ hm))]

/-- **One walk.** -/
theorem sectFold_inv (rid : Nat) (Made : Bool → TM (Nat × List Nat))
    (hkey : ∀ k e e', HoonMap.get (Made true) k = some e → HoonMap.get (Made false) k = some e' → False) (y : Bool) :
    ∀ (l : List Nat) (acc acc' : SectAcc TM) (g g' : Gen TM),
      l.foldlM (sectStep rid y (Made y)) acc g = some (acc', g') →
      ∃ W, SectInv rid Made (l.map fun k => (y, k)) acc g acc' g' W
  | [], acc, acc', g, g', h => by
    cases h
    exact ⟨[], SectInv.nil rid Made acc g⟩
  | k :: l, acc, acc', g, g', h => by
    rw [List.foldlM_cons] at h
    have h' : (sectStep rid y (Made y) acc k g).bind
        (fun p => l.foldlM (sectStep rid y (Made y)) p.1 p.2) = some (acc', g') := h
    cases e1 : sectStep rid y (Made y) acc k g with
    | none => rw [e1] at h'; cases h'
    | some p =>
      obtain ⟨acc1, g1⟩ := p
      rw [e1] at h'
      obtain ⟨W1, i1⟩ := sectStep_inv rid Made y k acc acc1 g g1 e1
      obtain ⟨W2, i2⟩ := sectFold_inv rid Made hkey y l acc1 acc' g1 g' h'
      exact ⟨W2 ++ W1, SectInv.trans hkey i1 i2⟩

/-! ## 2. The state after the threading -/

/-- **The state after the threading of `+sect`**, from `g` to `g'`.  `E0` and `E1` are the end blocks of the yes
and of the no branch (`b0`, `b1`, which hop with `t0`, `t1`), `J` the join (`bt`), and `W` the new parameters,
each with its `def` and its branch, all new registers.  `Made y` are the proxies that the branch `y` made.

* The join has the new parameters in front; each end block passes, for each, the `def` when the parameter was made
  for a proxy of its branch, and else nothing.
* A proxy of a branch whose tag does not hold the id of the region now has a new parameter as its `def`, one that
  was made for its old `def`; every other proxy is as before. -/
structure SectOut (rid : Nat) (Made : Bool → TM (Nat × List Nat)) (g g' : Gen TM) (E0 E1 J : Nat)
    (b0 b1 bt : Blob) (t0 t1 : Jmp) (W : List (Nat × Bool × Nat)) : Prop where
  re : g'.re = g.re + W.length
  bo : g'.bo = g.bo
  tags : g'.tags = g.tags
  drop : g'.drop = g.drop
  id_eq : g'.id = g.id
  blocks : g'.blocks = HoonMap.put (HoonMap.put (HoonMap.put g.blocks J { bt with par := W.map (·.2.2) ++ bt.par })
    E0 { b0 with fin := Termin.hop ⟨W.map (wArg true) ++ t0.args, J⟩ })
    E1 { b1 with fin := Termin.hop ⟨W.map (wArg false) ++ t1.args, J⟩ }
  w : ∀ e ∈ W, g.re ≤ e.2.2 ∧ e.2.2 < g'.re ∧
    ∃ k tag, HoonMap.get (Made e.2.1) k = some (e.1, tag) ∧ tag.any (· == rid) = false
  nd : (W.map (·.2.2)).Nodup
  cond_in : ∀ y k d tag, HoonMap.get (Made y) k = some (d, tag) → tag.any (· == rid) = false →
    ∃ t y', (d, y', t) ∈ W ∧ HoonMap.get g'.cond k = some (t, tag)
  cond_out : ∀ k, (∀ y d tag, HoonMap.get (Made y) k = some (d, tag) → tag.any (· == rid) = true) →
    HoonMap.get g'.cond k = HoonMap.get g.cond k

/-- The proxies that the two branches made: those of the state that `condBetween` lacks, and those of
`condBetween` that `condBefore` lacks. -/
def sectMade (g : Gen TM) (cB cW : TM (Nat × List Nat)) (y : Bool) : TM (Nat × List Nat) :=
  if y then difM g.cond cW else difM cW cB

/-- **The threading of `+sect`.**  The two end blocks and the join are three blocks. -/
theorem sectThread_law (rid E0 E1 : Nat) (cB cW : TM (Nat × List Nat)) (g g' : Gen TM)
    (h : sectThread rid E0 E1 cB cW g = some ((), g')) {b0 b1 bt : Blob} {t0 t1 : Jmp}
    (hb0 : HoonMap.get g.blocks E0 = some b0) (hf0 : b0.fin = Termin.hop t0)
    (hb1 : HoonMap.get g.blocks E1 = some b1) (hf1 : b1.fin = Termin.hop t1)
    (hbt : HoonMap.get g.blocks t0.there = some bt) (hn0 : E0 ≠ t0.there) (hn1 : E1 ≠ t0.there)
    (hn01 : E1 ≠ E0) :
    ∃ W, SectOut rid (sectMade g cB cW) g g' E0 E1 t0.there b0 b1 bt t0 t1 W := by
  have hkey : ∀ k e e', HoonMap.get (sectMade g cB cW true) k = some e →
      HoonMap.get (sectMade g cB cW false) k = some e' → False := by
    intro k e e' h1 h2
    have a := (get_difM _ _ k e h1).2
    have b := (get_difM _ _ k e' h2).1
    rw [a] at b; cases b
  unfold sectThread at h
  rw [hb0, hb1] at h
  simp only [Option.bind_some] at h
  split at h
  · rename_i u0 u1 f0 f1
    rw [hf0] at f0; cases f0
    rw [hf1] at f1; cases f1
    by_cases ht : t0.there ≠ t1.there
    · rw [if_pos ht] at h; cases h
    rw [if_neg ht, hbt] at h
    simp only [Option.bind_some] at h
    obtain ⟨acc1, g1, a1, h⟩ := bindC_some h
    obtain ⟨W1, i1⟩ := sectFold_inv rid (sectMade g cB cW) hkey true _ _ _ _ _ a1
    obtain ⟨acc2, g2, a2, h⟩ := bindC_some h
    obtain ⟨W2, i2⟩ := sectFold_inv rid (sectMade g cB cW) hkey false _ _ _ _ _ a2
    have I := SectInv.trans hkey i1 i2
    obtain ⟨u1, g3, j1, h⟩ := bindC_some h
    obtain ⟨u2, g4, j2, h⟩ := bindC_some h
    unfold jabBlock at j1
    rw [I.blocks, hbt] at j1
    simp only [Option.bind_some, Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and] at j1
    subst j1
    unfold jabBlock at j2
    simp only at j2
    rw [HoonMap.get_put, if_neg hn0, hb0] at j2
    simp only [Option.bind_some, lensHop, hf0, Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and] at j2
    subst j2
    unfold jabBlock at h
    simp only at h
    rw [HoonMap.get_put, if_neg hn01, HoonMap.get_put, if_neg hn1, hb1] at h
    simp only [Option.bind_some, lensHop, hf1, Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and] at h
    subst h
    refine ⟨W2 ++ W1, ?_⟩
    refine
      { re := I.re
        bo := I.bo
        tags := I.tags
        drop := I.drop
        id_eq := I.id_eq
        blocks := ?_
        w := fun e he => by
          obtain ⟨c1, c2, _, k, tag, _, hm, ho⟩ := I.w e he
          exact ⟨c1, c2, k, tag, hm, ho⟩
        nd := I.nd
        cond_in := ?_
        cond_out := ?_ }
    · have ht' : t1.there = t0.there := (Classical.not_not.1 ht).symm
      show HoonMap.put (HoonMap.put (HoonMap.put g.blocks t0.there _) E0 _) E1 _ = _
      rw [I.par, I.a0, I.a1, ht']
    · intro y k d tag hm ho
      have hmem : (y, k) ∈ (HoonMapKeys.keys (sectMade g cB cW true)).map (fun k => (true, k)) ++
          (HoonMapKeys.keys (sectMade g cB cW false)).map (fun k => (false, k)) := by
        have hk : k ∈ HoonMapKeys.keys (sectMade g cB cW y) :=
          (HoonMapKeys.mem_keys _ k).2 (by rw [hm]; rfl)
        cases y
        · exact List.mem_append_right _ (List.mem_map.2 ⟨k, hk, rfl⟩)
        · exact List.mem_append_left _ (List.mem_map.2 ⟨k, hk, rfl⟩)
      obtain ⟨t, ht, hc⟩ := I.cond_in y k d tag hmem hm ho
      rcases I.tars_new d t ht with he | ⟨y', hy'⟩
      · rw [HoonMap.get_empty] at he; cases he
      · exact ⟨t, y', hy', hc⟩
    · intro k hk
      exact I.cond_out k (fun y d tag _ hm => hk y d tag hm)
  · rename_i hno
    exact (hno t0 t1 hf0 hf1).elim

/-! ## 3. The run of the threaded state -/

/-- The new parameters of the join with what the end block of the branch `y` passes to each. -/
def wZ (y : Bool) (W : List (Nat × Bool × Nat)) : List (Option Nat × Nat) := W.map fun e => (wArg y e, e.2.2)

theorem wZ_fst (y : Bool) : ∀ W : List (Nat × Bool × Nat), (wZ y W).map (·.1) = W.map (wArg y)
  | [] => rfl
  | e :: W => congrArg (wArg y e :: ·) (wZ_fst y W)

theorem wZ_snd (y : Bool) : ∀ W : List (Nat × Bool × Nat), (wZ y W).map (·.2) = W.map (·.2.2)
  | [] => rfl
  | e :: W => congrArg (e.2.2 :: ·) (wZ_snd y W)

theorem mem_wZ {y : Bool} {W : List (Nat × Bool × Nat)} {d tn : Nat} : (some d, tn) ∈ wZ y W ↔ (d, y, tn) ∈ W := by
  unfold wZ
  constructor
  · intro h
    obtain ⟨⟨e1, e2, e3⟩, he, hee⟩ := List.mem_map.1 h
    simp only [wArg, Prod.mk.injEq] at hee
    obtain ⟨h1, h2⟩ := hee
    by_cases hy : e2 = y
    · rw [if_pos hy] at h1
      have h1' : e1 = d := Option.some.inj h1
      rw [← h1', ← hy, ← h2]
      exact he
    · rw [if_neg hy] at h1; cases h1
  · intro h
    exact List.mem_map.2 ⟨(d, y, tn), h, by simp [wArg]⟩

set_option maxHeartbeats 1600000 in
/-- **The run of the threaded state from the spine of a branch is the run of the state before.**

`gM` is the state before the threading and `gS` the state after; `y` is the branch (`true`: yes), `E` its end
block, `E'` the end block of the other branch, `J` the join, `t` the join's target; `W` lists the new parameters
with their `def`s and branches.  `Key y' k`: `k` is a proxy of the branch `y'` that was threaded.

* The state before: every register named is below `re-gen`; no register defined or passed is a proxy, and no
  `def` of a proxy is one.
* A new parameter is from `re-gen` on, and its `def` is the `def` of a proxy and is no parameter of the join.
* A threaded proxy has a new parameter as its `def`, made for its old `def` and its branch; other proxies are as
  before.
* `E` hops to `J` with the new arguments in front, `J` has the new parameters in front, and the other blocks
  except `E'` are as before.
* The spine `M`: holds `E`, not `E'` and not `J`; names no threaded proxy; a block of it other than `E` jumps
  into it.  `R x d`: a request at `x` names `d`.
* After the join, `V`: holds `t`, not the three blocks; names no threaded proxy of the other branch; defines no
  `def` that `E` passes, and no request at it names one; a block of it jumps into it, or is a branch on `rc`
  whose side taken when `rc` holds `c` is in it.
* `rc`: no block of `M` or `V` defines it, no request there names it, it is no parameter of the join.

Then from a block of the spine, on a store where `rc` holds `c` and where every `def` that `E` passes is written
or will be defined on every way to `E`, the two runs are the same. -/
theorem thread_state {gM gS : Gen TM} {W : List (Nat × Bool × Nat)} (y : Bool) {rc : Nat} (c : Noun)
    {O : Oracle σ} {scry : Noun} {rq : List Req} (Key : Bool → Nat → Prop) (M V : Nat → Prop)
    (E E' J t : Nat) (tE : List (Option Nat)) (par0 : List Nat) (R : Nat → Nat → Prop)
    (hnames : ∀ x b, HoonMap.get gM.blocks x = some b → ∀ r ∈ blobRegs b, r < gM.re)
    (hcond : ∀ k e, HoonMap.get gM.cond k = some e → k < gM.re ∧ e.1 < gM.re)
    (hprox : Prox gM) (hprox2 : ∀ k e, HoonMap.get gM.cond k = some e → HoonMap.get gM.cond e.1 = none)
    (hw : ∀ e ∈ W, gM.re ≤ e.2.2 ∧ e.1 ∉ par0 ∧ ∃ k tag, HoonMap.get gM.cond k = some (e.1, tag))
    (hnd : (W.map (·.2.2)).Nodup)
    (hkey : ∀ y' k, Key y' k → ∃ d tag t', HoonMap.get gM.cond k = some (d, tag) ∧
      HoonMap.get gS.cond k = some (t', tag) ∧ (d, y', t') ∈ W)
    (hnokey : ∀ k, (∀ y', ¬ Key y' k) → HoonMap.get gS.cond k = HoonMap.get gM.cond k)
    (hbE : HoonMap.get gM.blocks E = some ⟨[], [], Termin.hop ⟨tE, J⟩⟩)
    (hbE' : HoonMap.get gS.blocks E = some ⟨[], [], Termin.hop ⟨W.map (wArg y) ++ tE, J⟩⟩)
    (hbJ : HoonMap.get gM.blocks J = some ⟨par0, [], Termin.hop ⟨[], t⟩⟩)
    (hbJ' : HoonMap.get gS.blocks J = some ⟨W.map (·.2.2) ++ par0, [], Termin.hop ⟨[], t⟩⟩)
    (hraw : ∀ x, x ≠ E → x ≠ E' → x ≠ J → HoonMap.get gS.blocks x = HoonMap.get gM.blocks x)
    (hrqJ : rq.filter (·.o == J) = [])
    (hME : M E) (hMn : ∀ x, M x → x ≠ E' ∧ x ≠ J)
    (hMk : ∀ x b, M x → HoonMap.get gM.blocks x = some b → ∀ k ∈ blobRegs b, ∀ y', ¬ Key y' k)
    (hMin : ∀ x b, M x → x ≠ E → HoonMap.get gM.blocks x = some b → ∀ t' ∈ finTargets b.fin, M t')
    (hR : ∀ x d, R x d → ∃ q ∈ rq.filter (·.o == x), d ∈ flattenNeed q.sur.ned)
    (hVt : V t) (hVn : ∀ x, V x → x ≠ E ∧ x ≠ E' ∧ x ≠ J)
    (hVk : ∀ x b, V x → HoonMap.get gM.blocks x = some b → ∀ k ∈ blobRegs b, ¬ Key (!y) k)
    (hVd : ∀ x b, V x → HoonMap.get gM.blocks x = some b → ∀ e ∈ W, e.2.1 = y → e.1 ∉ Opt.blockDefs b)
    (hVrq : ∀ q ∈ rq, V q.o → ∀ r ∈ flattenNeed q.sur.ned, r < gM.re ∧ ∀ e ∈ W, e.2.1 = y → r ≠ e.1)
    (hVcl : ∀ x b, V x → HoonMap.get (unpM gM) x = some b → (∀ t' ∈ finTargets b.fin, V t') ∨
      ∃ z o, b = ⟨[], [], Termin.brz rc z o⟩ ∧ V (if c = A 0 then z else o).there)
    (hrcb : ∀ x b, (M x ∨ V x) → HoonMap.get gM.blocks x = some b → rc ∉ Opt.blockDefs b) (hrcp : rc ∉ par0)
    (hrcq : ∀ q ∈ rq, (M q.o ∨ V q.o) → rc ∉ flattenNeed q.sur.ned)
    (st : σ) (m : Regs) (tr : Trace) (j : Jmp) (hj : M j.there) (hm : HoonMap.get m rc = some (some c))
    (hdef : ∀ e ∈ W, e.2.1 = y → (HoonMap.get m e.1).isSome = true ∨ DefTo gM.blocks R (· = E) e.1 j.there) :
    runFrom O (unpM gS) rq scry st m tr j = runFrom O (unpM gM) rq scry st m tr j := by
  have hnk : ∀ r, HoonMap.get gM.cond r = none → ∀ y', ¬ Key y' r := by
    intro r hr y' hk
    obtain ⟨d, tag, t', h1, _⟩ := hkey y' r hk
    rw [hr] at h1; cases h1
  have F1 : ∀ r, HoonMap.get gM.cond r = none → unproxy gM.cond r = r ∧ unproxy gS.cond r = r := by
    intro r hr
    have hs : HoonMap.get gS.cond r = none := by rw [hnokey r (hnk r hr)]; exact hr
    exact ⟨by unfold unproxy; rw [hr], by unfold unproxy; rw [hs]⟩
  have F2 : ∀ k, (∀ y', ¬ Key y' k) → unproxy gS.cond k = unproxy gM.cond k := by
    intro k hk; unfold unproxy; rw [hnokey k hk]
  have hmapid : ∀ (l : List Nat) (f : Nat → Nat), (∀ r ∈ l, f r = r) → l.map f = l := fun l f h =>
    (List.map_congr_left h).trans (List.map_id l)
  have hargid : ∀ (l : List (Option Nat)) (f : Nat → Nat), (∀ r, some r ∈ l → f r = r) →
      l.map (Option.map f) = l := by
    intro l f h
    refine (List.map_congr_left (fun a ha => ?_)).trans (List.map_id l)
    cases a with
    | none => rfl
    | some r => simp only [Option.map_some, id]; rw [h r ha]
  have hdefid : ∀ x b, HoonMap.get gM.blocks x = some b → ∀ r ∈ Opt.blockDefs b, HoonMap.get gM.cond r = none :=
    fun x b hb r hr => hprox x b hb r (List.mem_append_left _ hr)
  have hjmpid : ∀ x b, HoonMap.get gM.blocks x = some b → ∀ j ∈ Opt.getJmps b.fin, ∀ r ∈ Opt.jmpRegs j,
      HoonMap.get gM.cond r = none :=
    fun x b hb j hj r hr => hprox x b hb r (List.mem_append_right _ (List.mem_flatMap.2 ⟨j, hj, hr⟩))
  have hdefs : ∀ x b, HoonMap.get gM.blocks x = some b →
      Opt.blockDefs (renBlob (unproxy gM.cond) b) = Opt.blockDefs b := fun x b hb => by
    rw [blockDefs_renBlob]; exact hmapid _ _ (fun r hr => (F1 r (hdefid x b hb r hr)).1)
  have htEid : ∀ r, some r ∈ tE → HoonMap.get gM.cond r = none := fun r hr =>
    hjmpid E _ hbE ⟨tE, J⟩ (by simp [Opt.getJmps]) r (List.mem_filterMap.2 ⟨some r, hr, rfl⟩)
  have hEu : HoonMap.get (unpM gM) E = some ⟨[], [], Termin.hop ⟨tE, J⟩⟩ := by
    rw [get_unpM, hbE]
    simp only [Option.map_some, renBlob, renFin, renJmp, List.map_nil]
    rw [hargid tE _ (fun r hr => (F1 r (htEid r hr)).1)]
  have hrqo : ∀ {x : Nat} {q : Req}, q ∈ rq.filter (·.o == x) → q ∈ rq ∧ q.o = x := fun hq =>
    ⟨(List.mem_filter.1 hq).1, by simpa using (List.mem_filter.1 hq).2⟩
  refine runFrom_thread (N := gM.re) M V E J t (wZ y W) tE par0
    (fun x a => HoonMap.get a rc = some (some c) ∧ ∀ e ∈ W, e.2.1 = y →
      (HoonMap.get a e.1).isSome = true ∨ DefTo (unpM gM) R (· = E) e.1 x)
    (fun _ a => HoonMap.get a rc = some (some c)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hEu ?_ ?_ ?_ ?_ hrqJ hVt ?_ ?_ st m tr j hj
    ⟨hm, fun e he hey => (hdef e he hey).imp_right (DefTo.unp hprox)⟩
  · intro e he
    obtain ⟨w, hw', rfl⟩ := List.mem_map.1 he
    exact (hw w hw').1
  · rw [wZ_snd]; exact hnd
  · intro d tn h
    obtain ⟨_, hp, k, tag, hk⟩ := hw _ (mem_wZ.1 h)
    exact ⟨(hcond k _ hk).2, hp⟩
  · intro r hr
    exact hnames E _ hbE r (List.mem_append_right _ (List.mem_append_right _ hr))
  · intro p hp
    exact hnames J _ hbJ p (List.mem_append_left _ hp)
  · intro x hx hxE
    rw [get_unpM, get_unpM, hraw x hxE (hMn x hx).1 (hMn x hx).2]
    cases hb : HoonMap.get gM.blocks x with
    | none => rfl
    | some b =>
      simp only [Option.map_some]
      rw [renBlob_congr (unproxy gS.cond) (unproxy gM.cond) b
        (fun r hr => F2 r (hMk x b hx hb r (List.mem_append_left _ hr)))
        (fun p hp r hr => F2 r (hMk x b hx hb r
          (List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨p, hp, hr⟩)))))
        (fun r hr => F2 r (hMk x b hx hb r (List.mem_append_right _ (List.mem_append_right _ hr))))]
  · intro x b hx hxE hb s1 a t1 i s1' a' t1' i' hix hI hstep
    rw [get_unpM] at hb
    cases hraw' : HoonMap.get gM.blocks x with
    | none => rw [hraw'] at hb; cases hb
    | some b0 =>
      rw [hraw'] at hb
      simp only [Option.map_some, Option.some.injEq] at hb
      subst hb
      have hub : HoonMap.get (unpM gM) x = some (renBlob (unproxy gM.cond) b0) := by rw [get_unpM, hraw']; rfl
      have htg : i'.there ∈ finTargets (renFin (unproxy gM.cond) b0.fin) := blockStep_target hstep
      rw [finTargets_renFin] at htg
      have hrc : HoonMap.get a' rc = HoonMap.get a rc :=
        blockStep_keep (keeps_of_defs (by rw [hdefs x b0 hraw']; exact hrcb x b0 (Or.inl hx) hraw'))
          (fun q hq => hrcq q (hrqo hq).1 (by rw [(hrqo hq).2]; exact Or.inl hx)) hstep
      refine ⟨hMin x b0 hx hxE hraw' _ htg, by rw [hrc]; exact hI.1, fun e he hey => ?_⟩
      rcases defTo_step hub (hR x e.1) (hI.2 e he hey) hstep with h | ⟨_, h⟩
      · exact Or.inl h
      · exact Or.inr h
  · rw [get_unpM, hbE', wZ_fst]
    simp only [Option.map_some, renBlob, renFin, renJmp, List.map_nil]
    rw [hargid (W.map (wArg y) ++ tE) _ (fun r hr => by
      rcases List.mem_append.1 hr with hr | hr
      · obtain ⟨e, he, hee⟩ := List.mem_map.1 hr
        unfold wArg at hee
        split at hee
        · have e1 : e.1 = r := Option.some.inj hee
          obtain ⟨_, _, k, tag, hk⟩ := hw e he
          rw [← e1]
          exact (F1 _ (hprox2 k _ hk)).2
        · cases hee
      · exact (F1 r (htEid r hr)).2)]
  · intro a i a1 m2 hiE hI h1 h2
    obtain ⟨p1, _⟩ := evalPass_present h1
    obtain ⟨q1, q2⟩ := fills_present _ _ _ h2
    refine ⟨fun d tn hmem => ?_, fun aJ h3 => ?_⟩
    · rcases hI.2 _ (mem_wZ.1 hmem) rfl with h | h
      · exact q1 d (p1 d h)
      · cases h with
        | here hb hd =>
          rw [hEu] at hb; cases hb
          rcases hd with hd | hd
          · simp [Opt.blockDefs] at hd
          · obtain ⟨q, hq, hdq⟩ := hR E d hd
            exact q2 q hq d hdq
        | step hb hs _ => exact (hs rfl).elim
    · rw [evalPass_get _ _ _ _ h3 rc hrcp,
        fills_get _ _ _ h2 rc (fun q hq => hrcq q (hrqo hq).1 (by rw [(hrqo hq).2]; exact Or.inl hME)),
        evalPass_get _ _ _ _ h1 rc (by simp)]
      exact hI.1
  · rw [get_unpM, hbJ]
    simp only [Option.map_some, renBlob, renFin, renJmp, List.map_nil]
    rw [hmapid par0 _ (fun r hr => (F1 r (hdefid J _ hbJ r (List.mem_append_left _ hr))).1)]
  · rw [get_unpM, hbJ', wZ_snd]
    simp only [Option.map_some, renBlob, renFin, renJmp, List.map_nil]
    rw [hmapid (W.map (·.2.2) ++ par0) _ (fun r hr => by
      rcases List.mem_append.1 hr with hr | hr
      · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hr
        have hge := (hw e he).1
        refine (F1 _ ?_).2
        cases hc : HoonMap.get gM.cond e.2.2 with
        | none => rfl
        | some x => have := (hcond _ _ hc).1; omega
      · exact (F1 r (hdefid J _ hbJ r (List.mem_append_left _ hr))).2)]
  · intro x hx
    obtain ⟨n1, n2, n3⟩ := hVn x hx
    cases hb : HoonMap.get gM.blocks x with
    | none =>
      left
      exact ⟨by rw [get_unpM, hb]; rfl, by rw [get_unpM, hraw x n1 n2 n3, hb]; rfl⟩
    | some b =>
      right
      refine ⟨b, unproxy gM.cond, unproxy gS.cond, by rw [get_unpM, hb]; rfl,
        by rw [get_unpM, hraw x n1 n2 n3, hb]; rfl, ?_⟩
      refine
        { par := fun p hp => ?_
          dst := fun p hp x' hx' => ?_
          jmp := fun i hi r hr => ?_
          use := fun r hr => ?_
          rq := fun q hq r hr => ?_ }
      · have hmem : p ∈ Opt.blockDefs b := List.mem_append_left _ hp
        have hc := F1 p (hdefid x b hb p hmem)
        refine ⟨hc.1.trans hc.2.symm, by rw [hc.1]; exact hnames x b hb p (List.mem_append_left _ hp), ?_⟩
        intro d tn hmz e
        exact hVd x b hx hb _ (mem_wZ.1 hmz) rfl (by rw [← e, hc.1]; exact hmem)
      · have hmem : x' ∈ Opt.blockDefs b := List.mem_append_right _ (List.mem_filterMap.2 ⟨p, hp, hx'⟩)
        have hc := F1 x' (hdefid x b hb x' hmem)
        refine ⟨hc.1.trans hc.2.symm, ?_⟩
        intro d tn hmz e
        exact hVd x b hx hb _ (mem_wZ.1 hmz) rfl (by rw [← e, hc.1]; exact hmem)
      · have hc := F1 r (hjmpid x b hb i hi r hr)
        exact hc.1.trans hc.2.symm
      · have hrb : r ∈ blobRegs b := by
          rcases hr with hr | hr
          · exact List.mem_append_right _ (List.mem_append_left _ hr)
          · exact List.mem_append_right _ (List.mem_append_right _ hr)
        have hlt : unproxy gM.cond r < gM.re := by
          unfold unproxy
          cases hc : HoonMap.get gM.cond r with
          | none => exact hnames x b hb r hrb
          | some e => exact (hcond r e hc).2
        refine ⟨hlt, ?_⟩
        by_cases hk : Key y r
        · obtain ⟨d, tag, t', h1, h2, h3⟩ := hkey y r hk
          right
          have e1 : unproxy gM.cond r = d := by unfold unproxy; rw [h1]
          have e2 : unproxy gS.cond r = t' := by unfold unproxy; rw [h2]
          rw [e1, e2]
          exact mem_wZ.2 h3
        · left
          refine (F2 r (fun y' hk' => ?_)).symm
          by_cases hy : y' = y
          · rw [hy] at hk'; exact hk hk'
          · have hy' : y' = !y := by
              cases y <;> cases y' <;> first | rfl | exact absurd rfl hy
            rw [hy'] at hk'
            exact hVk x b hx hb r hrb hk'
      · have h := hVrq q (hrqo hq).1 (by rw [(hrqo hq).2]; exact hx) r hr
        exact ⟨h.1, fun d tn hmz => h.2 _ (mem_wZ.1 hmz) rfl⟩
  · intro x b hx hb s1 a t1 i s1' a' t1' i' hix hmr hstep
    have hb2 := hb
    rw [get_unpM] at hb2
    cases hraw' : HoonMap.get gM.blocks x with
    | none => rw [hraw'] at hb2; cases hb2
    | some b0 =>
      rw [hraw'] at hb2
      simp only [Option.map_some, Option.some.injEq] at hb2
      subst hb2
      have hrc : HoonMap.get a' rc = HoonMap.get a rc :=
        blockStep_keep (keeps_of_defs (by rw [hdefs x b0 hraw']; exact hrcb x b0 (Or.inr hx) hraw'))
          (fun q hq => hrcq q (hrqo hq).1 (by rw [(hrqo hq).2]; exact Or.inr hx)) hstep
      refine ⟨?_, by rw [hrc]; exact hmr⟩
      rcases hVcl x _ hx hb with h | ⟨z, o, hbz, h⟩
      · exact h _ (blockStep_target hstep)
      · rw [hbz] at hstep
        obtain ⟨v, hv, rfl⟩ := blockStep_brz hstep
        have hv' : read rc a' = some c := by unfold read; rw [hrc, hmr]
        rw [hv'] at hv
        cases hv
        exact h

end Formalization.SkaModel.RunSpec
