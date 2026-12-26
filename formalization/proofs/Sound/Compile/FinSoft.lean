import proofs.Sound.Compile.FinSoftW

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # (SOFT): the law of `+coerce-soft`

`coerceSoftM b rin np ned o` (the model of `+coerce-soft`, `proofs/Model/Ska/CoerceSoftArm.lean`): the walk
(`coerceSoftW`, whose law is `coerceSoftW_spec` of `FinSoftW.lean`), and, when the walk made a request, the
fail block (`+soft-cons` of the entry need and a call of the bell by subject) and one `+mono-try-call` per
request.  This file proves `SoftLaw` (`Fin.lean`) of the product, and the four facts that `straight_law_of`
(`FinStraight.lean`) takes at it.

1. `runFrom_agree_on`: two codes with the same blocks on a closed set of labels, on stores that agree below `N`.
2. `TopExt`, `monoTryLoop_top`, `tries_top`: what the loops of the tries add, statically: the new blocks jump
   down only, and the label handed back is the last one made.
3. `tries_sem`: the fold of the tries runs the requests in the order they were made (`applyReqs`), and goes to
   `fail` with the registers outside the needs of the requests untouched when one does not go through.
4. `softCons_sem`: the ops of `+soft-cons` rebuild a noun that has the parts of the entry need.
5. `soft_law`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. Two codes with the same blocks on a closed set, on stores that agree below `N` -/

/-- **Two codes with the same blocks on a set of labels** closed under the jumps of its blocks, every block of it
naming registers below `N` only: the runs from a label of the set, on stores that agree below `N`, are the
same. -/
theorem runFrom_agree_on {N : Nat} (C : Nat → Prop) (O : Oracle σ) (scry : Noun) (bl bl' : TM Blob)
    (rq : List Req)
    (hbl : ∀ o, C o → HoonMap.get bl' o = HoonMap.get bl o)
    (hreg : ∀ o b, C o → HoonMap.get bl o = some b → RegsBelow N b ∧ ∀ t ∈ finTargets b.fin, C t)
    (st : σ) (m m' : Regs) (tr : Trace) (j : Jmp) (hj : C j.there) (hja : ∀ r ∈ j.args.filterMap id, r < N)
    (hA : Agree N m m') :
    runFrom O bl rq scry st m tr j = runFrom O bl' rq scry st m' tr j :=
  runFrom_prep (P := fun _ => True) (Stable.true N) C (fun _ => [])
    (by
      intro o ho
      rw [hbl o ho]
      cases HoonMap.get bl o <;> rfl)
    (fun o b ho hb => ⟨(hreg o b ho hb).1, fun j hj => (hreg o b ho hb).2 _ (by
      rw [finTargets_getJmps]
      exact List.mem_map_of_mem hj)⟩)
    (fun o _ st tr a a' hA' _ => entryRel_same O scry st tr rfl hA')
    st m m' tr j hj hja hA trivial

/-! ## 2. The loops of the tries, statically -/

/-- **A later state of `gen` whose new blocks jump down only**: `GExt`, and every block at or above the old
`bo-gen` is below the new one and names labels below its own, none of them 0. -/
structure TopExt (g g' : Gen TM) : Prop where
  ext : GExt g g'
  new : ∀ k b, g.bo ≤ k → HoonMap.get g'.blocks k = some b → k < g'.bo ∧ ∀ t ∈ finTargets b.fin, t < k ∧ 0 < t

/-- No block at or above `bo-gen`. -/
def Tight (g : Gen TM) : Prop := ∀ k b, HoonMap.get g.blocks k = some b → k < g.bo

theorem TopExt.tight {g g' : Gen TM} (h : TopExt g g') : Tight g' := by
  intro k b hb
  by_cases hk : g.bo ≤ k
  · exact (h.new k b hk hb).1
  · exact Nat.lt_of_lt_of_le (Nat.lt_of_not_le hk) h.ext.bo

theorem TopExt.re {g : Gen TM} (hd : g.drop = false) (ht : Tight g) (n : Nat) : TopExt g { g with re := n } :=
  ⟨GExt.re hd n, fun k b hk hb => absurd (ht k b hb) (Nat.not_lt.2 hk)⟩

theorem TopExt.refl {g : Gen TM} (hd : g.drop = false) (ht : Tight g) : TopExt g g :=
  ⟨GExt.refl hd, fun k b hk hb => absurd (ht k b hb) (Nat.not_lt.2 hk)⟩

theorem TopExt.trans {g g1 g2 : Gen TM} (h1 : TopExt g g1) (h2 : TopExt g1 g2) : TopExt g g2 :=
  ⟨h1.ext.trans h2.ext, fun k b hk hb => by
    by_cases hk1 : g1.bo ≤ k
    · exact h2.new k b hk1 hb
    · have hlt := Nat.lt_of_not_le hk1
      rw [h2.ext.blocks k hlt] at hb
      exact ⟨Nat.lt_of_lt_of_le hlt h2.ext.bo, (h1.new k b hk hb).2⟩⟩

theorem TopExt.emit {g : Gen TM} (hd : g.drop = false) (ht : Tight g) (b : Blob)
    (hb : ∀ t ∈ finTargets b.fin, t < g.bo ∧ 0 < t) :
    TopExt g { g with bo := g.bo + 1, blocks := HoonMap.put g.blocks g.bo b } :=
  ⟨GExt.emit hd b, fun k b' hk hb' => by
    have hb'' : HoonMap.get (HoonMap.put g.blocks g.bo b) k = some b' := hb'
    rw [HoonMap.get_put] at hb''
    by_cases e : k = g.bo
    · rw [ite_eq_left e] at hb''
      cases hb''
      rw [e]
      exact ⟨Nat.lt_succ_self _, hb⟩
    · rw [ite_eq_right e] at hb''
      exact absurd (ht k b' hb'') (Nat.not_lt.2 hk)⟩

/-- **The loop of `+mono-try-call`, statically**: the new blocks jump down only, and the label handed back is
`o` with no block made, or the last label made. -/
theorem monoTryLoop_top (fail : Nat) : ∀ (ned : Need) (r o : Nat) (g g' : Gen TM) (o' : Nat),
    monoTryLoop fail ned r o g = some (o', g') → g.drop = false → Tight g → o < g.bo → fail < g.bo →
    0 < o → 0 < fail →
    TopExt g g' ∧ ((o' = o ∧ g'.bo = g.bo) ∨ (g.bo ≤ o' ∧ o' + 1 = g'.bo))
  | Need.none, r, o, g, g', o', h, hd, ht, _, _, _, _ => by
    have e : some (o, g) = some (o', g') := h
    cases e
    exact ⟨TopExt.refl hd ht, Or.inl ⟨rfl, rfl⟩⟩
  | Need.lax _ _ _ _, r, o, g, g', o', h, hd, _, _, _, _, _ => by simp [monoTryLoop, crashM] at h
  | Need.this rn, r, o, g, g', o', h, hd, ht, ho, _, ho0, _ => by
    unfold monoTryLoop at h
    split at h
    · simp [crashM] at h
    · obtain ⟨e0, e⟩ := emitC_at hd h
      rw [e, e0]
      exact ⟨TopExt.emit hd ht _ (by intro t htt; simp [finTargets, jmp0] at htt; rw [htt]; exact ⟨ho, ho0⟩),
        Or.inr ⟨Nat.le_refl _, rfl⟩⟩
  | Need.pair hh t, r, o, g, g', o', h, hd, ht, ho, hf, ho0, hf0 => by
    unfold monoTryLoop at h
    obtain ⟨rt, ga, h1, h⟩ := bindC_some h
    have e1 : some (g.re, { g with re := g.re + 1 }) = some (rt, ga) := h1
    cases e1
    obtain ⟨rh, gb, h2, h⟩ := bindC_some h
    have e2 : some (g.re + 1, { g with re := g.re + 1 + 1 }) = some (rh, gb) := h2
    cases e2
    have x0 : TopExt g { g with re := g.re + 1 + 1 } := TopExt.re hd ht _
    obtain ⟨ot, gc, h3, h⟩ := bindC_some h
    obtain ⟨d3, q3⟩ := monoTryLoop_top fail t _ _ _ _ _ h3 hd ht ho hf ho0 hf0
    have hot : ot < gc.bo ∧ 0 < ot := by
      have := d3.ext.bo
      have e : ({ g with re := g.re + 1 + 1 } : Gen TM).bo = g.bo := rfl
      rcases q3 with ⟨e1, _⟩ | ⟨e1, e2⟩ <;> omega
    obtain ⟨hot, hot0⟩ := hot
    have hfc : fail < gc.bo := Nat.lt_of_lt_of_le hf d3.ext.bo
    obtain ⟨oh, gd, h4, h⟩ := bindC_some h
    obtain ⟨d4, q4⟩ := monoTryLoop_top fail hh _ _ _ _ _ h4 d3.ext.drop d3.tight hot hfc hot0 hf0
    have hoh : oh < gd.bo ∧ 0 < oh := by
      have := d4.ext.bo
      rcases q4 with ⟨e1, _⟩ | ⟨e1, e2⟩ <;> omega
    obtain ⟨hoh, hoh0⟩ := hoh
    obtain ⟨os, ge, h5, h⟩ := bindC_some h
    obtain ⟨e5o, e5⟩ := emitC_at d4.ext.drop h5
    subst e5
    have x5 := TopExt.emit d4.ext.drop d4.tight ⟨[], [Pole.hed r (g.re + 1), Pole.tal r g.re], Termin.hop (jmp0 oh)⟩
      (by intro t' htt; simp [finTargets, jmp0] at htt; rw [htt]; exact ⟨hoh, hoh0⟩)
    obtain ⟨e6o, e6⟩ := emitC_at (g := { gd with bo := gd.bo + 1, blocks := HoonMap.put gd.blocks gd.bo _ })
      d4.ext.drop h
    subst e6
    have x6 := TopExt.emit (g := { gd with bo := gd.bo + 1, blocks := HoonMap.put gd.blocks gd.bo _ })
      d4.ext.drop x5.tight
      ⟨[], [], Termin.clq r (jmp0 os) (jmp0 fail)⟩
      (by
        intro t' htt
        simp [finTargets, jmp0] at htt
        have hb1 := d3.ext.bo
        have hb2 := d4.ext.bo
        show t' < gd.bo + 1 ∧ 0 < t'
        rcases htt with e | e
        · rw [e, e5o]; omega
        · rw [e]; omega)
    refine ⟨(((x0.trans d3).trans d4).trans x5).trans x6, Or.inr ⟨?_, ?_⟩⟩
    · have hb1 := d3.ext.bo
      have hb2 := d4.ext.bo
      have e : ({ g with re := g.re + 1 + 1 } : Gen TM).bo = g.bo := rfl
      rw [e6o]
      show g.bo ≤ gd.bo + 1
      omega
    · rw [e6o]
  | Need.both rn hh t, r, o, g, g', o', h, hd, ht, ho, hf, ho0, hf0 => by
    unfold monoTryLoop at h
    obtain ⟨rt, ga, h1, h⟩ := bindC_some h
    have e1 : some (g.re, { g with re := g.re + 1 }) = some (rt, ga) := h1
    cases e1
    obtain ⟨rh, gb, h2, h⟩ := bindC_some h
    have e2 : some (g.re + 1, { g with re := g.re + 1 + 1 }) = some (rh, gb) := h2
    cases e2
    have x0 : TopExt g { g with re := g.re + 1 + 1 } := TopExt.re hd ht _
    obtain ⟨ot, gc, h3, h⟩ := bindC_some h
    obtain ⟨d3, q3⟩ := monoTryLoop_top fail t _ _ _ _ _ h3 hd ht ho hf ho0 hf0
    have hot : ot < gc.bo ∧ 0 < ot := by
      have := d3.ext.bo
      have e : ({ g with re := g.re + 1 + 1 } : Gen TM).bo = g.bo := rfl
      rcases q3 with ⟨e1, _⟩ | ⟨e1, e2⟩ <;> omega
    obtain ⟨hot, hot0⟩ := hot
    have hfc : fail < gc.bo := Nat.lt_of_lt_of_le hf d3.ext.bo
    obtain ⟨oh, gd, h4, h⟩ := bindC_some h
    obtain ⟨d4, q4⟩ := monoTryLoop_top fail hh _ _ _ _ _ h4 d3.ext.drop d3.tight hot hfc hot0 hf0
    have hoh : oh < gd.bo ∧ 0 < oh := by
      have := d4.ext.bo
      rcases q4 with ⟨e1, _⟩ | ⟨e1, e2⟩ <;> omega
    obtain ⟨hoh, hoh0⟩ := hoh
    split at h
    · simp [crashM] at h
    · obtain ⟨os, ge, h5, h⟩ := bindC_some h
      obtain ⟨e5o, e5⟩ := emitC_at d4.ext.drop h5
      subst e5
      have x5 := TopExt.emit d4.ext.drop d4.tight
        ⟨[], [Pole.hed r (g.re + 1), Pole.tal r g.re, Pole.mov r rn], Termin.hop (jmp0 oh)⟩
        (by intro t' htt; simp [finTargets, jmp0] at htt; rw [htt]; exact ⟨hoh, hoh0⟩)
      obtain ⟨e6o, e6⟩ := emitC_at (g := { gd with bo := gd.bo + 1, blocks := HoonMap.put gd.blocks gd.bo _ })
        d4.ext.drop h
      subst e6
      have x6 := TopExt.emit (g := { gd with bo := gd.bo + 1, blocks := HoonMap.put gd.blocks gd.bo _ })
        d4.ext.drop x5.tight
        ⟨[], [], Termin.clq r (jmp0 os) (jmp0 fail)⟩
        (by
          intro t' htt
          simp [finTargets, jmp0] at htt
          have hb1 := d3.ext.bo
          have hb2 := d4.ext.bo
          show t' < gd.bo + 1 ∧ 0 < t'
          rcases htt with e | e
          · rw [e, e5o]; omega
          · rw [e]; omega)
      refine ⟨(((x0.trans d3).trans d4).trans x5).trans x6, Or.inr ⟨?_, ?_⟩⟩
      · have hb1 := d3.ext.bo
        have hb2 := d4.ext.bo
        have e : ({ g with re := g.re + 1 + 1 } : Gen TM).bo = g.bo := rfl
        rw [e6o]
        show g.bo ≤ gd.bo + 1
        omega
      · rw [e6o]

/-- **The fold of the tries, statically.** -/
theorem tries_top (fail : Nat) (F : Nat → Nat × Need → CM TM Nat)
    (hF : ∀ nxt p, F nxt p = monoTryLoop fail p.2 p.1 nxt) :
    ∀ (L : List (Nat × Need)) (o : Nat) (g g' : Gen TM) (first : Nat),
    L.foldlM F o g = some (first, g') → g.drop = false → Tight g → o < g.bo → fail < g.bo →
    0 < o → 0 < fail →
    TopExt g g' ∧ ((first = o ∧ g'.bo = g.bo) ∨ (g.bo ≤ first ∧ first + 1 = g'.bo))
  | [], o, g, g', first, h, hd, ht, _, _, _, _ => by
    have e : some (o, g) = some (first, g') := h
    cases e
    exact ⟨TopExt.refl hd ht, Or.inl ⟨rfl, rfl⟩⟩
  | p :: L, o, g, g', first, h, hd, ht, ho, hf, ho0, hf0 => by
    rw [List.foldlM_cons] at h
    obtain ⟨o1, g1, h1, h2⟩ := bindC_some h
    rw [hF] at h1
    obtain ⟨d1, q1⟩ := monoTryLoop_top fail _ _ _ _ _ _ h1 hd ht ho hf ho0 hf0
    have hb1 := d1.ext.bo
    have ho1 : o1 < g1.bo ∧ 0 < o1 := by rcases q1 with ⟨e1, _⟩ | ⟨e1, e2⟩ <;> omega
    obtain ⟨d2, q2⟩ := tries_top fail F hF L o1 g1 g' first h2 d1.ext.drop d1.tight ho1.1
      (Nat.lt_of_lt_of_le hf hb1) ho1.2 hf0
    have hb2 := d2.ext.bo
    refine ⟨d1.trans d2, ?_⟩
    rcases q1 with ⟨e1, e1'⟩ | ⟨e1, e1'⟩ <;> rcases q2 with ⟨e2, e2'⟩ | ⟨e2, e2'⟩
    · exact Or.inl ⟨e2.trans e1, e2'.trans e1'⟩
    · exact Or.inr ⟨by omega, e2'⟩
    · exact Or.inr ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, e2'⟩

/-! ## 3. The fold of the tries runs the requests in the order they were made -/

theorem liftS_ofGen_some {α : Type} {m : CM TM α} {g g1 : Gen TM} {a : α} (h : m g = some (a, g1)) :
    liftS m (GenSf.ofGen g) = some (a, GenSf.ofGen g1) := by
  show (m g).map _ = _
  rw [h]
  rfl

/-- **The fold of `+mono-try-call` over the requests** `L` (the head made last) toward the block `o`: the blocks
run the requests in the order `L.reverse`.  On a store `M` that agrees below `N` with `E`: if the requests go
through on `E` (`applyReqs`), the run from `first` is the run from `o` on a store that agrees below `N` with what
they give; if one does not, it is the run from `fail` on a store that is `M` below `N` outside the registers of
the needs of the requests. -/
theorem tries_sem (fail : Nat) (F : Nat → Nat × Need → CM TM Nat)
    (hF : ∀ nxt p, F nxt p = monoTryLoop fail p.2 p.1 nxt) :
    ∀ (L : List (Nat × Need)) (o : Nat) (g g' : Gen TM) (first : Nat),
    L.foldlM F o g = some (first, g') → StOK (GenSf.ofGen g) →
    (∀ p ∈ L, p.1 < g.re ∧ HoonMap.get g.cond p.1 = none ∧
      ∀ k ∈ flattenNeed p.2, k < g.re ∧ HoonMap.get g.cond k = none) →
    o < g.bo → fail < g.bo →
    (StOK (GenSf.ofGen g') ∧ g.re ≤ g'.re ∧ g'.cond = g.cond ∧ g.bo ≤ g'.bo ∧
      (∀ k, k < g.bo → HoonMap.get (unpM g') k = HoonMap.get (unpM g) k) ∧ first < g'.bo) ∧
    ∀ {σ : Type} (O : Oracle σ) (scry : Noun) (bl : TM Blob),
      (∀ y, g.bo ≤ y → y < g'.bo → HoonMap.get bl y = HoonMap.get (unpM g') y) →
      ∀ (N : Nat), N ≤ g.re → (∀ p ∈ L, p.1 < N) → (∀ p ∈ L, ∀ q ∈ L, p.1 ∉ flattenNeed q.2) →
      ∀ (st : σ) (E M : Regs) (tr : Trace), Agree N E M → (∀ p ∈ L, ∃ x, read p.1 E = some x) →
        (∀ E', applyReqs L.reverse E = some E' →
          ∃ M', runFrom O bl [] scry st M tr ⟨[], first⟩ = runFrom O bl [] scry st M' tr ⟨[], o⟩ ∧ Agree N E' M') ∧
        (applyReqs L.reverse E = none →
          ∃ M', runFrom O bl [] scry st M tr ⟨[], first⟩ = runFrom O bl [] scry st M' tr ⟨[], fail⟩ ∧
            ∀ x, x < N → (∀ p ∈ L, x ∉ flattenNeed p.2) → HoonMap.get M' x = HoonMap.get M x)
  | [], o, g, g', first, h, hok, _, ho, _ => by
    have e : some (o, g) = some (first, g') := h
    cases e
    refine ⟨⟨hok, Nat.le_refl _, rfl, Nat.le_refl _, fun _ _ => rfl, ho⟩, ?_⟩
    intro σ O scry bl _ N _ _ _ st E M tr hA _
    refine ⟨fun E' hE' => ?_, fun hE' => ?_⟩
    · have e : some E = some E' := hE'
      cases e
      exact ⟨M, rfl, hA⟩
    · have e : some E = none := hE'
      cases e
  | p :: L, o, g, g', first, h, hok, hL, ho, hf => by
    rw [List.foldlM_cons] at h
    obtain ⟨o1, g1, h1, h2⟩ := bindC_some h
    rw [hF] at h1
    obtain ⟨hp1, hp2, hp3⟩ := hL p (List.mem_cons_self ..)
    obtain ⟨⟨X, _⟩, hq, hsem⟩ := mono_loop fail p.2 p.1 o (GenSf.ofGen g) (GenSf.ofGen g1) o1 (liftS_ofGen_some h1) hok
      (fun t => HoonMap.get_empty t) hp1 (fun k hk => (hp3 k hk).1) hp2 (fun k hk => (hp3 k hk).2) ho hf
    have hre1 : g.re ≤ g1.re := X.re_le
    have hbo1 : g.bo ≤ g1.bo := X.bo_le
    have hc1 : g1.cond = g.cond := X.cond
    have hfr1 : ∀ k, k < g.bo → HoonMap.get (unpM g1) k = HoonMap.get (unpM g) k := X.frame
    have ho1 : o1 < g1.bo := by
      rcases hq with ⟨e1, _⟩ | ⟨_, e2, _⟩
      · rw [e1]; exact Nat.lt_of_lt_of_le ho hbo1
      · exact e2
    obtain ⟨⟨hok', hre2, hc2, hbo2, hfr2, hfi⟩, hsemL⟩ := tries_sem fail F hF L o1 g1 g' first h2 X.ok
      (fun q hq' => by
        obtain ⟨a1, a2, a3⟩ := hL q (List.mem_cons_of_mem _ hq')
        rw [hc1]
        exact ⟨Nat.lt_of_lt_of_le a1 hre1, a2, fun k hk => ⟨Nat.lt_of_lt_of_le (a3 k hk).1 hre1, (a3 k hk).2⟩⟩)
      ho1 (Nat.lt_of_lt_of_le hf hbo1)
    refine ⟨⟨hok', Nat.le_trans hre1 hre2, hc2.trans hc1, Nat.le_trans hbo1 hbo2,
      fun k hk => (hfr2 k (Nat.lt_of_lt_of_le hk hbo1)).trans (hfr1 k hk), hfi⟩, ?_⟩
    intro σ O scry bl hbl N hN hsrcN hsrc st E M tr hA hrd
    obtain ⟨ihS, ihN⟩ := hsemL O scry bl (fun y hy1 hy2 => hbl y (Nat.le_trans hbo1 hy1) hy2) N (Nat.le_trans hN hre1)
      (fun q hq' => hsrcN q (List.mem_cons_of_mem _ hq'))
      (fun q hq' q' hq'' => hsrc q (List.mem_cons_of_mem _ hq') q' (List.mem_cons_of_mem _ hq''))
      st E M tr hA (fun q hq' => hrd q (List.mem_cons_of_mem _ hq'))
    have hsplit : applyReqs (p :: L).reverse E = (applyReqs L.reverse E).bind (applyReqs [p]) := by
      rw [List.reverse_cons, applyReqs_append]
    -- one try, on the final code
    have hstep : ∀ (E1 M1 : Regs), applyReqs L.reverse E = some E1 → Agree N E1 M1 →
        ∃ x m' mF, read p.1 E1 = some x ∧
          runFrom O bl [] scry st M1 tr ⟨[], o1⟩ =
            runFrom O bl [] scry st m' tr ⟨[], if fits p.2 x = true then o else fail⟩ ∧
          fillNeed whole (trim p.2 x) x M1 = some mF ∧ Agree g.re mF m' := by
      intro E1 M1 e1 hA1
      obtain ⟨x, hx⟩ := hrd p (List.mem_cons_self ..)
      have hgetE : HoonMap.get E1 p.1 = HoonMap.get E p.1 :=
        applyReqs_frame L.reverse E E1 e1 p.1 (fun q hq' => hsrc p (List.mem_cons_self ..) q
          (List.mem_cons_of_mem _ (List.mem_reverse.1 hq')))
      have hx1 : read p.1 E1 = some x := by
        unfold read at hx ⊢
        rw [hgetE]
        exact hx
      have hxM : read p.1 M1 = some x := by
        rw [read_agree hA1 (hsrcN p (List.mem_cons_self ..))]
        exact hx1
      obtain ⟨m', mF, hr, hfill, hAg⟩ := hsem O scry bl Hook.idle []
        (fun y hy1 hy2 => ⟨(hbl y hy1 (Nat.lt_of_lt_of_le hy2 hbo2)).trans (hfr2 y hy2), Hook.idle_inert y,
          fun _ => rfl⟩)
        st M1 M1 tr x (fun _ => rfl) (fun _ => rfl) hxM
      rw [runSoft_idle, runSoft_idle] at hr
      exact ⟨x, m', mF, hx1, hr, hfill, hAg⟩
    refine ⟨fun E' hE' => ?_, fun hE' => ?_⟩
    · rw [hsplit] at hE'
      cases e1 : applyReqs L.reverse E with
      | none => rw [e1] at hE'; cases hE'
      | some E1 =>
        rw [e1] at hE'
        obtain ⟨M1, hrun1, hA1⟩ := ihS E1 e1
        obtain ⟨x, m', mF, hx1, hr, hfill, hAg⟩ := hstep E1 M1 e1 hA1
        have hE'' : (fillNeed whole p.2 x E1).bind (applyReqs []) = some E' := by
          have h3 : applyReqs [p] E1 = some E' := hE'
          rw [applyReqs_cons, hx1] at h3
          exact h3
        cases e2 : fillNeed whole p.2 x E1 with
        | none => rw [e2] at hE''; cases hE''
        | some E2 =>
          rw [e2] at hE''
          have e3 : some E2 = some E' := hE''
          cases e3
          have hfit : fits p.2 x = true := by
            rw [← fillNeed_isSome whole p.2 x E1, e2]; rfl
          rw [ite_eq_left hfit] at hr
          rw [trim_fits _ _ hfit] at hfill
          obtain ⟨a, ha, hAa⟩ := fillNeed_agree_some whole p.2 x hA1 hfill
          rw [e2] at ha
          cases ha
          exact ⟨m', hrun1.trans hr, Agree.trans hAa (hAg.le hN)⟩
    · rw [hsplit] at hE'
      cases e1 : applyReqs L.reverse E with
      | none =>
        obtain ⟨M', hrun, hfr⟩ := ihN e1
        exact ⟨M', hrun, fun x hx hxn => hfr x hx (fun q hq' => hxn q (List.mem_cons_of_mem _ hq'))⟩
      | some E1 =>
        rw [e1] at hE'
        obtain ⟨M1, hrun1, hA1⟩ := ihS E1 e1
        obtain ⟨x, m', mF, hx1, hr, hfill, hAg⟩ := hstep E1 M1 e1 hA1
        have hE'' : (fillNeed whole p.2 x E1).bind (applyReqs []) = none := by
          have h3 : applyReqs [p] E1 = none := hE'
          rw [applyReqs_cons, hx1] at h3
          exact h3
        have hnf : fits p.2 x = false := by
          cases e2 : fillNeed whole p.2 x E1 with
          | none => exact fits_false_of_fill e2
          | some E2 => rw [e2] at hE''; cases hE''
        rw [hnf] at hr
        refine ⟨m', hrun1.trans hr, fun y hy hyn => ?_⟩
        have hy1 : y ∉ flattenNeed (trim p.2 x) := fun hc => hyn p (List.mem_cons_self ..) (trim_regs _ _ _ hc)
        rw [hAg y (Nat.lt_of_lt_of_le hy hN), fillNeed_get whole _ x M1 mF hfill y hy1, hA1 y hy,
          applyReqs_frame L.reverse E E1 e1 y (fun q hq' => hyn q (List.mem_cons_of_mem _ (List.mem_reverse.1 hq'))),
          hA y hy]

/-! ## 4. The ops of `+soft-cons` -/

theorem read_frame {m m' : Regs} {r : Nat} (h : HoonMap.get m' r = HoonMap.get m r) : read r m' = read r m := by
  unfold read; rw [h]

/-- **The ops of `+soft-cons`** (no `tom`) for a need whose registers are below `re-gen`: only `re-gen` moves;
the ops name registers of the need and new ones; on a store that holds the parts of a noun by the need they
return, leave the store as it was below the old `re-gen`, and put in `rub` a noun with the same parts by the
need (a part outside the need is what the sock has there). -/
theorem softCons_sem : ∀ (nd : Need) (axe : Nat) (k : Sock) (g g' : Gen TM) (wal : List SoftWalk)
    (kon : List Pole) (rub : Nat),
    softConsM [] nd axe k g = some ((wal, kon, rub), g') → (∀ r ∈ flattenNeed nd, r < g.re) →
    (∃ n, g' = { g with re := n }) ∧ g.re ≤ g'.re ∧ rub < g'.re ∧ (rub ∈ flattenNeed nd ∨ g.re ≤ rub) ∧
    (∀ p ∈ kon, ∀ x ∈ Opt.poleRegs p, x < g'.re ∧ (x ∈ flattenNeed nd ∨ g.re ≤ x)) ∧
    ∀ {σ : Type} (O : Oracle σ) (scry : Noun) (st : σ) (tr : Trace) (v : Noun) (M : Regs), Holds nd v M →
      ∃ M2 x, runOps O scry st M tr kon = some (Tone.zero (A 0), M2, tr, st) ∧
        (∀ y, y < g.re → HoonMap.get M2 y = HoonMap.get M y) ∧ read rub M2 = some x ∧
        Reb (needToOrd nd) k v x
  | Need.this r, axe, k, g, g', wal, kon, rub, h, hlt => by
    unfold softConsM at h
    have e : some ((([] : List SoftWalk), ([] : List Pole), r), g) = some ((wal, kon, rub), g') := h
    cases e
    have hr : r < g.re := hlt r (by simp [flattenNeed])
    refine ⟨⟨g.re, rfl⟩, Nat.le_refl _, hr, Or.inl (by simp [flattenNeed]), (fun p hp => nomatch hp), ?_⟩
    intro σ O scry st tr v M hh
    exact ⟨M, v, rfl, fun _ _ => rfl, read_of_get hh, Reb.refl _ _ _⟩
  | Need.both r hd tl, axe, k, g, g', wal, kon, rub, h, hlt => by
    unfold softConsM at h
    have e : some ((([] : List SoftWalk), ([] : List Pole), r), g) = some ((wal, kon, rub), g') := h
    cases e
    have hr : r < g.re := hlt r (by simp [flattenNeed])
    refine ⟨⟨g.re, rfl⟩, Nat.le_refl _, hr, Or.inl (by simp [flattenNeed]), (fun p hp => nomatch hp), ?_⟩
    intro σ O scry st tr v M hh
    cases v with
    | atom a => exact hh.elim
    | cell a b => exact ⟨M, _, rfl, fun _ _ => rfl, read_of_get hh.1, Reb.refl _ _ _⟩
  | Need.lax _ _ _ _, axe, k, g, g', wal, kon, rub, h, hlt => by
    unfold softConsM at h
    simp [List.lookup, crashM] at h
  | Need.none, axe, k, g, g', wal, kon, rub, h, hlt => by
    unfold softConsM at h
    cases k with
    | void =>
      have e : (none : Option ((List SoftWalk × List Pole × Nat) × Gen TM)) = some ((wal, kon, rub), g') := h
      cases e
    | mk c d =>
      have e : some ((([] : List SoftWalk), [Pole.imm d g.re], g.re), ({ g with re := g.re + 1 } : Gen TM)) =
          some ((wal, kon, rub), g') := h
      cases e
      refine ⟨⟨_, rfl⟩, Nat.le_succ _, Nat.lt_succ_self _, Or.inr (Nat.le_refl _), ?_, ?_⟩
      · intro p hp x hx
        simp at hp
        subst hp
        simp [Opt.poleRegs] at hx
        subst hx
        exact ⟨Nat.lt_succ_self _, Or.inr (Nat.le_refl _)⟩
      · intro σ O scry st tr v M hh
        refine ⟨HoonMap.put M g.re (some d), d, rfl, fun y hy => ?_, ?_, Or.inr ⟨c, d, rfl, rfl⟩⟩
        · rw [HoonMap.get_put, ite_eq_right (Nat.ne_of_lt hy)]
        · exact read_of_get (by rw [HoonMap.get_put, ite_eq_left rfl])
  | Need.pair hd tl, axe, k, g, g', wal, kon, rub, h, hlt => by
    unfold softConsM at h
    have h' : (softConsM [] hd (Hoon.pegF axe 2) (So.hed k) >>= fun x =>
        softConsM [] tl (Hoon.pegF axe 3) (So.tel k) >>= fun y => re >>= fun r =>
          (pure (x.1 ++ y.1, x.2.1 ++ y.2.1 ++ [Pole.con x.2.2 y.2.2 r], r) :
            CM TM (List SoftWalk × List Pole × Nat))) g = some ((wal, kon, rub), g') := h
    obtain ⟨⟨wh, oh, rh⟩, g1, h1, h'⟩ := bindC_some h'
    obtain ⟨⟨wt, ot, rt⟩, g2, h2, h'⟩ := bindC_some h'
    have e : some ((wh ++ wt, oh ++ ot ++ [Pole.con rh rt g2.re], g2.re), ({ g2 with re := g2.re + 1 } : Gen TM)) =
        some ((wal, kon, rub), g') := h'
    cases e
    have hlt1 : ∀ r ∈ flattenNeed hd, r < g.re := fun r hr => hlt r (mem_pair_left hr)
    obtain ⟨⟨n1, e1⟩, hre1, hrh, hrh', hk1, hs1⟩ := softCons_sem hd _ _ g g1 wh oh rh h1 hlt1
    have hlt2 : ∀ r ∈ flattenNeed tl, r < g1.re :=
      fun r hr => Nat.lt_of_lt_of_le (hlt r (mem_pair_right hr)) hre1
    obtain ⟨⟨n2, e2⟩, hre2, hrt, hrt', hk2, hs2⟩ := softCons_sem tl _ _ g1 g2 wt ot rt h2 hlt2
    refine ⟨⟨g2.re + 1, by rw [e2, e1]⟩, by show g.re ≤ g2.re + 1; omega, Nat.lt_succ_self _,
      Or.inr (Nat.le_trans hre1 hre2), ?_, ?_⟩
    · intro p hp x hx
      show x < g2.re + 1 ∧ _
      simp only [List.mem_append, List.mem_singleton] at hp
      rcases hp with (hp | hp) | hp
      · obtain ⟨a1, a2⟩ := hk1 p hp x hx
        exact ⟨by omega, a2.imp mem_pair_left id⟩
      · obtain ⟨a1, a2⟩ := hk2 p hp x hx
        exact ⟨by omega, a2.imp mem_pair_right (fun a => Nat.le_trans hre1 a)⟩
      · subst hp
        simp [Opt.poleRegs] at hx
        rcases hx with rfl | rfl | rfl
        · exact ⟨by omega, hrh'.imp mem_pair_left id⟩
        · exact ⟨by omega, hrt'.imp mem_pair_right (fun a => Nat.le_trans hre1 a)⟩
        · exact ⟨Nat.lt_succ_self _, Or.inr (Nat.le_trans hre1 hre2)⟩
    · intro σ O scry st tr v M hh
      cases v with
      | atom a => exact hh.elim
      | cell a b =>
        obtain ⟨M1, xh, r1, f1, rd1, so1⟩ := hs1 O scry st tr a M hh.1
        have hh2 : Holds tl b M1 := Holds.congr tl b M M1 (fun x hx => f1 x (hlt x (mem_pair_right hx))) hh.2
        obtain ⟨M2, xt, r2, f2, rd2, so2⟩ := hs2 O scry st tr b M1 hh2
        have rd1' : read rh M2 = some xh := (read_frame (f2 rh hrh)).trans rd1
        refine ⟨HoonMap.put M2 g2.re (some (C xh xt)), C xh xt, ?_, fun y hy => ?_, ?_, ?_⟩
        · rw [runOps_append, runOps_append, r1]
          simp only [Option.bind_some]
          rw [r2]
          simp only [Option.bind_some]
          simp [runOps, execPole, localPole, rd1', rd2, store]
        · rw [HoonMap.get_put, ite_eq_right (by omega), f2 y (by omega), f1 y hy]
        · exact read_of_get (by rw [HoonMap.get_put, ite_eq_left rfl])
        · exact Or.inr ⟨xh, xt, rfl, so1, so2⟩

/-! ## 5. The law of `+coerce-soft` -/

/-- `+bake-need` hands back no `%lax`. -/
theorem bakeGo_noLax : ∀ (ned : Need) (k : Sock) (imm : List (Nat × Noun)) (res : Need × List (Nat × Noun)),
    bakeGo ned k imm = some res → noLax res.1 = true
  | Need.none, k, imm, res, h => by
    rcases bakeGo_inv h with ⟨_, i, _, rfl⟩ | ⟨_, hr⟩
    · rfl
    · cases hr; rfl
  | Need.this r, k, imm, res, h => by
    rcases bakeGo_inv h with ⟨_, i, _, rfl⟩ | ⟨_, hr⟩
    · rfl
    · cases hr; rfl
  | Need.lax _ _ _ _, k, imm, res, h => by
    rcases bakeGo_inv h with ⟨_, i, _, rfl⟩ | ⟨_, hr⟩
    · rfl
    · exact hr.elim
  | Need.pair p q, k, imm, res, h => by
    rcases bakeGo_inv h with ⟨_, i, _, rfl⟩ | ⟨_, hr⟩
    · rfl
    · obtain ⟨l, rr, hp, hq, rfl⟩ := hr
      show noLax (consNeed l.1 rr.1) = true
      unfold consNeed
      split
      · rfl
      · show (noLax l.1 && noLax rr.1) = true
        rw [bakeGo_noLax p _ _ _ hp, bakeGo_noLax q _ _ _ hq]; rfl
  | Need.both r hh t, k, imm, res, h => by
    rcases bakeGo_inv h with ⟨_, i, _, rfl⟩ | ⟨_, hr⟩
    · rfl
    · obtain ⟨l, rr, hp, hq, rfl⟩ := hr
      show noLax (if l.1 = Need.none ∧ rr.1 = Need.none then Need.this r else Need.both r l.1 rr.1) = true
      split
      · rfl
      · show (noLax l.1 && noLax rr.1) = true
        rw [bakeGo_noLax hh _ _ _ hp, bakeGo_noLax t _ _ _ hq]; rfl

theorem jumpOpR_sub_targets (b : Bell) (rin : Option Ring) (rub : Nat) :
    finTargets (jumpOpR b rin (some rub) []) = [] := by
  cases rin <;> rfl

theorem jumpOpR_sub_regs (b : Bell) (rin : Option Ring) (rub : Nat) :
    Opt.finRegs (jumpOpR b rin (some rub) []) = [rub] := by
  cases rin <;> rfl

theorem jumpOpR_sub_ren (u : Nat → Nat) (b : Bell) (rin : Option Ring) (rub : Nat) :
    renFin u (jumpOpR b rin (some rub) []) = jumpOpR b rin (some (u rub)) [] := by
  cases rin <;> rfl

theorem jumpOpR_sub_step (O : Oracle σ) (scry : Noun) (b : Bell) (rin : Option Ring) (rub : Nat) (st : σ)
    (m : Regs) (tr : Trace) :
    finStep O scry (jumpOpR b rin (some rub) []) st m tr =
      (read rub m).bind fun v => (O.call st b true [v] tr scry).map .inl := by
  cases rin <;> rfl

/-- **(SOFT), the law of `+coerce-soft`.**  `g` is a state without soft calls that emits code, `ned` the need of
the code at its block `o` (no `%lax`, registers apart, below `re-gen`, no proxies), `o` is not 0 and no
terminator names 0 or `o`.  Then the product `(nd, first)` in `g'` meets `SoftLaw`, and the four facts that
`straight_law_of` takes hold of it. -/
theorem soft_law {b : Bell} {rin : Option Ring} {np : NeedOrd} {ned : Need} {o : Nat} {g g' : Gen TM} {nd : Need}
    {first : Nat} (hok : StOK (GenSf.ofGen g)) (hnl : noLax ned = true) (hnd : (flattenNeed ned).Nodup)
    (hlt : ∀ r ∈ flattenNeed ned, r < g.re) (hnp : ∀ r ∈ flattenNeed ned, HoonMap.get g.cond r = none)
    (ho : o < g.bo) (ho0 : 0 < o)
    (htgt0 : ∀ k b', HoonMap.get g.blocks k = some b' → 0 ∉ finTargets b'.fin)
    (hback : ∀ k b', HoonMap.get g.blocks k = some b' → o ∉ finTargets b'.fin)
    (h : coerceSoftM b rin np ned o g = some ((nd, first), g')) :
    SoftLaw b g ned o g' nd first ∧ (flattenNeed nd).Nodup ∧
    (∀ r ∈ flattenNeed nd, HoonMap.get g'.cond r = none) ∧
    (∀ k b', HoonMap.get g'.blocks k = some b' → 0 ∉ finTargets b'.fin) ∧
    (∀ k b', HoonMap.get g'.blocks k = some b' → first ∉ finTargets b'.fin) := by
  unfold coerceSoftM at h
  obtain ⟨⟨nd0, req⟩, g1, hw, h⟩ := bindC_some h
  obtain ⟨new, hreq, W⟩ := coerceSoftW_spec np ned [] g g1 nd0 req hw hlt hnd
  rw [List.append_nil] at hreq
  subst hreq
  obtain ⟨gg, g1', hget, h⟩ := bindC_some h
  have e : some (g1, g1) = some (gg, g1') := hget
  cases e
  obtain ⟨n, e1⟩ := W.gen
  subst e1
  have hn : g.re ≤ n := W.re_le
  have hd : g.drop = false := hok.nodrop
  have hcn : ∀ x, g.re ≤ x → HoonMap.get g.cond x = none := by
    intro x hx
    cases hc : HoonMap.get g.cond x with
    | none => rfl
    | some e => exact absurd (hok.cond x e hc).1 (Nat.not_lt.2 hx)
  have hnpn : ∀ r ∈ flattenNeed nd0, HoonMap.get g.cond r = none := fun r hr =>
    (W.regs r hr).elim (hnp r) (fun a => hcn r a.1)
  have hndlt : ∀ r ∈ flattenNeed nd0, r < n := fun r hr =>
    (W.regs r hr).elim (fun a => Nat.lt_of_lt_of_le (hlt r a) hn) (fun a => a.2)
  -- the stores of the two needs on a subject that has the parts of both
  have hfillA : ∀ (subj : Noun) (m' E' : Regs), fillNeed whole nd0 subj HoonMap.empty = some m' →
      Holds ned subj E' → (∀ x, x < g.re → x ∉ flattenNeed ned → HoonMap.get E' x = HoonMap.get m' x) →
      ∃ a, fillNeed whole ned subj HoonMap.empty = some a ∧ Agree g.re a E' := by
    intro subj m' E' hfill hHn hfr
    obtain ⟨a, ha, hga⟩ := fill_holds (m := HoonMap.empty) hnl hHn hnd
    refine ⟨a, ha, fun x hx => ?_⟩
    by_cases hxn : x ∈ flattenNeed ned
    · exact (hga x hxn).symm
    · rw [fillNeed_get whole ned subj _ a ha x hxn, hfr x hx hxn,
        fillNeed_get whole nd0 subj _ m' hfill x (fun hc => (W.regs x hc).elim hxn (fun a => absurd hx (Nat.not_lt.2 a.1)))]
  have hregs : ∀ k b', HoonMap.get (unpM g) k = some b' → RegsBelow g.re b' ∧ ∀ t ∈ finTargets b'.fin, t < g.bo := by
    intro k b' hb'
    refine ⟨unpM_regs hok hb', ?_⟩
    rw [get_unpM] at hb'
    cases hg : HoonMap.get g.blocks k with
    | none => rw [hg] at hb'; cases hb'
    | some b0 =>
      rw [hg] at hb'
      cases hb'
      show ∀ t ∈ finTargets (renFin _ b0.fin), t < g.bo
      rw [finTargets_renFin]
      exact (hok.lab k b0 hg).2
  by_cases hc : req = [] ∨ ({ g with re := n } : Gen TM).drop = true
  · -- no request: the code handed in
    rw [ite_eq_left hc] at h
    have e : some ((nd0, o), ({ g with re := n } : Gen TM)) = some ((nd, first), g') := h
    injection e with e
    injection e with ea eb
    injection ea with ea1 ea2
    have ea1' := ea1.symm
    subst ea1' ea2 eb
    have hnew : req = [] := hc.elim id (fun a => by rw [show ({ g with re := n } : Gen TM).drop = g.drop from rfl, hd] at a; cases a)
    subst hnew
    refine ⟨?_, W.nodup, hnpn, htgt0, hback⟩
    intro σ O st trace scry subj m' hfit hfill
    have hH : Holds nd subj m' := holds_fill whole nd subj _ m' hfill W.nodup
    have hHn : Holds ned subj m' := W.sem1 subj m' m' hH rfl
    obtain ⟨a, ha, hAg⟩ := hfillA subj m' m' hfill hHn (fun _ _ _ => rfl)
    rw [ha]
    exact (runFrom_agree_on (N := g.re) (fun k => k < g.bo) O scry (unpM g) (unpM g) [] (fun _ _ => rfl)
      (fun k b' _ hb' => hregs k b' hb') st a m' trace (jmp0 o) ho (fun r hr => nomatch hr) hAg).symm
  · rw [ite_eq_right hc] at h
    obtain ⟨⟨wal, kon, rub⟩, g2, hsc, h⟩ := bindC_some h
    obtain ⟨fail, g3, hem, h⟩ := bindC_some h
    obtain ⟨first', g4, hfo, h⟩ := bindC_some h
    have e : some ((nd0, first'), g4) = some ((nd, first), g') := h
    injection e with e
    injection e with ea eb
    injection ea with ea1 ea2
    have ea1' := ea1.symm
    have ea2' := ea2.symm
    have eb' := eb.symm
    subst ea1' ea2' eb'
    obtain ⟨⟨n2, e2⟩, hre2, hrub, hrub', hkon, hscs⟩ := softCons_sem nd 1 b.less _ g2 wal kon rub hsc hndlt
    subst e2
    have hn2 : n ≤ n2 := hre2
    obtain ⟨ef, e3⟩ := emitC_at (g := { { g with re := n } with re := n2 }) hd hem
    subst e3
    subst ef
    have hok2 : StOK (GenSf.ofGen ({ { g with re := n } with re := n2 } : Gen TM)) :=
      StOK_rew (StOK_rew hok hn) hn2
    have hkonlt : ∀ p ∈ kon, ∀ x ∈ Opt.poleRegs p, x < n2 := fun p hp x hx => (hkon p hp x hx).1
    have hok3 :=
      StOK_emit hok2 ⟨[], kon, jumpOpR b rin (some rub) []⟩
        (by intro t ht; rw [jumpOpR_sub_targets] at ht; cases ht)
        (by
          intro x hx
          simp only [Opt.blockDefs, List.nil_append, List.mem_filterMap] at hx
          obtain ⟨p, hp, hpx⟩ := hx
          exact hkonlt p hp x (aliasDst_regs hpx))
        (by
          intro x hx
          rw [List.mem_append, jumpOpR_sub_regs, List.mem_flatMap] at hx
          rcases hx with ⟨p, hp, hpx⟩ | hx
          · exact hkonlt p hp x hpx
          · simp at hx; rw [hx]; exact hrub)
        (by intro t ht; rw [jumpOpR_sub_targets] at ht; cases ht)
    have hsrcn : ∀ p ∈ req, p.1 < n := fun p hp => (W.src p hp).2.1
    obtain ⟨⟨hok', hre4, hc4, hbo4, hfr4, hfi⟩, hsem⟩ := tries_sem g.bo _ (fun nxt p => by obtain ⟨r, n⟩ := p; rfl) req o _ g' first hfo hok3
      (fun p hp => ⟨Nat.lt_of_lt_of_le (hsrcn p hp) hn2, hcn _ (W.src p hp).1,
        fun k hk => ⟨Nat.lt_of_lt_of_le (hlt k (W.sub p hp k hk).1) (Nat.le_trans hn hn2), hnp k (W.sub p hp k hk).1⟩⟩)
      (Nat.lt_succ_of_lt ho) (Nat.lt_succ_self _)
    obtain ⟨hT, hq⟩ := tries_top g.bo _ (fun nxt p => by obtain ⟨r, n⟩ := p; rfl) req o _ g' first hfo hok3.nodrop
      (fun k b' hb' => (hok3.lab k b' hb').1) (Nat.lt_succ_of_lt ho) (Nat.lt_succ_self _) ho0 (Nat.lt_of_le_of_lt (Nat.zero_le _) ho)
    -- the blocks of the product: an old block, the fail block, or a block of a try
    have hblk : ∀ k b', HoonMap.get g'.blocks k = some b' →
        (k < g.bo ∧ HoonMap.get g.blocks k = some b') ∨ finTargets b'.fin = [] ∨
        (g.bo + 1 ≤ k ∧ k < g'.bo ∧ ∀ t ∈ finTargets b'.fin, t < k ∧ 0 < t) := by
      intro k b' hb'
      by_cases hk : g.bo + 1 ≤ k
      · exact Or.inr (Or.inr ⟨hk, hT.new k b' hk hb'⟩)
      · rw [hT.ext.blocks k (Nat.lt_of_not_le hk)] at hb'
        have hb'' : HoonMap.get (HoonMap.put g.blocks g.bo ⟨[], kon, jumpOpR b rin (some rub) []⟩) k = some b' := hb'
        rw [HoonMap.get_put] at hb''
        by_cases e : k = g.bo
        · rw [ite_eq_left e] at hb''
          cases hb''
          exact Or.inr (Or.inl (jumpOpR_sub_targets b rin rub))
        · rw [ite_eq_right e] at hb''
          exact Or.inl ⟨(hok.lab k b' hb'').1, hb''⟩
    have hcond : g'.cond = g.cond := hc4
    have hbo3 : g.bo + 1 ≤ g'.bo := hbo4
    refine ⟨?_, W.nodup, fun r hr => by rw [hcond]; exact hnpn r hr, fun k b' hb' h0 => ?_, fun k b' hb' hf => ?_⟩
    · intro σ O st trace scry subj m' hfit hfill
      have hH : Holds nd subj m' := holds_fill whole nd subj _ m' hfill W.nodup
      obtain ⟨hS, hN⟩ := hsem O scry (unpM g') (fun _ _ _ => rfl) n hn2 hsrcn
        (fun p hp q hq hc => (W.sub q hq p.1 hc).2 (W.src p hp).2.2) st m' m' trace (Agree.refl _ _)
        (fun p hp => by
          obtain ⟨u, hu⟩ := Holds.defd nd subj m' hH p.1 (W.src p hp).2.2
          exact ⟨u, read_of_get hu⟩)
      cases ea : applyReqs req.reverse m' with
      | some E' =>
        obtain ⟨M', hrun, hAg⟩ := hS E' ea
        have hHn : Holds ned subj E' := W.sem1 subj m' E' hH ea
        obtain ⟨a, ha, hAa⟩ := hfillA subj m' E' hfill hHn (fun x _ hxn =>
          applyReqs_frame req.reverse m' E' ea x (fun p hp hc => hxn (W.sub p (List.mem_reverse.1 hp) x hc).1))
        rw [ha]
        show runFrom O (unpM g') [] scry st m' trace ⟨[], first⟩ = runFrom O (unpM g) [] scry st a trace ⟨[], o⟩
        rw [hrun]
        refine (runFrom_agree_on (N := g.re) (fun k => k < g.bo) O scry (unpM g) (unpM g') []
          (fun k hk => ?_) (fun k b' _ hb' => hregs k b' hb') st a M' trace ⟨[], o⟩ ho (fun r hr => nomatch hr)
          (Agree.trans hAa (hAg.le hn))).symm
        rw [hfr4 k (Nat.lt_succ_of_lt hk), get_unpM, get_unpM]
        show (HoonMap.get (HoonMap.put g.blocks g.bo _) k).map _ = _
        rw [HoonMap.get_put, ite_eq_right (Nat.ne_of_lt hk)]
      | none =>
        obtain ⟨M', hrun, hfr⟩ := hN ea
        cases ef : fillNeed whole ned subj HoonMap.empty with
        | some a =>
          have hfit' : fits ned subj = true := by rw [← fillNeed_isSome whole ned subj HoonMap.empty, ef]; rfl
          have := W.sem2 subj m' hH hfit'
          rw [ea] at this
          cases this
        | none =>
          have hH' : Holds nd subj M' := Holds.congr nd subj m' M'
            (fun x hx => hfr x (hndlt x hx) (fun p hp hc => (W.sub p hp x hc).2 hx)) hH
          obtain ⟨M2, x, hops, _, hrd, hso⟩ := hscs O scry st trace subj M' hH'
          refine ⟨x, hso, ?_⟩
          show runFrom O (unpM g') [] scry st m' trace ⟨[], first⟩ = _
          rw [hrun]
          have hgetf : HoonMap.get (unpM g') g.bo = some ⟨[], kon, jumpOpR b rin (some rub) []⟩ := by
            rw [hfr4 g.bo (Nat.lt_succ_self _), get_unpM]
            show (HoonMap.get (HoonMap.put g.blocks g.bo _) g.bo).map _ = _
            rw [HoonMap.get_put, ite_eq_left rfl]
            show some (renBlob (unproxy g.cond) ⟨[], kon, jumpOpR b rin (some rub) []⟩) = _
            have hu : ∀ p ∈ kon, ∀ y ∈ Opt.poleRegs p, unproxy g.cond y = y := fun p hp y hy =>
              unproxy_fix ((hkon p hp y hy).2.elim (hnpn y) (fun a => hcn y (Nat.le_trans hn a)))
            have hurub : unproxy g.cond rub = rub :=
              unproxy_fix (hrub'.elim (hnpn rub) (fun a => hcn rub (Nat.le_trans hn a)))
            have hmap : kon.map (renPole (unproxy g.cond)) = kon := by
              have : kon.map (renPole (unproxy g.cond)) = kon.map id :=
                List.map_congr_left (fun p hp => renPole_id _ p (hu p hp))
              rw [this, List.map_id]
            unfold renBlob
            simp only [List.map_nil, hmap, jumpOpR_sub_ren, hurub]
          rw [runFrom_eq, hgetf]
          simp only [Option.bind_some]
          have hbs : blockStep O scry ⟨[], kon, jumpOpR b rin (some rub) []⟩ [] st M' trace ⟨[], g.bo⟩ =
              (O.call st b true [x] trace scry).map .inl := by
            have hev : evalPass [] [] M' = some M' := rfl
            unfold blockStep
            rw [hev]
            simp only [Option.bind_some]
            show (runOps O scry st M' trace kon).bind _ = _
            rw [hops]
            simp only [Option.bind_some]
            rw [jumpOpR_sub_step, hrd]
            rfl
          show (blockStep O scry ⟨[], kon, jumpOpR b rin (some rub) []⟩ [] st M' trace ⟨[], g.bo⟩).bind _ = _
          rw [hbs]
          cases O.call st b true [x] trace scry <;> rfl
    · rcases hblk k b' hb' with ⟨_, hg⟩ | hg | ⟨_, _, hg⟩
      · exact htgt0 k b' hg h0
      · rw [hg] at h0; cases h0
      · exact absurd (hg 0 h0).2 (Nat.lt_irrefl 0)
    · rcases hblk k b' hb' with ⟨hk, hg⟩ | hg | ⟨hk1, hk2, hg⟩
      · rcases hq with ⟨e1, _⟩ | ⟨e1, _⟩
        · rw [e1] at hf; exact hback k b' hg hf
        · have h1 : first < g.bo := (hok.lab k b' hg).2 first hf
          have e1' : g.bo + 1 ≤ first := e1
          clear e1 hT hsem hok3 hok2
          omega
      · rw [hg] at hf; cases hf
      · rcases hq with ⟨_, e2⟩ | ⟨_, e2⟩
        · have e2' : g'.bo = g.bo + 1 := e2
          omega
        · have := (hg first hf).1
          omega

end Formalization.SkaModel.RunSpec
