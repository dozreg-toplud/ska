import lemmas.Fin.FinSoftW

/-! # (SOFT), part two: the law of `+coerce-soft` (track FIN, run four, 2026-12-20)

`coerceSoftM b rin np ned o` (the model of Hoon lines 6673 to 6740, `Run/Model/Ska/CoerceSoftArm.lean`): the walk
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
`bo-gen` is below the new one and names labels below its own. -/
structure TopExt (g g' : Gen TM) : Prop where
  ext : GExt g g'
  new : ∀ k b, g.bo ≤ k → HoonMap.get g'.blocks k = some b → k < g'.bo ∧ ∀ t ∈ finTargets b.fin, t < k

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
    (hb : ∀ t ∈ finTargets b.fin, t < g.bo) :
    TopExt g { g with bo := g.bo + 1, blocks := HoonMap.put g.blocks g.bo b } :=
  ⟨GExt.emit hd b, fun k b' hk hb' => by
    have hb'' : HoonMap.get (HoonMap.put g.blocks g.bo b) k = some b' := hb'
    rw [HoonMap.get_put] at hb''
    by_cases e : k = g.bo
    · rw [if_pos e] at hb''
      cases hb''
      rw [e]
      exact ⟨Nat.lt_succ_self _, hb⟩
    · rw [if_neg e] at hb''
      exact absurd (ht k b' hb'') (Nat.not_lt.2 hk)⟩

/-- **The loop of `+mono-try-call`, statically**: the new blocks jump down only, and the label handed back is
`o` with no block made, or the last label made. -/
theorem monoTryLoop_top (fail : Nat) : ∀ (ned : Need) (r o : Nat) (g g' : Gen TM) (o' : Nat),
    monoTryLoop fail ned r o g = some (o', g') → g.drop = false → Tight g → o < g.bo → fail < g.bo →
    TopExt g g' ∧ ((o' = o ∧ g'.bo = g.bo) ∨ (g.bo ≤ o' ∧ o' + 1 = g'.bo))
  | Need.none, r, o, g, g', o', h, hd, ht, _, _ => by
    have e : some (o, g) = some (o', g') := h
    cases e
    exact ⟨TopExt.refl hd ht, Or.inl ⟨rfl, rfl⟩⟩
  | Need.lax _ _ _ _, r, o, g, g', o', h, hd, _, _, _ => by simp [monoTryLoop, crashM] at h
  | Need.this rn, r, o, g, g', o', h, hd, ht, ho, _ => by
    unfold monoTryLoop at h
    split at h
    · simp [crashM] at h
    · obtain ⟨e0, e⟩ := emitC_at hd h
      rw [e, e0]
      exact ⟨TopExt.emit hd ht _ (by intro t htt; simp [finTargets, jmp0] at htt; rw [htt]; exact ho),
        Or.inr ⟨Nat.le_refl _, rfl⟩⟩
  | Need.pair hh t, r, o, g, g', o', h, hd, ht, ho, hf => by
    unfold monoTryLoop at h
    obtain ⟨rt, ga, h1, h⟩ := bindC_some h
    have e1 : some (g.re, { g with re := g.re + 1 }) = some (rt, ga) := h1
    cases e1
    obtain ⟨rh, gb, h2, h⟩ := bindC_some h
    have e2 : some (g.re + 1, { g with re := g.re + 1 + 1 }) = some (rh, gb) := h2
    cases e2
    have x0 : TopExt g { g with re := g.re + 1 + 1 } := TopExt.re hd ht _
    obtain ⟨ot, gc, h3, h⟩ := bindC_some h
    obtain ⟨d3, q3⟩ := monoTryLoop_top fail t _ _ _ _ _ h3 hd ht ho hf
    have hot : ot < gc.bo := by
      have := d3.ext.bo
      have e : ({ g with re := g.re + 1 + 1 } : Gen TM).bo = g.bo := rfl
      rcases q3 with ⟨e1, _⟩ | ⟨_, e2⟩ <;> omega
    have hfc : fail < gc.bo := Nat.lt_of_lt_of_le hf d3.ext.bo
    obtain ⟨oh, gd, h4, h⟩ := bindC_some h
    obtain ⟨d4, q4⟩ := monoTryLoop_top fail hh _ _ _ _ _ h4 d3.ext.drop d3.tight hot hfc
    have hoh : oh < gd.bo := by
      have := d4.ext.bo
      rcases q4 with ⟨e1, _⟩ | ⟨_, e2⟩ <;> omega
    obtain ⟨os, ge, h5, h⟩ := bindC_some h
    obtain ⟨e5o, e5⟩ := emitC_at d4.ext.drop h5
    subst e5
    have x5 := TopExt.emit d4.ext.drop d4.tight ⟨[], [Pole.hed r (g.re + 1), Pole.tal r g.re], Termin.hop (jmp0 oh)⟩
      (by intro t' htt; simp [finTargets, jmp0] at htt; rw [htt]; exact hoh)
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
        show t' < gd.bo + 1
        rcases htt with e | e
        · rw [e, e5o]; exact Nat.lt_succ_self _
        · rw [e]; omega)
    refine ⟨(((x0.trans d3).trans d4).trans x5).trans x6, Or.inr ⟨?_, ?_⟩⟩
    · have hb1 := d3.ext.bo
      have hb2 := d4.ext.bo
      have e : ({ g with re := g.re + 1 + 1 } : Gen TM).bo = g.bo := rfl
      rw [e6o]
      show g.bo ≤ gd.bo + 1
      omega
    · rw [e6o]
  | Need.both rn hh t, r, o, g, g', o', h, hd, ht, ho, hf => by
    unfold monoTryLoop at h
    obtain ⟨rt, ga, h1, h⟩ := bindC_some h
    have e1 : some (g.re, { g with re := g.re + 1 }) = some (rt, ga) := h1
    cases e1
    obtain ⟨rh, gb, h2, h⟩ := bindC_some h
    have e2 : some (g.re + 1, { g with re := g.re + 1 + 1 }) = some (rh, gb) := h2
    cases e2
    have x0 : TopExt g { g with re := g.re + 1 + 1 } := TopExt.re hd ht _
    obtain ⟨ot, gc, h3, h⟩ := bindC_some h
    obtain ⟨d3, q3⟩ := monoTryLoop_top fail t _ _ _ _ _ h3 hd ht ho hf
    have hot : ot < gc.bo := by
      have := d3.ext.bo
      have e : ({ g with re := g.re + 1 + 1 } : Gen TM).bo = g.bo := rfl
      rcases q3 with ⟨e1, _⟩ | ⟨_, e2⟩ <;> omega
    have hfc : fail < gc.bo := Nat.lt_of_lt_of_le hf d3.ext.bo
    obtain ⟨oh, gd, h4, h⟩ := bindC_some h
    obtain ⟨d4, q4⟩ := monoTryLoop_top fail hh _ _ _ _ _ h4 d3.ext.drop d3.tight hot hfc
    have hoh : oh < gd.bo := by
      have := d4.ext.bo
      rcases q4 with ⟨e1, _⟩ | ⟨_, e2⟩ <;> omega
    split at h
    · simp [crashM] at h
    · obtain ⟨os, ge, h5, h⟩ := bindC_some h
      obtain ⟨e5o, e5⟩ := emitC_at d4.ext.drop h5
      subst e5
      have x5 := TopExt.emit d4.ext.drop d4.tight
        ⟨[], [Pole.hed r (g.re + 1), Pole.tal r g.re, Pole.mov r rn], Termin.hop (jmp0 oh)⟩
        (by intro t' htt; simp [finTargets, jmp0] at htt; rw [htt]; exact hoh)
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
          show t' < gd.bo + 1
          rcases htt with e | e
          · rw [e, e5o]; exact Nat.lt_succ_self _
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
    TopExt g g' ∧ ((first = o ∧ g'.bo = g.bo) ∨ (g.bo ≤ first ∧ first + 1 = g'.bo))
  | [], o, g, g', first, h, hd, ht, _, _ => by
    have e : some (o, g) = some (first, g') := h
    cases e
    exact ⟨TopExt.refl hd ht, Or.inl ⟨rfl, rfl⟩⟩
  | p :: L, o, g, g', first, h, hd, ht, ho, hf => by
    rw [List.foldlM_cons] at h
    obtain ⟨o1, g1, h1, h2⟩ := bindC_some h
    rw [hF] at h1
    obtain ⟨d1, q1⟩ := monoTryLoop_top fail _ _ _ _ _ _ h1 hd ht ho hf
    have hb1 := d1.ext.bo
    have ho1 : o1 < g1.bo := by rcases q1 with ⟨e1, _⟩ | ⟨_, e2⟩ <;> omega
    obtain ⟨d2, q2⟩ := tries_top fail F hF L o1 g1 g' first h2 d1.ext.drop d1.tight ho1 (Nat.lt_of_lt_of_le hf hb1)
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
          rw [if_pos hfit] at hr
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

end Formalization.SkaModel.RunSpec
