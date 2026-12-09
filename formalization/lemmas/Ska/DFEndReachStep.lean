import lemmas.Ska.DFEndReach
import lemmas.Ska.DFEndSame

/-!
# The reach clause through the steps of the run (track DF6)

`DFReach` (`Ska/DFEndReach.lean`) through the steps `kuStepsGS_of` asks, each from the clause before the step and the
state facts `RSide` (all of `DFSide`).

* The frames: `rfr_emit` (`+emit` of a block whose jumps are targets of the top), `RFr.quiet` (a step that makes no
  label and keeps every block's end), `DFReach.quiet` (the clause over such a step at any stack), `softAs_head` (a
  req-only soft step keeps the heads).
* **`DFReach.emitTop`**: one block whose jumps are targets of the top, then a quiet tail; the new top's targets are
  the block or old targets of the top, its lazy blocks old ones of the top or the block itself (then the block is
  its only target).  `DFReach.hopTop`: the case of a `%next` goal at the new block.
* The steps: `dfR_emit` (`hop`, `tail`, `inc`, `epil`), `dfR_split`, `dfR_into`, `dfR_copy`, `dfR_copyAll`,
  `dfR_past`, `dfR_pastIf`, `dfR_lazyBound`, `dfR_simpleNext`, ...
* **`candC_kerf`**, `candC_lazyShut`, `candC_collapse`: the premises `hC` of `dfGS_kerf`, `dfGS_lazyShut`,
  `dfGS_collapse` (the fields `kerf`, `lazyShut`, `collapse` of `DFStepOpen` before this track) from the clause.
  Track M11: `candC_kernQ` at any step that keeps the blocks' ends and the soft entries but their `req`; `candC_kerf`
  reads both off `kerf_spec`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Formalization
namespace SkaModel
namespace Raw
open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-! ## Frames -/

/-- **`+emit` as the clause reads it**: the label is the old `bo`, `bo` grows by one, the labels stay below it, and
the frame holds at every `T` that holds the block's jumps. -/
theorem rfr_emit {b : Blob} {g g1 : Comp.Gen Map} {o : Nat} {T : Nat → Prop}
    (e : (emit b : CM Map Nat) g = some (o, g1)) (hl : LabLt g) (hj : ∀ j ∈ getJmps b.fin, T j.there) :
    o = g.bo ∧ g1.bo = g.bo + 1 ∧ LabLt g1 ∧ RFr T g g1 := by
  rw [emit_apply] at e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
  have get_lt : ∀ k, k < g.bo → HoonMap.get (g.emitted b).blocks k = HoonMap.get g.blocks k := fun k hk => by
    simp only [Gen.emitted]; split
    · rfl
    · rw [HoonMap.get_put, if_neg (by omega)]
  refine ⟨rfl, by simp [Gen.emitted], fun k b' hb' => ?_, by simp [Gen.emitted],
    fun k hk => sameAt_of_get (get_lt k hk), fun k b' hb' hk j hjj => ?_⟩
  · simp only [Gen.emitted] at hb' ⊢
    split at hb'
    · have := hl k b' hb'; omega
    · rw [HoonMap.get_put] at hb'; split at hb'
      · omega
      · have := hl k b' hb'; omega
  · simp only [Gen.emitted] at hb'
    split at hb'
    · exact absurd (hl k b' hb') (Nat.not_lt.mpr hk)
    · rw [HoonMap.get_put] at hb'; split at hb'
      · cases hb'; exact Or.inr (hj j hjj)
      · exact absurd (hl k b' hb') (Nat.not_lt.mpr hk)

/-- A frame, then a step that makes no label and keeps every block's end. -/
theorem RFr.quiet {T : Nat → Prop} {g g1 g2 : Comp.Gen Map} (F : RFr T g g1) (hl : LabLt g1) (hq : Comp.Quiet g1 g2) :
    RFr T g g2 := by
  have s := sameAt_of_quiet hq hl
  refine ⟨by rw [hq.2]; exact F.bo, fun k hk => (F.same k hk).trans (s k), fun k b2 hb2 hk j hjj => ?_⟩
  cases e1 : HoonMap.get g1.blocks k with
  | none => rw [(s k).2 e1] at hb2; cases hb2
  | some b1 =>
    obtain ⟨b', hb', -, hf⟩ := (s k).1 b1 e1
    rw [hb2] at hb'; cases hb'
    rw [hf] at hjj; exact F.jt k b1 e1 hk j hjj

/-- **A req-only soft step keeps the heads**: every entry after is one before with the same head. -/
theorem softAs_head {sf sf' : Map SoftCall}
    (h : ∀ k, (HoonMap.get sf' k).map softBare = (HoonMap.get sf k).map softBare) :
    ∀ k c, HoonMap.get sf' k = some c → ∃ c0, HoonMap.get sf k = some c0 ∧ c0.head = c.head := fun k c hc => by
  have hk := h k
  rw [hc] at hk
  cases e : HoonMap.get sf k with
  | none => rw [e] at hk; cases hk
  | some c0 =>
    rw [e] at hk
    exact ⟨c0, rfl, (congrArg SoftCall.head (Option.some.inj hk)).symm⟩

/-- A path of blocks with the same ends. -/
theorem RAv.same {bl bl' : Map Blob} (hq : ∀ k, SameAt k bl bl') {A : Nat → Prop} {x k : Nat} (h : RAv bl' A x k) :
    RAv bl A x k := by
  induction h with
  | refl ha => exact RAv.refl ha
  | @step x k b j hb hj ha _ ih =>
    cases e : HoonMap.get bl x with
    | none => rw [(hq x).2 e] at hb; cases hb
    | some b0 =>
      obtain ⟨b', hb', -, hf⟩ := (hq x).1 b0 e
      rw [hb] at hb'; cases hb'
      rw [hf] at hj
      exact RAv.step e hj ha ih

/-- **The clause over a step that makes no label and keeps every block's end and every soft entry's head**, at any
stack. -/
theorem DFReach.quiet {Γ : Type} [GMark Γ] {Gs : List (GEl S Γ)} {s s' : GenSf Map} (R : DFReach Gs s)
    (hl : LabLt s.g) (hq : Comp.Quiet s.g s'.g)
    (hsf : ∀ k c, HoonMap.get s'.soft k = some c → ∃ c0, HoonMap.get s.soft k = some c0 ∧ c0.head = c.head) :
    DFReach Gs s' := by
  have sm := sameAt_of_quiet hq hl
  have hH : ∀ (e : GEl S Γ) k, KlH s'.soft e k → KlH s.soft e k := fun e k hk => by
    rcases hk with hk | ⟨k', c, hc, hh, hk'⟩
    · exact Or.inl hk
    · obtain ⟨c0, hc0, hh0⟩ := hsf k' c hc
      exact Or.inr ⟨k', c0, hc0, hh0.trans hh, hk'⟩
  refine ⟨fun e he k hk => by rw [hq.2]; exact R.ent e he k hk,
    fun e he k hk a ha hu t ht hp => R.r e he k (hH e k hk) a ha hu t ht (hp.same sm), R.t.imp fun h => ?_⟩
  exact ⟨fun hu hv hex x hx t ht hp => h.1 hu hv hex x hx t ht (hp.same sm),
    fun hu hv hex x hx t ht hp => h.2 hu hv hex x hx t ht (hp.same sm)⟩

/-- `RSide` over such a step. -/
theorem RSide.quiet {Γ : Type} {Gs : List (GEl S Γ)} {s s' : GenSf Map} (Sd : RSide Gs s) (hq : Comp.Quiet s.g s'.g)
    (hsf : ∀ k c, HoonMap.get s'.soft k = some c → ∃ c0, HoonMap.get s.soft k = some c0 ∧ c0.head = c.head) :
    RSide Gs s' := by
  have sm := sameAt_of_quiet hq Sd.lab
  have hb : ∀ k b', HoonMap.get s'.g.blocks k = some b' → ∃ b0, HoonMap.get s.g.blocks k = some b0 ∧ b'.fin = b0.fin :=
    fun k b' hb' => by
      cases e : HoonMap.get s.g.blocks k with
      | none => rw [(sm k).2 e] at hb'; cases hb'
      | some b0 =>
        obtain ⟨b2, hb2, -, hf⟩ := (sm k).1 b0 e
        rw [hb'] at hb2; cases hb2
        exact ⟨b0, rfl, hf⟩
  refine ⟨fun k b' hb' => ?_, fun k b' j hb' hj => ?_, fun e he t ht => by rw [hq.2]; exact Sd.tgt e he t ht,
    fun o c hc => ?_⟩
  · obtain ⟨b0, hb0, -⟩ := hb k b' hb'
    rw [hq.2]; exact Sd.lab k b0 hb0
  · obtain ⟨b0, hb0, hf⟩ := hb k b' hb'
    rw [hf] at hj
    rw [hq.2]; exact Sd.jmp k b0 j hb0 hj
  · obtain ⟨c0, hc0, hh⟩ := hsf o c hc
    rw [hq.2, ← hh]; exact Sd.soft o c0 hc0

/-! ## One block, then a quiet tail -/

/-- **The clause after `+emit` of a block whose jumps are targets of the top, then a quiet tail** (track DF6): the
new top's targets are the block or targets of the old top, its lazy blocks are old ones of the top or the block
itself, and in the latter case the block is its only target. -/
theorem DFReach.emitTopL {Γ : Type} [GMark Γ] {b : Blob} {e0 e1 : GEl S Γ} {Gs : List (GEl S Γ)} {s : GenSf Map}
    {o : Nat} {g1 g2 : Comp.Gen Map} {sf2 : Map SoftCall} (R : DFReach (e0 :: Gs) s) (Sd : RSide (e0 :: Gs) s)
    (e : (emit b : CM Map Nat) s.g = some (o, g1))
    (hj : ∀ j ∈ getJmps b.fin, j.there ∈ gTgts e0.1 ∨ (j.there < s.g.bo ∧ RLike Gs s (PendT (e0 :: Gs)) j.there))
    (hq : Comp.Quiet g1 g2)
    (hsf : ∀ k c, HoonMap.get sf2 k = some c → ∃ c0, HoonMap.get s.soft k = some c0 ∧ c0.head = c.head)
    (h0 : UnM e0) (h1 : UnM e1) (htg : ∀ t ∈ gTgts e1.1, t = o ∨ t ∈ gTgts e0.1)
    (hent : ∀ p ∈ elEnt e1, (∃ p0 ∈ elEnt e0, p0.1 = p.1) ∨ p.1 = o)
    (hT : (∃ p ∈ elEnt e1, p.1 = o) → ∀ t ∈ gTgts e1.1, t = o) :
    DFReach (e1 :: Gs) ⟨g2, sf2⟩ := by
  obtain ⟨rfl, hb1, hl1, F⟩ := rfr_emit
    (T := fun u => u ∈ gTgts e0.1 ∨ (u < s.g.bo ∧ RLike Gs s (PendT (e0 :: Gs)) u)) e Sd.lab hj
  have F2 := F.quiet hl1 hq
  have hbo2 : g2.bo = s.g.bo + 1 := by rw [hq.2, hb1]
  refine R.topL (s' := ⟨g2, sf2⟩) Sd F2 (fun u hu => hu.elim
      (fun h => ⟨Sd.tgt e0 (List.mem_cons_self ..) u h, Or.inl h⟩) fun h => ⟨h.1, Or.inr h.2⟩)
    h0 h1 (fun t ht hlt => ?_) (fun k hk => ?_)
    (fun k c hc => Or.inl (hsf k c hc)) (fun hex => ?_)
  · rcases htg t ht with h | h
    · rw [h] at hlt; exact absurd hlt (Nat.lt_irrefl _)
    · exact h
  · obtain ⟨p, hp, hk⟩ := hk
    rcases hent p hp with ⟨p0, hp0, h⟩ | h
    · exact Or.inl ⟨p0, hp0, h.trans hk⟩
    · refine Or.inr ⟨by rw [← hk, h]; exact Nat.le_refl _, ?_⟩
      show k < g2.bo
      rw [hbo2, ← hk, h]; exact Nat.lt_succ_self _
  · obtain ⟨k, p, hp, hk⟩ := hex
    rcases hent p hp with ⟨p0, hp0, h⟩ | h
    · exact Or.inl ⟨p0.1, p0, hp0, rfl⟩
    · exact Or.inr fun x hx => by rw [hT ⟨p, hp, h⟩ x hx]; exact Nat.le_refl _

/-- `DFReach.emitTopL` at a block whose jumps are all targets of the top. -/
theorem DFReach.emitTop {Γ : Type} [GMark Γ] {b : Blob} {e0 e1 : GEl S Γ} {Gs : List (GEl S Γ)} {s : GenSf Map}
    {o : Nat} {g1 g2 : Comp.Gen Map} {sf2 : Map SoftCall} (R : DFReach (e0 :: Gs) s) (Sd : RSide (e0 :: Gs) s)
    (e : (emit b : CM Map Nat) s.g = some (o, g1)) (hj : ∀ j ∈ getJmps b.fin, j.there ∈ gTgts e0.1)
    (hq : Comp.Quiet g1 g2)
    (hsf : ∀ k c, HoonMap.get sf2 k = some c → ∃ c0, HoonMap.get s.soft k = some c0 ∧ c0.head = c.head)
    (h0 : UnM e0) (h1 : UnM e1) (htg : ∀ t ∈ gTgts e1.1, t = o ∨ t ∈ gTgts e0.1)
    (hent : ∀ p ∈ elEnt e1, (∃ p0 ∈ elEnt e0, p0.1 = p.1) ∨ p.1 = o)
    (hT : (∃ p ∈ elEnt e1, p.1 = o) → ∀ t ∈ gTgts e1.1, t = o) :
    DFReach (e1 :: Gs) ⟨g2, sf2⟩ :=
  R.emitTopL Sd e (fun j hj' => Or.inl (hj j hj')) hq hsf h0 h1 htg hent hT

/-- **`DFReach.emitTop` at a hop to the target of a `%next` top, the new top a `%next` goal at the hop**: the new
trees' lazy blocks are lazy blocks of the old trees, or the hop itself. -/
theorem DFReach.hopTop {Γ : Type} [GMark Γ] {body : List Pole} {laz u : Lazy S} {th : Jmp} {R R' : List (Lazy S)}
    {γ γ' : Γ} {Gs : List (GEl S Γ)} {s : GenSf Map} {o : Nat} {g1 g2 : Comp.Gen Map} {sf2 : Map SoftCall}
    (Rr : DFReach ((CGoalL.next laz th, R, γ) :: Gs) s) (Sd : RSide ((CGoalL.next laz th, R, γ) :: Gs) s)
    (e : (emit ⟨[], body, Termin.hop th⟩ : CM Map Nat) s.g = some (o, g1)) (hq : Comp.Quiet g1 g2)
    (hsf : ∀ k c, HoonMap.get sf2 k = some c → ∃ c0, HoonMap.get s.soft k = some c0 ∧ c0.head = c.head)
    (hγ : GMark.mark γ = false) (hγ' : GMark.mark γ' = false)
    (hent : ∀ p ∈ entries u ++ R'.flatMap entries, (∃ p0 ∈ entries laz ++ R.flatMap entries, p0.1 = p.1) ∨ p.1 = o) :
    DFReach ((CGoalL.next u (jmp0 o), R', γ') :: Gs) ⟨g2, sf2⟩ :=
  Rr.emitTop (e1 := (CGoalL.next u (jmp0 o), R', γ')) Sd e
    (fun j hj => by
      simp only [getJmps, List.mem_singleton] at hj; subst hj
      exact List.mem_singleton_self _)
    hq hsf hγ hγ' (fun t ht => Or.inl (List.mem_singleton.mp ht)) hent
    (fun _ t ht => List.mem_singleton.mp ht)

/-! ## The steps of `CM` -/

/-- **`hop`, `epil`**: a hop block to the target of a `%next` top; the trees are kept (the ghost may change to
another unmarked one). -/
theorem dfR_hop {Γ : Type} [GMark Γ] {b : Blob} {laz : Lazy S} {th : Jmp} {R : List (Lazy S)} {γ γ' : Γ}
    {Gs : List (GEl S Γ)} {s s' : GenSf Map} {o : Nat} (hp : b.par = []) (hf : b.fin = Termin.hop th)
    (e : liftS (emit b : CM Map Nat) s = some (o, s'))
    (Rr : DFReach ((CGoalL.next laz th, R, γ) :: Gs) s) (Sd : RSide ((CGoalL.next laz th, R, γ) :: Gs) s)
    (hγ : GMark.mark γ = false) (hγ' : GMark.mark γ' = false) :
    DFReach ((CGoalL.next laz (jmp0 o), R, γ') :: Gs) s' := by
  obtain ⟨g', e', rfl⟩ := liftS_some e
  obtain ⟨bp, bb, bf⟩ := b
  simp only at hp hf
  subst hp hf
  exact Rr.hopTop Sd e' (Comp.Quiet.refl g') (fun k c hc => ⟨c, hc, rfl⟩) hγ hγ' fun p hp => Or.inl ⟨p, hp, rfl⟩

/-- **`tail`, `inc`, `tailBond`**: a block whose jumps are targets of the top or labels below `bo` with the clause's
two claims (`RLike`: `TailJ`'s `LabNil` labels), then a goal at it with a sure tree and more sure riders (no lazy
block); the soft map may gain an entry (`hsf`: every entry after is one before with its head; `tailBondS` puts
none at `Nw = true`). -/
theorem dfR_tail {Γ : Type} [GMark Γ] {b : Blob} {sur : Sure S} {rs : List (Sure S)} {G : CGoalL S}
    {R : List (Lazy S)} {γ γ' : Γ} {Gs : List (GEl S Γ)} {s s' : GenSf Map} {o : Nat}
    (hj : ∀ j ∈ getJmps b.fin, j.there ∈ gTgts G ∨ (j.there < s.g.bo ∧ RLike Gs s (PendT Gs) j.there))
    (e : liftS (emit b : CM Map Nat) s = some (o, s'))
    (Rr : DFReach ((G, R, γ) :: Gs) s) (Sd : RSide ((G, R, γ) :: Gs) s)
    (hγ : GMark.mark γ = false) (hγ' : GMark.mark γ' = false) :
    DFReach ((CGoalL.next (ofSure sur) (jmp0 o), rs.map ofSure ++ R, γ') :: Gs) s' := by
  obtain ⟨g', e', rfl⟩ := liftS_some e
  have hP : ∀ y, PendT Gs y → PendT (((G, R, γ) : GEl S Γ) :: Gs) y := fun y =>
    (pendT_cons_unM (not_pendE_of_unM (show UnM ((G, R, γ) : GEl S Γ) from hγ)) y).mpr
  refine Rr.emitTopL (e1 := (CGoalL.next (ofSure sur) (jmp0 o), rs.map ofSure ++ R, γ')) Sd e'
    (fun j hjj => (hj j hjj).imp_right fun h => ⟨h.1, fun e he k hk hp => h.2.1 e he k hk (hp.mono fun y hy =>
      hy.imp_left (hP y)), fun e he hu hex x hx hp => h.2.2 e he hu hex x hx (hp.mono hP)⟩) (Comp.Quiet.refl g')
    (fun k c hc => ⟨c, hc, rfl⟩) hγ hγ' (fun t ht => Or.inl (List.mem_singleton.mp ht)) (fun p hp => ?_)
    (fun _ t ht => List.mem_singleton.mp ht)
  simp only [elEnt, gEnt, entries_ofSure, List.nil_append, List.flatMap_append, List.mem_append] at hp
  rcases hp with hp | hp
  · simp [List.flatMap_map, entries_ofSure] at hp
  · exact Or.inl ⟨p, List.mem_append_right _ hp, rfl⟩

/-- **`+split`**: the head's and the tail's lazy blocks are the tree's (`lab_splitL`). -/
theorem dfR_split {Γ : Type} [GMark Γ] (nex : NextL S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ))
    (s : GenSf Map) (x : Lazy S × Lazy S × Nat) (s' : GenSf Map) (hL : LL nex.laz s.g)
    (e : liftS (splitL nex) s = some (x, s')) (Rr : DFReach ((nex.goal, R, γ) :: Gs) s)
    (Sd : RSide ((nex.goal, R, γ) :: Gs) s) (hγ : GMark.mark γ = false) :
    DFReach ((CGoalL.next x.1 (jmp0 x.2.2), x.2.1 :: R, γ) :: Gs) s' := by
  obtain ⟨g', e', rfl⟩ := liftS_some e
  obtain ⟨hed, tel, o⟩ := x
  have L := lab_splitL (Q := fun y => ∃ p0 ∈ entries nex.laz ++ R.flatMap entries, p0.1 = y) e' hL.1
    fun q hq => ⟨q, List.mem_append_left _ hq, rfl⟩
  unfold splitL at e'
  obtain ⟨o', g1, e1, e0⟩ := bind_some e'
  obtain ⟨⟨h', t'⟩, g2, e2, e0⟩ := bind_some e0
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e0
  obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := e0
  refine Rr.hopTop Sd e1 ((qm_splitLoop _ _).q _ _ _ e2) (fun k c hc => ⟨c, hc, rfl⟩) hγ hγ fun p hp => ?_
  simp only [List.flatMap_cons, List.mem_append] at hp
  rcases hp with hp | hp | hp
  · exact Or.inl (L.2.2.1 p hp)
  · exact Or.inl (L.2.2.2 p hp)
  · exact Or.inl ⟨p, List.mem_append_right _ hp, rfl⟩

/-- **`+into`**: the two trees' lazy blocks are the tree's (`lab_intoL`). -/
theorem dfR_into {Γ : Type} [GMark Γ] (nex : NextL S) (axe : Nat) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ))
    (s : GenSf Map) (x : Lazy S × Lazy S × Nat) (s' : GenSf Map) (hL : LL nex.laz s.g)
    (e : liftS (intoL nex axe) s = some (x, s')) (Rr : DFReach ((nex.goal, R, γ) :: Gs) s)
    (Sd : RSide ((nex.goal, R, γ) :: Gs) s) (hγ : GMark.mark γ = false) :
    DFReach ((CGoalL.next x.2.1 (jmp0 x.2.2), x.1 :: R, γ) :: Gs) s' := by
  obtain ⟨g', e', rfl⟩ := liftS_some e
  obtain ⟨d, r, o⟩ := x
  have L := lab_intoL (Q := fun y => ∃ p0 ∈ entries nex.laz ++ R.flatMap entries, p0.1 = y) e' hL.1
    fun q hq => ⟨q, List.mem_append_left _ hq, rfl⟩
  unfold intoL at e'
  obtain ⟨o', g1, e1, e0⟩ := bind_some e'
  obtain ⟨⟨d', r'⟩, g2, e2, e0⟩ := bind_some e0
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e0
  obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := e0
  refine Rr.hopTop Sd e1 ((qm_intoLoopL _ _ _).q _ _ _ e2) (fun k c hc => ⟨c, hc, rfl⟩) hγ hγ fun p hp => ?_
  simp only [List.flatMap_cons, List.mem_append] at hp
  rcases hp with hp | hp | hp
  · exact Or.inl (L.2.2.2 p hp)
  · exact Or.inl (L.2.2.1 p hp)
  · exact Or.inl ⟨p, List.mem_append_right _ hp, rfl⟩

/-- **`+copy`** of the first rider into the goal: the merged tree's lazy blocks are the two trees' (`lab_copyL`). -/
theorem dfR_copy {Γ : Type} [GMark Γ] (first : NextL S) (second : Lazy S) (R : List (Lazy S)) (γ : Γ)
    (Gs : List (GEl S Γ)) (s : GenSf Map) (x : NextL S) (s' : GenSf Map) (hL : LL first.laz s.g ∧ LL second s.g)
    (e : liftS (copyL first second) s = some (x, s')) (Rr : DFReach ((first.goal, second :: R, γ) :: Gs) s)
    (Sd : RSide ((first.goal, second :: R, γ) :: Gs) s) (hγ : GMark.mark γ = false) :
    DFReach ((x.goal, R, γ) :: Gs) s' := by
  obtain ⟨g', e', rfl⟩ := liftS_some e
  have L := lab_copyL (Q := fun y => ∃ p0 ∈ entries first.laz ++ (second :: R).flatMap entries, p0.1 = y) e'
    hL.1.1 hL.2.1 (fun q hq => ⟨q, List.mem_append_left _ hq, rfl⟩)
    (fun q hq => ⟨q, List.mem_append_right _ (List.mem_flatMap.mpr ⟨second, List.mem_cons_self .., hq⟩), rfl⟩)
  unfold copyL at e'
  obtain ⟨o, g1, e1, e0⟩ := bind_some e'
  obtain ⟨laz, g2, e2, e0⟩ := bind_some e0
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e0
  obtain ⟨rfl, rfl⟩ := e0
  refine Rr.hopTop Sd e1 ((qm_copyLazyL _ _ _).q _ _ _ e2) (fun k c hc => ⟨c, hc, rfl⟩) hγ hγ fun p hp => ?_
  rcases List.mem_append.mp hp with hp | hp
  · exact Or.inl (L.2 p hp)
  · obtain ⟨l, hl, hp⟩ := List.mem_flatMap.mp hp
    exact Or.inl ⟨p, List.mem_append_right _ (List.mem_flatMap.mpr ⟨l, List.mem_cons_of_mem _ hl, hp⟩), rfl⟩

/-- **A hop with a tag** (`+past`, `+past-if`, `+lazy-bound` when they park the need): the tree's lazy blocks are
old ones or the hop. -/
theorem dfR_hopTag {Γ : Type} [GMark Γ] {laz u : Lazy S} {th : Jmp} {R : List (Lazy S)} {γ : Γ}
    {Gs : List (GEl S Γ)} {s : GenSf Map} {o : Nat} {g1 g2 : Comp.Gen Map} {region : List Nat} {w : Unit}
    (e1 : (emit ⟨[], [], Termin.hop th⟩ : CM Map Nat) s.g = some (o, g1))
    (e2 : (setTag o region : CM Map Unit) g1 = some (w, g2))
    (Rr : DFReach ((CGoalL.next laz th, R, γ) :: Gs) s) (Sd : RSide ((CGoalL.next laz th, R, γ) :: Gs) s)
    (hγ : GMark.mark γ = false)
    (hu : ∀ p ∈ entries u, (∃ p0 ∈ entries laz ++ R.flatMap entries, p0.1 = p.1) ∨ p.1 = s.g.bo) :
    DFReach ((CGoalL.next u (jmp0 o), R, γ) :: Gs) ⟨g2, s.soft⟩ := by
  have ho := (emit_lab e1).1
  refine Rr.hopTop Sd e1 ((QM.setTag' _ _).q _ _ _ e2) (fun k c hc => ⟨c, hc, rfl⟩) hγ hγ fun p hp => ?_
  rcases List.mem_append.mp hp with hp | hp
  · exact (hu p hp).imp_right fun h => h.trans ho.symm
  · exact Or.inl ⟨p, List.mem_append_right _ hp, rfl⟩

/-- **`+past`**: the goal kept, or its need parked in a bond behind a fresh tagged hop (`pastL_lab`). -/
theorem dfR_past {Γ : Type} [GMark Γ] (cod : Bell → Option Bool) (nex : NextL S) (nom : Nomm) (region : List Nat)
    (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (s : GenSf Map) (x : NextL S) (s' : GenSf Map)
    (e : liftS (pastL cod nex nom region) s = some (x, s')) (Rr : DFReach ((nex.goal, R, γ) :: Gs) s)
    (Sd : RSide ((nex.goal, R, γ) :: Gs) s) (hγ : GMark.mark γ = false) :
    DFReach ((x.goal, R, γ) :: Gs) s' := by
  obtain ⟨g', e', rfl⟩ := liftS_some e
  have L := pastL_lab (Q := fun y => (∃ p0 ∈ entries nex.laz ++ R.flatMap entries, p0.1 = y) ∨ y = s.g.bo) e'
    (fun q hq => Or.inl ⟨q, List.mem_append_left _ hq, rfl⟩) fun _ => Or.inr rfl
  unfold pastL at e'
  split at e'
  · simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    exact Rr
  · cases hh : hinted cod nom with
    | none => simp [hh] at e'
    | some b =>
    cases b with
    | false =>
      simp only [hh, pure_apply, Option.some.injEq, Prod.mk.injEq] at e'
      obtain ⟨rfl, rfl⟩ := e'
      exact Rr
    | true =>
      simp only [hh] at e'
      obtain ⟨o, g1, e1, e0⟩ := bind_some e'
      obtain ⟨u, g2, e2, e0⟩ := bind_some e0
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e0
      obtain ⟨rfl, rfl⟩ := e0
      exact dfR_hopTag e1 e2 Rr Sd hγ L

/-- **`+past-if`** (`pastIfL_lab`). -/
theorem dfR_pastIf {Γ : Type} [GMark Γ] (snd : Nomm → NeedOrd → Bool) (nex : NextL S) (nom : Nomm)
    (region : List Nat) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (s : GenSf Map) (x : NextL S)
    (s' : GenSf Map) (e : liftS (pastIfL snd nex nom region) s = some (x, s'))
    (Rr : DFReach ((nex.goal, R, γ) :: Gs) s) (Sd : RSide ((nex.goal, R, γ) :: Gs) s)
    (hγ : GMark.mark γ = false) : DFReach ((x.goal, R, γ) :: Gs) s' := by
  obtain ⟨g', e', rfl⟩ := liftS_some e
  have L := pastIfL_lab (Q := fun y => (∃ p0 ∈ entries nex.laz ++ R.flatMap entries, p0.1 = y) ∨ y = s.g.bo) e'
    (fun q hq => Or.inl ⟨q, List.mem_append_left _ hq, rfl⟩) fun _ => Or.inr rfl
  unfold pastIfL at e'
  split at e'
  · simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    exact Rr
  · obtain ⟨o, g1, e1, e0⟩ := bind_some e'
    obtain ⟨u, g2, e2, e0⟩ := bind_some e0
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e0
    obtain ⟨rfl, rfl⟩ := e0
    exact dfR_hopTag e1 e2 Rr Sd hγ L

/-- **`+lazy-bound`** (`lazyBound_lab`). -/
theorem dfR_lazyBound {Γ : Type} [GMark Γ] (nex : NextL S) (region : List Nat) (R : List (Lazy S)) (γ : Γ)
    (Gs : List (GEl S Γ)) (s : GenSf Map) (x : NextL S) (s' : GenSf Map)
    (e : liftS (Comp.lazyBound nex region) s = some (x, s')) (Rr : DFReach ((nex.goal, R, γ) :: Gs) s)
    (Sd : RSide ((nex.goal, R, γ) :: Gs) s) (hγ : GMark.mark γ = false) :
    DFReach ((x.goal, R, γ) :: Gs) s' := by
  obtain ⟨g', e', rfl⟩ := liftS_some e
  have L := lazyBound_lab (Q := fun y => (∃ p0 ∈ entries nex.laz ++ R.flatMap entries, p0.1 = y) ∨ y = s.g.bo) e'
    (fun q hq => Or.inl ⟨q, List.mem_append_left _ hq, rfl⟩) fun _ => Or.inr rfl
  unfold Comp.lazyBound at e'
  obtain ⟨o, g1, e1, e0⟩ := bind_some e'
  obtain ⟨u, g2, e2, e0⟩ := bind_some e0
  split at e0
  · simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e0
    obtain ⟨rfl, rfl⟩ := e0
    exact dfR_hopTag e1 e2 Rr Sd hγ L
  · cases e0

/-- **`+copy` of every rider** (`dfGS_copyAll`'s induction: the clause beside `DFG` and `DFSide`, which give the
state facts of each stage). -/
theorem dfR_copyAll [MapKeys Map] {Γ : Type} [GMark Γ] (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) :
    ∀ (bys : List (Lazy S)) (nex : NextL S) (s : GenSf Map) (x : NextL S) (s' : GenSf Map), NoA nex.th →
      LL nex.laz s.g → (∀ b ∈ bys, LL b s.g) → liftS (copyAll nex bys) s = some (x, s') →
      DFG ((nex.goal, bys ++ R, γ) :: Gs) s → DFSide ((nex.goal, bys ++ R, γ) :: Gs) s →
      DFReach ((nex.goal, bys ++ R, γ) :: Gs) s → DFReach ((x.goal, R, γ) :: Gs) s'
  | [], nex, s, x, s', hn, hL, hB, e, D, St, Rr => by
    obtain ⟨g', e', rfl⟩ := liftS_some e
    simp only [copyAll, pure_apply, Option.some.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    exact Rr
  | b :: rest, nex, s, x, s', hn, hL, hB, e, D, St, Rr => by
    obtain ⟨g', e', rfl⟩ := liftS_some e
    simp only [copyAll] at e'
    obtain ⟨nex1, g1, e1, e2⟩ := bind_some e'
    have hbo : s.g.bo ≤ g1.bo := ((nc_copyL nex b hn).fnj s.g nex1 g1 St.lab e1).1
    have hLb := hB b (List.mem_cons_self ..)
    obtain ⟨D1, St1⟩ := dfGS_copy nex b (rest ++ R) γ Gs hn s nex1 ⟨g1, s.soft⟩ ⟨hL, hLb⟩
      (by simp [liftS, e1]) D St
    have R1 := dfR_copy nex b (rest ++ R) γ Gs s nex1 ⟨g1, s.soft⟩ ⟨hL, hLb⟩ (by simp [liftS, e1]) Rr St.rside D.mk0
    have hL1 := lab_copyL (Q := fun k => k < g1.bo) e1 hL.1 hLb.1 (fun y hy => Nat.lt_of_lt_of_le (hL.2 y hy) hbo)
      (fun y hy => Nat.lt_of_lt_of_le (hLb.2 y hy) hbo)
    exact dfR_copyAll R γ Gs rest nex1 ⟨g1, s.soft⟩ x ⟨g', s.soft⟩ (noA_copyL e1) hL1
      (fun b' hb' => ⟨(hB b' (List.mem_cons_of_mem _ hb')).1,
        fun y hy => Nat.lt_of_lt_of_le ((hB b' (List.mem_cons_of_mem _ hb')).2 y hy) hbo⟩)
      (by simp [liftS, e2]) D1 St1 R1

/-- **`+simple-next`**: a `%next` goal is kept; `%done` and `%pick` become a `%next` goal with a sure tree at a
fresh block that jumps to the goal's targets. -/
theorem dfR_simpleNext {Γ : Type} [GMark Γ] (goal : CGoalL S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ))
    (s : GenSf Map) (x : NextL S) (s' : GenSf Map) (e : liftS (simpleNextL goal) s = some (x, s'))
    (Rr : DFReach ((goal, R, γ) :: Gs) s) (Sd : RSide ((goal, R, γ) :: Gs) s) (hγ : GMark.mark γ = false) :
    DFReach ((x.goal, R, γ) :: Gs) s' := by
  obtain ⟨g', e', rfl⟩ := liftS_some e
  have key : ∀ (b : Blob), (∀ j ∈ getJmps b.fin, j.there ∈ gTgts goal) → ∀ (r : Nat) (g0 : Comp.Gen Map),
      (re : CM Map Nat) s.g = some (r, g0) → ∀ (o : Nat) (g1 : Comp.Gen Map) (sur : Sure S),
      (emit b : CM Map Nat) g0 = some (o, g1) →
      DFReach ((CGoalL.next (ofSure sur) (jmp0 o), R, γ) :: Gs) ⟨g1, s.soft⟩ := fun b hj r g0 er o g1 sur e1 => by
    have Q := (QM.re' (Map := Map)).q _ _ _ er
    have R0 : DFReach ((goal, R, γ) :: Gs) ⟨g0, s.soft⟩ := Rr.quiet Sd.lab Q fun k c hc => ⟨c, hc, rfl⟩
    have Sd0 : RSide ((goal, R, γ) :: Gs) ⟨g0, s.soft⟩ := Sd.quiet Q fun k c hc => ⟨c, hc, rfl⟩
    refine R0.emitTop (e1 := (CGoalL.next (ofSure sur) (jmp0 o), R, γ)) Sd0 e1 hj (Comp.Quiet.refl g1)
      (fun k c hc => ⟨c, hc, rfl⟩) hγ hγ (fun t ht => Or.inl (List.mem_singleton.mp ht)) (fun p hp => ?_)
      (fun _ t ht => List.mem_singleton.mp ht)
    simp only [elEnt, gEnt, entries_ofSure, List.nil_append] at hp
    exact Or.inl ⟨p, List.mem_append_right _ hp, rfl⟩
  cases goal with
  | next laz th =>
    simp only [simpleNextL, pure_apply, Option.some.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    exact Rr
  | done =>
    simp only [simpleNextL] at e'
    obtain ⟨r, g0, er, e0⟩ := bind_some e'
    obtain ⟨o, g1, e1, e0⟩ := bind_some e0
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e0
    obtain ⟨rfl, rfl⟩ := e0
    exact key _ (fun j hj => by simp [getJmps] at hj) r g0 er o g1 _ e1
  | pick z o1 =>
    simp only [simpleNextL] at e'
    obtain ⟨r, g0, er, e0⟩ := bind_some e'
    obtain ⟨o, g1, e1, e0⟩ := bind_some e0
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e0
    obtain ⟨rfl, rfl⟩ := e0
    exact key _ (fun j hj => by
      simp only [getJmps, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl <;> simp [gTgts]) r g0 er o g1 _ e1

/-! ## `+kerf`: the premise of `dfGS_kerf` from the clause -/

/-- The register of a `%this` tree is a register of the stack at the tree's target. -/
theorem this_mem_elsV {Γ : Type} {r o : Nat} {R : List (Lazy S)} {γ : Γ} {Gs : List (GEl S Γ)} :
    r ∈ elsV (((CGoalL.next (ofSure ⟨Need.this r, HoonSet.empty⟩) (jmp0 o), R, γ) : GEl S Γ) :: Gs) o := by
  rw [mem_elsV_cons]; left
  rw [elEs_nextF]
  exact tw_fEs.mpr ⟨_, List.mem_cons_self .., tw_treeEs.mpr (Or.inl ⟨rfl, by simp [ofSure, flattenNeed]⟩)⟩

/-- **`+kern` at the target `o` of the top: `CandC` at `KernPx` from the clause at the walk's pre-state** (track
DF6): every exempt read is at a lazy block of the walked tree, a lazy block of the top `e1`; the original `r` of the
walk's proxy is a register of the stack after at `o`; the step keeps the blocks' ends (`Q`) and the soft entries
but their `req` (`hb`, so their heads).  Track M11: of any such step, not only a run of `+kern`. -/
theorem candC_kernQ {Γ : Type} [GMark Γ] {e1 e2 : GEl S Γ} {Gs : List (GEl S Γ)} {o r : Nat} {laz : Lazy S}
    {s1 : GenSf Map} {g2 : Comp.Gen Map} {sf2 : Map SoftCall} (Q : Comp.Quiet s1.g g2)
    (hb : ∀ k, (HoonMap.get sf2 k).map softBare = (HoonMap.get s1.soft k).map softBare)
    (R1 : DFReach (e1 :: Gs) s1) (hl : LabLt s1.g)
    (h1 : UnM e1) (h2 : UnM e2) (ht1 : gTgts e1.1 = [o]) (ht2 : gTgts e2.1 = [o])
    (hE : ∀ p ∈ entries laz, p ∈ elEnt e1) (hr : r ∈ elsV (e2 :: Gs) o) :
    CandC (e2 :: Gs) g2 sf2 (KernPx (fun e => e ∈ (o, laz) :: entries laz) o r g2.cond) := by
  have hsf := softAs_head hb
  have sm := sameAt_of_quiet Q hl
  refine candC_of_reach R1 h1 h2 (ht2.trans ht1.symm) (fun A x k _ hp => hp.same sm) hsf (fun k z hE' => ?_)
    (fun k z hE' _ y hy => ?_)
  · obtain ⟨hko, ⟨p, hp, hpk⟩, l, hz⟩ := hE'
    rcases List.mem_cons.mp hp with rfl | hp
    · exact absurd hpk.symm hko
    · exact ⟨p, hE p hp, hpk⟩
  · obtain ⟨-, -, l, hz⟩ := hE'
    rw [ht1] at hy
    have hu : unproxy g2.cond z = r := by simp [unproxy, hz]
    rw [List.mem_singleton.mp hy, hu]; exact hr

/-- **`candC_kernQ` at a run of `+kern`** (`qs_kernS`, `softAs_step`). -/
theorem candC_kern {Γ : Type} [GMark Γ] {e1 e2 : GEl S Γ} {Gs : List (GEl S Γ)} {o r : Nat} {laz : Lazy S}
    {s1 s2 : GenSf Map} (e : kernS o laz s1 = some (r, s2)) (R1 : DFReach (e1 :: Gs) s1) (hl : LabLt s1.g)
    (h1 : UnM e1) (h2 : UnM e2) (ht1 : gTgts e1.1 = [o]) (ht2 : gTgts e2.1 = [o])
    (hE : ∀ p ∈ entries laz, p ∈ elEnt e1) (hr : r ∈ elsV (e2 :: Gs) o) :
    CandC (e2 :: Gs) s2.g s2.soft (KernPx (fun e => e ∈ (o, laz) :: entries laz) o r s2.g.cond) :=
  candC_kernQ ((qs_kernS o laz).q _ _ _ e) (softAs_step (fun M0 => Compiler.kcs_kernS (keptAsk_softAs M0) o laz) e)
    R1 hl h1 h2 ht1 ht2 hE hr

/-- **`+kerf`: `CandC` at `KernPx` from the clause, and the clause after** (track DF6; the field `kerf` of
`DFStepOpen` before it).  The clause is carried over the hop (`DFReach.hopTop`: the goal's tree at the fresh label
`o`); there every exempt read of `+kern` is at a lazy block of the tree, and the original `r` of its proxy is the
register of the new tree `%this r` at `o`, the top's target (`candC_of_reach`); `+kern` keeps the blocks' ends
(`qs_kernS`) and the soft entries' heads (`softAs_step`); track M11: all four read off `kerf_spec`. -/
theorem candC_kerf {Γ : Type} [GMark Γ] (nex : NextL S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ))
    (s : GenSf Map) (x : Nat × Nat) (s' : GenSf Map) (e : kerfS nex s = some (x, s'))
    (Rr : DFReach ((nex.goal, R, γ) :: Gs) s) (Sd : RSide ((nex.goal, R, γ) :: Gs) s)
    (hγ : GMark.mark γ = false) :
    CandC ((CGoalL.next (ofSure ⟨Need.this x.2, HoonSet.empty⟩) (jmp0 x.1), R, γ) :: Gs) s'.g s'.soft
        (KernPx (fun e => e ∈ (x.1, nex.laz) :: entries nex.laz) x.1 x.2 s'.g.cond) ∧
      DFReach ((CGoalL.next (ofSure ⟨Need.this x.2, HoonSet.empty⟩) (jmp0 x.1), R, γ) :: Gs) s' := by
  have K := kerf_spec e
  obtain ⟨-, -, hl1, -⟩ := rfr_emit (T := fun _ => True) K.hop Sd.lab fun _ _ => trivial
  have R1 : DFReach ((CGoalL.next nex.laz (jmp0 x.1), R, γ) :: Gs) ⟨s.g.emitted _, s.soft⟩ :=
    Rr.hopTop Sd K.hop (Comp.Quiet.refl _) (fun k c hc => ⟨c, hc, rfl⟩) hγ hγ fun p hp => Or.inl ⟨p, hp, rfl⟩
  refine ⟨candC_kernQ (e1 := (CGoalL.next nex.laz (jmp0 x.1), R, γ)) (s1 := ⟨s.g.emitted _, s.soft⟩) K.quiet K.bare
      R1 hl1 hγ hγ rfl rfl (fun p hp => List.mem_append_left _ hp) this_mem_elsV, ?_⟩
  have hs2 : s' = ⟨s'.g, s'.soft⟩ := rfl
  rw [hs2]
  exact Rr.hopTop Sd K.hop K.quiet (softAs_head K.bare) hγ hγ fun p hp => by
    simp only [entries_ofSure, List.nil_append] at hp
    exact Or.inl ⟨p, List.mem_append_right _ hp, rfl⟩

/-! ## `+lazy-shut`, `+collapse-lazy-atom`, `+mede`, the class `NeuK` -/

/-- **`+lazy-shut`: `CandC` at `KernPx` from the clause at the pre-state, and the clause after** (track DF6; the first
part of the field `lazyShut` of `DFStepOpen` before it): the rider is a tree at the top's target `o`, its lazy blocks
are lazy blocks of the top, and the walk's new tree `%this r` is a rider at `o`. -/
theorem candC_lazyShut {Γ : Type} [GMark Γ] (o : Nat) (laz l0 : Lazy S) (R : List (Lazy S)) (γ : Γ)
    (Gs : List (GEl S Γ)) (s : GenSf Map) (x : Lazy S) (s' : GenSf Map) (e : lazyShutS o laz s = some (x, s'))
    (Rr : DFReach ((CGoalL.next l0 (jmp0 o), laz :: R, γ) :: Gs) s)
    (Sd : RSide ((CGoalL.next l0 (jmp0 o), laz :: R, γ) :: Gs) s) (hγ : GMark.mark γ = false) :
    (∀ r, kernS o laz s = some (r, s') →
      CandC ((CGoalL.next l0 (jmp0 o), ofSure ⟨Need.this r, HoonSet.empty⟩ :: R, γ) :: Gs) s'.g s'.soft
        (KernPx (fun e => e ∈ (o, laz) :: entries laz) o r s'.g.cond)) ∧
      DFReach ((CGoalL.next l0 (jmp0 o), x :: R, γ) :: Gs) s' := by
  refine ⟨fun r er => candC_kern (e1 := (CGoalL.next l0 (jmp0 o), laz :: R, γ)) er Rr Sd.lab hγ hγ rfl rfl
    (fun p hp => List.mem_append_right _ (List.mem_flatMap.mpr ⟨laz, List.mem_cons_self .., hp⟩)) ?_, ?_⟩
  · rw [mem_elsV_cons]; left
    rw [elEs_nextF]
    exact tw_fEs.mpr ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..),
      tw_treeEs.mpr (Or.inl ⟨rfl, by simp [ofSure, flattenNeed]⟩)⟩
  · have Q : Comp.Quiet s.g s'.g := (qs_lazyShutS o laz).q _ _ _ e
    have hsf := softAs_head (softAs_step (fun M0 => Compiler.kcs_lazyShutS (keptAsk_softAs M0) o laz) e)
    refine (Rr.quiet Sd.lab Q hsf).topSame (Sd.quiet Q hsf) hγ hγ (fun t ht => ht) fun k hk => ?_
    obtain ⟨p, hp, hk⟩ := hk
    refine ⟨p, ?_, hk⟩
    simp only [elEnt, gEnt, List.flatMap_cons, List.mem_append] at hp ⊢
    rcases hp with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (lazyShutS_ent e p h))
    · exact Or.inr (Or.inr h)

/-- A block put at `bo` (`+emit` at a state that does not drop): the frame at every `T` that holds its jumps. -/
theorem rfr_put {g : Comp.Gen Map} {b : Blob} {k1 : Nat} {T : Nat → Prop} (hl : LabLt g)
    (hj : ∀ j ∈ getJmps b.fin, T j.there) :
    RFr T g { g with re := k1, bo := g.bo + 1, blocks := HoonMap.put g.blocks g.bo b } := by
  refine ⟨Nat.le_succ _, fun k hk => sameAt_of_get ?_, fun k b' hb' hk j hjj => ?_⟩
  · show HoonMap.get (HoonMap.put g.blocks g.bo b) k = HoonMap.get g.blocks k
    rw [HoonMap.get_put, if_neg (by omega)]
  · have hb'' : HoonMap.get (HoonMap.put g.blocks g.bo b) k = some b' := hb'
    rw [HoonMap.get_put] at hb''
    split at hb''
    · cases hb''; exact Or.inr (hj j hjj)
    · exact absurd (hl k b' hb'') (Nat.not_lt.mpr hk)

/-- **`+collapse-lazy-atom` as the clause reads it**: the blocks below `bo` keep their ends, and the one block it may
make (`%bom`) has no jump. -/
theorem rfr_collapse {nex : NextL S} {s s' : GenSf Map} {x : Option (Nat × Nat)}
    (e : collapseLazyAtomLS nex s = some (x, s')) (hl : LabLt s.g) (hd : s.g.drop = false) :
    RFr (fun _ => False) s.g s'.g := by
  unfold collapseLazyAtomLS at e
  split at e
  · cases e
  split at e
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj e); exact RFr.refl _ hl
  obtain ⟨ned0, s0, e0, e⟩ := cms_bind_some e
  obtain ⟨g0, e0', rfl⟩ := liftS_some e0
  obtain ⟨⟨r, o⟩, s1, e1, e⟩ := cms_bind_some e
  obtain ⟨g1, e1', rfl⟩ := liftS_some e1
  obtain ⟨ss, s2, hg, e⟩ := cms_bind_some e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hg)
  have L0 := sureRequireLook_spec e0'
  obtain ⟨k0, rfl⟩ := L0.gen
  have hd0 : ({ s.g with re := k0 } : Comp.Gen Map).drop = false := hd
  obtain ⟨-, -, hcase⟩ := collapseHead_spec hd0 e1'
  have F1 : RFr (fun _ => False) s.g g1 ∧ LabLt g1 ∧ g1.drop = false := by
    rcases hcase with ⟨-, k1, rfl⟩ | ⟨-, k1, rfl⟩
    · exact ⟨RFr.ofEq _ hl rfl rfl, hl, hd⟩
    · refine ⟨rfr_put hl (fun j hj => by simp [getJmps] at hj), fun k b' hb' => ?_, hd⟩
      have hb'' : HoonMap.get (HoonMap.put s.g.blocks s.g.bo ⟨[], [], Termin.bom Option.none⟩) k = some b' := hb'
      show k < s.g.bo + 1
      rw [HoonMap.get_put] at hb''
      split at hb''
      · omega
      · exact Nat.lt_succ_of_lt (hl k b' hb'')
  split at e
  · rename_i hdd; exact absurd hdd (by simp [F1.2.2])
  obtain ⟨u, s3, e3, e⟩ := cms_bind_some e
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj e)
  exact F1.1.quiet F1.2.1 ((qs_walkLazyS (fun o' sur => qs_collapseGateS r o o' sur) _ _).q _ _ _ e3)

/-- **`+collapse-lazy-atom`: `CandC` at `KernPx` from the clause at the pre-state, when the proxy's original is a
register of the root need, and the clause after** (track DF6; the field `collapse` of `DFStepOpen` before it; a fresh
original is an orphan, `dfGS_collapse`).  The stack is kept; the original is a register of the goal's tree at its
target. -/
theorem candC_collapse {Γ : Type} [GMark Γ] (nex : NextL S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ))
    (s : GenSf Map) (x : Option (Nat × Nat)) (s' : GenSf Map) (e : collapseLazyAtomLS nex s = some (x, s'))
    (Rr : DFReach ((nex.goal, R, γ) :: Gs) s) (Sd : RSide ((nex.goal, R, γ) :: Gs) s) (hd : s.g.drop = false)
    (hγ : GMark.mark γ = false) :
    (∀ r o, x = some (r, o) → NMem nex.laz.sure.ned r → CandC ((nex.goal, R, γ) :: Gs) s'.g s'.soft
        (KernPx (fun e => e ∈ entries nex.laz) o r s'.g.cond)) ∧
      DFReach ((nex.goal, R, γ) :: Gs) s' := by
  have hsf := softAs_head (softAs_step (fun M0 => Compiler.kcs_collapseLazyAtomLS (keptAsk_softAs M0) nex) e)
  have F := rfr_collapse e Sd.lab hd
  refine ⟨fun r o _ hn => candC_of_reach (e1 := (nex.goal, R, γ)) (e2 := (nex.goal, R, γ)) Rr hγ hγ rfl
      (fun A x k hx hp => (F.old Sd.jmp hp (Sd.tgt hx.choose (List.mem_cons_of_mem _ hx.choose_spec.1) x
        hx.choose_spec.2)).1) hsf (fun k z hE => ?_) (fun k z hE _ y hy => ?_), Rr.frame Sd F hsf⟩
  · obtain ⟨-, ⟨p, hp, hpk⟩, -⟩ := hE
    exact ⟨p, List.mem_append_left _ hp, hpk⟩
  · obtain ⟨-, -, l, hz⟩ := hE
    have hu : unproxy s'.g.cond z = r := by simp [unproxy, hz]
    have hy' : y = nex.th.there := List.mem_singleton.mp hy
    rw [hu, hy', mem_elsV_cons]; left
    show TW (elEs ((CGoalL.next nex.laz nex.th, R, γ) : GEl S Γ)) nex.th.there r
    rw [elEs_nextF, fEs, List.flatMap_cons, tw_append]
    exact Or.inl ⟨(nex.th.there, nex.laz), List.mem_cons_self .., rfl, (mem_flatten _ _).mpr hn⟩

/-- **`+mede`**: the hop, then a quiet walk that keeps the soft entries' heads; the goal's tree is dropped. -/
theorem dfR_mede {Γ : Type} [GMark Γ] (th : Jmp) (som : Noun) (laz : Lazy S) (R : List (Lazy S)) (γ : Γ)
    (Gs : List (GEl S Γ)) (s : GenSf Map) (o : Nat) (s' : GenSf Map) (e : medeLS th som laz s = some (o, s'))
    (Rr : DFReach ((CGoalL.next laz th, R, γ) :: Gs) s) (Sd : RSide ((CGoalL.next laz th, R, γ) :: Gs) s)
    (hd : s.g.drop = false) (hγ : GMark.mark γ = false) :
    DFReach ((CGoalL.next (ofSure Sure.bunt) (jmp0 o), R, γ) :: Gs) s' := by
  have hsf := softAs_head (softAs_step (fun M0 => Compiler.kcs_medeLS (keptAsk_softAs M0) th som laz) e)
  unfold medeLS at e
  obtain ⟨o1, s1, e1', e0⟩ := cms_bind_some e
  obtain ⟨g1, e1, rfl⟩ := liftS_some e1'
  obtain ⟨ss, s2, hg, e0⟩ := cms_bind_some e0
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hg)
  have hd1 : g1.drop = false := by rw [(emit_eq e1 hd).2]; exact hd
  simp only [hd1, Bool.false_eq_true, if_false] at e0
  obtain ⟨u, s3, e2, e0⟩ := cms_bind_some e0
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e0)
  have Q : Comp.Quiet g1 s3.g := (qs_walkLazyS (fun o s => QuietOn.bind' (QuietOn.liftS (qm_sureRequireLook _))
    fun _ => qs_medeLoopS _ _ _) _ _).q _ _ _ e2
  have hs3 : s3 = ⟨s3.g, s3.soft⟩ := rfl
  rw [hs3]
  exact Rr.hopTop Sd e1 Q hsf hγ hγ fun p hp => by
    simp only [entries_ofSure, List.nil_append] at hp
    exact Or.inl ⟨p, List.mem_append_right _ hp, rfl⟩

/-- The frame of a step of the class `NeuK`: the old blocks are kept, the new ones jump to new labels. -/
theorem rfr_neuK {g g' : Comp.Gen Map} (K : NeuK g g') : RFr (fun _ => False) g g' :=
  ⟨K.bo, fun k hk => sameAt_of_get (K.old k hk), fun k b hb hk j hj => Or.inl (K.jmp k b hk hb j hj).1⟩

/-- **The clause over a step of the class `NeuK`** (`re`, `doneBlocks`, `+need-ord-alloc-regs`, ...), at any stack. -/
theorem dfR_neuK {Γ : Type} [GMark Γ] {Gs : List (GEl S Γ)} {s : GenSf Map} {g' : Comp.Gen Map}
    (Rr : DFReach Gs s) (Sd : RSide Gs s) (K : NeuK s.g g') : DFReach Gs ⟨g', s.soft⟩ :=
  Rr.frame Sd (rfr_neuK K) fun k c hc => ⟨c, hc, rfl⟩

/-! ## `leaf` -/

/-- **A bomb block**: `dfR_tail` at a block with no jump. -/
theorem dfR_bomb {Γ : Type} [GMark Γ] (miss : Option Nat) (G : CGoalL S) (R : List (Lazy S)) (γ : Γ)
    (Gs : List (GEl S Γ)) (s : GenSf Map) (x : NextL S) (s' : GenSf Map)
    (e : liftS (bombL miss : CM Map (NextL S)) s = some (x, s'))
    (Rr : DFReach ((G, R, γ) :: Gs) s) (Sd : RSide ((G, R, γ) :: Gs) s) (hγ : GMark.mark γ = false) :
    DFReach ((x.goal, R, γ) :: Gs) s' := by
  obtain ⟨g', e', rfl⟩ := liftS_some e
  unfold bombL at e'
  obtain ⟨o, g1, e1, e2⟩ := bind_some e'
  have e1' : liftS (emit ⟨[], [], Termin.bom miss⟩ : CM Map Nat) s = some (o, ⟨g1, s.soft⟩) := by
    unfold liftS; rw [e1]; rfl
  simp only [pure, Option.some.injEq, Prod.mk.injEq] at e2
  obtain ⟨rfl, rfl⟩ := e2
  exact dfR_tail (sur := Sure.bunt) (rs := []) (fun j hj => by simp [getJmps] at hj) e1' Rr Sd hγ hγ

/-- **`leaf`** (`%0`, and `%1` at a goal that is no `%next`): the bomb; `+simple-next` and `fromL`, whose lazy blocks
are at the labels of the tree's (`fromL_ent`); the constant's block at `%done`; at `%pick` one of the goal's two
targets, or the bomb. -/
theorem dfR_hleaf {Γ : Type} [GMark Γ] (env : CallEnv) (sup : Option Nomm) (nm : Nomm) (goal : CGoalL S)
    (region : List Nat) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ))
    (hn : (∃ ax, nm = Nomm.n0 ax) ∨ ∃ k, nm = Nomm.n1 k ∧ ∀ laz th, goal ≠ CGoalL.next laz th)
    (s : GenSf Map) (x : NextL S) (s' : GenSf Map) (e : liftS (runLC env sup nm goal region) s = some (x, s'))
    (Rr : DFReach ((goal, R, γ) :: Gs) s) (Sd : RSide ((goal, R, γ) :: Gs) s)
    (Sd' : RSide ((x.goal, R, γ) :: Gs) s') (hγ : GMark.mark γ = false) :
    DFReach ((x.goal, R, γ) :: Gs) s' := by
  rcases hn with ⟨ax, rfl⟩ | ⟨k, rfl, hk⟩
  · by_cases hax : ax = 0
    · subst hax
      simp only [runLC, runLCG, ↓reduceIte] at e
      cases goal <;> exact dfR_bomb _ _ R γ Gs s x s' e Rr Sd hγ
    · obtain ⟨g', e', rfl⟩ := liftS_some e
      simp only [runLC, runLCG, hax, if_false] at e'
      obtain ⟨nex, g1, e1, e2⟩ := bind_some e'
      have e1' : liftS (simpleNextL goal : CM Map (NextL S)) s = some (nex, ⟨g1, s.soft⟩) := by
        unfold liftS; rw [e1]; rfl
      have R1 := dfR_simpleNext goal R γ Gs s nex ⟨g1, s.soft⟩ e1' Rr Sd hγ
      by_cases h1 : ax = 1
      · simp only [h1, if_true, pure, Option.some.injEq, Prod.mk.injEq] at e2
        obtain ⟨rfl, rfl⟩ := e2
        exact R1
      · simp only [h1, if_false] at e2
        cases hf : fromL ax nex.laz with
        | none => rw [hf] at e2; cases e2
        | some laz =>
          rw [hf] at e2
          simp only [pure, Option.some.injEq, Prod.mk.injEq] at e2
          obtain ⟨rfl, rfl⟩ := e2
          refine R1.topSame (e1 := ((NextL.mk laz nex.th).goal, R, γ)) (Sd'.top fun t ht => ht) hγ hγ
            (fun t ht => ht) fun k hk => ?_
          obtain ⟨p, hp, hk⟩ := hk
          rcases List.mem_append.mp hp with hp | hp
          · obtain ⟨l, -, hl⟩ := (fromL_ent ax nex.laz laz hf).mem_right hp
            exact ⟨(p.1, l), List.mem_append_left _ hl, hk⟩
          · exact ⟨p, List.mem_append_right _ hp, hk⟩
  · cases goal with
    | next laz th => exact absurd rfl (hk laz th)
    | done =>
      obtain ⟨g', e', rfl⟩ := liftS_some e
      simp only [runLC, runLCG] at e'
      obtain ⟨r, g1, e1, e2⟩ := bind_some e'
      obtain ⟨rfl, rfl⟩ := re_eq e1
      obtain ⟨o, g2, e3, e4⟩ := bind_some e2
      have e3' : liftS (emit ⟨[], [Pole.imm k s.g.re], Termin.don s.g.re⟩ : CM Map Nat)
          ⟨{ s.g with re := s.g.re + 1 }, s.soft⟩ = some (o, ⟨g2, s.soft⟩) := by
        unfold liftS; rw [e3]; rfl
      simp only [pure, Option.some.injEq, Prod.mk.injEq] at e4
      obtain ⟨rfl, rfl⟩ := e4
      have R1 : DFReach ((CGoalL.done, R, γ) :: Gs) ⟨{ s.g with re := s.g.re + 1 }, s.soft⟩ := ⟨Rr.ent, Rr.r, Rr.t⟩
      have Sd1 : RSide ((CGoalL.done, R, γ) :: Gs) ⟨{ s.g with re := s.g.re + 1 }, s.soft⟩ :=
        ⟨Sd.lab, Sd.jmp, Sd.tgt, Sd.soft⟩
      exact dfR_tail (sur := Sure.bunt) (rs := []) (fun j hj => by simp [getJmps] at hj) e3' R1 Sd1 hγ hγ
    | pick y n =>
      have keep : ∀ kp : Jmp, kp.there ∈ gTgts (CGoalL.pick y n : CGoalL S) →
          DFReach ((CGoalL.next (ofSure Sure.bunt) kp, R, γ) :: Gs) s := fun kp hkp =>
        Rr.topSame Sd hγ hγ (fun t ht => by rw [List.mem_singleton.mp ht]; exact hkp) fun k hk => by
          obtain ⟨p, hp, hk⟩ := hk
          refine ⟨p, ?_, hk⟩
          simp only [elEnt, gEnt, entries_ofSure, List.nil_append] at hp ⊢
          exact hp
      by_cases hk0 : k = A 0
      · obtain ⟨g', e', rfl⟩ := liftS_some e
        simp only [runLC, runLCG, hk0, ↓reduceIte, pure, Option.some.injEq, Prod.mk.injEq] at e'
        obtain ⟨rfl, rfl⟩ := e'
        exact keep y (by simp [gTgts])
      · by_cases hk1 : k = A 1
        · obtain ⟨g', e', rfl⟩ := liftS_some e
          simp only [runLC, runLCG, hk0, hk1, ↓reduceIte, pure, Option.some.injEq, Prod.mk.injEq] at e'
          obtain ⟨rfl, rfl⟩ := e'
          exact keep n (by simp [gTgts])
        · simp only [runLC, runLCG, hk0, hk1, ↓reduceIte] at e
          exact dfR_bomb Option.none _ R γ Gs s x s' e Rr Sd hγ

/-! ## `+fork-sure` -/

/-- **The clause when the top `%next` goal is parked as a pending element under two kids** (track DF6;
`+fork-sure`): the kids have no lazy block and fresh targets; the new blocks jump to new labels or to the parked
goal's target `th`, which is a pending target after the step, so no path from a kid's target that avoids the pending
targets leaves the new blocks; the paths from the rest are old paths, and the pending targets grew. -/
theorem DFReach.forkTop {Γ : Type} [GMark Γ] {laz : Lazy S} {th : Jmp} {R : List (Lazy S)} {γ γp : Γ}
    {k0 k1 : GEl S Γ} {Gs : List (GEl S Γ)} {s s' : GenSf Map}
    (Rr : DFReach ((CGoalL.next laz th, R, γ) :: Gs) s) (Sd : RSide ((CGoalL.next laz th, R, γ) :: Gs) s)
    (F : RFr (fun u => u = th.there) s.g s'.g) (hγ : GMark.mark γ = false) (hγp : GMark.mark γp = true)
    (ht0 : ∀ t ∈ gTgts k0.1, s.g.bo ≤ t) (ht1 : ∀ t ∈ gTgts k1.1, s.g.bo ≤ t)
    (hk0 : ∀ k, ¬ KlE k0 k) (hk1 : ∀ k, ¬ KlE k1 k)
    (hsf : ∀ k c, HoonMap.get s'.soft k = some c → ∃ c0, HoonMap.get s.soft k = some c0 ∧ c0.head = c.head) :
    DFReach (k0 :: k1 :: (CGoalL.next (ofSure Sure.bunt) th, R, γp) :: Gs) s' := by
  have m0 : ((CGoalL.next laz th, R, γ) : GEl S Γ) ∈ (CGoalL.next laz th, R, γ) :: Gs := List.mem_cons_self ..
  have h0 : UnM ((CGoalL.next laz th, R, γ) : GEl S Γ) := hγ
  have hmp : ¬ UnM ((CGoalL.next (ofSure Sure.bunt) th, R, γp) : GEl S Γ) := fun hu => by
    rw [UnM, hγp] at hu; cases hu
  have hth : PendT (k0 :: k1 :: (CGoalL.next (ofSure Sure.bunt) th, R, γp) :: Gs) th.there :=
    ⟨(CGoalL.next (ofSure Sure.bunt) th, R, γp), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
      ⟨hγp, _, _, rfl⟩, List.mem_singleton_self _⟩
  have hP : ∀ y, PendT ((CGoalL.next laz th, R, γ) :: Gs) y →
      PendT (k0 :: k1 :: (CGoalL.next (ofSure Sure.bunt) th, R, γp) :: Gs) y := fun y ⟨q, hq, hqe, hy⟩ => by
    rcases List.mem_cons.mp hq with hq | hq
    · rw [hq] at hqe; exact absurd hqe (not_pendE_of_unM h0)
    · exact ⟨q, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq)), hqe, hy⟩
  have hEE : ∀ e ∈ k0 :: k1 :: (CGoalL.next (ofSure Sure.bunt) th, R, γp) :: Gs, ∀ k, KlE e k →
      ∃ e' ∈ (CGoalL.next laz th, R, γ) :: Gs, KlE e' k ∧ gTgts e'.1 = gTgts e.1 := fun e he k hk => by
    rcases List.mem_cons.mp he with he | he
    · rw [he] at hk; exact absurd hk (hk0 k)
    rcases List.mem_cons.mp he with he | he
    · rw [he] at hk; exact absurd hk (hk1 k)
    rcases List.mem_cons.mp he with he | he
    · rw [he] at hk ⊢
      obtain ⟨q, hq, hqk⟩ := hk
      simp only [elEnt, gEnt, entries_ofSure, List.nil_append] at hq
      exact ⟨_, m0, ⟨q, List.mem_append_right _ hq, hqk⟩, rfl⟩
    · exact ⟨e, List.mem_cons_of_mem _ he, hk, rfl⟩
  have hEH : ∀ e ∈ k0 :: k1 :: (CGoalL.next (ofSure Sure.bunt) th, R, γp) :: Gs, ∀ k, KlH s'.soft e k →
      ∃ e' ∈ (CGoalL.next laz th, R, γ) :: Gs, KlH s.soft e' k ∧ gTgts e'.1 = gTgts e.1 := fun e he k hk => by
    rcases hk with hk | ⟨k', c, hc, hh, hk'⟩
    · obtain ⟨e', he', hk', hte⟩ := hEE e he k hk
      exact ⟨e', he', Or.inl hk', hte⟩
    · obtain ⟨e', he', hk'', hte⟩ := hEE e he k' hk'
      obtain ⟨c0, hc0, hh0⟩ := hsf k' c hc
      exact ⟨e', he', Or.inr ⟨k', c0, hc0, hh0.trans hh, hk''⟩, hte⟩
  have hfresh : ∀ (A : Nat → Prop) (t k : Nat),
      (∀ y, PendT (k0 :: k1 :: (CGoalL.next (ofSure Sure.bunt) th, R, γp) :: Gs) y → A y) → s.g.bo ≤ t →
      k < s.g.bo → ¬ RAv s'.g.blocks A t k := fun A t k hA ht hk hp => by
    obtain ⟨u, hu, hp'⟩ := F.new hp ht hk
    exact hp'.start (hA u (hu ▸ hth))
  have unmA : ∀ a ∈ k0 :: k1 :: (CGoalL.next (ofSure Sure.bunt) th, R, γp) :: Gs, UnM a → ∀ t ∈ gTgts a.1,
      s.g.bo ≤ t ∨ (a ∈ Gs ∧ t < s.g.bo) := fun a ha hu t ht => by
    rcases List.mem_cons.mp ha with ha | ha
    · rw [ha] at ht; exact Or.inl (ht0 t ht)
    rcases List.mem_cons.mp ha with ha | ha
    · rw [ha] at ht; exact Or.inl (ht1 t ht)
    rcases List.mem_cons.mp ha with ha | ha
    · rw [ha] at hu; exact absurd hu hmp
    · exact Or.inr ⟨ha, Sd.tgt a (List.mem_cons_of_mem _ ha) t ht⟩
  have kid : ∀ kk : GEl S Γ, (∀ t ∈ gTgts kk.1, s.g.bo ≤ t) →
      ∀ a ∈ k0 :: k1 :: (CGoalL.next (ofSure Sure.bunt) th, R, γp) :: Gs,
      TSide s'.g.blocks (PendT (k0 :: k1 :: (CGoalL.next (ofSure Sure.bunt) th, R, γp) :: Gs)) a kk :=
    fun kk hkk a ha hu _ hex x hx t ht hp => by
      rcases List.mem_cons.mp ha with ha | ha
      · rw [ha] at hex; exact absurd hex.choose_spec (hk0 _)
      rcases List.mem_cons.mp ha with ha | ha
      · rw [ha] at hex; exact absurd hex.choose_spec (hk1 _)
      rcases List.mem_cons.mp ha with ha | ha
      · rw [ha] at hu; exact absurd hu hmp
      · exact hfresh _ t x (fun y hy => hy) (hkk t ht) (Sd.tgt a (List.mem_cons_of_mem _ ha) x hx) hp
  refine ⟨fun e he k hk => ?_, fun e he k hk a ha hu t ht hp => ?_, ?_⟩
  · obtain ⟨e', he', hk', -⟩ := hEE e he k hk
    exact Nat.lt_of_lt_of_le (Rr.ent e' he' k hk') F.bo
  · obtain ⟨e', he', hk', hte⟩ := hEH e he k hk
    have hkb := Rr.hlt Sd he' hk'
    rcases unmA a ha hu t ht with hfr | ⟨haG, htb⟩
    · exact hfresh _ t k (fun y hy => Or.inl hy) hfr hkb hp
    · exact Rr.r e' he' k hk' a (List.mem_cons_of_mem _ haG) hu t ht
        ((F.old Sd.jmp hp htb).1.mono fun y hy => hy.elim (fun h => Or.inl (hP y h)) fun h => Or.inr (hte ▸ h))
  · refine List.pairwise_cons.mpr ⟨fun a ha => ⟨fun _ _ hex => absurd hex.choose_spec (hk0 _),
        kid k0 ht0 a (List.mem_cons_of_mem _ ha)⟩,
      List.pairwise_cons.mpr ⟨fun a ha => ⟨fun _ _ hex => absurd hex.choose_spec (hk1 _),
        kid k1 ht1 a (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha))⟩,
      List.pairwise_cons.mpr ⟨fun a ha => ⟨fun hu => absurd hu hmp, fun _ hu => absurd hu hmp⟩,
        (List.pairwise_cons.mp Rr.t).2.imp_of_mem fun {a b} ha hb h => ?_⟩⟩⟩
    exact ⟨fun hu hv hex x hx t ht hp => h.1 hu hv hex x hx t ht
        ((F.old Sd.jmp hp (Sd.tgt b (List.mem_cons_of_mem _ hb) t ht)).1.mono hP),
      fun hu hv hex x hx t ht hp => h.2 hu hv hex x hx t ht
        ((F.old Sd.jmp hp (Sd.tgt a (List.mem_cons_of_mem _ ha) t ht)).1.mono hP)⟩

/-- **`+fork-sure`** (the two `oo` and `forkSure`): the kids' blocks at `bo`, `bo + 1` hop to the join block at
`bo + 2`, which hops to the parked goal's target. -/
theorem dfR_forkSure {Γ : Type} [GMark Γ] (laz : Lazy S) (th : Jmp) (R : List (Lazy S)) (γ γp : Γ)
    (hγp : GMark.mark γp = true) (Gs : List (GEl S Γ)) (s : GenSf Map) (x : (Nat × Nat) × (Sure S × Sure S))
    (s' : GenSf Map) (e : forkSureO (fun m => liftS m) laz.sure th.there s = some (x, s'))
    (Rr : DFReach ((CGoalL.next laz th, R, γ) :: Gs) s) (Sd : RSide ((CGoalL.next laz th, R, γ) :: Gs) s)
    (hd : s.g.drop = false) (hγ : GMark.mark γ = false) :
    DFReach ((CGoalL.next (mk x.2.1 [] []) (jmp0 x.1.1), [], γ) :: (CGoalL.next (mk x.2.2 [] []) (jmp0 x.1.2), [], γ) ::
      (CGoalL.next (ofSure Sure.bunt) th, R, γp) :: Gs) s' := by
  unfold forkSureO at e
  obtain ⟨o0, s1, e1, e⟩ := stateT_bind_some e
  obtain ⟨o1, s2, e2, e⟩ := stateT_bind_some e
  obtain ⟨⟨p0, p1⟩, s3, e3, e⟩ := stateT_bind_some e
  simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  obtain ⟨e1', f1⟩ := liftS_run e1
  obtain ⟨e2', f2⟩ := liftS_run e2
  obtain ⟨e3', f3⟩ := liftS_run e3
  simp only [oo, Option.some.injEq, Prod.mk.injEq] at e1' e2'
  obtain ⟨rfl, h1⟩ := e1'
  obtain ⟨rfl, h2⟩ := e2'
  rw [← h2, ← h1] at e3'
  have ho1 : s1.g.bo = s.g.bo + 1 := by rw [← h1]
  have e3'' : (forkSure laz.sure th.there s.g.bo (s.g.bo + 1) { s.g with bo := s.g.bo + 2 } : Option _) =
      some ((p0, p1), s3.g) := e3'
  obtain ⟨-, -, -, -, -, -, -, -, -, hbo', -, -, -, hb0, hb1, hbj, hold⟩ := forkSure_spec e3'' hd
  obtain ⟨-, -, hfa⟩ := forkSure_frame e3'
  have hsf : s3.soft = s.soft := by rw [f3, f2, f1]
  obtain ⟨g', sf⟩ := s3
  dsimp only at hsf hbo' hb0 hb1 hbj hold hfa ⊢
  subst hsf
  rw [ho1]
  have hnew : ∀ k, s.g.bo + 3 ≤ k → HoonMap.get g'.blocks k = Option.none := fun k hk => by
    rw [hfa k (by omega) (by omega) (by show k ≠ s.g.bo + 2; omega)]
    cases h : HoonMap.get s.g.blocks k with
    | none => rfl
    | some b => exact absurd (Sd.lab k b h) (by omega)
  have F : RFr (fun u => u = th.there) s.g g' := by
    refine ⟨by omega, fun k hk => sameAt_of_get (hold k hk), fun k b hb hk j hj => ?_⟩
    by_cases ha : k = s.g.bo
    · subst ha; rw [hb0] at hb; cases hb
      simp only [getJmps, List.mem_singleton] at hj; subst hj; exact Or.inl (Nat.le_add_right _ _)
    · by_cases hb' : k = s.g.bo + 1
      · subst hb'; rw [hb1] at hb; cases hb
        simp only [getJmps, List.mem_singleton] at hj; subst hj; exact Or.inl (by show s.g.bo ≤ s.g.bo + 2; omega)
      · by_cases hc : k = s.g.bo + 2
        · subst hc; rw [hbj] at hb; cases hb
          simp only [getJmps, List.mem_singleton] at hj; subst hj; exact Or.inr rfl
        · rw [hnew k (by omega)] at hb; cases hb
  exact Rr.forkTop (s' := ⟨g', s.soft⟩) Sd F hγ hγp
    (fun t ht => by rw [List.mem_singleton.mp ht]; exact Nat.le_refl _)
    (fun t ht => by rw [List.mem_singleton.mp ht]; exact Nat.le_succ _)
    (fun k hk => by obtain ⟨q, hq, -⟩ := hk; simp [elEnt, gEnt, entries, forkEntries, bondEntries] at hq)
    (fun k hk => by obtain ⟨q, hq, -⟩ := hk; simp [elEnt, gEnt, entries, forkEntries, bondEntries] at hq)
    fun k c hc => ⟨c, hc, rfl⟩

/-! ## The join of a `%6`: the two hops of `hopJoin` -/

/-- Two frames in a row. -/
theorem RFr.trans {T : Nat → Prop} {g0 g1 g2 : Comp.Gen Map} (a : RFr T g0 g1) (b : RFr T g1 g2) : RFr T g0 g2 := by
  refine ⟨Nat.le_trans a.bo b.bo, fun k hk => (a.same k hk).trans (b.same k (Nat.lt_of_lt_of_le hk a.bo)),
    fun k b2 hb2 hk j hj => ?_⟩
  by_cases h1 : k < g1.bo
  · cases e1 : HoonMap.get g1.blocks k with
    | none => rw [(b.same k h1).2 e1] at hb2; cases hb2
    | some b1 =>
      obtain ⟨b', hb', -, hf⟩ := (b.same k h1).1 b1 e1
      rw [hb2] at hb'; cases hb'
      rw [hf] at hj; exact a.jt k b1 e1 hk j hj
  · exact (b.jt k b2 hb2 (Nat.le_of_not_lt h1) j hj).imp_left (Nat.le_trans a.bo)

/-- **The clause after the two hops that close a `%6`** (track DF6; `hopJoin`): the kids' goals and the parked goal
become one `%pick` goal at two fresh hop blocks, with a fork rider whose lazy blocks are the hops and the kids', and
the parked riders.  A path from a live target of the rest to a lazy block of a kid avoided the kid's target or
reached it, which (T) forbids for a kid with a lazy block; for the parked riders (T) is not there (the parked
element is marked): premise `hG`, the (T) of the goal before it was parked.  From a hop block a path goes on from
the kid's target, a live target before the step. -/
theorem dfR_hopJoin {Γ : Type} [GMark Γ] {b0 b : Blob} {l0 l1 : Lazy S} {th0 th1 : Jmp} {G : CGoalL S}
    {γ0 γ1 γ γp : Γ} {R : List (Lazy S)} {Gs : List (GEl S Γ)} {s s1 s' : GenSf Map} {y n : Nat}
    (hf0 : b0.fin = Termin.hop th0) (hf1 : b.fin = Termin.hop th1) (hgn : ∀ laz th, G ≠ CGoalL.next laz th)
    (e0 : liftS (emit b0 : CM Map Nat) s = some (y, s1)) (e1 : liftS (emit b : CM Map Nat) s1 = some (n, s'))
    (Rr : DFReach ((CGoalL.next l0 th0, [], γ0) :: (CGoalL.next l1 th1, [], γ1) :: (G, R, γp) :: Gs) s)
    (Sd : RSide ((CGoalL.next l0 th0, [], γ0) :: (CGoalL.next l1 th1, [], γ1) :: (G, R, γp) :: Gs) s)
    (h0 : GMark.mark γ0 = false) (h1 : GMark.mark γ1 = false) (hγ : GMark.mark γ = false)
    (hG : (∃ k, KlE ((G, R, γp) : GEl S Γ) k) → ∀ a ∈ Gs, UnM a → ∀ x ∈ gTgts G, ∀ t ∈ gTgts a.1,
      ¬ RAv s.g.blocks (PendT Gs) t x) :
    DFReach ((CGoalL.pick (jmp0 y) (jmp0 n), mk Sure.bunt [((y, l0), (n, l1))] [] :: R, γ) :: Gs) s' := by
  obtain ⟨g1, e0', rfl⟩ := liftS_some e0
  obtain ⟨g2, e1', rfl⟩ := liftS_some e1
  obtain ⟨rfl, hb1, hl1, F01⟩ := rfr_emit (T := fun u => u = th0.there ∨ u = th1.there) e0' Sd.lab
    (fun j hj => by rw [hf0] at hj; simp only [getJmps, List.mem_singleton] at hj; exact Or.inl (by rw [hj]))
  obtain ⟨rfl, hb2, hl2, F12⟩ := rfr_emit (T := fun u => u = th0.there ∨ u = th1.there) e1' hl1
    (fun j hj => by rw [hf1] at hj; simp only [getJmps, List.mem_singleton] at hj; exact Or.inr (by rw [hj]))
  have F := F01.trans F12
  have hb1' : g1.bo = s.g.bo + 1 := hb1
  have hb2' : g2.bo = g1.bo + 1 := hb2
  have u0 : UnM ((CGoalL.next l0 th0, [], γ0) : GEl S Γ) := h0
  have u1 : UnM ((CGoalL.next l1 th1, [], γ1) : GEl S Γ) := h1
  have un : UnM ((CGoalL.pick (jmp0 s.g.bo) (jmp0 g1.bo), mk Sure.bunt [((s.g.bo, l0), (g1.bo, l1))] [] :: R, γ) : GEl S Γ) :=
    hγ
  have hnp : ¬ PendE ((G, R, γp) : GEl S Γ) := fun ⟨_, laz, th, e⟩ => hgn laz th e
  have m0 : ((CGoalL.next l0 th0, [], γ0) : GEl S Γ) ∈
      (CGoalL.next l0 th0, [], γ0) :: (CGoalL.next l1 th1, [], γ1) :: (G, R, γp) :: Gs := List.mem_cons_self ..
  have m1 : ((CGoalL.next l1 th1, [], γ1) : GEl S Γ) ∈
      (CGoalL.next l0 th0, [], γ0) :: (CGoalL.next l1 th1, [], γ1) :: (G, R, γp) :: Gs :=
    List.mem_cons_of_mem _ (List.mem_cons_self ..)
  have mp : ((G, R, γp) : GEl S Γ) ∈
      (CGoalL.next l0 th0, [], γ0) :: (CGoalL.next l1 th1, [], γ1) :: (G, R, γp) :: Gs :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have mG : ∀ a ∈ Gs, a ∈ (CGoalL.next l0 th0, [], γ0) :: (CGoalL.next l1 th1, [], γ1) :: (G, R, γp) :: Gs :=
    fun a ha => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha))
  have hPs : ∀ z, PendT ((CGoalL.next l0 th0, [], γ0) :: (CGoalL.next l1 th1, [], γ1) :: (G, R, γp) :: Gs) z ↔
      PendT Gs z := fun z =>
    (pendT_cons_unM (not_pendE_of_unM u0) z).trans ((pendT_cons_unM (not_pendE_of_unM u1) z).trans
      (pendT_cons_unM hnp z))
  have hPn : ∀ z, PendT ((CGoalL.pick (jmp0 s.g.bo) (jmp0 g1.bo), mk Sure.bunt [((s.g.bo, l0), (g1.bo, l1))] [] :: R,
      γ) :: Gs) z ↔ PendT Gs z := fun z => pendT_cons_unM (not_pendE_of_unM un) z
  have hfr : ∀ x ∈ gTgts (CGoalL.pick (jmp0 s.g.bo) (jmp0 g1.bo) : CGoalL S), s.g.bo ≤ x := fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Nat.le_refl _
    · rw [List.mem_singleton.mp hx]; show s.g.bo ≤ g1.bo; omega
  have hth0 : th0.there < s.g.bo := Sd.tgt _ m0 _ (List.mem_singleton_self _)
  have hth1 : th1.there < s.g.bo := Sd.tgt _ m1 _ (List.mem_singleton_self _)
  obtain ⟨hk0all, hrest⟩ := List.pairwise_cons.mp Rr.t
  obtain ⟨hk1all, hrest⟩ := List.pairwise_cons.mp hrest
  obtain ⟨-, hGs⟩ := List.pairwise_cons.mp hrest
  -- the lazy blocks of the new top
  have hcls : ∀ k, KlE ((CGoalL.pick (jmp0 s.g.bo) (jmp0 g1.bo), mk Sure.bunt [((s.g.bo, l0), (g1.bo, l1))] [] :: R,
      γ) : GEl S Γ) k → s.g.bo ≤ k ∧ k < g2.bo ∨ KlE ((CGoalL.next l0 th0, [], γ0) : GEl S Γ) k ∨
        KlE ((CGoalL.next l1 th1, [], γ1) : GEl S Γ) k ∨ KlE ((G, R, γp) : GEl S Γ) k := fun k hk => by
    obtain ⟨p, hp, rfl⟩ := hk
    simp only [elEnt, gEnt, List.flatMap_cons, entries, bondEntries, forkEntries, List.nil_append, List.append_nil,
      List.mem_append, List.mem_cons] at hp
    rcases hp with ((rfl | hp) | (rfl | hp)) | hp
    · exact Or.inl ⟨Nat.le_refl _, by show s.g.bo < g2.bo; omega⟩
    · exact Or.inr (Or.inl ⟨p, List.mem_append_left _ hp, rfl⟩)
    · exact Or.inl ⟨by show s.g.bo ≤ g1.bo; omega, by show g1.bo < g2.bo; omega⟩
    · exact Or.inr (Or.inr (Or.inl ⟨p, List.mem_append_left _ hp, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨p, List.mem_append_right _ hp, rfl⟩))
  have hclsH : ∀ k, KlH s.soft ((CGoalL.pick (jmp0 s.g.bo) (jmp0 g1.bo),
      mk Sure.bunt [((s.g.bo, l0), (g1.bo, l1))] [] :: R, γ) : GEl S Γ) k → s.g.bo ≤ k ∨
        KlH s.soft ((CGoalL.next l0 th0, [], γ0) : GEl S Γ) k ∨
        KlH s.soft ((CGoalL.next l1 th1, [], γ1) : GEl S Γ) k ∨ KlH s.soft ((G, R, γp) : GEl S Γ) k := fun k hk => by
    rcases hk with hk | ⟨k', c, hc, hh, hk'⟩
    · rcases hcls k hk with h | h | h | h
      · exact Or.inl h.1
      · exact Or.inr (Or.inl (Or.inl h))
      · exact Or.inr (Or.inr (Or.inl (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · rcases hcls k' hk' with h | h | h | h
      · exact absurd (Sd.soft k' c hc).1 (Nat.not_lt.mpr h.1)
      · exact Or.inr (Or.inl (Or.inr ⟨k', c, hc, hh, h⟩))
      · exact Or.inr (Or.inr (Or.inl (Or.inr ⟨k', c, hc, hh, h⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k', c, hc, hh, h⟩)))
  -- no old path from a live target of the rest to a lazy block of an old element whose targets (T) guards
  have splitR : ∀ e ∈ (CGoalL.next l0 th0, [], γ0) :: (CGoalL.next l1 th1, [], γ1) :: (G, R, γp) :: Gs, ∀ k,
      KlH s.soft e k →
      ((∃ k, KlE e k) → ∀ a ∈ Gs, UnM a → ∀ x ∈ gTgts e.1, ∀ t ∈ gTgts a.1, ¬ RAv s.g.blocks (PendT Gs) t x) →
      ∀ a ∈ Gs, UnM a → ∀ t ∈ gTgts a.1, ¬ RAv s.g.blocks (PendT Gs) t k := fun e he k hk hT a ha hu t ht hp => by
    rcases hp.split (fun z => z ∈ gTgts e.1) with h | ⟨u, hu', h⟩
    · exact Rr.r e he k hk a (mG a ha) hu t ht (h.mono fun z hz => hz.imp_left (hPs z).mp)
    · exact hT hk.ex a ha hu u hu' t ht h
  have hcore : ∀ k, (KlH s.soft ((CGoalL.next l0 th0, [], γ0) : GEl S Γ) k ∨
      KlH s.soft ((CGoalL.next l1 th1, [], γ1) : GEl S Γ) k ∨ KlH s.soft ((G, R, γp) : GEl S Γ) k) →
      ∀ a ∈ Gs, UnM a → ∀ t ∈ gTgts a.1, ¬ RAv s.g.blocks (PendT Gs) t k := fun k hk a ha hu t ht => by
    rcases hk with hk | hk | hk
    · exact splitR _ m0 k hk (fun hex a ha hu x hx t ht hp =>
        (hk0all a (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha))).1 u0 hu hex x hx t ht
          (hp.mono fun z => (hPs z).mp)) a ha hu t ht
    · exact splitR _ m1 k hk (fun hex a ha hu x hx t ht hp =>
        (hk1all a (List.mem_cons_of_mem _ ha)).1 u1 hu hex x hx t ht (hp.mono fun z => (hPs z).mp)) a ha hu t ht
    · exact splitR _ mp k hk hG a ha hu t ht
  refine ⟨fun e he k hk => ?_, fun e he k hk a ha hu t ht hp => ?_,
    List.pairwise_cons.mpr ⟨fun a ha => ⟨fun _ hu hex x hx t ht hp => ?_, fun hu _ hexa x hx t ht hp => ?_⟩,
      hGs.imp_of_mem fun {a c} ha hc h => ⟨fun hu hv hex x hx t ht hp => ?_, fun hu hv hex x hx t ht hp => ?_⟩⟩⟩
  · show k < g2.bo
    rcases List.mem_cons.mp he with he | he
    · rw [he] at hk
      rcases hcls k hk with h | h | h | h
      · exact h.2
      · have := Rr.ent _ m0 k h; omega
      · have := Rr.ent _ m1 k h; omega
      · have := Rr.ent _ mp k h; omega
    · have := Rr.ent e (mG e he) k hk; omega
  · rcases List.mem_cons.mp he with he | he
    · rw [he] at hk hp
      rcases List.mem_cons.mp ha with ha | ha
      · rw [ha] at ht; exact hp.start (Or.inr ht)
      · have htb := Sd.tgt a (mG a ha) t ht
        obtain ⟨hp1, hkb⟩ := F.old Sd.jmp (hp.mono (A' := PendT Gs) fun z hz => Or.inl ((hPn z).mpr hz)) htb
        rcases hclsH k hk with h | h
        · exact absurd hkb (Nat.not_lt.mpr h)
        · exact hcore k h a ha hu t ht hp1
    · have hkb := Rr.hlt Sd (mG e he) hk
      rcases List.mem_cons.mp ha with ha | ha
      · rw [ha] at ht
        obtain ⟨u, hu', hp'⟩ := F.new hp (hfr t ht) hkb
        have hub : u < s.g.bo := by rcases hu' with rfl | rfl <;> assumption
        have hp1 := ((F.old Sd.jmp hp' hub).1).mono (A' := fun z => PendT ((CGoalL.next l0 th0, [], γ0) ::
          (CGoalL.next l1 th1, [], γ1) :: (G, R, γp) :: Gs) z ∨ z ∈ gTgts e.1)
          fun z hz => hz.imp_left fun h => (hPn z).mpr ((hPs z).mp h)
        rcases hu' with rfl | rfl
        · exact Rr.r e (mG e he) k hk _ m0 u0 _ (List.mem_singleton_self _) hp1
        · exact Rr.r e (mG e he) k hk _ m1 u1 _ (List.mem_singleton_self _) hp1
      · exact Rr.r e (mG e he) k hk a (mG a ha) hu t ht
          ((F.old Sd.jmp hp (Sd.tgt a (mG a ha) t ht)).1.mono fun z hz =>
            hz.imp_left fun h => (hPn z).mpr ((hPs z).mp h))
  · exact absurd (F.old Sd.jmp hp (Sd.tgt a (mG a ha) t ht)).2 (Nat.not_lt.mpr (hfr x hx))
  · have hxb := Sd.tgt a (mG a ha) x hx
    obtain ⟨u, hu', hp'⟩ := F.new hp (hfr t ht) hxb
    have hub : u < s.g.bo := by rcases hu' with rfl | rfl <;> assumption
    have hp1 := ((F.old Sd.jmp hp' hub).1).mono (A' := PendT ((CGoalL.next l0 th0, [], γ0) ::
      (CGoalL.next l1 th1, [], γ1) :: (G, R, γp) :: Gs)) fun z h => (hPn z).mpr ((hPs z).mp h)
    rcases hu' with rfl | rfl
    · exact (hk0all a (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha))).2 hu u0 hexa x hx _
        (List.mem_singleton_self _) hp1
    · exact (hk1all a (List.mem_cons_of_mem _ ha)).2 hu u1 hexa x hx _ (List.mem_singleton_self _) hp1
  · exact h.1 hu hv hex x hx t ht ((F.old Sd.jmp hp (Sd.tgt c (mG c hc) t ht)).1.mono fun z h =>
      (hPn z).mpr ((hPs z).mp h))
  · exact h.2 hu hv hex x hx t ht ((F.old Sd.jmp hp (Sd.tgt a (mG a ha) t ht)).1.mono fun z h =>
      (hPn z).mpr ((hPs z).mp h))

/-- **A path from a label below an old `bo`, when the blocks below it are those of the old state**: a path of the old
state (the frame of the two branch runs of a `%6`, the open field `join`). -/
theorem RAv.under {bl bl0 : Map Blob} {B : Nat} (hsame : ∀ k b', k < B → HoonMap.get bl k = some b' →
    HoonMap.get bl0 k = some b') (hj : ∀ k b' (j : Jmp), HoonMap.get bl0 k = some b' → j ∈ getJmps b'.fin → j.there < B)
    {A : Nat → Prop} {x k : Nat} (h : RAv bl A x k) : x < B → RAv bl0 A x k := by
  induction h with
  | refl ha => exact fun _ => RAv.refl ha
  | @step x k b j hb hjj ha _ ih =>
    intro hx
    have hb0 := hsame x b hx hb
    exact RAv.step hb0 hjj ha (ih (hj x b j hb0 hjj))

/-! ## `tailBond`: the block, `+soft-new`, `+soft-bond` -/

/-- **`+soft-new` and `+soft-bond` after the call block** (track DF6): three hop blocks `l → t`, `o → l`, `h → o`
from the old `bo` on, the soft entry moved to the key `o` with the head `h`; the new top is a goal at `h` whose tree
has one lazy block, `o`.  New labels only, but the hop to the old top's target `t`. -/
theorem dfR_newBond {Γ : Type} [GMark Γ] (t kin : Nat) (b : Bell) (rin : Option Noun) (ned : Need)
    (so : NeedOrd) (pro out : Nat) (aux : Option (Nat × Noun)) (sr : Sure S) (region : List Nat)
    (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (s : GenSf Map) (x : NextL S) (s' : GenSf Map)
    (e : (do softNew t kin b rin ned so pro out aux; Comp.softBond (⟨ofSure sr, jmp0 t⟩ : NextL S) region :
      CMS Map (NextL S)) s = some (x, s'))
    (Rr : DFReach ((CGoalL.next (ofSure sr) (jmp0 t), R, γ) :: Gs) s)
    (Sd : RSide ((CGoalL.next (ofSure sr) (jmp0 t), R, γ) :: Gs) s) (hγ : GMark.mark γ = false) :
    DFReach ((x.goal, R, γ) :: Gs) s' := by
  obtain ⟨u0, s0, e0, e⟩ := cms_bind_some e
  simp only [softNew, Option.some.injEq, Prod.mk.injEq] at e0
  obtain ⟨-, rfl⟩ := e0
  unfold Comp.softBond at e
  obtain ⟨l, s1, e1, e⟩ := cms_bind_some e
  obtain ⟨g1, f1, rfl⟩ := liftS_some e1
  obtain ⟨o, s2, e2, e⟩ := cms_bind_some e
  obtain ⟨g2, f2, rfl⟩ := liftS_some e2
  obtain ⟨h, s3, e3, e⟩ := cms_bind_some e
  obtain ⟨g3, f3, rfl⟩ := liftS_some e3
  obtain ⟨u, s4, e4, e⟩ := cms_bind_some e
  obtain ⟨g4, f4, rfl⟩ := liftS_some e4
  obtain ⟨c, hc, e⟩ := Option.map_eq_some_iff.mp e
  dsimp only at f1 f2 f3 f4 hc e
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  have hc' : c = ⟨kin, b, rin, ned, so, t, t, t, pro, out, aux, []⟩ := by
    rw [HoonMap.get_put] at hc
    split at hc
    · exact (Option.some.inj hc).symm
    · exact absurd rfl ‹_›
  subst hc'
  obtain ⟨rfl, hb1, hl1, F1⟩ := rfr_emit (T := fun u => u = t ∨ s.g.bo ≤ u) f1 Sd.lab
    (fun j hj => by simp only [getJmps, List.mem_singleton] at hj; rw [hj]; exact Or.inl rfl)
  have hb1' : g1.bo = s.g.bo + 1 := hb1
  obtain ⟨rfl, hb2, hl2, F2⟩ := rfr_emit (T := fun u => u = t ∨ s.g.bo ≤ u) f2 hl1
    (fun j hj => by simp only [getJmps, List.mem_singleton] at hj; rw [hj]; exact Or.inr (Nat.le_refl _))
  have hb2' : g2.bo = g1.bo + 1 := hb2
  obtain ⟨rfl, hb3, hl3, F3⟩ := rfr_emit (T := fun u => u = t ∨ s.g.bo ≤ u) f3 hl2
    (fun j hj => by
      simp only [getJmps, List.mem_singleton] at hj; rw [hj]; exact Or.inr (by show s.g.bo ≤ g1.bo; omega))
  have hb3' : g3.bo = g2.bo + 1 := hb3
  obtain ⟨hb4, hbo4, -, -⟩ := setTag_eq f4
  have F0 := ((F1.trans F2).trans F3).trans (RFr.ofEq _ hl3 hb4 hbo4)
  have F : RFr (fun u => u ∈ gTgts ((CGoalL.next (ofSure sr) (jmp0 t), R, γ) : GEl S Γ).1) s.g g4 :=
    ⟨F0.bo, F0.same, fun k b' hb' hk j hj => (F0.jt k b' hb' hk j hj).elim Or.inl
      fun h => h.elim (fun h => Or.inr (by rw [h]; exact List.mem_singleton_self _)) Or.inl⟩
  refine Rr.top (e1 := ((NextL.mk (mk Sure.bunt [] [(g1.bo, ofSure (ofSure sr).sure)]) (jmp0 g2.bo)).goal, R, γ))
    (s' := ⟨g4, _⟩) Sd F hγ hγ (fun t' ht' hlt => ?_) (fun k hk => ?_) (fun k c hc => ?_) (fun _ => Or.inr fun x hx => ?_)
  · rw [List.mem_singleton.mp ht'] at hlt
    have : g2.bo < s.g.bo := hlt
    omega
  · obtain ⟨p, hp, rfl⟩ := hk
    simp only [NextL.goal, elEnt, gEnt, entries, bondEntries, forkEntries, entries_ofSure, List.nil_append,
      List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | hp
    · exact Or.inr ⟨by show s.g.bo ≤ g1.bo; omega, by show g1.bo < g4.bo; omega⟩
    · exact Or.inl ⟨p, List.mem_append_right _ hp, rfl⟩
  · have hc2 : HoonMap.get (HoonMap.put (HoonMap.del (HoonMap.put s.soft t
        (⟨kin, b, rin, ned, so, t, t, t, pro, out, aux, []⟩ : SoftCall)) t) g1.bo
        { (⟨kin, b, rin, ned, so, t, t, t, pro, out, aux, []⟩ : SoftCall) with head := g2.bo, last := s.g.bo }) k =
        some c := hc
    rw [HoonMap.get_put] at hc2
    split at hc2
    · rename_i hk
      cases hc2
      exact Or.inr ⟨by rw [hk]; show s.g.bo ≤ g1.bo; omega, by show s.g.bo ≤ g2.bo; omega⟩
    · rw [HoonMap.get_del] at hc2
      split at hc2
      · cases hc2
      · rw [HoonMap.get_put] at hc2
        split at hc2
        · contradiction
        · exact Or.inl ⟨c, hc2, rfl⟩
  · rw [List.mem_singleton.mp hx]; show s.g.bo ≤ g2.bo; omega

/-- **`tailBondS`**: the block (`dfR_tail`), then nothing (no soft call) or `dfR_newBond`. -/
theorem dfR_tailBond {Γ : Type} [GMark Γ] (b : Blob) (c : Option SoftCall) (sur : Sure S) (region : List Nat)
    (G : CGoalL S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (s : GenSf Map) (x : NextL S) (s' : GenSf Map)
    (e : tailBondS (Map := Map) b c sur region s = some (x, s'))
    (hj : ∀ j ∈ getJmps b.fin, j.there ∈ gTgts G ∨ (j.there < s.g.bo ∧ RLike Gs s (PendT Gs) j.there))
    (Rr : DFReach ((G, R, γ) :: Gs) s) (Sd : RSide ((G, R, γ) :: Gs) s)
    (Sd1 : ∀ o s1, liftS (emit b : CM Map Nat) s = some (o, s1) →
      RSide ((CGoalL.next (ofSure sur) (jmp0 o), R, γ) :: Gs) s1)
    (hγ : GMark.mark γ = false) : DFReach ((x.goal, R, γ) :: Gs) s' := by
  unfold tailBondS at e
  obtain ⟨o, s1, e1, e⟩ := cms_bind_some e
  have R1 : DFReach ((CGoalL.next (ofSure sur) (jmp0 o), R, γ) :: Gs) s1 :=
    dfR_tail (sur := sur) (rs := []) hj e1 Rr Sd hγ hγ
  cases c with
  | none =>
    obtain ⟨u, s2, e2, e⟩ := cms_bind_some e
    simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at e2
    obtain ⟨-, rfl⟩ := e2
    have ho : o = s.g.bo ∧ s1.soft = s.soft := by
      obtain ⟨g', e', rfl⟩ := liftS_some e1
      exact ⟨(rfr_emit (T := fun _ => True) e' Sd.lab fun _ _ => trivial).1, rfl⟩
    have hn : HoonMap.get s1.soft o = Option.none := by
      rw [ho.1, ho.2]
      cases h : HoonMap.get s.soft s.g.bo with
      | none => rfl
      | some c => exact absurd (Sd.soft _ c h).1 (Nat.lt_irrefl _)
    have hs : s1.isSoft o = false := by simp [GenSf.isSoft, hn]
    simp only [withSoft, hs, Bool.false_eq_true, ↓reduceIte, pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact R1
  | some en =>
    obtain ⟨u, s2, e2, e⟩ := cms_bind_some e
    simp only [softNew, Option.some.injEq, Prod.mk.injEq] at e2
    obtain ⟨-, rfl⟩ := e2
    simp only [withSoft, GenSf.isSoft, HoonMap.get_put, ↓reduceIte, Option.isSome_some] at e
    exact dfR_newBond o en.kin en.b en.rin en.ned en.sur en.pro en.out en.aux sur region R γ Gs s1 x s' e R1
      (Sd1 o s1 e1) hγ

#check @rfr_emit
#check @RFr.quiet
#check @softAs_head
#check @RAv.same
#check @DFReach.quiet
#check @RSide.quiet
#check @DFReach.emitTop
#check @DFReach.hopTop
#check @dfR_hop
#check @dfR_tail
#check @dfR_split
#check @dfR_into
#check @dfR_copy
#check @dfR_hopTag
#check @dfR_past
#check @dfR_pastIf
#check @dfR_lazyBound
#check @dfR_copyAll
#check @dfR_simpleNext
#check @this_mem_elsV
#check @candC_kerf
#check @DFReach.emitTopL
#check @candC_kern
#check @candC_lazyShut
#check @rfr_put
#check @rfr_collapse
#check @candC_collapse
#check @dfR_mede
#check @rfr_neuK
#check @dfR_neuK
#check @dfR_newBond
#check @dfR_tailBond
#print axioms dfR_tailBond
#check @RFr.trans
#check @dfR_hopJoin
#check @RAv.under
#print axioms dfR_hopJoin
#check @dfR_bomb
#check @dfR_hleaf
#check @DFReach.forkTop
#check @dfR_forkSure
#print axioms dfR_hleaf
#print axioms dfR_forkSure
#print axioms candC_lazyShut
#print axioms candC_collapse
#print axioms candC_kerf
#print axioms dfR_copyAll

end Raw
end SkaModel
end Formalization
