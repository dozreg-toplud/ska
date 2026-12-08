import lemmas.Ska.DFEndBond

/-! # `DFG` through `+fork-sure` (track O51m)

`forkSureO` takes the labels `L`, `L + 1` (`L` the old `bo`) and puts there the kids' hops, which pass their
fresh registers to the join `L + 2`, whose parameters are the old root's registers and which hops to the old
target `th`.  The stack's top `(next laz th, R)` becomes the two kids (sure trees of fresh registers at `L`,
`L + 1`) over the pending element `(next bunt th, R)`.  No old block changes, but the join defines old tree
registers, so neither `dfG_neutral` nor `dfG_emitTop` covers it: `dfGS_forkSure` proves `DFG` and `DFSide` from
the block facts of `forkSure_spec`.  A register live at a kid's target is killed there (its fresh registers),
or defined at the join (the old root's registers and their keys), or live at `th` with the old kills, where the
old `DFOrph` holds (the old top is unmarked).  The unmarked elements of the rest keep their liveness: if the old
root has a register, no path from their targets meets `th` (`DFG.apart`), and none meets a new block.  Track DF2: the
pending element has a MARKED ghost `γp` (`hγp`; the calculus' `pmG Pm γ`), so it is `PendE` and `DFOrph` asks nothing
at `th`; the kids keep the unmarked `γ` and are apart from each other and from the rest (no block jumps to `L` or
`L + 1`; they reach an old label only through `th`).  The run fact `hent` (`th` an entry, FALSE) is gone.  EXECUTED
first in the old form (scratch `track-o51/m/m2.lean`: 616 of 616 `+fork-sure` calls), in the new one with the family
(`track-df2/mk3.py`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Raw
open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- Blocks that keep every block of `bl`: liveness is kept. -/
theorem liveK_of_sub {bl bl' : Map Blob} {K : Nat → Nat → Prop}
    (h : ∀ k b, HoonMap.get bl k = some b → HoonMap.get bl' k = some b) {k z : Nat}
    (hl : LiveK bl K k z) : LiveK bl' K k z := by
  induction hl with
  | here hb hr hk => exact LiveK.here (h _ _ hb) hr hk
  | next hb hj _ hd hk ih => exact LiveK.next (h _ _ hb) hj ih hd hk

/-- Blocks that keep every block of `bl`: reachability is kept. -/
theorem rFrom_of_sub {bl bl' : Map Blob}
    (h : ∀ k b, HoonMap.get bl k = some b → HoonMap.get bl' k = some b) {a z : Nat}
    (hr : RFrom bl a z) : RFrom bl' a z := by
  induction hr with
  | refl x => exact RFrom.refl x
  | step hb hj _ ih => exact RFrom.step (h _ _ hb) hj ih

/-- **Liveness from a label of `P`** in blocks that agree with `bl` on `P`, where `bl`'s blocks at `P` jump into
`P`: the walk never leaves `P` (track O51p: `P` a predicate; the old form is `P := (· < L)`, the old labels). -/
theorem liveK_of_below {bl bl' : Map Blob} {K : Nat → Nat → Prop} {P : Nat → Prop}
    (h : ∀ k, P k → HoonMap.get bl' k = HoonMap.get bl k)
    (hj : ∀ k b (j : Jmp), P k → HoonMap.get bl k = some b → j ∈ getJmps b.fin → P j.there) {k z : Nat}
    (hl : LiveK bl' K k z) : P k → LiveK bl K k z := by
  induction hl with
  | here hb hr hk => intro hkL; rw [h _ hkL] at hb; exact LiveK.here hb hr hk
  | next hb hj' _ hd hk ih =>
    intro hkL; rw [h _ hkL] at hb; exact LiveK.next hb hj' (ih (hj _ _ _ hkL hb hj')) hd hk

/-- **Reachability from a label of `P`** in blocks `bl'` whose blocks at `P` are blocks of `bl` (track DF3: one
direction is enough; a label of `P` with no block in `bl` has none in `bl'`), where `bl`'s blocks at `P` jump into
`P`: the walk never leaves `P` and is a walk of `bl`. -/
theorem rFrom_of_kept {bl bl' : Map Blob} {P : Nat → Prop}
    (h : ∀ k b, P k → HoonMap.get bl' k = some b → HoonMap.get bl k = some b)
    (hj : ∀ k b (j : Jmp), P k → HoonMap.get bl k = some b → j ∈ getJmps b.fin → P j.there) {a z : Nat}
    (hr : RFrom bl' a z) : P a → RFrom bl a z := by
  induction hr with
  | refl x => exact fun _ => RFrom.refl x
  | step hb hj' _ ih =>
    intro haL; exact RFrom.step (h _ _ haL hb) hj' (ih (hj _ _ _ haL (h _ _ haL hb) hj'))

/-- **Reachability from a label of `P`** in blocks that agree with `bl` on `P` (the instance of `rFrom_of_kept` at
equal blocks). -/
theorem rFrom_of_below {bl bl' : Map Blob} {P : Nat → Prop}
    (h : ∀ k, P k → HoonMap.get bl' k = HoonMap.get bl k)
    (hj : ∀ k b (j : Jmp), P k → HoonMap.get bl k = some b → j ∈ getJmps b.fin → P j.there) {a z : Nat}
    (hr : RFrom bl' a z) : P a → RFrom bl a z :=
  rFrom_of_kept (fun k b hk hb => by rw [← h k hk]; exact hb) hj hr

/-- A predicate closed under the jumps of `bl` holds along every path (track O51p). -/
theorem rFrom_closed {bl : Map Blob} {P : Nat → Prop}
    (hj : ∀ k b (j : Jmp), P k → HoonMap.get bl k = some b → j ∈ getJmps b.fin → P j.there) {a z : Nat}
    (hr : RFrom bl a z) : P a → P z := by
  induction hr with
  | refl x => exact id
  | step hb hj' _ ih => exact fun ha => ih (hj _ _ _ ha hb hj')

/-- The closure of `P` in blocks that agree on `P` (track O51p). -/
theorem closed_of_agree {bl bl' : Map Blob} {P : Nat → Prop}
    (h : ∀ k, P k → HoonMap.get bl' k = HoonMap.get bl k)
    (hj : ∀ k b (j : Jmp), P k → HoonMap.get bl k = some b → j ∈ getJmps b.fin → P j.there) :
    ∀ k b (j : Jmp), P k → HoonMap.get bl' k = some b → j ∈ getJmps b.fin → P j.there :=
  fun k b j hk hb hjm => hj k b j hk (by rw [← h k hk]; exact hb) hjm

/-- One step of `RFrom`. -/
theorem rFrom_cases {bl : Map Blob} {a z : Nat} (h : RFrom bl a z) :
    a = z ∨ ∃ (b : Blob) (j : Jmp), HoonMap.get bl a = some b ∧ j ∈ getJmps b.fin ∧ RFrom bl j.there z := by
  cases h with
  | refl => exact Or.inl rfl
  | step hb hj hr => exact Or.inr ⟨_, _, hb, hj, hr⟩

/-- The structural facts of a soft entry hold from any label off its region, `last` and `plain`. -/
theorem SoftSese.reent {bl : Map Blob} {e e' o : Nat} {c : SoftCall} (h : SoftSese bl e o c)
    (he : ¬ SoftReg bl o c.last e' ∧ e' ≠ c.last ∧ e' ≠ c.plain) : SoftSese bl e' o c :=
  ⟨h.head, h.hd, he, h.into, h.plain⟩

/-- **`hforkSure` of `kuStepsGS_of` at `DFG`, with `DFSide` kept** (track O51m): see the header.  Premise beyond
the field: none (track DF2: `hent` is gone; `hγp`, the pending element's mark, is the calculus' `pmG Pm γ`).
Track O51o: the kids are `mk x.2.i F Bd`, whose entries carry `laz`'s registers at `laz`'s entry labels (`hE`), so
`hn` is gone: at `F = Bd = []` under the field's `hn` it is the field (`tw_entries_none`, the `example` below); at
`F, Bd = laz.fork, laz.bond` it is the root step of `+fork` (`forkLoop`'s `+fork-sure`), the kids' trees before
the islands. -/
theorem dfGS_forkSure [MapKeys Map] {Γ : Type} [GMark Γ] (laz : Lazy S) (th : Jmp) (R : List (Lazy S)) (γ γp : Γ)
    (hγp : GMark.mark γp = true) (hhp : ∀ z ∈ GMark.held γp, z ∈ GMark.held γ)
    (Gs : List (GEl S Γ)) (F : List (ForkE S)) (Bd : List (Nat × Lazy S))
    (hE : ∀ x q, TW (entries (mk Sure.bunt F Bd)) x q ↔ TW (entries laz) x q)
    (s : GenSf Map) (x : (Nat × Nat) × (Sure S × Sure S)) (s' : GenSf Map)
    (e : forkSureO (fun m => liftS m) laz.sure th.there s = some (x, s'))
    (D : DFG ((CGoalL.next laz th, R, γ) :: Gs) s) (St : DFSide ((CGoalL.next laz th, R, γ) :: Gs) s) :
    DFG ((CGoalL.next (mk x.2.1 F Bd) (jmp0 x.1.1), [], γ) :: (CGoalL.next (mk x.2.2 F Bd) (jmp0 x.1.2), [], γ) ::
        (CGoalL.next (ofSure Sure.bunt) th, R, γp) :: Gs) s' ∧
      DFSide ((CGoalL.next (mk x.2.1 F Bd) (jmp0 x.1.1), [], γ) :: (CGoalL.next (mk x.2.2 F Bd) (jmp0 x.1.2), [], γ) ::
        (CGoalL.next (ofSure Sure.bunt) th, R, γp) :: Gs) s' := by
  -- the step: `L`, `L + 1` taken, then `+fork-sure`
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
  obtain ⟨-, -, -, -, -, -, -, hfr, hre, hbo', hdr, hcd, -, hb0, hb1, hbj, hold⟩ := forkSure_spec e3'' St.drop
  obtain ⟨-, -, hfa⟩ := forkSure_frame e3'
  have hsf : s3.soft = s.soft := by rw [f3, f2, f1]
  obtain ⟨g', sf⟩ := s3
  dsimp only at hsf hfr hre hbo' hdr hcd hb0 hb1 hbj hold hfa ⊢
  subst hsf
  simp only [jmp0] at hb0 hb1 ⊢
  rw [ho1]
  -- the old facts
  have hL : ∀ k b, HoonMap.get s.g.blocks k = some b → k < s.g.bo := St.lab
  have hJ : ∀ k b (j : Jmp), HoonMap.get s.g.blocks k = some b → j ∈ getJmps b.fin → j.there < s.g.bo := St.jmp
  have hthL : th.there < s.g.bo := St.tgt _ (List.mem_cons_self ..) _ (List.mem_singleton_self _)
  have hnew : ∀ k, s.g.bo + 3 ≤ k → HoonMap.get g'.blocks k = Option.none := fun k hk => by
    rw [hfa k (by omega) (by omega) (by show k ≠ s.g.bo + 2; omega)]
    cases h : HoonMap.get s.g.blocks k with
    | none => rfl
    | some b => exact absurd (hL k b h) (by omega)
  have hblk : ∀ k b, HoonMap.get g'.blocks k = some b → (k < s.g.bo ∧ HoonMap.get s.g.blocks k = some b) ∨
      (k = s.g.bo ∧ b = ⟨[], [], Termin.hop ⟨(flattenNeed p0.ned).map some, s.g.bo + 2⟩⟩) ∨
      (k = s.g.bo + 1 ∧ b = ⟨[], [], Termin.hop ⟨(flattenNeed p1.ned).map some, s.g.bo + 2⟩⟩) ∨
      (k = s.g.bo + 2 ∧ b = ⟨flattenNeed laz.sure.ned, [], Termin.hop ⟨[], th.there⟩⟩) := fun k b hb => by
    by_cases h0 : k < s.g.bo
    · exact Or.inl ⟨h0, by rw [← hold k h0]; exact hb⟩
    · by_cases ha : k = s.g.bo
      · subst ha; rw [hb0] at hb; cases hb; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · by_cases hb' : k = s.g.bo + 1
        · subst hb'; rw [hb1] at hb; cases hb; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · by_cases hc : k = s.g.bo + 2
          · subst hc; rw [hbj] at hb; cases hb; exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
          · rw [hnew k (by omega)] at hb; cases hb
  have hsub : ∀ k b, HoonMap.get s.g.blocks k = some b → HoonMap.get g'.blocks k = some b := fun k b hb => by
    rw [hold k (hL k b hb)]; exact hb
  -- the jumps of the new blocks
  have hJ' : ∀ k b (j : Jmp), HoonMap.get g'.blocks k = some b → j ∈ getJmps b.fin →
      (k < s.g.bo ∧ j.there < s.g.bo) ∨ (s.g.bo ≤ k ∧ k < s.g.bo + 2 ∧ j.there = s.g.bo + 2) ∨
      (k = s.g.bo + 2 ∧ j.there = th.there) := fun k b j hb hj => by
    rcases hblk k b hb with ⟨hk, hb⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨hk, hJ k b j hb hj⟩
    · simp only [getJmps, List.mem_singleton] at hj; subst hj; exact Or.inr (Or.inl ⟨by omega, by omega, rfl⟩)
    · simp only [getJmps, List.mem_singleton] at hj; subst hj; exact Or.inr (Or.inl ⟨by omega, by omega, rfl⟩)
    · simp only [getJmps, List.mem_singleton] at hj; subst hj; exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  -- the trees of the old and the new stack
  -- the kids keep `laz`'s entries (`hE`): the trees at the old entries are the same before and after
  have hO : ∀ x q, q ∈ elsV ((CGoalL.next laz th, R, γ) :: Gs) x ↔
      (x = th.there ∧ q ∈ flattenNeed laz.sure.ned) ∨ (TW (entries laz) x q ∨ TW (fEs R th.there) x q) ∨
        q ∈ elsV Gs x := fun x q => by
    rw [mem_elsV_cons, elEs_nextF, fEs, List.flatMap_cons, tw_append, ← fEs, tw_treeEs]
    simp only [or_assoc]
  have hK : ∀ x q, q ∈ elsV ((CGoalL.next (mk p0 F Bd) ⟨[], s.g.bo⟩, [], γ) ::
      (CGoalL.next (mk p1 F Bd) ⟨[], s.g.bo + 1⟩, [], γ) :: (CGoalL.next (ofSure Sure.bunt) th, R, γp) :: Gs) x ↔
      (x = s.g.bo ∧ NMem p0.ned q) ∨ (x = s.g.bo + 1 ∧ NMem p1.ned q) ∨
        (TW (entries laz) x q ∨ TW (fEs R th.there) x q) ∨ q ∈ elsV Gs x := fun x q => by
    have hm : ∀ (sr : Sure S) x q, TW (entries (mk sr F Bd)) x q ↔ TW (entries laz) x q := fun _ => hE
    rw [mem_elsV_cons, mem_elsV_cons, mem_elsV_cons, elEs_nextF, elEs_nextF, elEs_nextF]
    simp only [fEs, List.flatMap_cons, List.flatMap_nil, List.append_nil, tw_append, tw_treeEs, entries_ofSure,
      tw_nil, or_false, ← mem_flatten, hm]
    rw [← fEs]
    have hbn : ∀ q, q ∉ flattenNeed (ofSure (Sure.bunt : Sure S)).sure.ned := fun q h => by
      simp [ofSure, Sure.bunt, flattenNeed] at h
    constructor
    · rintro ((h | h) | (h | h) | (h | h) | h)
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl (Or.inl h)))
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl (Or.inl h)))
      · exact absurd h.2 (hbn q)
      · exact Or.inr (Or.inr (Or.inl (Or.inr h)))
      · exact Or.inr (Or.inr (Or.inr h))
    · rintro (h | h | (h | h) | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl (Or.inl h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr (Or.inl (Or.inr h)))
      · exact Or.inr (Or.inr (Or.inr h))
  -- the soft entries' structural facts at the new blocks, from every new target
  have hsese : ∀ p c, HoonMap.get s.soft p = some c → ∀ t, (t = th.there ∨ (∃ e ∈ Gs, t ∈ gTgts e.1) ∨
      t = s.g.bo ∨ t = s.g.bo + 1) → SoftSese g'.blocks t p c := fun p c hc t ht => by
    have hso := St.soft p c hc
    have hsame : ∀ k, k < s.g.bo → SameAt k s.g.blocks g'.blocks := fun k hk => sameAt_of_get (hold k hk)
    have hreg : ∀ y, SoftReg s.g.blocks p c.last y → y < s.g.bo := fun y h => softReg_lt hJ hso.1 h
    have G : ∀ t0, SoftSese s.g.blocks t0 p c → SoftSese g'.blocks t0 p c := fun t0 h0 =>
      h0.grow hsame hL hJ hso.1 fun k b j hk hb hj => by
        have hth := D.sese _ (List.mem_cons_self ..) th.there (List.mem_singleton_self _) p c hc
        rcases hJ' k b j hb hj with ⟨hk', -⟩ | ⟨-, -, hj'⟩ | ⟨-, hj'⟩
        · omega
        · rw [hj']; exact ⟨fun h => absurd (hreg _ h) (by omega), by omega, by omega⟩
        · rw [hj']; exact hth.ent
    have hth := G _ (D.sese _ (List.mem_cons_self ..) th.there (List.mem_singleton_self _) p c hc)
    have hR : ∀ y, SoftReg g'.blocks p c.last y ↔ SoftReg s.g.blocks p c.last y :=
      fun y => softReg_sameAt hsame hL hJ hso.1
    rcases ht with rfl | ⟨e, he, ht⟩ | rfl | rfl
    · exact hth
    · exact G _ (D.sese e (List.mem_cons_of_mem _ he) t ht p c hc)
    · exact hth.reent ⟨fun h => absurd (hreg _ ((hR _).mp h)) (by omega), by omega, by omega⟩
    · exact hth.reent ⟨fun h => absurd (hreg _ ((hR _).mp h)) (by omega), by omega, by omega⟩
  -- the new stack's targets
  have hT : ∀ e ∈ ((CGoalL.next (mk p0 F Bd) ⟨[], s.g.bo⟩, [], γ) ::
      (CGoalL.next (mk p1 F Bd) ⟨[], s.g.bo + 1⟩, [], γ) :: (CGoalL.next (ofSure Sure.bunt) th, R, γp) :: Gs :
        List (GEl S Γ)), ∀ t ∈ gTgts e.1,
      t = th.there ∨ (∃ e ∈ Gs, t ∈ gTgts e.1) ∨ t = s.g.bo ∨ t = s.g.bo + 1 := fun e he t ht => by
    simp only [List.mem_cons] at he
    rcases he with rfl | rfl | rfl | he
    · simp only [gTgts, List.mem_singleton] at ht; exact Or.inr (Or.inr (Or.inl ht))
    · simp only [gTgts, List.mem_singleton] at ht; exact Or.inr (Or.inr (Or.inr ht))
    · simp only [gTgts, List.mem_singleton] at ht; exact Or.inl ht
    · exact Or.inr (Or.inl ⟨e, he, ht⟩)
  have hTlt : ∀ e ∈ Gs, ∀ t ∈ gTgts e.1, t < s.g.bo := fun e he t ht =>
    St.tgt e (List.mem_cons_of_mem _ he) t ht
  -- the soft heads are old labels
  have hhd : ∀ p c, HoonMap.get s.soft p = some c → c.head < s.g.bo := fun p c hc => by
    obtain ⟨b, hb, -⟩ := St.head p c hc; exact hL _ _ hb
  have hV : ∀ k, s.g.bo ≤ k → vOpsL id ((softCalls s.soft).map Prod.snd) k = [] := fun k hk => by
    unfold vOpsL vCels vImms
    have : (List.filter (fun c => decide (c.head = k)) ((softCalls s.soft).map Prod.snd)) = [] := by
      refine List.filter_eq_nil_iff.mpr fun c hc => ?_
      obtain ⟨p, hp⟩ := mem_softCalls_map.mp hc
      have := hhd p c hp
      simp only [decide_eq_true_eq]; omega
    rw [this]; rfl
  -- the marks: the pending element is marked; the kids' labels are jumped to by no block and reach an old label
  -- through `th` only
  have hnP : ¬ UnM ((CGoalL.next (ofSure Sure.bunt) th, R, γp) : GEl S Γ) := fun h => by
    have h' := hγp.symm.trans (show GMark.mark γp = false from h); cases h'
  have hnj : ∀ k, (k = s.g.bo ∨ k = s.g.bo + 1) → ∀ a, RFrom g'.blocks a k → a = k := fun k hk a hr =>
    rFrom_eq_of_noJmp (fun k' b j hb hj => by
      rcases hJ' k' b j hb hj with ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨-, h⟩ <;> omega) hr
  have hrb : ∀ a y, a < s.g.bo → RFrom g'.blocks a y → RFrom s.g.blocks a y := fun a y ha hr =>
    rFrom_of_below (P := fun k => k < s.g.bo) (fun k hk => hold k hk) (fun k b j _ hb hj => hJ k b j hb hj) hr ha
  have hkr : ∀ k y, (k = s.g.bo ∨ k = s.g.bo + 1) → y < s.g.bo → RFrom g'.blocks k y → RFrom s.g.blocks th.there y :=
    fun k y hk hy hr => by
      rcases rFrom_cases hr with h0 | ⟨b, j, hb, hj, hr1⟩
      · omega
      · have hj1 : j.there = s.g.bo + 2 := by
          rcases hJ' k b j hb hj with ⟨h, -⟩ | ⟨-, -, h⟩ | ⟨h, -⟩ <;> omega
        rw [hj1] at hr1
        rcases rFrom_cases hr1 with h0 | ⟨b2, j2, hb2, hj2, hr2⟩
        · omega
        · have hj2' : j2.there = th.there := by
            rcases hJ' _ b2 j2 hb2 hj2 with ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨-, h⟩
            · omega
            · omega
            · exact h
          rw [hj2'] at hr2
          exact hrb _ _ hthL hr2
  have hA := List.pairwise_cons.mp D.apart.1
  have hreg0 : ∀ q, q ∈ flattenNeed laz.sure.ned → TW (elEs ((CGoalL.next laz th, R, γ) : GEl S Γ)) th.there q :=
    fun q hq => by
      rw [elEs_nextF, fEs, List.flatMap_cons, tw_append, tw_treeEs]; exact Or.inl (Or.inl ⟨rfl, hq⟩)
  -- a kid (an unmarked element at `L` or `L + 1`) and an element of the rest
  have hkA : ∀ (K : GEl S Γ) k, (k = s.g.bo ∨ k = s.g.bo + 1) → gTgts K.1 = [k] → ∀ a ∈ Gs, NoSide g'.blocks K a :=
    fun K k hk hK a ha _ hua => by
      refine ⟨fun _ y hy t hta hr => ?_, fun hreg y hy t hta hr => ?_⟩
      · rw [hK, List.mem_singleton] at hy; subst hy
        have := hnj y hk t hr
        have := hTlt a ha t hta
        omega
      · rw [hK, List.mem_singleton] at hta; subst hta
        exact (hA.1 a ha D.mk0 hua).2 hreg y hy th.there (List.mem_singleton_self _)
          (hkr t y hk (hTlt a ha y hy) hr)
  have hAp : DFApart g'.blocks ((CGoalL.next (mk p0 F Bd) ⟨[], s.g.bo⟩, [], γ) ::
      (CGoalL.next (mk p1 F Bd) ⟨[], s.g.bo + 1⟩, [], γ) :: (CGoalL.next (ofSure Sure.bunt) th, R, γp) :: Gs) := by
    have hA3 : DFApart g'.blocks Gs := DFApart.blocks ⟨hA.2, (dfSelf_cons.mp D.apart.2).2⟩
      fun a ha t ht y hr => hrb t y (hTlt a ha t ht) hr
    refine ⟨?_, dfSelf_cons.mpr ⟨fun _ => selfA_next, dfSelf_cons.mpr ⟨fun _ => selfA_next,
      dfSelf_cons.mpr ⟨fun _ => selfA_next, hA3.2⟩⟩⟩⟩
    refine List.pairwise_cons.mpr ⟨fun a ha => ?_, List.pairwise_cons.mpr ⟨fun a ha => ?_,
      List.pairwise_cons.mpr ⟨fun a _ h _ => absurd h hnP, hA3.1⟩⟩⟩
    · simp only [List.mem_cons] at ha
      rcases ha with rfl | rfl | ha
      · refine fun _ _ => ⟨fun _ y hy t ht hr => ?_, fun _ y hy t ht hr => ?_⟩
        · simp only [gTgts, List.mem_singleton] at hy ht; subst hy ht
          have := hnj _ (Or.inl rfl) _ hr; omega
        · simp only [gTgts, List.mem_singleton] at hy ht; subst hy ht
          have := hnj _ (Or.inr rfl) _ hr; omega
      · exact fun _ h => absurd h hnP
      · exact hkA _ s.g.bo (Or.inl rfl) rfl a ha
    · simp only [List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact fun _ h => absurd h hnP
      · exact hkA _ (s.g.bo + 1) (Or.inr rfl) rfl a ha
  -- the held registers (track DF4): held by the old stack, so below the old `re` (no new register), defined by
  -- no old block and in no old tree (the join block defines registers of the old top's tree)
  have hH : DFHold ((CGoalL.next (mk p0 F Bd) ⟨[], s.g.bo⟩, [], γ) ::
      (CGoalL.next (mk p1 F Bd) ⟨[], s.g.bo + 1⟩, [], γ) :: (CGoalL.next (ofSure Sure.bunt) th, R, γp) :: Gs)
      (⟨g', s.soft⟩ : GenSf Map) := by
    intro e0 he0 z hz
    have hz0 : ∃ a ∈ ((CGoalL.next laz th, R, γ) :: Gs : List (GEl S Γ)), z ∈ GMark.held a.2.2 := by
      simp only [List.mem_cons] at he0
      rcases he0 with rfl | rfl | rfl | he0
      · exact ⟨_, List.mem_cons_self .., hz⟩
      · exact ⟨_, List.mem_cons_self .., hz⟩
      · exact ⟨_, List.mem_cons_self .., hhp z hz⟩
      · exact ⟨e0, List.mem_cons_of_mem _ he0, hz⟩
    obtain ⟨a, ha, hza⟩ := hz0
    obtain ⟨k1, k2, k3, k4⟩ := D.hold a ha z hza
    refine ⟨Nat.lt_of_lt_of_le k1 hre, (by show unproxy g'.cond z = z; rw [hcd]; exact k2), fun hd => ?_, fun x => ⟨fun hm => ?_, (k4 x).2⟩⟩
    · obtain ⟨o, b, hb, hm⟩ := defd_iff.mp hd
      simp only [unpM, get_mapVals] at hb
      obtain ⟨b0, hb0', rfl⟩ := Option.map_eq_some_iff.mp hb
      rw [blockDefs_renBlob] at hm
      obtain ⟨d, hd', hdz⟩ := List.mem_map.mp hm
      rw [hcd] at hdz
      rcases hblk o b0 hb0' with ⟨-, hb1'⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact k3 (defd_iff.mpr ⟨o, _, by simp only [unpM, get_mapVals, hb1']; rfl,
          by rw [blockDefs_renBlob]; exact List.mem_map.mpr ⟨d, hd', hdz⟩⟩)
      · simp [blockDefs, defsOf] at hd'
      · simp [blockDefs, defsOf] at hd'
      · simp only [blockDefs, defsOf, List.filterMap_nil, List.append_nil] at hd'
        have hv : d ∈ elsV ((CGoalL.next laz th, R, γ) :: Gs) th.there := (hO _ _).mpr (Or.inl ⟨rfl, hd'⟩)
        rw [D.unp d (Or.inr ⟨_, Or.inl hv⟩)] at hdz
        subst hdz
        exact (k4 _).1 hv
    · rcases (hK x z).mp hm with ⟨-, hm⟩ | ⟨-, hm⟩ | hm | hm
      · have := (hfr z (Or.inl hm)).1; omega
      · have := (hfr z (Or.inr hm)).1; omega
      · exact (k4 x).1 ((hO x z).mpr (Or.inr (Or.inl hm)))
      · exact (k4 x).1 ((hO x z).mpr (Or.inr (Or.inr hm)))
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, hAp, fun _ h => by cases h; exact D.mk0, hH⟩, ?_⟩
  -- `defLt`
  · intro y hy
    obtain ⟨o, b, hb, hm⟩ := defd_iff.mp hy
    simp only [unpM, get_mapVals] at hb
    obtain ⟨b0, hb0, rfl⟩ := Option.map_eq_some_iff.mp hb
    rw [blockDefs_renBlob] at hm
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hm
    rw [hcd]
    rcases hblk o b0 hb0 with ⟨-, hb1⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Nat.lt_of_lt_of_le (D.defLt _ (defd_iff.mpr ⟨o, _, by simp only [unpM, get_mapVals, hb1]; rfl,
        by rw [blockDefs_renBlob]; exact List.mem_map_of_mem hd⟩)) hre
    · simp [blockDefs, defsOf] at hd
    · simp [blockDefs, defsOf] at hd
    · simp only [blockDefs, defsOf, List.filterMap_nil, List.append_nil] at hd
      have hv : d ∈ elsV ((CGoalL.next laz th, R, γ) :: Gs) th.there := (hO _ _).mpr (Or.inl ⟨rfl, hd⟩)
      rw [D.unp d (Or.inr ⟨_, Or.inl hv⟩)]
      exact Nat.lt_of_lt_of_le (St.vlt _ _ (Or.inr hv)) hre
  -- `unp`
  · intro y hy
    rw [hcd]
    rcases hy with hy | ⟨z, hz | hz⟩
    · exact D.unp y (Or.inl (Nat.le_trans hre hy))
    · rcases (hK z y).mp hz with ⟨-, hm⟩ | ⟨-, hm⟩ | hm | hm
      · exact D.unp y (Or.inl (hfr y (Or.inl hm)).1)
      · exact D.unp y (Or.inl (hfr y (Or.inr hm)).1)
      · exact D.unp y (Or.inr ⟨z, Or.inl ((hO z y).mpr (Or.inr (Or.inl hm)))⟩)
      · exact D.unp y (Or.inr ⟨z, Or.inl ((hO z y).mpr (Or.inr (Or.inr hm)))⟩)
    · exact D.unp y (Or.inr ⟨z, Or.inr hz⟩)
  -- `into`
  · intro k b j c hb hj hc
    simp only [unpM, get_mapVals] at hb
    obtain ⟨b0, hb0, rfl⟩ := Option.map_eq_some_iff.mp hb
    simp only [renBlob, getJmps_renFin, List.mem_map] at hj
    obtain ⟨j0, hj0, rfl⟩ := hj
    have hso := St.soft _ _ hc
    rcases hJ' k b0 j0 hb0 hj0 with ⟨hk, -⟩ | ⟨-, -, hj'⟩ | ⟨-, hj'⟩
    · have hb1 : HoonMap.get s.g.blocks k = some b0 := by rw [← hold k hk]; exact hb0
      refine D.into k (renBlob (unproxy s.g.cond) b0) (renJmp (unproxy s.g.cond) j0) c ?_ ?_ hc
      · simp only [unpM, get_mapVals, hb1]; rfl
      · simp only [renBlob, getJmps_renFin, List.mem_map]; exact ⟨j0, hj0, rfl⟩
    · exact absurd hso.1 (by simp only [renJmp] at *; omega)
    · have := D.ent _ (List.mem_cons_self ..) th.there (List.mem_singleton_self _)
      simp only [renJmp] at hc; rw [hj'] at hc; rw [this] at hc; cases hc
  -- `ent`
  · intro e he t ht
    rcases hT e he t ht with rfl | ⟨e', he', ht'⟩ | rfl | rfl
    · exact D.ent _ (List.mem_cons_self ..) _ (List.mem_singleton_self _)
    · exact D.ent e' (List.mem_cons_of_mem _ he') t ht'
    · cases h : HoonMap.get s.soft s.g.bo with
      | none => rfl
      | some c => exact absurd (St.soft _ c h).1 (Nat.lt_irrefl _)
    · cases h : HoonMap.get s.soft (s.g.bo + 1) with
      | none => rfl
      | some c => exact absurd (St.soft _ c h).1 (by omega)
  -- `sese`
  · intro e he t ht p c hc
    exact hsese p c hc t (hT e he t ht)
  -- `DFOrph`
  · intro bl' hp' e he t ht hen z hl
    obtain ⟨bl, hp⟩ := post_exists (vOpsL id ((softCalls s.soft).map Prod.snd)) s.g.blocks
    dsimp only at hl hen ⊢
    rw [hcd] at hl ⊢
    have hag : ∀ k, k < s.g.bo → HoonMap.get (mapVals (augBlob (keysTo s.g.cond)) bl') k =
        HoonMap.get (mapVals (augBlob (keysTo s.g.cond)) bl) k := fun k hk => by
      rw [get_mapVals, get_mapVals, hp' k, hp k, hold k hk]
    have hajb : ∀ k b (j : Jmp), k < s.g.bo → HoonMap.get (mapVals (augBlob (keysTo s.g.cond)) bl) k = some b →
        j ∈ getJmps b.fin → j.there < s.g.bo := fun k b j _ hb hj => by
      rw [get_mapVals, hp k] at hb
      obtain ⟨b1, hb1, rfl⟩ := Option.map_eq_some_iff.mp hb
      obtain ⟨b0, hb0, rfl⟩ := Option.map_eq_some_iff.mp hb1
      exact hJ k b0 j hb0 hj
    have hasub : ∀ k b, HoonMap.get (mapVals (augBlob (keysTo s.g.cond)) bl) k = some b →
        HoonMap.get (mapVals (augBlob (keysTo s.g.cond)) bl') k = some b := fun k b hb => by
      have hk : k < s.g.bo := by
        rw [get_mapVals, hp k] at hb
        obtain ⟨b1, hb1, -⟩ := Option.map_eq_some_iff.mp hb
        obtain ⟨b0, hb0, -⟩ := Option.map_eq_some_iff.mp hb1
        exact hL k b0 hb0
      rw [hag k hk]; exact hb
    have hrlt : ∀ a y, RFrom (mapVals (augBlob (keysTo s.g.cond)) bl) a y → a < s.g.bo → y < s.g.bo :=
      fun a y h => by
        induction h with
        | refl => exact id
        | step hb hj _ ih => exact fun ha => ih (hajb _ _ _ ha hb hj)
    have hrold : ∀ a y, RFrom (mapVals (augBlob (keysTo s.g.cond)) bl) a y → RFrom s.g.blocks a y :=
      fun a y h => rFrom_of_fin (fun k => (fin_augPost hp k).symm) h
    have ndef : ∀ y, Defd (unpM g') y → Defd (unpM s.g) y ∨ ∃ d ∈ flattenNeed laz.sure.ned, d = y := fun y hy => by
      obtain ⟨o, b, hb, hm⟩ := defd_iff.mp hy
      simp only [unpM, get_mapVals] at hb
      obtain ⟨b0, hb0, rfl⟩ := Option.map_eq_some_iff.mp hb
      rw [blockDefs_renBlob] at hm
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hm
      rw [hcd]
      rcases hblk o b0 hb0 with ⟨-, hb1⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl (defd_iff.mpr ⟨o, _, by simp only [unpM, get_mapVals, hb1]; rfl,
          by rw [blockDefs_renBlob]; exact List.mem_map_of_mem hd⟩)
      · simp [blockDefs, defsOf] at hd
      · simp [blockDefs, defsOf] at hd
      · simp only [blockDefs, defsOf, List.filterMap_nil, List.append_nil] at hd
        have hv : d ∈ elsV ((CGoalL.next laz th, R, γ) :: Gs) th.there := (hO _ _).mpr (Or.inl ⟨rfl, hd⟩)
        exact Or.inr ⟨d, hd, (D.unp d (Or.inr ⟨_, Or.inl hv⟩)).symm⟩
    -- the old alternatives at an old entry `tO` give the new ones at `t0`, which reaches what `tO` reaches
    have conv : ∀ tO t0, (∀ t2, RFrom s.g.blocks tO t2 → RFrom g'.blocks t0 t2) →
        ((unproxy s.g.cond z < s.g.re ∧ ¬ Defd (unpM s.g) (unproxy s.g.cond z) ∧
          ∀ x, unproxy s.g.cond z ∉ elsV ((CGoalL.next laz th, R, γ) :: Gs) x ∧
            unproxy s.g.cond z ∉ softV s.soft x) ∨
        (unproxy s.g.cond z ≠ z ∧ ∃ e' ∈ ((CGoalL.next laz th, R, γ) :: Gs), ∃ t' ∈ gTgts e'.1,
          PendE e' ∧ RFrom s.g.blocks tO t' ∧
          LiveK (mapVals (augBlob (keysTo s.g.cond)) bl)
            (fun x y => unproxy s.g.cond y ∈ elsV ((CGoalL.next laz th, R, γ) :: Gs) x) t' z)) →
        ((unproxy s.g.cond z < g'.re ∧ ¬ Defd (unpM g') (unproxy s.g.cond z) ∧
          ∀ x, unproxy s.g.cond z ∉ elsV ((CGoalL.next (mk p0 F Bd) ⟨[], s.g.bo⟩, [], γ) ::
            (CGoalL.next (mk p1 F Bd) ⟨[], s.g.bo + 1⟩, [], γ) :: (CGoalL.next (ofSure Sure.bunt) th, R, γp) :: Gs) x ∧
            unproxy s.g.cond z ∉ softV s.soft x) ∨
        (unproxy s.g.cond z ≠ z ∧ ∃ e' ∈ ((CGoalL.next (mk p0 F Bd) ⟨[], s.g.bo⟩, [], γ) ::
            (CGoalL.next (mk p1 F Bd) ⟨[], s.g.bo + 1⟩, [], γ) :: (CGoalL.next (ofSure Sure.bunt) th, R, γp) :: Gs),
          ∃ t' ∈ gTgts e'.1, PendE e' ∧
          RFrom g'.blocks t0 t' ∧
          LiveK (mapVals (augBlob (keysTo s.g.cond)) bl') (fun x y => unproxy s.g.cond y ∈
            elsV ((CGoalL.next (mk p0 F Bd) ⟨[], s.g.bo⟩, [], γ) :: (CGoalL.next (mk p1 F Bd) ⟨[], s.g.bo + 1⟩, [], γ) ::
              (CGoalL.next (ofSure Sure.bunt) th, R, γp) :: Gs) x) t' z)) := by
      intro tO t0 hr0 h
      rcases h with ⟨h1, h2, h3⟩ | ⟨hu, e2, he2, t2, ht2, hn2, hr2, hl2⟩
      · refine Or.inl ⟨Nat.lt_of_lt_of_le h1 hre, fun hd => ?_, fun x => ⟨fun hm => ?_, (h3 x).2⟩⟩
        · rcases ndef _ hd with hd | ⟨d, hd', hdz⟩
          · exact h2 hd
          · exact (h3 th.there).1 ((hO _ _).mpr (Or.inl ⟨rfl, hdz ▸ hd'⟩))
        · rcases (hK x _).mp hm with ⟨-, hm⟩ | ⟨-, hm⟩ | hm | hm
          · exact absurd (hfr _ (Or.inl hm)).1 (by omega)
          · exact absurd (hfr _ (Or.inr hm)).1 (by omega)
          · exact (h3 x).1 ((hO x _).mpr (Or.inr (Or.inl hm)))
          · exact (h3 x).1 ((hO x _).mpr (Or.inr (Or.inr hm)))
      · rcases List.mem_cons.mp he2 with rfl | he2
        · exact (hn2.not_unM (D.top _ rfl)).elim
        · refine Or.inr ⟨hu, e2, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he2)), t2, ht2,
            hn2, hr0 t2 hr2, ?_⟩
          have ht2L : t2 < s.g.bo := hTlt e2 he2 t2 ht2
          refine liveK_of_sub hasub (LiveK.mono_on hl2 fun x hx hk => ?_)
          rcases (hK x _).mp hk with ⟨rfl, -⟩ | ⟨rfl, -⟩ | hm | hm
          · exact absurd (hrlt _ _ hx ht2L) (Nat.lt_irrefl _)
          · exact absurd (hrlt _ _ hx ht2L) (by omega)
          · exact (hO x _).mpr (Or.inr (Or.inl hm))
          · exact (hO x _).mpr (Or.inr (Or.inr hm))
    -- a register live at a kid's target is live at `th`, and no register of the old root
    have kid : ∀ (k : Nat) (n : Need), s.g.bo ≤ k →
        HoonMap.get g'.blocks k = some ⟨[], [], Termin.hop ⟨(flattenNeed n).map some, s.g.bo + 2⟩⟩ →
        (∀ q, NMem n q → s.g.re ≤ q ∧ q ∈ elsV ((CGoalL.next (mk p0 F Bd) ⟨[], s.g.bo⟩, [], γ) ::
          (CGoalL.next (mk p1 F Bd) ⟨[], s.g.bo + 1⟩, [], γ) :: (CGoalL.next (ofSure Sure.bunt) th, R, γp) :: Gs) k) →
        LiveK (mapVals (augBlob (keysTo s.g.cond)) bl') (fun x y => unproxy s.g.cond y ∈
            elsV ((CGoalL.next (mk p0 F Bd) ⟨[], s.g.bo⟩, [], γ) :: (CGoalL.next (mk p1 F Bd) ⟨[], s.g.bo + 1⟩, [], γ) ::
              (CGoalL.next (ofSure Sure.bunt) th, R, γp) :: Gs) x) k z →
        LiveK (mapVals (augBlob (keysTo s.g.cond)) bl') (fun x y => unproxy s.g.cond y ∈
            elsV ((CGoalL.next (mk p0 F Bd) ⟨[], s.g.bo⟩, [], γ) :: (CGoalL.next (mk p1 F Bd) ⟨[], s.g.bo + 1⟩, [], γ) ::
              (CGoalL.next (ofSure Sure.bunt) th, R, γp) :: Gs) x) th.there z ∧
          unproxy s.g.cond z ∉ flattenNeed laz.sure.ned := by
      intro k n hk hbk hn hlk
      have gk : HoonMap.get (mapVals (augBlob (keysTo s.g.cond)) bl') k =
          some (augBlob (keysTo s.g.cond) (post [] ⟨[], [], Termin.hop ⟨(flattenNeed n).map some, s.g.bo + 2⟩⟩)) := by
        rw [get_mapVals, hp' k, hbk, hV k hk]; rfl
      have gj : HoonMap.get (mapVals (augBlob (keysTo s.g.cond)) bl') (s.g.bo + 2) =
          some (augBlob (keysTo s.g.cond) (post [] ⟨flattenNeed laz.sure.ned, [], Termin.hop (jmp0 th.there)⟩)) := by
        rw [get_mapVals, hp' _, hbj, hV _ (by omega)]; rfl
      obtain ⟨b, hb, hr | ⟨j, hj, hl2, hd⟩⟩ := liveK_cases hlk
      · rw [gk] at hb; cases hb
        have hz : z ∈ flattenNeed n := by
          obtain ⟨-, hr⟩ := hr
          simp [augBlob, post, augOps, OpsRF, defsOf, finRegs, jmpRegs] at hr
          exact hr
        have hu : unproxy s.g.cond z = z := D.unp z (Or.inl (hn z ((mem_flatten n z).mp hz)).1)
        exact absurd (by rw [hu]; exact (hn z ((mem_flatten n z).mp hz)).2) (LiveK.notK hlk)
      · rw [gk] at hb; cases hb
        simp only [augBlob, post, getJmps, List.mem_singleton] at hj; subst hj
        obtain ⟨b, hb, hr | ⟨j, hj, hl3, hd3⟩⟩ := liveK_cases hl2
        · rw [gj] at hb; cases hb
          obtain ⟨-, hr⟩ := hr
          simp [augBlob, post, augOps, finRegs, jmpRegs, jmp0, OpsRF, not_opsRF_pdefs] at hr
        · rw [gj] at hb; cases hb
          simp only [augBlob, post, getJmps, List.mem_singleton] at hj; subst hj
          refine ⟨hl3, fun hm => hd3 ?_⟩
          have hpu : unproxy s.g.cond (unproxy s.g.cond z) = unproxy s.g.cond z :=
            D.unp _ (Or.inr ⟨_, Or.inl ((hO _ _).mpr (Or.inl ⟨rfl, hm⟩))⟩)
          rw [mem_blockDefs_aug_iff]
          by_cases hz : unproxy s.g.cond z = z
          · exact Or.inl (by rw [← hz]; exact hm)
          · exact Or.inr (Or.inl (List.mem_flatMap.mpr ⟨_, hm, mem_keysTo_of hpu.symm hz⟩))
    simp only [List.mem_cons] at he
    rcases he with rfl | rfl | rfl | he1
    · simp only [gTgts, List.mem_singleton] at ht; subst ht
      obtain ⟨hl2, hnr⟩ := kid s.g.bo p0.ned (Nat.le_refl _) hb0
        (fun q hq => ⟨(hfr q (Or.inl hq)).1, (hK _ _).mpr (Or.inl ⟨rfl, hq⟩)⟩) hl
      have hl1 := LiveK.mono_on (K := fun x y => unproxy s.g.cond y ∈ elsV ((CGoalL.next laz th, R, γ) :: Gs) x)
        (liveK_of_below hag hajb hl2 hthL) fun x _ hk => by
          rcases (hO x _).mp hk with ⟨rfl, hm⟩ | hm | hm
          · exact absurd hm hnr
          · exact (hK x _).mpr (Or.inr (Or.inr (Or.inl hm)))
          · exact (hK x _).mpr (Or.inr (Or.inr (Or.inr hm)))
      exact conv th.there s.g.bo (fun t2 h => RFrom.step hb0 (List.mem_singleton_self _)
          (RFrom.step hbj (List.mem_singleton_self _) (rFrom_of_sub hsub h)))
        (D.orph bl hp _ (List.mem_cons_self ..) th.there (List.mem_singleton_self _) (D.top _ rfl) z hl1)
    · simp only [gTgts, List.mem_singleton] at ht; subst ht
      obtain ⟨hl2, hnr⟩ := kid (s.g.bo + 1) p1.ned (by omega) hb1
        (fun q hq => ⟨(hfr q (Or.inr hq)).1, (hK _ _).mpr (Or.inr (Or.inl ⟨rfl, hq⟩))⟩) hl
      have hl1 := LiveK.mono_on (K := fun x y => unproxy s.g.cond y ∈ elsV ((CGoalL.next laz th, R, γ) :: Gs) x)
        (liveK_of_below hag hajb hl2 hthL) fun x _ hk => by
          rcases (hO x _).mp hk with ⟨rfl, hm⟩ | hm | hm
          · exact absurd hm hnr
          · exact (hK x _).mpr (Or.inr (Or.inr (Or.inl hm)))
          · exact (hK x _).mpr (Or.inr (Or.inr (Or.inr hm)))
      exact conv th.there (s.g.bo + 1) (fun t2 h => RFrom.step hb1 (List.mem_singleton_self _)
          (RFrom.step hbj (List.mem_singleton_self _) (rFrom_of_sub hsub h)))
        (D.orph bl hp _ (List.mem_cons_self ..) th.there (List.mem_singleton_self _) (D.top _ rfl) z hl1)
    · exact absurd hen hnP
    · have htL : t < s.g.bo := hTlt e he1 t ht
      have hl1 := LiveK.mono_on (K := fun x y => unproxy s.g.cond y ∈ elsV ((CGoalL.next laz th, R, γ) :: Gs) x)
        (liveK_of_below hag hajb hl htL) fun x hx hk => by
          rcases (hO x _).mp hk with ⟨rfl, hm⟩ | hm | hm
          · exact absurd (hrold _ _ hx) ((hA.1 e he1 D.mk0 hen).1
              ⟨th.there, _, hreg0 _ hm⟩
              th.there (List.mem_singleton_self _) t ht)
          · exact (hK x _).mpr (Or.inr (Or.inr (Or.inl hm)))
          · exact (hK x _).mpr (Or.inr (Or.inr (Or.inr hm)))
      exact conv t t (fun t2 h => rFrom_of_sub hsub h)
        (D.orph bl hp e (List.mem_cons_of_mem _ he1) t ht hen z hl1)
  -- `DFSide`
  · refine ⟨?_, fun k b hb => ?_, fun k b j hb hj => ?_, fun e he t ht => ?_, fun z q hq => ?_, fun z q hz => ?_,
      fun o c hc => ?_, fun x b z hb hz => ?_, fun r w l hrl => ?_, fun o c hc => ?_⟩
    · show g'.drop = false; rw [hdr]; exact St.drop
    · show k < g'.bo
      rcases hblk k b hb with ⟨hk, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
    · show j.there < g'.bo
      rcases hJ' k b j hb hj with ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨-, h⟩ <;> omega
    · show t < g'.bo
      rcases hT e he t ht with rfl | ⟨e1, he1, ht1⟩ | rfl | rfl
      · omega
      · have := hTlt e1 he1 t ht1; omega
      · omega
      · omega
    · show q < g'.re
      rcases hq with hq | hq
      · exact Nat.lt_of_lt_of_le (St.vlt z q (Or.inl hq)) hre
      · rcases (hK z q).mp hq with ⟨-, hm⟩ | ⟨-, hm⟩ | hm | hm
        · exact (hfr q (Or.inl hm)).2
        · exact (hfr q (Or.inr hm)).2
        · exact Nat.lt_of_lt_of_le (St.vlt z q (Or.inr ((hO z q).mpr (Or.inr (Or.inl hm))))) hre
        · exact Nat.lt_of_lt_of_le (St.vlt z q (Or.inr ((hO z q).mpr (Or.inr (Or.inr hm))))) hre
    · change g'.bo ≤ z at hz
      refine ⟨fun h => (St.vbo z q (by omega)).1 h, fun h => ?_⟩
      rcases (hK z q).mp h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | hm | hm
      · omega
      · omega
      · exact (St.vbo z q (by omega)).2 ((hO z q).mpr (Or.inr (Or.inl hm)))
      · exact (St.vbo z q (by omega)).2 ((hO z q).mpr (Or.inr (Or.inr hm)))
    · obtain ⟨h1, h2, h3⟩ := St.soft o c hc
      show o < g'.bo ∧ c.last < g'.bo ∧ c.plain < g'.bo
      exact ⟨by omega, by omega, by omega⟩
    · show z < g'.re
      rcases hblk x b hb with ⟨hx, hb1⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Nat.lt_of_lt_of_le (St.ment x b z hb1 hz) hre
      · rw [hV _ (Nat.le_refl _)] at hz
        simp [BlockRF, post, OpsRF, defsOf, finRegs, jmpRegs, blockDefs] at hz
        exact (hfr z (Or.inl ((mem_flatten _ z).mp hz))).2
      · rw [hV _ (by omega)] at hz
        simp [BlockRF, post, OpsRF, defsOf, finRegs, jmpRegs, blockDefs] at hz
        exact (hfr z (Or.inr ((mem_flatten _ z).mp hz))).2
      · rw [hV _ (by omega)] at hz
        simp [BlockRF, post, OpsRF, defsOf, finRegs, jmpRegs, jmp0, blockDefs] at hz
        exact Nat.lt_of_lt_of_le (St.vlt _ z (Or.inr ((hO _ _).mpr (Or.inl ⟨rfl, hz⟩)))) hre
    · show w < g'.re
      rw [hcd] at hrl; exact Nat.lt_of_lt_of_le (St.cond r w l hrl) hre
    · obtain ⟨b, hb, hf⟩ := St.head o c hc
      exact ⟨b, hsub _ _ hb, hf⟩

/-- **`dfGS_forkSure`'s `hE` at the field `hforkSure`** (track O51o): under the field's `hn` the kids
`ofSure x.2.i = mk x.2.i [] []` keep `laz`'s entries, which carry no register. -/
theorem tw_entries_none {laz : Lazy S} (hn : noneEquivalentL (mk Sure.bunt laz.fork laz.bond) = true) :
    ∀ x q, TW (entries (mk Sure.bunt ([] : List (ForkE S)) [])) x q ↔ TW (entries laz) x q := fun x q =>
  ⟨fun ⟨_, he, _⟩ => by simp [entries, bondEntries, forkEntries] at he, fun ⟨e, he, _, hq⟩ => by
    have he' : e ∈ entries (mk Sure.bunt laz.fork laz.bond) := by rw [entries_mk]; exact he
    rw [allE_noneL _ 0 hn e (List.mem_cons_of_mem _ he')] at hq
    cases hq⟩

/-- The field `hforkSure` (kids `ofSure`, premise `hn`) is the instance `F = Bd = []`. -/
example [MapKeys Map] {Γ : Type} [GMark Γ] (laz : Lazy S) (th : Jmp) (R : List (Lazy S)) (γ γp : Γ)
    (hγp : GMark.mark γp = true) (hhp : ∀ z ∈ GMark.held γp, z ∈ GMark.held γ) (Gs : List (GEl S Γ))
    (hn : noneEquivalentL (mk Sure.bunt laz.fork laz.bond) = true) (s : GenSf Map)
    (x : (Nat × Nat) × (Sure S × Sure S)) (s' : GenSf Map)
    (e : forkSureO (fun m => liftS m) laz.sure th.there s = some (x, s'))
    (D : DFG ((CGoalL.next laz th, R, γ) :: Gs) s) (St : DFSide ((CGoalL.next laz th, R, γ) :: Gs) s) :
    DFG ((CGoalL.next (ofSure x.2.1) (jmp0 x.1.1), [], γ) :: (CGoalL.next (ofSure x.2.2) (jmp0 x.1.2), [], γ) ::
        (CGoalL.next (ofSure Sure.bunt) th, R, γp) :: Gs) s' ∧
      DFSide ((CGoalL.next (ofSure x.2.1) (jmp0 x.1.1), [], γ) :: (CGoalL.next (ofSure x.2.2) (jmp0 x.1.2), [], γ) ::
        (CGoalL.next (ofSure Sure.bunt) th, R, γp) :: Gs) s' :=
  dfGS_forkSure laz th R γ γp hγp hhp Gs [] [] (tw_entries_none hn) s x s' e D St

/-! ## The ghost reset: `rst` -/

/-- **`hrst` of `kuStepsGS_of` at `DFG`, with `DFSide` kept** (track O51m): `DFG` and `DFSide` read the stack only
through its trees and targets and the ghosts' marks, so any UNMARKED ghost that `Ck` admits at the state's `cond`
(`hck`, the field `ckAny`; track DF2: for an unmarked `γ` it gives an unmarked `γ'`; track DF4: one that holds no register `γ` does not) will do (`DFG.topEq`).  No
premise. -/
theorem dfGS_rst {Γ : Type} [GMark Γ] {Ck : Γ → CGoalL S → Map (Nat × List Nat) → Prop}
    (hck : ∀ g c (γ : Γ), GMark.mark γ = false →
      ∃ γ', GMark.mark γ' = false ∧ (∀ z ∈ GMark.held γ', z ∈ GMark.held γ) ∧ Ck γ' g c)
    (g : CGoalL S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (s : GenSf Map)
    (D : DFG ((g, R, γ) :: Gs) s) (St : DFSide ((g, R, γ) :: Gs) s) :
    ∃ γ', (DFG ((g, R, γ') :: Gs) s ∧ DFSide ((g, R, γ') :: Gs) s) ∧ Ck γ' g s.g.cond := by
  obtain ⟨γ', hγ', hh, hγ⟩ := hck g s.g.cond γ D.mk0
  have he : StackEq ((g, R, γ) :: Gs) ((g, R, γ') :: Gs) := StackEq.top (fun _ _ => Iff.rfl) rfl
  exact ⟨γ', ⟨D.topEq (e' := (g, R, γ')) (fun _ _ => Iff.rfl) rfl hγ'
    (fun z hz => Or.inl ⟨_, List.mem_cons_self .., hh z hz⟩), St.congr he⟩, hγ⟩

#check @liveK_of_sub
#check @rFrom_of_sub
#check @liveK_of_below
#check @rFrom_of_kept
#check @rFrom_of_below
#check @SoftSese.reent
#check @dfGS_forkSure
#check @tw_entries_none
#print axioms dfGS_forkSure
#check @DFSide.congr
#check @dfGS_rst
#print axioms dfGS_rst

end Raw
end SkaModel
end Formalization
