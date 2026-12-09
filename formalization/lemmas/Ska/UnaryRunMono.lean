import lemmas.Ska.UnaryRun
import lemmas.Ska.DownParVRunAt
import lemmas.Ska.DownParVSoft

/-!
# `MonoKeep` at `DI`: the call blocks of `mono` `&` keep `DPV` over the goal stack (track U5, 2026-12-08)

`MonoKeep` (`UnaryRunSteps.lean`) is the one step of the whole-subject run with no soft counterpart: the
call blocks `monoBlocks` of a direct call with `mono` `&`.  At the family `DI` (`DPV` over the goal
stack) it was an open premise (`UnaryDIOpen.mono`, executed by `checks/Ska/UnaryEndCheck.lean`, `gateM`);
here it is a theorem.

* `hr_monoTryLoop`, `bt_monoTryLoop`: `+mono-try-call`'s loop keeps `RG` (its answer's `jmp0` fits, and
  it is the label it was handed or a new one) and every per-block clause that blocks with no parameter
  meet.
* `tw_freshTop`, **`di_freshTop`**: `DI` across new blocks whose parameters are below a bound `R0` and
  whose jumps pass registers from `R0` on, at a top whose tree is a register `sp` below `R0` at a new
  label `o`; no reachability is needed: the new jumps pass registers that are no parameter and no
  virtual parameter anywhere.
* `di_monoDone`: the `%done` goal with no memo key (no jump passes anything).
* `di_monoMerge`: after `+simple-next` and `+kerf`, the merge block `[merged]` and the two call blocks
  passing the fresh `pro-opt`, `pro-pes` (the bound `R0` is `pro-opt`).
* **`monoKeep_DI`**: `MonoKeep` at `DI`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-! ## `+mono-try-call`'s loop -/

/-- The precondition of `+mono-try-call`'s loop for `RG`: the jumps into `o` and `fail` fit, and `B` is
below `bo`. -/
def MJ (o fail B : Nat) (g : Comp.Gen Map) : Prop := JFit g (jmp0 o) ∧ JFit g (jmp0 fail) ∧ B ≤ g.bo

theorem mj_stab {T : Nat → Prop} (o fail B : Nat) : ∀ g g' : Comp.Gen Map, Fr T g g' → MJ o fail B g → MJ o fail B g' :=
  fun _ _ F h => ⟨h.1.fr F, h.2.1.fr F, Nat.le_trans h.2.2 F.bo⟩

/-- The hop of a step of `+mono-try-call`'s loop (its new label from `B` on). -/
theorem hr_monoHop {A : Nat → Prop} (body : List Pole) (oh fail B : Nat) :
    GTrip id (fun _ => True) A (MJ oh fail B) (emit ⟨[], body, Termin.hop (jmp0 oh)⟩ : CM Map Nat)
      (fun os g => MJ os fail B g ∧ B ≤ os) :=
  GTrip.conseq (hr_emitHop body (jmp0 oh) (P := MJ oh fail B) (fun g _ h => ⟨h.1, trivial⟩) (mj_stab oh fail B))
    (fun _ h => h) fun os g h => ⟨⟨h.2.1, h.1.2.1, h.1.2.2⟩, h.2.2 B fun g h => h.2.2⟩

/-- The cell test of a step of `+mono-try-call`'s loop: into `os` or `fail`. -/
theorem hr_monoClq {A : Nat → Prop} (r os fail B : Nat) :
    GTrip id (fun _ => True) A (fun g => MJ os fail B g ∧ B ≤ os)
      (emit ⟨[], [], Termin.clq r (jmp0 os) (jmp0 fail)⟩ : CM Map Nat) (fun x g => MJ x fail B g ∧ B ≤ x) := by
  refine GTrip.conseq (GTrip.emit' (P := fun g => MJ os fail B g ∧ B ≤ os) (fun g _ h j hj => ?_)
    (fun g _ h _ j hj => ?_) (fun g g' F h => ⟨mj_stab os fail B g g' F h.1, h.2⟩)) (fun _ h => h)
    (fun x g h => ⟨⟨h.2.2.1 rfl, h.1.1.2.1, h.1.1.2.2⟩, h.2.2.2 B fun g h => h.1.2.2⟩)
  · simp only [finJumps, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl
    · exact ⟨h.1.1, trivial⟩
    · exact ⟨h.1.2.1, trivial⟩
  · simp only [finJumps, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl <;> rfl

/-- **`+mono-try-call`'s loop keeps `RG`** (the triple `GTrip` of `RawStRun.lean`): from jumps that fit
into `o` and `fail`, its answer's `jmp0` fits, and it is `o` or a label from `B` on. -/
theorem hr_monoTryLoop {A : Nat → Prop} (fail : Nat) : ∀ (ned : Need) (r o B : Nat),
    GTrip id (fun _ => True) A (MJ o fail B) (monoTryLoop fail ned r o : CM Map Nat)
      (fun x g => MJ x fail B g ∧ (x = o ∨ B ≤ x))
  | Need.none, r, o, B => by
    unfold monoTryLoop
    exact GTrip.pure' fun g h => ⟨h, Or.inl rfl⟩
  | Need.this rn, r, o, B => by
    unfold monoTryLoop
    exact GTrip.ite' _ GTrip.fail (GTrip.conseq (hr_monoHop _ o fail B) (fun _ h => h)
      fun x g h => ⟨h.1, Or.inr h.2⟩)
  | Need.pair hn tn, r, o, B => by
    unfold monoTryLoop
    exact GTrip.bind' (GTrip.quiet (QuietOn.ofQM QM.re') (mj_stab o fail B)) fun rt =>
      GTrip.bind' (GTrip.quiet (QuietOn.ofQM QM.re') (mj_stab o fail B)) fun rh =>
      GTrip.bind' (hr_monoTryLoop fail tn rt o B) fun ot =>
      GTrip.bind' (GTrip.conseq (Q' := fun oh g => MJ oh fail B g) (hr_monoTryLoop fail hn rh ot B) (fun g h => h.1)
        (fun _ _ h => h.1)) fun oh =>
      GTrip.bind' (hr_monoHop _ oh fail B) fun os =>
      GTrip.conseq (hr_monoClq r os fail B) (fun _ h => h) fun x g h => ⟨h.1, Or.inr h.2⟩
  | Need.both rn hn tn, r, o, B => by
    unfold monoTryLoop
    exact GTrip.bind' (GTrip.quiet (QuietOn.ofQM QM.re') (mj_stab o fail B)) fun rt =>
      GTrip.bind' (GTrip.quiet (QuietOn.ofQM QM.re') (mj_stab o fail B)) fun rh =>
      GTrip.bind' (hr_monoTryLoop fail tn rt o B) fun ot =>
      GTrip.bind' (GTrip.conseq (Q' := fun oh g => MJ oh fail B g) (hr_monoTryLoop fail hn rh ot B) (fun g h => h.1)
        (fun _ _ h => h.1)) fun oh =>
      GTrip.ite' _ GTrip.fail (GTrip.bind' (hr_monoHop _ oh fail B) fun os =>
        GTrip.conseq (hr_monoClq r os fail B) (fun _ h => h) fun x g h => ⟨h.1, Or.inr h.2⟩)

/-- **`+mono-try-call`'s loop keeps every per-block clause** that the blocks with no parameter meet. -/
theorem bt_monoTryLoop {PB : List Nat → Termin → Prop} (h0 : ∀ f, PB [] f) (fail : Nat) :
    ∀ (ned : Need) (r o : Nat), BTrip id PB (monoTryLoop fail ned r o : CM Map Nat)
  | Need.none, _, _ => by unfold monoTryLoop; exact BTrip.pure'
  | Need.this rn, r, o => by unfold monoTryLoop; exact BTrip.ite' _ BTrip.fail (BTrip.emit' (h0 _))
  | Need.pair hn tn, r, o => by
    unfold monoTryLoop
    exact BTrip.bind' (BTrip.quiet (QuietOn.ofQM QM.re')) fun rt => BTrip.bind' (BTrip.quiet (QuietOn.ofQM QM.re'))
      fun rh => BTrip.bind' (bt_monoTryLoop h0 fail tn rt o) fun ot => BTrip.bind' (bt_monoTryLoop h0 fail hn rh ot)
      fun oh => BTrip.bind' (BTrip.emit' (h0 _)) fun os => BTrip.emit' (h0 _)
  | Need.both rn hn tn, r, o => by
    unfold monoTryLoop
    exact BTrip.bind' (BTrip.quiet (QuietOn.ofQM QM.re')) fun rt => BTrip.bind' (BTrip.quiet (QuietOn.ofQM QM.re'))
      fun rh => BTrip.bind' (bt_monoTryLoop h0 fail tn rt o) fun ot => BTrip.bind' (bt_monoTryLoop h0 fail hn rh ot)
      fun oh => BTrip.ite' _ BTrip.fail (BTrip.bind' (BTrip.emit' (h0 _)) fun os => BTrip.emit' (h0 _))

/-! ## `DI` across fresh blocks -/

/-- **The top after the call blocks of `mono` `&`**: a register of its trees at `z` is the fresh `sp` or
a rider's root at `o`, or one of the old top's at `z` (a rider's entries). -/
theorem tw_freshTop {Γ : Type} (G : CGoalL S) (R : List (Lazy S)) (γ : Γ) (sp o z q : Nat)
    (hw : TW (elEs ((CGoalL.next (ofSure (lazyReg sp)) (jmp0 o), R, γ) : GEl S Γ)) z q) :
    (z = o ∧ (q = sp ∨ ∃ r ∈ R, q ∈ flattenNeed r.sure.ned)) ∨ TW (elEs ((G, R, γ) : GEl S Γ)) z q := by
  obtain ⟨p, hp, rfl, hq⟩ := hw
  rcases List.mem_append.mp hp with hp | hp
  · rw [gTree_next] at hp
    obtain ⟨h1, h2⟩ := tw_lazyReg (S := S) ⟨p, hp, rfl, hq⟩
    exact Or.inl ⟨h1, Or.inl h2⟩
  · obtain ⟨a, ha, hp⟩ := List.mem_flatMap.mp hp
    rw [riderEs_next] at hp
    simp only [treeEs, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact Or.inl ⟨rfl, Or.inr ⟨a, ha, hq⟩⟩
    · exact Or.inr ⟨p, List.mem_append_right _ (List.mem_flatMap.mpr ⟨a, ha, List.mem_append_right _ hp⟩), rfl, hq⟩

/-- **`DI` across fresh blocks** (track U5): from `DI` at a top `(G, R, γ)` and the state `g`, a state
`g'` that keeps the old labels (`SameAt` below `g.bo`), has `RG`, parameters distinct and below `R0`
(`AllB (PBR R0)`), and new jumps that pass registers from `R0` on (below `re`), has `DI` at the top
`(next (ofSure (lazyReg sp)) (jmp0 o), R, γ)`: the register `sp` below `R0` at a new label `o` whose
`jmp0` fits.  The old top's tree goes but for its riders' entries; the new jumps' registers are no
parameter and no virtual parameter anywhere (`safeV_fresh`), so no path needs to be followed. -/
theorem di_freshTop {Γ : Type} {G : CGoalL S} {R : List (Lazy S)} {γ : Γ} {Gs : List (GEl S Γ)}
    {g g' : Comp.Gen Map} {R0 sp o : Nat} (D : DI ((G, R, γ) :: Gs) (GenSf.ofGen g))
    (hrg : RG g') (hbo : g.bo ≤ g'.bo) (hold : ∀ k, k < g.bo → SameAt k g.blocks g'.blocks)
    (hA : AllB (PBR R0) g') (hR0 : g.re ≤ R0) (hR1 : R0 ≤ g'.re) (hsp : sp < R0)
    (hnew : ∀ k b j r, g.bo ≤ k → HoonMap.get g'.blocks k = some b → j ∈ getJmps b.fin → some r ∈ j.args →
      R0 ≤ r ∧ r < g'.re)
    (hfit : JFit g' (jmp0 o)) (ho : g.bo ≤ o) :
    DI ((CGoalL.next (ofSure (lazyReg sp)) (jmp0 o), R, γ) :: Gs) (GenSf.ofGen g') := by
  have hR : ∀ r ∈ R, ∀ q ∈ flattenNeed r.sure.ned, q < g.re := fun r hr q hq => by
    cases G with
    | done =>
      have h0 : R = [] := (D.el _ (List.mem_cons_self ..)).2 rfl
      subst h0; cases hr
    | next laz th =>
      exact D.vlt th.there q (Or.inr (mem_elsV.mpr ⟨_, List.mem_cons_self .., ⟨(th.there, r),
        List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, hr, List.mem_append_left _ (by simp [gTgts])⟩), rfl, hq⟩⟩))
    | pick y n =>
      exact D.vlt y.there q (Or.inr (mem_elsV.mpr ⟨_, List.mem_cons_self .., ⟨(y.there, r),
        List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, hr, List.mem_append_left _ (by simp [gTgts])⟩), rfl, hq⟩⟩))
  have hcl : ∀ z q, q ∈ elsV ((CGoalL.next (ofSure (lazyReg sp)) (jmp0 o), R, γ) :: Gs) z →
      (z = o ∧ q < R0) ∨ q ∈ elsV ((G, R, γ) :: Gs) z := by
    intro z q hq
    obtain ⟨el, hel, hw⟩ := mem_elsV.mp hq
    rcases List.mem_cons.mp hel with rfl | hel
    · rcases tw_freshTop G R γ sp o z q hw with ⟨hz, h1 | ⟨r, hr, h1⟩⟩ | hw'
      · exact Or.inl ⟨hz, h1 ▸ hsp⟩
      · exact Or.inl ⟨hz, Nat.lt_of_lt_of_le (hR r hr q h1) hR0⟩
      · exact Or.inr (mem_elsV.mpr ⟨_, List.mem_cons_self .., hw'⟩)
    · exact Or.inr (mem_elsV.mpr ⟨el, List.mem_cons_of_mem _ hel, hw⟩)
  have hV : ∀ z q, q ∈ softV (GenSf.ofGen g' : GenSf Map).soft z ++
      elsV ((CGoalL.next (ofSure (lazyReg sp)) (jmp0 o), R, γ) :: Gs) z → q < R0 := by
    intro z q hq
    rcases List.mem_append.mp hq with hq | hq
    · simp [GenSf.ofGen, softV_empty] at hq
    · rcases hcl z q hq with ⟨-, h⟩ | h
      · exact h
      · exact Nat.lt_of_lt_of_le (D.vlt z q (Or.inr h)) hR0
  have hJ : JmpLt g := fun k b j hb hj => D.rg.rk.2.2 k b hb j (by rw [← getJmps_eq]; exact hj)
  have dv0 : DownParV g.blocks (fun z => softV (GenSf.ofGen g' : GenSf Map).soft z ++
      elsV ((CGoalL.next (ofSure (lazyReg sp)) (jmp0 o), R, γ) :: Gs) z) :=
    D.dpv.up fun z q hz hq => by
      obtain ⟨y, b, j, hb, hj, hr⟩ := hz
      have hzb : z < g.bo := rfrom_lt hJ hr (hJ y b j hb hj)
      rcases List.mem_append.mp hq with hq | hq
      · simp [GenSf.ofGen, softV_empty] at hq
      · rcases hcl z q hq with ⟨rfl, -⟩ | h
        · omega
        · exact ⟨z, RFrom.refl _, List.mem_append_right _ h⟩
  have dpv := downParV_grow dv0 (fun x b hb => hold x (D.rg.lab x b hb)) (fun y b j hb hj => hold _ (hJ y b j hb hj))
    (fun z _ r hr => hr) fun y b' j hb' hn hj => by
      have hy : g.bo ≤ y := Nat.le_of_not_lt fun hy => by
        obtain ⟨b0, hb0, -⟩ := sameAt_back (hold y hy) hb'
        rw [hn] at hb0; cases hb0
      exact safeV_fresh (R := R0) (fun r hr => (hnew y b' j r hy hb' hj hr).1)
        fun z _ => ⟨fun p hp => hV z p hp, fun bz hbz p hp => (hA z bz hbz).2 p hp⟩
  exact {
    dpv := dpv
    rg := hrg
    ab := ab_of_le hA hR1
    arg := fun y b j r hb hj hr => by
      by_cases hy : y < g.bo
      · obtain ⟨b0, hb0, -, hf⟩ := sameAt_back (hold y hy) hb
        rw [hf] at hj
        exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (D.arg y b0 j r hb0 hj hr) hR0) hR1
      · exact (hnew y b j r (Nat.le_of_not_lt hy) hb hj hr).2
    vlt := fun z q hq => Nat.lt_of_lt_of_le (hV z q (List.mem_append.mpr hq)) hR1
    vbo := fun z q hz => ⟨by simp [GenSf.ofGen, softV_empty], fun hq => by
      rcases hcl z q hq with ⟨rfl, -⟩ | h
      · exact absurd hfit.2.1 (Nat.not_lt.mpr hz)
      · exact (D.vbo z q (Nat.le_trans hbo hz)).2 h⟩
    fit := fun el hel laz th hg => by
      rcases List.mem_cons.mp hel with rfl | hel
      · injection hg with hg1 hg2; subst hg2; exact hfit
      · exact jfit_sameAt (D.fit el (List.mem_cons_of_mem _ hel) laz th hg) hbo hold
    key := fun k c hc => by simp [GenSf.ofGen, HoonMap.get_empty] at hc
    el := fun e he => by
      obtain ⟨e0, he0, k⟩ := elOK_top (e0 := (G, R, γ)) (elOK_next g' (ofSure (lazyReg sp)) (jmp0 o) R γ) e he
      exact k ((D.el e0 he0).fit fun _ h => jfit_sameAt h hbo hold) }

/-! ## The call blocks of `mono` `&` -/

/-- **`%done` with no memo key**: the register `sub-pes`, two blocks that end in a call (no jump), and
`+mono-try-call` (no parameter, no jump passes anything): `di_freshTop` at the bound `re` of the end
(`hsp`: `sub-pes` below it, from the count). -/
theorem di_monoDone {Γ : Type} {b : Bell} {subNed : Need} {R : List (Lazy S)} {γ : Γ} {Gs : List (GEl S Γ)}
    {g g' : Comp.Gen Map} {x : Nat × Nat} (D : DI ((CGoalL.done, R, γ) :: Gs) (GenSf.ofGen g))
    (hre : g.re ≤ g'.re) (hsp : x.1 < g'.re)
    (e : (monoBlocks b Option.none subNed (CGoalL.done : CGoalL S) : CM Map (Nat × Nat)) g = some (x, g')) :
    DI ((CGoalL.next (ofSure (lazyReg x.1)) (jmp0 x.2), R, γ) :: Gs) (GenSf.ofGen g') := by
  have st : ∀ g0 g1 : Comp.Gen Map, Fr (fun _ => True) g0 g1 → g.bo ≤ g0.bo → g.bo ≤ g1.bo :=
    fun _ _ F h => Nat.le_trans h F.bo
  have Tr : GTrip id (fun _ => True) (fun _ => False) (fun g0 : Comp.Gen Map => g.bo ≤ g0.bo)
      (monoBlocks b Option.none subNed (CGoalL.done : CGoalL S) : CM Map (Nat × Nat))
      (fun x g0 => JFit g0 (jmp0 x.2) ∧ g.bo ≤ x.2) := by
    unfold monoBlocks monoTryCall
    refine GTrip.bind' (GTrip.quiet (QuietOn.ofQM QM.re') st) fun sp => ?_
    refine GTrip.bind' (GTrip.conseq (Q' := fun opt g0 => JFit g0 (jmp0 opt) ∧ g.bo ≤ g0.bo ∧ g.bo ≤ opt)
      (GTrip.emit' (P := fun g0 : Comp.Gen Map => g.bo ≤ g0.bo) (fun _ _ _ j hj => by simp [finJumps] at hj)
        (fun _ _ _ _ j hj => by simp [finJumps] at hj) st) (fun _ h => h)
      (fun opt g0 h => ⟨h.2.2.1 rfl, h.1, h.2.2.2 g.bo fun _ h => h⟩)) fun opt => ?_
    refine GTrip.bind' (GTrip.conseq (Q' := fun pes g0 => MJ opt pes g.bo g0 ∧ g.bo ≤ opt)
      (GTrip.emit' (P := fun g0 : Comp.Gen Map => JFit g0 (jmp0 opt) ∧ g.bo ≤ g0.bo ∧ g.bo ≤ opt)
        (fun _ _ _ j hj => by simp [finJumps] at hj) (fun _ _ _ _ j hj => by simp [finJumps] at hj)
        (fun g0 g1 F h => ⟨h.1.fr F, Nat.le_trans h.2.1 F.bo, h.2.2⟩)) (fun _ h => h)
      (fun pes g0 h => ⟨⟨h.1.1, h.2.2.1 rfl, h.1.2.1⟩, h.1.2.2⟩)) fun pes => ?_
    refine GTrip.bind' (GTrip.frame (F := fun _ => g.bo ≤ opt) (hr_monoTryLoop pes subNed sp opt g.bo)
      fun _ _ _ h => h) fun o => GTrip.pure' fun g0 h => ⟨h.1.1.1, ?_⟩
    rcases h.1.2 with h' | h'
    · rw [h']; exact h.2
    · exact h'
  have Bt : BTrip id (PBR g.re) (monoBlocks b Option.none subNed (CGoalL.done : CGoalL S) : CM Map (Nat × Nat)) := by
    unfold monoBlocks monoTryCall
    exact BTrip.bind' (BTrip.quiet (QuietOn.ofQM QM.re')) fun sp => BTrip.bind' (BTrip.emit' (pbr_nil _ _)) fun opt =>
      BTrip.bind' (BTrip.emit' (pbr_nil _ _)) fun pes => BTrip.bind' (bt_monoTryLoop (pbr_nil _) _ _ _ _) fun o =>
        BTrip.pure'
  have Fn : FreshNJ (monoBlocks b Option.none subNed (CGoalL.done : CGoalL S) : CM Map (Nat × Nat)) := by
    unfold monoBlocks monoTryCall
    exact FreshNJ.bind' (FreshNJ.ofQM QM.re') fun sp => FreshNJ.bind' (FreshNJ.emit' fun j hj => by simp [getJmps] at hj)
      fun opt => FreshNJ.bind' (FreshNJ.emit' fun j hj => by simp [getJmps] at hj) fun pes =>
        FreshNJ.bind' (freshNJ_monoTryLoop _ _ _ _) fun o => FreshNJ.pure' _
  obtain ⟨hrg, ⟨F, K⟩, hfit, ho⟩ := Tr.run g x g' D.rg (Nat.le_refl _) e
  have hA := (Bt.run g x g' D.ab trivial e).1
  obtain ⟨-, -, -, hn⟩ := Fn g x g' D.rg.lab e
  exact di_freshTop (R0 := g'.re) D hrg F.bo (fun k hk => K k hk id)
    (allB_mono (fun _ _ h => ⟨h.1, fun r hr => Nat.lt_of_lt_of_le (h.2 r hr) hre⟩) hA) hre (Nat.le_refl _) hsp
    (fun k bk j r hk hb hj hr => by rw [hn k bk hb hk j hj] at hr; cases hr) hfit ho

/-- **`+emit` of a hop whose jump fits**: `RG`, the frame, the old labels kept, the new block at the old
`bo` (its `jmp0` fits when it has no parameter). -/
theorem emitHop_run {b : Blob} {th : Jmp} (hf : b.fin = Termin.hop th) {g g' : Comp.Gen Map} {n : Nat} (R : RG g)
    (hj : JFit g th) (e : (emit b : CM Map Nat) g = some (n, g')) :
    RG g' ∧ Fr (fun _ => True) g g' ∧ (∀ k, k < g.bo → SameAt k g.blocks g'.blocks) ∧
      HoonMap.get g'.blocks n = some b ∧ (b.par = [] → JFit g' (jmp0 n)) ∧ n = g.bo ∧ g'.bo = g.bo + 1 ∧
      g'.re = g.re := by
  obtain ⟨hn, rfl⟩ := Prod.mk.inj (Option.some.inj ((emit_apply b g).symm.trans e))
  subst hn
  obtain ⟨R', F, hbl, hbo, -⟩ := rg_emitS (T := fun _ => True) (b := b) R
    (fun j hj' => by rw [hf] at hj'; simp only [finJumps, List.mem_singleton] at hj'; subst hj'; exact hj)
    (fun _ _ => trivial) (fun h => by rw [hf] at h; simp [Compiler.twoWay] at h)
  exact ⟨R', F, fun k hk => by rw [hbl]; exact SameAt.put (Nat.ne_of_lt hk), by rw [hbl, HoonMap.get_put, if_pos rfl],
    fun hp => jfit_emitted R hp, rfl, hbo, rfl⟩

/-- **After `+simple-next` and `+kerf`**: the merge block `[merged] [mov merged pro] hop out`, the two call
blocks hopping into it passing the fresh `pro-opt`, `pro-pes`, and `+mono-try-call`: `di_freshTop` at the
bound `pro-opt` (`merged` and `sub-pes` below it; the old top's tree, `pro` at `out`, goes). -/
theorem di_monoMerge {Γ : Type} {b : Bell} {key : Option Noun} {subNed : Need} {out pro : Nat} {R : List (Lazy S)}
    {γ : Γ} {Gs : List (GEl S Γ)} {g g' : Comp.Gen Map} {x : Nat × Nat}
    (D : DI ((CGoalL.next (ofSure ⟨Need.this pro, HoonSet.empty⟩) (jmp0 out), R, γ) :: Gs) (GenSf.ofGen g))
    (e : (do
      let merged ← re
      let subPes ← re
      let merge ← emit ⟨[merged], [Pole.mov merged pro], Termin.hop (jmp0 out)⟩
      let proOpt ← re
      let proPes ← re
      let opt ← emit ⟨[], [callOp b key Option.none (flattenNeed subNed) proOpt], Termin.hop ⟨[some proOpt], merge⟩⟩
      let pes ← emit ⟨[], [callOp b key (some subPes) (flattenNeed subNed) proPes], Termin.hop ⟨[some proPes], merge⟩⟩
      let o ← monoTryCall subNed opt subPes pes
      pure (subPes, o) : CM Map (Nat × Nat)) g = some (x, g')) :
    DI ((CGoalL.next (ofSure (lazyReg x.1)) (jmp0 x.2), R, γ) :: Gs) (GenSf.ofGen g') := by
  have Rg : RG g := D.rg
  obtain ⟨merged, g1, e1, e⟩ := bind_some e
  obtain ⟨sp, g2, e2, e⟩ := bind_some e
  obtain ⟨merge, g3, e3, e⟩ := bind_some e
  obtain ⟨pO, g4, e4, e⟩ := bind_some e
  obtain ⟨pP, g5, e5, e⟩ := bind_some e
  obtain ⟨opt, g6, e6, e⟩ := bind_some e
  obtain ⟨pes, g7, e7, e⟩ := bind_some e
  obtain ⟨o, g8, e8, e⟩ := bind_some e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
  have E1 := re_eq e1
  have E2 := re_eq e2
  have E4 := re_eq e4
  have E5 := re_eq e5
  have hr1 : g1.re = g.re + 1 := by rw [E1.2]
  have hr2 : g2.re = g1.re + 1 := by rw [E2.2]
  have hr4 : g4.re = g3.re + 1 := by rw [E4.2]
  have hr5 : g5.re = g4.re + 1 := by rw [E5.2]
  have hm := E1.1
  have hs := E2.1
  have hpo := E4.1
  have hpp := E5.1
  -- `RG`, the frame and the kept labels along the prefix
  obtain ⟨R1, F1, b1, s1⟩ := rg_qm (T := fun _ => True) QM.re' Rg e1
  obtain ⟨R2, F2, b2, s2⟩ := rg_qm (T := fun _ => True) QM.re' R1 e2
  obtain ⟨R3, F3, s3, m3, -, rfl, b3, r3⟩ :=
    emitHop_run rfl R2 (((D.fit _ (List.mem_cons_self ..) _ _ rfl).fr F1).fr F2) e3
  obtain ⟨R4, F4, b4, s4⟩ := rg_qm (T := fun _ => True) QM.re' R3 e4
  obtain ⟨R5, F5, b5, s5⟩ := rg_qm (T := fun _ => True) QM.re' R4 e5
  have hM5 : HasPar g2.bo [merged] g5 := hasPar_stab _ _ _ _ F5 (hasPar_stab _ _ _ _ F4 ⟨_, m3, rfl⟩)
  obtain ⟨R6, F6, s6, m6, j6, rfl, b6, r6⟩ := emitHop_run rfl R5 (jfit_hasPar R5 hM5 rfl) e6
  obtain ⟨R7, F7, s7, m7, j7, rfl, b7, r7⟩ := emitHop_run rfl R6 (jfit_hasPar R6 (hasPar_stab _ _ _ _ F6 hM5) rfl) e7
  -- `+mono-try-call`
  have pre : MJ g5.bo g6.bo g.bo g7 := ⟨(j6 rfl).fr F7, j7 rfl, by omega⟩
  obtain ⟨R8, ⟨F8, K8⟩, ⟨hfit, -, -⟩, ho⟩ :=
    (hr_monoTryLoop (A := fun _ => False) _ subNed _ _ g.bo).run g7 o g8 R7 pre e8
  have hre8 := ((up_monoTryLoop _ _ _ _).up g7 o g8 e8).re
  have hbo8 : g7.bo ≤ g8.bo := F8.bo
  have K8' : ∀ k, k < g7.bo → SameAt k g7.blocks g8.blocks := fun k hk => K8 k hk id
  obtain ⟨-, -, sF, nF⟩ := freshNJ_monoTryLoop (Map := Map) _ _ _ _ g7 o g8 R7.lab e8
  -- the parameters: distinct, below `pro-opt`
  have Q : ∀ {g0 g0' : Comp.Gen Map} {r0 : Nat}, (re : CM Map Nat) g0 = some (r0, g0') →
      AllB (PBR (g.re + 2)) g0 → AllB (PBR (g.re + 2)) g0' :=
    fun e0 A => ((BTrip.quiet (PB := PBR (g.re + 2)) (QuietOn.ofQM QM.re')).run _ _ _ A trivial e0).1
  have A0 : AllB (PBR (g.re + 2)) g :=
    allB_mono (fun _ _ h => ⟨h.1, fun r hr => Nat.lt_of_lt_of_le (h.2 r hr) (Nat.le_add_right _ 2)⟩) D.ab
  have A3 := ((BTrip.emit' (PB := PBR (g.re + 2)) ⟨by simp, fun r hr => by
    simp only [List.mem_singleton] at hr; omega⟩).run _ _ _ (Q e2 (Q e1 A0)) trivial e3).1
  have A6 := ((BTrip.emit' (PB := PBR (g.re + 2)) (pbr_nil _ _)).run _ _ _ (Q e5 (Q e4 A3)) trivial e6).1
  have A7 := ((BTrip.emit' (PB := PBR (g.re + 2)) (pbr_nil _ _)).run _ _ _ A6 trivial e7).1
  have A8 := ((bt_monoTryLoop (pbr_nil _) _ _ _ _).run g7 o g8 A7 trivial e8).1
  -- the new jumps pass `pro-opt`, `pro-pes` or nothing
  have hnew : ∀ k bk j r, g.bo ≤ k → HoonMap.get g8.blocks k = some bk → j ∈ getJmps bk.fin → some r ∈ j.args →
      g.re + 2 ≤ r ∧ r < g8.re := by
    intro k bk j r hk hb hj hr
    by_cases h7 : k < g7.bo
    · obtain ⟨c7, hc7, -, hf7⟩ := sameAt_back (sF k h7) hb
      rw [hf7] at hj
      by_cases k6 : k = g6.bo
      · subst k6
        rw [m7] at hc7; cases hc7
        simp only [getJmps, List.mem_singleton] at hj; subst hj
        simp only [List.mem_singleton, Option.some.injEq] at hr
        omega
      · obtain ⟨c6, hc6, -, hf6⟩ := sameAt_back (s7 k (by omega)) hc7
        rw [hf6] at hj
        by_cases k5 : k = g5.bo
        · subst k5
          rw [m6] at hc6; cases hc6
          simp only [getJmps, List.mem_singleton] at hj; subst hj
          simp only [List.mem_singleton, Option.some.injEq] at hr
          omega
        · obtain ⟨c5, hc5, -, hf5⟩ := sameAt_back (s6 k (by omega)) hc6
          obtain ⟨c3, hc3, -, hf3⟩ := sameAt_back ((s4 k).trans (s5 k)) hc5
          have hk2 : k = g2.bo := by omega
          subst hk2
          rw [m3] at hc3; cases hc3
          rw [hf5, hf3] at hj
          simp only [getJmps, List.mem_singleton] at hj; subst hj
          simp [jmp0] at hr
    · rw [nF k bk hb (by omega) j hj] at hr; cases hr
  have hold : ∀ k, k < g.bo → SameAt k g.blocks g8.blocks := fun k hk =>
    (s1 k).trans ((s2 k).trans ((s3 k (by omega)).trans ((s4 k).trans ((s5 k).trans ((s6 k (by omega)).trans
      ((s7 k (by omega)).trans (K8' k (by omega))))))))
  exact di_freshTop (R0 := g.re + 2) D R8 (by omega) hold A8 (by omega) (by omega) (by dsimp only; omega) hnew hfit
    (by rcases ho with h | h <;> omega)

/-- **`MonoKeep` at `DI`** (track U5; was the open `UnaryDIOpen.mono`, executed by
`checks/Ska/UnaryEndCheck.lean`, `gateM`): the `%done` goal with no memo key (`di_monoDone`), else
`+simple-next` (`di_simpleNext`), `+kerf` (`di_kerf`) and the merge (`di_monoMerge`); the register
`sub-pes` below the end's `re` from the count (`kur_monoBlocksD`). -/
theorem monoKeep_DI {Γ : Type} : MonoKeep (S := S) (Map := Map) (Γ := Γ) (fun Gs g => DI Gs (GenSf.ofGen g)) := by
  intro b key subNed goal R γ Gs hgj g x g' hP e D gx
  obtain ⟨hre, -, hc, -, -⟩ := kur_monoBlocksD (dAx_noD (Map := Map)) b key subNed goal hgj g x g' hP.1 e
  have hsp : x.1 < g'.re := (gxl_of_gxd (gxd_of_countX gx hre hc)).2 x.1 (by simp)
  rcases key with _ | k <;> cases goal
  rotate_left
  · exact di_monoDone D hre hsp e
  all_goals
    unfold monoBlocks at e
    dsimp only at e
    obtain ⟨nex, g1, e1, e⟩ := bind_some e
    obtain ⟨⟨out, pro⟩, g2, e2, e⟩ := bind_some e
    have hL := (kur_simpleNextL (dAx_noD (Map := Map)) _ g nex g1 hP.1 e1).2.2.2.1
    have hth : NoA nex.th := simpleNextL_ends (goalJ_noA_iff.mp hgj) _ _ _ e1
    have D1 := di_simpleNext _ R γ Gs hgj (GenSf.ofGen g) nex (GenSf.ofGen g1) hP.1
      (by rw [liftS_ofGen, e1]; rfl) D
      (gxl_sub (gxl_of_gxd gx) fun y => by simp only [List.nil_append, List.count_append]; omega)
    have hk : kerfS nex (GenSf.ofGen g1) = some ((out, pro), GenSf.ofGen g2) := by
      have h := kerfS_sim (Map := Map) (le := false) nex g1
      rw [h, e2]; rfl
    exact di_monoMerge (di_kerf nex R γ Gs hth (GenSf.ofGen g1) (out, pro) (GenSf.ofGen g2) hL hk D1) e

#check @MJ
#check @hr_monoTryLoop
#check @bt_monoTryLoop
#check @tw_freshTop
#check @di_freshTop
#check @di_monoDone
#check @emitHop_run
#check @di_monoMerge
#check @monoKeep_DI
#print axioms monoKeep_DI

end Raw
end SkaModel
end Formalization
