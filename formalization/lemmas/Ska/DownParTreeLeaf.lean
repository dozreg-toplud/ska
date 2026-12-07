import lemmas.Ska.DownParTreeSplit

/-!
# `+simple-next` and the leaves at `DI` (tracks C10, C10b; after C9e's `ElOK`)

`kuStepsGS_of`'s `hsimpleNext`: a `%next` goal is kept; `%done` (no rider: `ElOK`) becomes a `%next`
goal at a fresh `%don` block, its one register fresh; `%pick` becomes a `%next` goal at a fresh `%brn`
block, its register fresh and its riders moved from the two targets to the block, which jumps to both.

* **`di_simpleNext`** (`hsimpleNext`).
* (track C10b) `+from` per label: `flat_fromSure`, **`tw_fromL`** (mutual with `tw_fromForks`,
  `tw_fromBonds`), **`di_fromL`** (a law, `DI.nextLaw`); the leaves: **`di_bomb`** (the riders at the
  fresh `%bom` label, which no jump reaches), **`di_pickOne`** (`%1` naming a branch of a `%pick`),
  **`di_leaf`** (`hleaf`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Formalization
namespace SkaModel
namespace Raw
open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- The root of `+simple-next`'s new goal: its one register is the fresh `r`. -/
theorem tw_lazyReg {r o z q : Nat} (hw : TW (treeEs (ofSure (lazyReg (S := S) r)) o) z q) : z = o ∧ q = r := by
  rcases tw_treeEs.mp hw with ⟨h1, hq⟩ | hw
  · exact ⟨h1, by simpa [ofSure, lazyReg, flattenNeed] using hq⟩
  · rw [entries_ofSure] at hw; exact absurd hw tw_nil

/-- **`hsimpleNext` of `kuStepsGS_of` at `DI`**. -/
theorem di_simpleNext {Γ : Type} (goal : CGoalL S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ))
    (hg : GoalJ NoA goal) (s : GenSf Map) (x : NextL S) (s' : GenSf Map) (hL : LG goal s.g)
    (e : liftS (simpleNextL goal) s = some (x, s')) (D : DI ((goal, R, γ) :: Gs) s)
    (hx : GXl s.g.re (sarG goal)) : DI ((x.goal, R, γ) :: Gs) s' := by
  obtain ⟨g', e', rfl⟩ := liftS_some e
  have hel0 := D.el _ (List.mem_cons_self ..)
  cases goal with
  | next laz th =>
    simp only [simpleNextL, pure_apply, Option.some.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    exact D
  | done =>
    have hR : R = [] := hel0.2 rfl
    subst hR
    obtain ⟨hrg, -, hfit⟩ :=
      (hr_simpleNextL (T := fun _ => True) (A := fun _ => False) (CGoalL.done : CGoalL S)).run s.g x g' D.rg trivial e'
    have e0 := e'
    rw [simpleNextL_done] at e0
    simp only [Option.some.injEq, Prod.mk.injEq] at e0
    obtain ⟨rfl, rfl⟩ := e0
    have D1 := di_neutral (nc_simpleNextL _ hg) e' (Nat.le_succ _) D hrg
    refine DI.retree (Es := [_]) (R := s.g.re) D1 (argLt_nc (nc_simpleNextL _ hg) e' D.rg.lab D.arg) (fun z q hw => Or.inr ?_)
      (fun laz th h => ?_) (elOK_next _ _ _ _ _)
    · simp only [NextL.goal] at hw
      rw [elEs_nextF] at hw
      obtain ⟨l, hl, hwl⟩ := tw_fEs.mp hw
      rcases List.mem_singleton.mp hl with rfl
      obtain ⟨rfl, rfl⟩ := tw_lazyReg hwl
      exact ⟨Or.inl (Nat.le_refl _), Nat.lt_succ_self _, Nat.lt_succ_self _⟩
    · injection h with h1 h2; subst h2; exact hfit
  | pick y n =>
    have hy := hel0.1 y n rfl
    have hyn := goalJ_pick_iff.mp hg
    obtain ⟨hrg, -, hfit⟩ :=
      (hr_simpleNextL (T := fun _ => True) (A := fun _ => False) (CGoalL.pick y n)).run s.g x g' D.rg
        ⟨⟨hy.1, trivial⟩, ⟨hy.2, trivial⟩, hyn.1, hyn.2⟩ e'
    have e0 := e'
    simp only [simpleNextL] at e0
    obtain ⟨r, g1, e1, e0⟩ := bind_some e0
    rw [re_apply, Option.some.injEq, Prod.mk.injEq] at e1
    obtain ⟨rfl, rfl⟩ := e1
    obtain ⟨o', g2, e2, e0⟩ := bind_some e0
    rw [emit_apply, Option.some.injEq, Prod.mk.injEq] at e2
    obtain ⟨rfl, rfl⟩ := e2
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e0
    obtain ⟨rfl, rfl⟩ := e0
    have D1 := di_neutral (nc_simpleNextL _ hg) e' (Nat.le_succ _) D hrg
    have hpath : ∀ (j : Jmp), j = y → RFrom (({ s.g with re := s.g.re + 1 } : Comp.Gen Map).emitted
        ⟨[], [], Termin.brn s.g.re y n⟩).blocks s.g.bo j.there := fun j hj =>
      RFrom.one (j := j) (emitted_get _ _ D.rg.drop) (by rw [hj]; simp [getJmps])
    refine DI.retree (Es := [_]) (R := s.g.re) D1 (argLt_nc (nc_simpleNextL _ hg) e' D.rg.lab D.arg) (fun z q hw => ?_)
      (fun laz th h => ?_) (elOK_next _ _ _ _ _)
    · simp only [NextL.goal] at hw
      rw [elEs_nextF] at hw
      obtain ⟨l, hl, hwl⟩ := tw_fEs.mp hw
      rcases List.mem_cons.mp hl with rfl | hl
      · obtain ⟨rfl, rfl⟩ := tw_lazyReg hwl
        exact Or.inr ⟨Or.inl (Nat.le_refl _), Nat.lt_succ_self _, Nat.lt_succ_self _⟩
      · have old : ∀ z', TW (riderEs (CGoalL.pick y n) l) z' q →
            TW (elEs ((CGoalL.pick y n, R, γ) : GEl S Γ)) z' q := fun z' h' => by
          obtain ⟨p, hp, h1, h2⟩ := h'
          exact ⟨p, by simp only [elEs, List.mem_append, List.mem_flatMap]; exact Or.inr ⟨l, hl, hp⟩, h1, h2⟩
        rcases tw_treeEs.mp hwl with ⟨rfl, hq⟩ | ⟨p, hp, h1, h2⟩
        · exact Or.inl ⟨y.there, hpath y rfl, _, List.mem_singleton_self _, old _ ⟨(y.there, l), by simp [riderEs, gTgts], rfl, hq⟩⟩
        · exact Or.inl ⟨z, RFrom.refl _, _, List.mem_singleton_self _, old _ ⟨p, by simp only [riderEs, List.mem_append]; exact Or.inr hp, h1, h2⟩⟩
    · injection h with h1 h2; subst h2; exact hfit

/-! ## `+from` -/

/-- `+from-sure` only wraps: each register of the new sure need is one of the old. -/
theorem flat_fromSure {axe : Nat} {s s' : Sure S} (h : fromSure axe s = some s') {q : Nat}
    (hq : q ∈ flattenNeed s'.ned) : q ∈ flattenNeed s.ned := by
  unfold fromSure at h
  split at h
  · cases h
  split at h
  · split at h
    · cases h
    · cases h; simp [flattenNeed] at hq
  · cases h
    exact (mem_flatten _ _).mpr (nmem_fromPath _ axe q ((mem_flatten _ _).mp hq))

mutual
/-- **`+from` per label**: every register of the new tree (rooted at `t`) is one of the old tree's at the
same label (`+from-sure` wraps the needs, the forks and bonds keep their labels). -/
theorem tw_fromL (axe : Nat) : ∀ (l l' : Lazy S) (t : Nat), fromL axe l = some l' →
    ∀ z q, TW (treeEs l' t) z q → TW (treeEs l t) z q
  | mk s f b, l', t, h, z, q, hw => by
    unfold fromL at h
    split at h
    · obtain ⟨s', hs, rfl⟩ := Option.map_eq_some_iff.mp h
      rcases tw_treeEs.mp hw with ⟨hz, hq⟩ | hw
      · exact tw_treeEs.mpr (Or.inl ⟨hz, flat_fromSure hs hq⟩)
      · rw [entries_ofSure] at hw; exact absurd hw tw_nil
    · obtain ⟨s', hs, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨f', hf, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.mp h
      rcases tw_treeEs.mp hw with ⟨hz, hq⟩ | hw
      · exact tw_treeEs.mpr (Or.inl ⟨hz, flat_fromSure hs hq⟩)
      · refine tw_treeEs.mpr (Or.inr ?_)
        simp only [entries] at hw ⊢
        rcases tw_append.mp hw with hw | hw
        · exact tw_append.mpr (Or.inl (tw_fromBonds axe b b' hb z q hw))
        · exact tw_append.mpr (Or.inr (tw_fromForks axe f f' hf z q hw))

theorem tw_fromForks (axe : Nat) : ∀ (f f' : List (ForkE S)), fromForks axe f = some f' →
    ∀ z q, TW (forkEntries f') z q → TW (forkEntries f) z q
  | [], f', h, z, q, hw => by
    simp only [fromForks, Option.some.injEq] at h
    subst h; exact hw
  | ((oy, y), (on, n)) :: rest, f', h, z, q, hw => by
    simp only [fromForks] at h
    obtain ⟨y', hy, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨n', hn, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨r', hr, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [forkEntries] at hw ⊢
    rcases tw_append.mp hw with hw | hw
    · rcases tw_append.mp hw with hw | hw
      · exact tw_append.mpr (Or.inl (tw_append.mpr (Or.inl (tw_fromL axe y y' oy hy z q hw))))
      · exact tw_append.mpr (Or.inl (tw_append.mpr (Or.inr (tw_fromL axe n n' on hn z q hw))))
    · exact tw_append.mpr (Or.inr (tw_fromForks axe rest r' hr z q hw))

theorem tw_fromBonds (axe : Nat) : ∀ (b b' : List (Nat × Lazy S)), fromBonds axe b = some b' →
    ∀ z q, TW (bondEntries b') z q → TW (bondEntries b) z q
  | [], b', h, z, q, hw => by
    simp only [fromBonds, Option.some.injEq] at h
    subst h; exact hw
  | (o, l) :: rest, b', h, z, q, hw => by
    simp only [fromBonds] at h
    obtain ⟨l', hl, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨r', hr, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [bondEntries] at hw ⊢
    rcases tw_append.mp hw with hw | hw
    · exact tw_append.mpr (Or.inl (tw_fromL axe l l' o hl z q hw))
    · exact tw_append.mpr (Or.inr (tw_fromBonds axe rest r' hr z q hw))
end

/-- **`+from` at `DI`** (a law): the goal's tree replaced by its `+from`, within it per label. -/
theorem di_fromL {Γ : Type} {axe : Nat} {laz laz' : Lazy S} {th : Jmp} {R : List (Lazy S)} {γ : Γ}
    {Gs : List (GEl S Γ)} {s : GenSf Map} (h : fromL axe laz = some laz') (D : DI ((CGoalL.next laz th, R, γ) :: Gs) s) :
    DI ((CGoalL.next laz' th, R, γ) :: Gs) s :=
  D.nextLaw fun z q hw => by
    obtain ⟨l, hl, hwl⟩ := tw_fEs.mp hw
    rcases List.mem_cons.mp hl with rfl | hl
    · exact tw_fEs.mpr ⟨laz, List.mem_cons_self .., tw_fromL axe laz _ th.there h z q hwl⟩
    · exact tw_fEs.mpr ⟨l, List.mem_cons_of_mem _ hl, hwl⟩

/-! ## The leaves -/

/-- **`+bomb` at `DI`**, at any goal: the riders move to the fresh `%bom` block, which no jump reaches
(`not_reached_emitted`), so `DPV` costs nothing; the goal's tree is dropped. -/
theorem di_bomb {Γ : Type} (miss : Option Nat) (G : CGoalL S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ))
    (s : GenSf Map) (x : NextL S) (s' : GenSf Map) (e : liftS (bombL miss : CM Map (NextL S)) s = some (x, s'))
    (D : DI ((G, R, γ) :: Gs) s) : DI ((x.goal, R, γ) :: Gs) s' := by
  obtain ⟨g', e', rfl⟩ := liftS_some e
  obtain ⟨hrg, -, hfit⟩ :=
    (hr_bombL (T := fun _ => True) (A := fun _ => False) (P := fun _ => True) miss).run s.g x g' D.rg trivial e'
  have e0 := e'
  simp only [bombL] at e0
  obtain ⟨o, g1, e1, e0⟩ := bind_some e0
  rw [emit_apply, Option.some.injEq, Prod.mk.injEq] at e1
  obtain ⟨rfl, rfl⟩ := e1
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e0
  obtain ⟨rfl, rfl⟩ := e0
  have D1 := di_neutral (nc_bombL miss) e' (Nat.le_refl _) D hrg
  refine DI.retree (Es := [_]) (R := s.g.re) D1 (argLt_nc (nc_bombL miss) e' D.rg.lab D.arg) (fun z q hw => ?_)
    (fun laz th h => ?_) (elOK_next _ _ _ _ _)
  · simp only [NextL.goal] at hw
    rw [elEs_nextF] at hw
    obtain ⟨l, hl, hwl⟩ := tw_fEs.mp hw
    rcases List.mem_cons.mp hl with rfl | hl
    · exact absurd hwl tw_bunt_nil
    · rcases tw_treeEs.mp hwl with ⟨rfl, hq⟩ | hwe
      · exact Or.inr ⟨Or.inr (not_reached_emitted D.rg (fun j hj => by simp [getJmps] at hj)), D.riderLt (List.mem_cons_self ..) hl hq,
          Nat.lt_succ_self _⟩
      · exact Or.inl ⟨z, RFrom.refl _, _, List.mem_singleton_self _, tw_riderEntries hl hwe⟩
  · injection h with h1 h2; subst h2; exact hfit

/-- **`%1` at a `%pick` goal that names a branch**: the riders stay at that branch's target; the goal's
tree is the bunt (no register). -/
theorem di_pickOne {Γ : Type} {y n t : Jmp} {R : List (Lazy S)} {γ : Γ} {Gs : List (GEl S Γ)} {s : GenSf Map}
    (ht : t = y ∨ t = n) (D : DI ((CGoalL.pick y n, R, γ) :: Gs) s) :
    DI ((CGoalL.next (ofSure Sure.bunt) t, R, γ) :: Gs) s := by
  have hyn := (D.el _ (List.mem_cons_self ..)).1 y n rfl
  refine DI.retree (Es := [_]) (R := s.g.re) D D.arg (fun z q hw => Or.inl ⟨z, RFrom.refl _, _, List.mem_singleton_self _, ?_⟩) (fun laz th h => ?_)
    (elOK_next _ _ _ _ _)
  · rw [elEs_nextF] at hw
    obtain ⟨l, hl, hwl⟩ := tw_fEs.mp hw
    rcases List.mem_cons.mp hl with rfl | hl
    · exact absurd hwl tw_bunt_nil
    · rcases tw_treeEs.mp hwl with ⟨rfl, hq⟩ | hwe
      · refine ⟨(t.there, l), ?_, rfl, hq⟩
        simp only [elEs, List.mem_append, List.mem_flatMap]
        refine Or.inr ⟨l, hl, List.mem_append_left _ ?_⟩
        rcases ht with rfl | rfl <;> simp [gTgts]
      · exact tw_riderEntries hl hwe
  · injection h with h1 h2; subst h2
    rcases ht with rfl | rfl
    · exact hyn.1
    · exact hyn.2

/-- **`hleaf` of `kuStepsGS_of` at `DI`**: `%0 0` and `%1` at a `%pick` goal that names no branch are
`+bomb` (`di_bomb`); `%0 1` is `+simple-next` (`di_simpleNext`), `%0 ax` that and `+from` (`di_fromL`);
`%1` at `%done` emits a `%don` block (no rider: `ElOK`; the bunt tree has no register), at `%pick` it
names a branch (`di_pickOne`). -/
theorem di_leaf {Γ : Type} (env : CallEnv) (sup : Option Nomm) (nm : Nomm) (goal : CGoalL S) (region : List Nat)
    (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ))
    (hn : (∃ ax, nm = Nomm.n0 ax) ∨ ∃ k, nm = Nomm.n1 k ∧ ∀ laz th, goal ≠ CGoalL.next laz th)
    (hg : GoalJ NoA goal) (s : GenSf Map) (x : NextL S) (s' : GenSf Map) (hL : LG goal s.g)
    (e : liftS (runLC env sup nm goal region) s = some (x, s')) (D : DI ((goal, R, γ) :: Gs) s)
    (hx : GXl s.g.re (sarG goal)) : DI ((x.goal, R, γ) :: Gs) s' := by
  rcases hn with ⟨ax, rfl⟩ | ⟨k, rfl, hk⟩
  · by_cases h0 : ax = 0
    · subst h0
      simp only [runLC, ↓reduceIte] at e
      exact di_bomb _ goal R γ Gs s x s' e D
    obtain ⟨g', e', rfl⟩ := liftS_some e
    simp only [runLC, if_neg h0] at e'
    obtain ⟨nex, g1, e1, e2⟩ := bind_some e'
    have D1 := di_simpleNext goal R γ Gs hg s nex ⟨g1, s.soft⟩ hL (by simp [liftS, e1]) D hx
    by_cases h1 : ax = 1
    · rw [if_pos h1, pure_apply, Option.some.injEq, Prod.mk.injEq] at e2
      obtain ⟨rfl, rfl⟩ := e2
      exact D1
    · rw [if_neg h1] at e2
      cases hf : fromL ax nex.laz with
      | none => simp only [hf] at e2; cases e2
      | some laz =>
        simp only [hf, pure_apply, Option.some.injEq, Prod.mk.injEq] at e2
        obtain ⟨rfl, rfl⟩ := e2
        exact di_fromL hf D1
  · cases goal with
    | next laz th => exact absurd rfl (hk laz th)
    | done =>
      have hR : R = [] := (D.el _ (List.mem_cons_self ..)).2 rfl
      subst hR
      obtain ⟨g', e', rfl⟩ := liftS_some e
      have T : GTrip id (fun _ => True) (fun _ => False) (fun _ => True)
          (runLC env sup (Nomm.n1 k) (CGoalL.done : CGoalL S) region : CM Map (NextL S)) (fun x g => JFit g x.th) := by
        simp only [runLC]
        exact GTrip.bind' (GTrip.quiet (QuietOn.ofQM QM.re') (fun _ _ _ h => h)) fun r =>
          GTrip.bind' (hr_emitEnd rfl rfl (fun _ _ _ h => h)) fun o => GTrip.pure' fun g h => h.2
      obtain ⟨hrg, -, hfit⟩ := T.run s.g x g' D.rg trivial e'
      have hnc := nc_runLC_n1 (Map := Map) env sup k (CGoalL.done : CGoalL S) region hk
      have e0 := e'
      simp only [runLC] at e0
      obtain ⟨r, g1, e1, e0⟩ := bind_some e0
      rw [re_apply, Option.some.injEq, Prod.mk.injEq] at e1
      obtain ⟨rfl, rfl⟩ := e1
      obtain ⟨o, g2, e2, e0⟩ := bind_some e0
      rw [emit_apply, Option.some.injEq, Prod.mk.injEq] at e2
      obtain ⟨rfl, rfl⟩ := e2
      simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e0
      obtain ⟨rfl, rfl⟩ := e0
      have D1 := di_neutral hnc e' (Nat.le_succ _) D hrg
      refine DI.retree (Es := [_]) (R := s.g.re) D1 (argLt_nc hnc e' D.rg.lab D.arg) (fun z q hw => ?_) (fun laz th h => ?_)
        (elOK_next _ _ _ _ _)
      · simp only [NextL.goal] at hw
        rw [elEs_nextF] at hw
        obtain ⟨l, hl, hwl⟩ := tw_fEs.mp hw
        rcases List.mem_singleton.mp hl with rfl
        exact absurd hwl tw_bunt_nil
      · injection h with h1 h2; subst h2; exact hfit
    | pick y n =>
      by_cases hk0 : k = A 0
      · obtain ⟨g', e', rfl⟩ := liftS_some e
        simp only [runLC, if_pos hk0, pure_apply, Option.some.injEq, Prod.mk.injEq] at e'
        obtain ⟨rfl, rfl⟩ := e'
        exact di_pickOne (Or.inl rfl) D
      by_cases hk1 : k = A 1
      · obtain ⟨g', e', rfl⟩ := liftS_some e
        simp only [runLC, if_neg hk0, if_pos hk1, pure_apply, Option.some.injEq, Prod.mk.injEq] at e'
        obtain ⟨rfl, rfl⟩ := e'
        exact di_pickOne (Or.inr rfl) D
      · simp only [runLC, if_neg hk0, if_neg hk1] at e
        exact di_bomb _ _ R γ Gs s x s' e D

#check @tw_lazyReg
#check @di_simpleNext
#check @flat_fromSure
#check @tw_fromL
#check @di_fromL
#check @di_bomb
#check @di_pickOne
#check @di_leaf

end Raw
end SkaModel
end Formalization
