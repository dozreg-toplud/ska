import lemmas.Ska.MeanRunOS
import lemmas.Ska.DownParTreeLeaf
import lemmas.Ska.DownParVRunFork

/-!
# `MI` and `OS` at a new top, at the leaves and at `+into` (track W28p)

Fields of `kuStepsGS_DMO` (`MeanRunProd.lean`) at `MI` and `OS` together:
* **`mi_freshTop`**, **`os_freshTop`**: a new top whose goal's tree and new riders have no entry, at the
  fresh label `bo`, the old riders moved there (the tail of a call, `+bomb`, `%1` at `%done`); W28o's
  `os_tail` is `os_freshTop`'s instance.  **`mo_tail`** (`htail`: no premise now), **`mo_bomb`**,
  **`mo_pickOne`**.
* `+from` (`%0` at an axis from 2 on): `+from-sure` puts the look `axe` into a node with no need, so a quiet
  entry at a live `%mean` key stops being one; elsewhere it keeps the root at a pure path
  (`fromSure_mean`).  The fact it needs is ONE premise, `LiveOnly (¬ Quiet ·)` of the goal's tree (no quiet
  entry at a live key).  **`mo_fromL`** (`allE_fromL` of `RunTreeFrame.lean` twice: the tree clause, and
  for `OS` the label of a non-quiet old entry), **`mo_leaf`** (`hleaf` from that premise).
* `+into` (W28m's finding: the recipient gets the look `axe` at EVERY node): **`mo_into`** from
  `LiveOnly (fun _ => False)` of the goal's tree (W28m's `IntoQuiet`: no entry at a live key), through
  `allE_walkLoop` at a label clause.
`LiveOnly P s L`: every entry of `L` is at a label with no live key (`NotLive`) or meets `P`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- **Every entry of `L` is at a label with no live `%mean` key, or meets `P`** (track W28p): the fact `+from`
(`P = ¬ Quiet`) and `+into` (`P = False`, W28m's `IntoQuiet`) ask of the goal's tree. -/
def LiveOnly (P : Sure S → Prop) (s : GenSf Map) (L : List (Nat × Lazy S)) : Prop :=
  ∀ p ∈ L, NotLive s p.1 ∨ P p.2.sure

/-! ## A new top at the fresh label -/

/-- **`MI` at a new top at the fresh `bo`**: its tree and the new riders have no entry, the old riders move
there (their entries are old); any step that keeps what `MI` reads. -/
theorem mi_freshTop {Γ : Type} {G : CGoalL S} {R : List (Lazy S)} {γ : Γ} {Gs : List (GEl S Γ)} {s : GenSf Map}
    {g' : Comp.Gen Map} (D : MI ((G, R, γ) :: Gs) s) (hk : TieKeep s.g g') (hl : LabLt g') (hbo : s.g.bo < g'.bo)
    {laz : Lazy S} {N : List (Lazy S)} (hN : ∀ t ∈ laz :: N, entries t = []) :
    MI ((CGoalL.next laz (jmp0 s.g.bo), N ++ R, γ) :: Gs) ⟨g', s.soft⟩ := by
  refine D.frame hk hl (Nat.le_of_lt hbo) fun e1 he1 p hp => ?_
  rcases List.mem_cons.mp he1 with rfl | he1
  · rw [elEs_nextF, fEs] at hp
    obtain ⟨l, hl', hpl⟩ := List.mem_flatMap.mp hp
    rw [treeEs, List.mem_cons] at hpl
    rcases hpl with rfl | hpe
    · exact Or.inr ⟨hbo, Or.inr (D.fresh (Nat.le_refl _) _)⟩
    · rcases List.mem_cons.mp hl' with rfl | hl'
      · rw [hN _ (List.mem_cons_self ..)] at hpe; cases hpe
      rcases List.mem_append.mp hl' with hl' | hl'
      · rw [hN _ (List.mem_cons_of_mem _ hl')] at hpe; cases hpe
      · exact Or.inl ⟨_, List.mem_cons_self .., by
          unfold elEs; exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨l, hl', List.mem_append_right _ hpe⟩)⟩
  · exact Or.inl ⟨e1, List.mem_cons_of_mem _ he1, hp⟩

/-- **`OS` at a new top whose tree and new riders have no entry** (track W28p, was W28o's `os_tail`, its
instance): the old goal's tree is dropped, the op definitions kept. -/
theorem os_freshTop {Γ : Type} {G : CGoalL S} {R : List (Lazy S)} {γ : Γ} {Gs : List (GEl S Γ)} {s s' : GenSf Map}
    {laz : Lazy S} {N : List (Lazy S)} {th : Jmp} (O : OS ((G, R, γ) :: Gs) s) (hk : TieKeep s.g s'.g)
    (hs : s'.soft = s.soft) (hN : ∀ t ∈ laz :: N, entries t = []) : OS ((CGoalL.next laz th, N ++ R, γ) :: Gs) s' := by
  rw [os_cons] at O ⊢
  rw [elTrees_next, ← List.cons_append, List.append_assoc]
  refine allOneSide_append (fun t ht => notLive_nil (hN t ht)) (allOneSide_grow (allOneSide_sublist O ?_) (.of_eq hs) hk.ops)
  simp only [elTrees, List.append_assoc]; exact List.sublist_append_right _ _

/-- **`htail` at `MI` and `OS`**: a block, then a goal at it whose tree and new riders are sure needs. -/
theorem mo_tail {Γ : Type} (b : Blob) (sur : Nat → Sure S) (rs : Nat → List (Sure S)) (G : CGoalL S) (R : List (Lazy S))
    (γ : Γ) (Gs : List (GEl S Γ)) (s : GenSf Map) (o : Nat) (s' : GenSf Map) (e : liftS (emit b : CM Map Nat) s = some (o, s'))
    (D : MI ((G, R, γ) :: Gs) s) (O : OS ((G, R, γ) :: Gs) s) :
    MI ((CGoalL.next (ofSure (sur o)) (jmp0 o), (rs o).map ofSure ++ R, γ) :: Gs) s' ∧
      OS ((CGoalL.next (ofSure (sur o)) (jmp0 o), (rs o).map ofSure ++ R, γ) :: Gs) s' := by
  obtain ⟨g', e', rfl⟩ := liftS_some e
  obtain ⟨T, L, -⟩ := tieKeep_emit_lab e' D.lab
  have B := emit_lt e'
  obtain ⟨rfl, -⟩ := emit_lab e'
  have hN : ∀ t ∈ ofSure (sur s.g.bo) :: (rs s.g.bo).map ofSure, entries t = [] := fun t ht => by
    rcases List.mem_cons.mp ht with rfl | ht
    · exact entries_ofSure _
    · obtain ⟨y, -, rfl⟩ := List.mem_map.mp ht; exact entries_ofSure _
  exact ⟨mi_freshTop D T L B hN, os_freshTop O T rfl hN⟩

/-- **`+bomb` at `MI` and `OS`**, at any goal: the bunt tree at the fresh `%bom` block, the riders moved there. -/
theorem mo_bomb {Γ : Type} (miss : Option Nat) (G : CGoalL S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ))
    (s : GenSf Map) (x : NextL S) (s' : GenSf Map) (e : liftS (bombL miss : CM Map (NextL S)) s = some (x, s'))
    (D : MI ((G, R, γ) :: Gs) s) (O : OS ((G, R, γ) :: Gs) s) :
    MI ((x.goal, R, γ) :: Gs) s' ∧ OS ((x.goal, R, γ) :: Gs) s' := by
  obtain ⟨g', e', rfl⟩ := liftS_some e
  have e0 := e'
  simp only [bombL] at e0
  obtain ⟨o, g1, e1, e0⟩ := bind_some e0
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e0
  obtain ⟨rfl, rfl⟩ := e0
  obtain ⟨T, L, -⟩ := tieKeep_emit_lab e1 D.lab
  have B := emit_lt e1
  obtain ⟨rfl, -⟩ := emit_lab e1
  have hN : ∀ t ∈ [ofSure (Sure.bunt : Sure S)], entries t = [] := fun t ht => by
    rw [List.mem_singleton] at ht; rw [ht]; exact entries_ofSure _
  exact ⟨mi_freshTop (N := []) D T L B hN, os_freshTop (N := []) O T rfl hN⟩

/-- **`%1` at a `%pick` goal that names a branch, at `MI` and `OS`**: the bunt tree, the riders at that branch. -/
theorem mo_pickOne {Γ : Type} {y n t : Jmp} {R : List (Lazy S)} {γ : Γ} {Gs : List (GEl S Γ)} {s : GenSf Map}
    (ht : t = y ∨ t = n) (ht' : t.there < s.g.bo) (D : MI ((CGoalL.pick y n, R, γ) :: Gs) s)
    (O : OS ((CGoalL.pick y n, R, γ) :: Gs) s) :
    MI ((CGoalL.next (ofSure Sure.bunt) t, R, γ) :: Gs) s ∧ OS ((CGoalL.next (ofSure Sure.bunt) t, R, γ) :: Gs) s := by
  refine ⟨D.subEl fun e' he' p hp => ?_, ?_⟩
  · rcases List.mem_cons.mp he' with rfl | he'
    · rw [elEs_nextF, fEs] at hp
      obtain ⟨l, hl, hpl⟩ := List.mem_flatMap.mp hp
      rcases List.mem_cons.mp hl with rfl | hl
      · exact Or.inr ⟨(treeEs_bunt hpl).1 ▸ ht', (treeEs_bunt hpl).2⟩
      · refine Or.inl ⟨_, List.mem_cons_self .., ?_⟩
        unfold elEs
        refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨l, hl, ?_⟩)
        rw [treeEs, List.mem_cons] at hpl
        unfold riderEs
        rcases hpl with rfl | hpe
        · rcases ht with rfl | rfl <;> simp [gTgts]
        · exact List.mem_append_right _ hpe
    · exact Or.inl ⟨e', List.mem_cons_of_mem _ he', hp⟩
  · rw [os_cons] at O ⊢
    exact allOneSide_append (A := [ofSure Sure.bunt]) (fun t ht => by
      rw [List.mem_singleton] at ht; rw [ht]; exact notLive_nil (entries_ofSure _)) O

/-! ## `+from` -/

theorem toList_setRun_nil {f : Nat → Nat} {lok : S} (h : HoonSet.toList lok = []) :
    HoonSet.toList (setRun f lok) = [] := by
  unfold setRun; rw [h]; exact toList_empty

/-- **One node of `+from`** keeps the tree clause where its label has no live key or its sure need is not
quiet (a root at a pure path stays at one, `proot_fromPath`; no look is added). -/
theorem fromSure_mean {s : GenSf Map} {axe k : Nat} {s0 s1 : Sure S} (hs : fromSure axe s0 = some s1)
    (hM : MeanSureAt s.g s.soft k s0) (hN : NotLive s k ∨ ¬ Quiet s0) : MeanSureAt s.g s.soft k s1 := by
  intro c hc hkin hh r hr
  rcases hN with hN | hN
  · exact Or.inr (hN c hc hkin hh r hr).symm
  rcases hM c hc hkin hh r hr with ⟨hn | hp, hl⟩ | h
  · exact absurd ⟨hn, hl⟩ hN
  · left
    unfold fromSure at hs
    split at hs
    · cases hs
    rw [if_neg hp.ne_none] at hs
    cases hs
    exact ⟨Or.inr (proot_fromPath hp axe), toList_setRun_nil hl⟩
  · exact Or.inr h

theorem fromEnt_fst {axe : Nat} {a b : List (Nat × Lazy S)} (h : FromEnt axe a b) : b.map Prod.fst = a.map Prod.fst := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- **`+from` keeps the within-tree clause** (track W28r) where no quiet entry is at a live key: there at most one
entry is at each live key, and `+from` keeps the labels in place (`fromL_ent`). -/
theorem oneSideIn_fromL {s : GenSf Map} {axe : Nat} {laz laz' : Lazy S} (h : fromL axe laz = some laz')
    (hW : OneSideIn s (entries laz)) (hq : ∀ p ∈ entries laz, NotLive s p.1 ∨ ¬ Quiet p.2.sure) :
    OneSideIn s (entries laz') := by
  have hf := fromEnt_fst (fromL_ent axe laz laz' h)
  intro k c hc hkin hh r hr hnd hnq
  have nl : ¬ NotLive s k := fun hn => (hn c hc hkin hh r hr).elim hnd hnq
  have P0 : (entries laz).Pairwise (fun l m => l.1 = k → m.1 = k → False) :=
    (hW k c hc hkin hh r hr hnd hnq).imp_of_mem fun {l m} hl hm hp h1 h2 =>
      (hp h1 h2).elim ((hq l hl).resolve_left (by rw [h1]; exact nl)) ((hq m hm).resolve_left (by rw [h2]; exact nl))
  have P1 : ((entries laz).map Prod.fst).Pairwise (fun a b => a = k → b = k → False) := List.pairwise_map.mpr P0
  rw [← hf] at P1
  exact (List.pairwise_map.mp P1).imp fun h h1 h2 => (h h1 h2).elim

/-- **`+from` at `MI` and `OS`** (at one state) where no quiet entry of the goal's tree is at a live key. -/
theorem mo_fromL {Γ : Type} {axe : Nat} {laz laz' : Lazy S} {th : Jmp} {R : List (Lazy S)} {γ : Γ}
    {Gs : List (GEl S Γ)} {s : GenSf Map} (h : fromL axe laz = some laz') (D : MI ((CGoalL.next laz th, R, γ) :: Gs) s)
    (O : OS ((CGoalL.next laz th, R, γ) :: Gs) s) (hq : LiveOnly (fun x => ¬ Quiet x) s (treeEs laz th.there)) :
    MI ((CGoalL.next laz' th, R, γ) :: Gs) s ∧ OS ((CGoalL.next laz' th, R, γ) :: Gs) s := by
  have Dold : ∀ p ∈ treeEs laz th.there, MeanSureAt s.g s.soft p.1 p.2.sure := fun p hp =>
    D.tree _ (List.mem_cons_self ..) p (by rw [elEs_nextF, fEs, List.flatMap_cons]; exact List.mem_append_left _ hp)
  have A := allE_fromL axe (Q := fun k s0 => MeanSureAt s.g s.soft k s0 ∧ (NotLive s k ∨ ¬ Quiet s0))
    (Q' := MeanSureAt s.g s.soft) (fun _ _ _ hs hQ => fromSure_mean hs hQ.1 hQ.2) laz laz' th.there h
    (fun p hp => ⟨Dold p hp, hq p hp⟩)
  have hlab : ∀ p ∈ elEs ((CGoalL.next laz' th, R, γ) : GEl S Γ), p.1 < s.g.bo :=
    elEs_nextLt (D.tgtLt (Nat.le_refl _)) fun l hl q hq => by
      rcases List.mem_cons.mp hl with rfl | hl
      · exact fromL_lab (Q := (· < s.g.bo)) h (D.entLt (Nat.le_refl _) _ (List.mem_cons_self ..)) q hq
      · exact D.entLt (Nat.le_refl _) l (List.mem_cons_of_mem _ hl) q hq
  refine ⟨D.top (fun p hp => ?_) hlab, ?_⟩
  · rw [elEs_nextF, fEs, List.flatMap_cons] at hp
    rcases List.mem_append.mp hp with hp | hp
    · exact A p hp
    · exact D.tree _ (List.mem_cons_self ..) p (by
        rw [elEs_nextF, fEs, List.flatMap_cons]; exact List.mem_append_right _ hp)
  · rw [os_cons, elTrees_next] at O ⊢
    have B := allE_fromL axe (Q := fun k _ => NotLive s k ∨ ∃ l0 ∈ entries laz, l0.1 = k ∧ ¬ Quiet l0.2.sure)
      (Q' := fun k _ => NotLive s k ∨ ∃ l0 ∈ entries laz, l0.1 = k ∧ ¬ Quiet l0.2.sure) (fun _ _ _ _ h => h)
      laz laz' s.g.bo h (AllE.cons.mpr ⟨Or.inl (D.notLive_fresh (Nat.le_refl _)), fun p hp =>
        (hq p (List.mem_cons_of_mem _ hp)).imp_right fun hn => ⟨p, hp, rfl, hn⟩⟩)
    exact allOneSide_replace (A := []) O (fun l hl =>
      ((AllE.cons.mp B).2 l hl).elim (fun h => Or.inr (Or.inr h)) fun ⟨l0, h0, e0, q0⟩ =>
        Or.inl ⟨l0, h0, e0, fun q => absurd q q0⟩)
      (oneSideIn_fromL h (O.2 laz (List.mem_append_left _ (List.mem_cons_self ..)))
        fun p hp => hq p (List.mem_cons_of_mem _ hp))

/-- **`hleaf` at `MI` and `OS`** (`di_leaf`'s cases): `+bomb` (`mo_bomb`), `+simple-next` and `+from`
(`mo_fromL`, from the premise at a `%next` goal: no quiet entry of its tree at a live key), `%1` at `%done`
(a fresh top), at `%pick` (`mo_pickOne`). -/
theorem mo_leaf {Γ : Type} (env : CallEnv) (sup : Option Nomm) (nm : Nomm) (goal : CGoalL S) (region : List Nat)
    (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ))
    (hn : (∃ ax, nm = Nomm.n0 ax) ∨ ∃ k, nm = Nomm.n1 k ∧ ∀ laz th, goal ≠ CGoalL.next laz th)
    (hg : GoalJ NoA goal) (s : GenSf Map) (x : NextL S) (s' : GenSf Map) (hL : LG goal s.g)
    (e : liftS (runLC env sup nm goal region) s = some (x, s')) (D : MI ((goal, R, γ) :: Gs) s)
    (O : OS ((goal, R, γ) :: Gs) s) (hx : GXl s.g.re (sarG goal))
    (hq : ∀ ax laz th, nm = Nomm.n0 ax → 2 ≤ ax → goal = CGoalL.next laz th →
      LiveOnly (fun x => ¬ Quiet x) s (treeEs laz th.there)) (hT : x.th.there < s'.g.bo) :
    MI ((x.goal, R, γ) :: Gs) s' ∧ OS ((x.goal, R, γ) :: Gs) s' := by
  rcases hn with ⟨ax, rfl⟩ | ⟨k, rfl, hk⟩
  · by_cases h0 : ax = 0
    · subst h0
      simp only [runLC, ↓reduceIte] at e
      exact mo_bomb _ goal R γ Gs s x s' e D O
    obtain ⟨g', e', rfl⟩ := liftS_some e
    simp only [runLC, if_neg h0] at e'
    obtain ⟨nex, g1, e1, e2⟩ := bind_some e'
    obtain ⟨D1, W⟩ := mi_simpleNext goal R γ Gs hg s nex ⟨g1, s.soft⟩ hL (by simp [liftS, e1]) D hx
    have O1 := os_simpleNext O W
    by_cases h1 : ax = 1
    · rw [if_pos h1, pure_apply, Option.some.injEq, Prod.mk.injEq] at e2
      obtain ⟨rfl, rfl⟩ := e2
      exact ⟨D1, O1⟩
    · rw [if_neg h1] at e2
      cases hf : fromL ax nex.laz with
      | none => simp only [hf] at e2; cases e2
      | some laz =>
        simp only [hf, pure_apply, Option.some.injEq, Prod.mk.injEq] at e2
        obtain ⟨rfl, rfl⟩ := e2
        refine mo_fromL hf D1 O1 fun p hp => ?_
        rcases W.2.2 with hgx | ⟨hE, hth⟩
        · exact (hq ax nex.laz nex.th rfl (by omega) hgx p hp).imp_left fun h => h.mono W.1 (.of_eq W.2.1)
        · rw [treeEs, hE, hth, List.mem_singleton] at hp
          subst hp
          exact Or.inl ((D.notLive_fresh (Nat.le_refl _)).mono W.1 (.of_eq W.2.1))
  · cases goal with
    | next laz th => exact absurd rfl (hk laz th)
    | done =>
      obtain ⟨g', e', rfl⟩ := liftS_some e
      have hnc := nc_runLC_n1 (Map := Map) env sup k (CGoalL.done : CGoalL S) region hk
      have T := hnc.tg s.g x g' D.lab e'
      have F := hnc.fnj s.g x g' D.lab e'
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
      have hN : ∀ t ∈ [ofSure (Sure.bunt : Sure S)], entries t = [] := fun t ht => by
        rw [List.mem_singleton] at ht; rw [ht]; exact entries_ofSure _
      exact ⟨mi_freshTop (N := []) D T F.2.1 hT hN, os_freshTop (N := []) O T rfl hN⟩
    | pick y n =>
      by_cases hk0 : k = A 0
      · obtain ⟨g', e', rfl⟩ := liftS_some e
        simp only [runLC, if_pos hk0, pure_apply, Option.some.injEq, Prod.mk.injEq] at e'
        obtain ⟨rfl, rfl⟩ := e'
        exact mo_pickOne (Or.inl rfl) hT D O
      by_cases hk1 : k = A 1
      · obtain ⟨g', e', rfl⟩ := liftS_some e
        simp only [runLC, if_neg hk0, if_pos hk1, pure_apply, Option.some.injEq, Prod.mk.injEq] at e'
        obtain ⟨rfl, rfl⟩ := e'
        exact mo_pickOne (Or.inr rfl) hT D O
      · simp only [runLC, if_neg hk0, if_neg hk1] at e
        exact mo_bomb _ _ R γ Gs s x s' e D O

/-! ## `+into` -/

/-- **`hinto` at `MI` and `OS`** where no entry of the goal's tree is at a live key (W28m's `IntoQuiet`): the
two halves' entries are at the old entries' labels (`allE_walkLoop` at a label clause), their roots and the
riders' at the fresh hop. -/
theorem mo_into {Γ : Type} (nex : NextL S) (axe : Nat) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ))
    (hn : NoA nex.th) (s : GenSf Map) (x : Lazy S × Lazy S × Nat) (s' : GenSf Map)
    (e : liftS (intoL nex axe) s = some (x, s')) (D : MI ((nex.goal, R, γ) :: Gs) s) (O : OS ((nex.goal, R, γ) :: Gs) s)
    (hq : LiveOnly (fun _ => False) s (entries nex.laz)) (hlt : x.2.2 < s'.g.bo) :
    MI ((CGoalL.next x.2.1 (jmp0 x.2.2), x.1 :: R, γ) :: Gs) s' ∧
      OS ((CGoalL.next x.2.1 (jmp0 x.2.2), x.1 :: R, γ) :: Gs) s' := by
  obtain ⟨g', e', rfl⟩ := liftS_some e
  have F := (nc_intoL nex axe hn).fnj s.g x g' D.lab e'
  have T := (nc_intoL nex axe hn).tg s.g x g' D.lab e'
  have e0 := e'
  unfold intoL at e0
  obtain ⟨o, g1, e1, e0⟩ := bind_some e0
  obtain ⟨⟨dd, rr⟩, g2, e2, e0⟩ := bind_some e0
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e0
  obtain ⟨rfl, rfl⟩ := e0
  obtain ⟨rfl, -⟩ := emit_lab e1
  have hK : WalkKeeps (Map := Map) (intoSure (S := S) axe) (fun _ _ => True) (fun _ k _ => NotLive s k) :=
    ⟨fun _ => trivial, fun _ _ => trivial, fun _ _ _ h => h, fun _ _ _ _ _ _ _ h => ⟨trivial, h, h⟩⟩
  obtain ⟨-, A⟩ := allE_walkLoop (walk2_into axe) hK nex.laz s.g.bo g1 g2 (dd, rr) e2
    (AllE.cons.mpr ⟨D.notLive_fresh (Nat.le_refl _), fun p hp => (hq p hp).resolve_right id⟩)
  have hd : ∀ p ∈ entries dd, NotLive s p.1 := fun p hp => A p (List.mem_append_left _ (List.mem_cons_of_mem _ hp))
  have hr : ∀ p ∈ entries rr, NotLive s p.1 := fun p hp => A p (List.mem_append_right _ (List.mem_cons_of_mem _ hp))
  have IL := intoL_lab (Q := (· < g2.bo)) e' (MI.entLt (laz := nex.laz) (th := nex.th) D F.1 _ (List.mem_cons_self ..))
  refine ⟨D.frame T F.2.1 F.1 fun e1 he1 p hp => ?_, ?_⟩
  · rcases List.mem_cons.mp he1 with rfl | he1
    · rw [elEs_nextF, fEs] at hp
      obtain ⟨l, hl, hpl⟩ := List.mem_flatMap.mp hp
      rw [treeEs, List.mem_cons] at hpl
      rcases hpl with rfl | hpe
      · exact Or.inr ⟨hlt, Or.inr (D.fresh (Nat.le_refl _) _)⟩
      · rcases List.mem_cons.mp hl with rfl | hl
        · exact Or.inr ⟨IL.2 p hpe, Or.inr (notLive_mean (hr p hpe) T _)⟩
        rcases List.mem_cons.mp hl with rfl | hl
        · exact Or.inr ⟨IL.1 p hpe, Or.inr (notLive_mean (hd p hpe) T _)⟩
        · exact Or.inl ⟨_, List.mem_cons_self .., by
            rw [show nex.goal = CGoalL.next nex.laz nex.th from rfl, elEs_nextF, fEs]
            exact List.mem_flatMap.mpr ⟨l, List.mem_cons_of_mem _ hl, List.mem_cons_of_mem _ hpe⟩⟩
    · exact Or.inl ⟨e1, List.mem_cons_of_mem _ he1, hp⟩
  · rw [os_cons] at O ⊢
    rw [elTrees_next]
    show AllOneSide _ ([rr, dd] ++ (R ++ Gs.flatMap elTrees))
    refine allOneSide_append (fun t ht l hl => ?_) (allOneSide_grow (allOneSide_sublist O ?_) (.refl _) T.ops)
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
      rcases ht with rfl | rfl
      · exact (hr l hl).mono T (.refl _)
      · exact (hd l hl).mono T (.refl _)
    · simp only [NextL.goal, elTrees, gLaz, List.singleton_append, List.cons_append]
      exact List.sublist_cons_self _ _

/-! ## `+fork` and `+fork-sure` -/

/-- **The three elements `+fork` and `+fork-sure` push, at `MI` and `OS`**: two kids whose roots and entries
are at labels from the old `bo` on (no live key there, `MI.klt`), with no rider, and the bunt goal at the old
target carrying the riders; any step that keeps what `MI` reads.  (W28o's worry, that `OS` needs the two
kids one-sided at live keys, does not arise: every kid entry is at a fresh label, `rg_forkL`.) -/
theorem mo_forkTop {Γ : Type} {laz : Lazy S} {th : Jmp} {R : List (Lazy S)} {γ : Γ} {Gs : List (GEl S Γ)}
    {s : GenSf Map} {g' : Comp.Gen Map} (D : MI ((CGoalL.next laz th, R, γ) :: Gs) s)
    (O : OS ((CGoalL.next laz th, R, γ) :: Gs) s) (hk : TieKeep s.g g') (hl : LabLt g') (hbo : s.g.bo ≤ g'.bo)
    {a b : NextL S} (ha : s.g.bo ≤ a.th.there) (hb : s.g.bo ≤ b.th.there)
    (hea : ∀ p ∈ entries a.laz, s.g.bo ≤ p.1) (heb : ∀ p ∈ entries b.laz, s.g.bo ≤ p.1)
    (hla : ∀ p ∈ treeEs a.laz a.th.there, p.1 < g'.bo) (hlb : ∀ p ∈ treeEs b.laz b.th.there, p.1 < g'.bo) :
    MI ((a.goal, [], γ) :: (b.goal, [], γ) :: (CGoalL.next (ofSure Sure.bunt) th, R, γ) :: Gs) ⟨g', s.soft⟩ ∧
      OS ((a.goal, [], γ) :: (b.goal, [], γ) :: (CGoalL.next (ofSure Sure.bunt) th, R, γ) :: Gs) ⟨g', s.soft⟩ := by
  have kid : ∀ c : NextL S, s.g.bo ≤ c.th.there → (∀ p ∈ entries c.laz, s.g.bo ≤ p.1) → ∀ p ∈ elEs ((c.goal, [], γ) : GEl S Γ),
      MeanSureAt g' s.soft p.1 p.2.sure := fun c hc he p hp => by
    have hp' : p ∈ treeEs c.laz c.th.there := by simpa [elEs, NextL.goal, gTree] using hp
    rw [treeEs, List.mem_cons] at hp'
    rcases hp' with rfl | hpe
    · exact D.fresh hc _
    · exact D.fresh (he p hpe) _
  refine ⟨D.frame hk hl hbo fun e1 he1 p hp => ?_, ?_⟩
  · simp only [List.mem_cons] at he1
    rcases he1 with rfl | rfl | rfl | he1
    · exact Or.inr ⟨hla p (by simpa [elEs, NextL.goal, gTree] using hp), Or.inr (kid a ha hea p hp)⟩
    · exact Or.inr ⟨hlb p (by simpa [elEs, NextL.goal, gTree] using hp), Or.inr (kid b hb heb p hp)⟩
    · rw [elEs_nextF, fEs] at hp
      obtain ⟨l, hl', hpl⟩ := List.mem_flatMap.mp hp
      rcases List.mem_cons.mp hl' with rfl | hl'
      · exact Or.inr ⟨(treeEs_bunt hpl).1 ▸ D.tgtLt hbo, Or.inl (treeEs_bunt hpl).2⟩
      · exact Or.inl ⟨_, List.mem_cons_self .., by
          rw [elEs_nextF, fEs]; exact List.mem_flatMap.mpr ⟨l, List.mem_cons_of_mem _ hl', hpl⟩⟩
    · exact Or.inl ⟨e1, List.mem_cons_of_mem _ he1, hp⟩
  · have nl : ∀ k, s.g.bo ≤ k → NotLive (⟨g', s.soft⟩ : GenSf Map) k := fun k h c hc _ hh =>
      absurd (D.klt k c hc hh) (Nat.not_lt.mpr h)
    unfold OS at O ⊢
    show AllOneSide _ ([a.laz, b.laz, ofSure Sure.bunt] ++ (R ++ Gs.flatMap elTrees))
    refine allOneSide_append (fun t ht l hl => ?_) (allOneSide_grow (allOneSide_sublist O ?_) (.refl _) hk.ops)
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact nl _ (hea l hl)
      · exact nl _ (heb l hl)
      · rw [entries_ofSure] at hl; cases hl
    · rw [List.flatMap_cons, elTrees_next]; exact List.sublist_cons_self _ _

/-- **`hfork` at `MI` and `OS`** where `+fork` keeps what `MI` reads (`TieKeep`: a fact of the state step
alone, not of the trees): `rg_forkL` (from `DI`) puts the kids at `bo`, `bo + 1` and their entries from
`bo + 2` on, and gives `RG` (so `LabLt`) and `bo` up after the step. -/
theorem mo_fork {Γ : Type} (nex : NextL S) (rc : Nat) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ))
    (s : GenSf Map) (x : NextL S × NextL S) (s' : GenSf Map) (hL : LL nex.laz s.g)
    (e : liftS (forkL nex rc) s = some (x, s')) (Di : DI ((nex.goal, R, γ) :: Gs) s)
    (D : MI ((nex.goal, R, γ) :: Gs) s) (O : OS ((nex.goal, R, γ) :: Gs) s) (hT : TieKeep s.g s'.g)
    (hT1 : x.1.th.there < s'.g.bo) (hT2 : x.2.th.there < s'.g.bo) :
    MI ((x.1.goal, [], γ) :: (x.2.goal, [], γ) :: (CGoalL.next (ofSure Sure.bunt) nex.th, R, γ) :: Gs) s' ∧
      OS ((x.1.goal, [], γ) :: (x.2.goal, [], γ) :: (CGoalL.next (ofSure Sure.bunt) nex.th, R, γ) :: Gs) s' := by
  obtain ⟨g', e', rfl⟩ := liftS_some e
  obtain ⟨RG', Fr', h1, h2, -, -, -, hlab⟩ := rg_forkL nex rc Di.rg (Di.fit _ (List.mem_cons_self ..) nex.laz nex.th rfl)
    (fun y hy => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy; exact hL.2 p hp) e'
  exact mo_forkTop D O hT RG'.lab Fr'.bo (by rw [h1]; exact Nat.le_refl _) (by rw [h2]; exact Nat.le_succ _)
    (fun p hp => by have := hlab p.1 (Or.inl (List.mem_map.mpr ⟨p, hp, rfl⟩)); omega)
    (fun p hp => by have := hlab p.1 (Or.inr (List.mem_map.mpr ⟨p, hp, rfl⟩)); omega)
    (fun p hp => by
      rw [treeEs, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact hT1
      · exact (hlab p.1 (Or.inl (List.mem_map.mpr ⟨p, hp, rfl⟩))).2)
    (fun p hp => by
      rw [treeEs, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact hT2
      · exact (hlab p.1 (Or.inr (List.mem_map.mpr ⟨p, hp, rfl⟩))).2)

/-- **`hforkSure` at `MI` and `OS`** where `+fork-sure` (with its two `oo`) keeps what `MI` reads, `LabLt` and
`bo` up (a fact of the state step alone): the kids are sure needs at `bo`, `bo + 1`. -/
theorem mo_forkSure {Γ : Type} (laz : Lazy S) (th : Jmp) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ))
    (s : GenSf Map) (x : (Nat × Nat) × (Sure S × Sure S)) (s' : GenSf Map)
    (e : forkSureO (fun m => liftS m) laz.sure th.there s = some (x, s'))
    (D : MI ((CGoalL.next laz th, R, γ) :: Gs) s) (O : OS ((CGoalL.next laz th, R, γ) :: Gs) s)
    (hK : TieKeep s.g s'.g ∧ LabLt s'.g ∧ s.g.bo ≤ s'.g.bo) (hT1 : x.1.1 < s'.g.bo) (hT2 : x.1.2 < s'.g.bo) :
    MI ((CGoalL.next (ofSure x.2.1) (jmp0 x.1.1), [], γ) :: (CGoalL.next (ofSure x.2.2) (jmp0 x.1.2), [], γ) ::
        (CGoalL.next (ofSure Sure.bunt) th, R, γ) :: Gs) s' ∧
      OS ((CGoalL.next (ofSure x.2.1) (jmp0 x.1.1), [], γ) :: (CGoalL.next (ofSure x.2.2) (jmp0 x.1.2), [], γ) ::
        (CGoalL.next (ofSure Sure.bunt) th, R, γ) :: Gs) s' := by
  unfold forkSureO at e
  obtain ⟨o0, s1, e1, e⟩ := stateT_bind_some e
  obtain ⟨o1, s2, e2, e⟩ := stateT_bind_some e
  obtain ⟨p, s3, e3, e⟩ := stateT_bind_some e
  simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  obtain ⟨g1, e1', rfl⟩ := liftS_some e1
  obtain ⟨g2, e2', rfl⟩ := liftS_some e2
  obtain ⟨g3, e3', rfl⟩ := liftS_some e3
  simp only [oo, Option.some.injEq, Prod.mk.injEq] at e1' e2'
  obtain ⟨rfl, rfl⟩ := e1'
  obtain ⟨rfl, rfl⟩ := e2'
  exact mo_forkTop (a := ⟨ofSure p.1, jmp0 s.g.bo⟩) (b := ⟨ofSure p.2, jmp0 (s.g.bo + 1)⟩) D O hK.1 hK.2.1 hK.2.2
    (Nat.le_refl _) (Nat.le_succ _) (fun q hq => by rw [entries_ofSure] at hq; cases hq)
    (fun q hq => by rw [entries_ofSure] at hq; cases hq)
    (fun q hq => by simp only [treeEs, entries_ofSure, List.mem_singleton] at hq; subst hq; exact hT1)
    (fun q hq => by simp only [treeEs, entries_ofSure, List.mem_singleton] at hq; subst hq; exact hT2)

/-! ## The joins: `+sect` and the hop join of `%6` -/

/-- **Two kids merged into one rider** (`+sect`, the hop join): no two trees of `a :: b :: L` meet at a live key
unless one side is quiet, and every entry of `t` is one of `a`'s or `b`'s or at a label with no live key. -/
theorem copyOneSide_merge {s : GenSf Map} {a b t : Lazy S} {L : List (Lazy S)} (h : CopyOneSide s (a :: b :: L))
    (hv : ∀ l ∈ entries t, l ∈ entries a ∨ l ∈ entries b ∨ NotLive s l.1) : CopyOneSide s (t :: L) := by
  intro k c hc hkin hh r hr hnd hnq
  obtain ⟨Pa, P'⟩ := List.pairwise_cons.mp (h k c hc hkin hh r hr hnd hnq)
  obtain ⟨Pb, PL⟩ := List.pairwise_cons.mp P'
  refine List.pairwise_cons.mpr ⟨fun m hm l hl x hx hlk hxk => ?_, PL⟩
  rcases hv l hl with h1 | h1 | h1
  · exact Pa m (List.mem_cons_of_mem _ hm) l h1 x hx hlk hxk
  · exact Pb m hm l h1 x hx hlk hxk
  · exact (h1 c (by rw [hlk]; exact hc) hkin (by rw [hlk]; exact hh) r hr).elim (fun d => absurd d hnd)
      fun q => absurd q hnq

/-- **The join of two kids at `MI` and `OS`**: the kids' elements (no rider) and the element below them become
one `%pick` element at the fresh `y`, `n`, whose rider is the fork of the kids' trees there and which carries
the old riders; the old goal's tree is dropped; any step that keeps what `MI` reads. -/
theorem mo_joinTop {Γ : Type} {l0 l1 : Lazy S} {th0 th1 : Jmp} {G : CGoalL S} {γ0 γ1 : Γ} {R : List (Lazy S)} {γ : Γ}
    {Gs : List (GEl S Γ)} {s : GenSf Map} {g' : Comp.Gen Map}
    (D : MI ((CGoalL.next l0 th0, [], γ0) :: (CGoalL.next l1 th1, [], γ1) :: (G, R, γ) :: Gs) s)
    (O : OS ((CGoalL.next l0 th0, [], γ0) :: (CGoalL.next l1 th1, [], γ1) :: (G, R, γ) :: Gs) s)
    (hk : TieKeep s.g g') (hl : LabLt g') (hbo : s.g.bo ≤ g'.bo) {y n : Nat} (hy : s.g.bo ≤ y) (hn : s.g.bo ≤ n)
    (hy' : y < g'.bo) (hn' : n < g'.bo) :
    MI ((CGoalL.pick (jmp0 y) (jmp0 n), mk Sure.bunt [((y, l0), (n, l1))] [] :: R, γ) :: Gs) ⟨g', s.soft⟩ ∧
      OS ((CGoalL.pick (jmp0 y) (jmp0 n), mk Sure.bunt [((y, l0), (n, l1))] [] :: R, γ) :: Gs) ⟨g', s.soft⟩ := by
  have kid0 : ∀ p ∈ entries l0, p ∈ elEs ((CGoalL.next l0 th0, [], γ0) : GEl S Γ) := fun p hp => by
    rw [elEs_nextF, fEs]; exact List.mem_flatMap.mpr ⟨l0, List.mem_singleton_self _, List.mem_cons_of_mem _ hp⟩
  have kid1 : ∀ p ∈ entries l1, p ∈ elEs ((CGoalL.next l1 th1, [], γ1) : GEl S Γ) := fun p hp => by
    rw [elEs_nextF, fEs]; exact List.mem_flatMap.mpr ⟨l1, List.mem_singleton_self _, List.mem_cons_of_mem _ hp⟩
  have hent : ∀ p ∈ entries (mk Sure.bunt [((y, l0), (n, l1))] [] : Lazy S),
      p = (y, l0) ∨ p ∈ entries l0 ∨ p = (n, l1) ∨ p ∈ entries l1 := fun p hp => by
    simp only [entries, bondEntries, forkEntries, List.nil_append, List.append_nil, List.mem_append,
      List.mem_cons] at hp
    rcases hp with (h | h) | (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  have hrid : ∀ (r : Lazy S) (p : Nat × Lazy S), p ∈ riderEs (CGoalL.pick (jmp0 y) (jmp0 n)) r →
      p.1 = y ∨ p.1 = n ∨ p ∈ entries r := fun r p hp => by
    unfold riderEs at hp
    rcases List.mem_append.mp hp with hp | hp
    · simp only [gTgts, jmp0, List.map_cons, List.map_nil, List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr hp)
  refine ⟨D.frame hk hl hbo fun e1 he1 p hp => ?_, ?_⟩
  · rcases List.mem_cons.mp he1 with rfl | he1
    · unfold elEs at hp
      rcases List.mem_append.mp hp with hp | hp
      · simp [gTree] at hp
      obtain ⟨r, hr, hpr⟩ := List.mem_flatMap.mp hp
      rcases hrid r p hpr with h | h | hpe
      · exact Or.inr ⟨h ▸ hy', Or.inr (D.fresh (h ▸ hy) _)⟩
      · exact Or.inr ⟨h ▸ hn', Or.inr (D.fresh (h ▸ hn) _)⟩
      rcases List.mem_cons.mp hr with rfl | hr
      · rcases hent p hpe with rfl | h | rfl | h
        · exact Or.inr ⟨hy', Or.inr (D.fresh hy _)⟩
        · exact Or.inl ⟨_, List.mem_cons_self .., kid0 p h⟩
        · exact Or.inr ⟨hn', Or.inr (D.fresh hn _)⟩
        · exact Or.inl ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), kid1 p h⟩
      · exact Or.inl ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), by
          unfold elEs; exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, hr, List.mem_append_right _ hpe⟩)⟩
    · exact Or.inl ⟨e1, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he1)), hp⟩
  · unfold OS at O ⊢
    have O1 : AllOneSide s (l0 :: l1 :: (R ++ Gs.flatMap elTrees)) := allOneSide_sublist O (by
      simp only [List.flatMap_cons, elTrees, gLaz, List.append_assoc, List.nil_append, List.cons_append,
        List.singleton_append, List.append_nil]
      exact ((List.sublist_append_right (gLaz G) _).cons_cons l1).cons_cons l0)
    have M := copyOneSide_merge (t := mk Sure.bunt [((y, l0), (n, l1))] []) O1.1 fun l hl => by
      rcases hent l hl with rfl | h | rfl | h
      · exact Or.inr (Or.inr (D.notLive_fresh hy))
      · exact Or.inl h
      · exact Or.inr (Or.inr (D.notLive_fresh hn))
      · exact Or.inr (Or.inl h)
    have hE : entries (mk (Sure.bunt : Sure S) [((y, l0), (n, l1))] []) =
        ((y, l0) :: entries l0) ++ ((n, l1) :: entries l1) := by
      simp [entries, bondEntries, forkEntries]
    have W : OneSideIn s (entries (mk (Sure.bunt : Sure S) [((y, l0), (n, l1))] [])) := by
      rw [hE]
      intro k c hc hkin hh r hr hnd hnq
      have nk : ∀ {j}, s.g.bo ≤ j → j ≠ k := fun hj e =>
        ((D.notLive_fresh hj) c (by rw [e]; exact hc) hkin (by rw [e]; exact hh) r hr).elim hnd hnq
      have P := (List.pairwise_cons.mp (O1.1 k c hc hkin hh r hr hnd hnq)).1 l1 (List.mem_cons_self ..)
      refine List.pairwise_append.mpr ⟨oneSideIn_cons (D.notLive_fresh hy) (O1.2 l0 (List.mem_cons_self ..))
        k c hc hkin hh r hr hnd hnq, oneSideIn_cons (D.notLive_fresh hn)
          (O1.2 l1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))) k c hc hkin hh r hr hnd hnq,
        fun a ha b hb hak hbk => ?_⟩
      rcases List.mem_cons.mp ha with rfl | ha
      · exact absurd hak (nk hy)
      rcases List.mem_cons.mp hb with rfl | hb
      · exact absurd hbk (nk hn)
      exact P a ha b hb hak hbk
    show AllOneSide _ (mk Sure.bunt [((y, l0), (n, l1))] [] :: (R ++ Gs.flatMap elTrees))
    exact allOneSide_grow ⟨M, fun t ht => (List.mem_cons.mp ht).elim (fun h => h ▸ W)
      fun ht => O1.2 t (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))⟩ (.refl _) hk.ops

/-- **The hop join of `%6` at `MI` and `OS`** (`hhopJoin`, no premise): two hop blocks at `bo` and `bo + 1`. -/
theorem mo_hopJoin {Γ : Type} (b0 b : Blob) (l0 l1 : Lazy S) (th0 th1 : Jmp) (G : CGoalL S) (γ0 γ1 : Γ)
    (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (s : GenSf Map) (y : Nat) (s1 : GenSf Map) (n : Nat)
    (s' : GenSf Map) (e0 : liftS (emit b0 : CM Map Nat) s = some (y, s1)) (e1 : liftS (emit b : CM Map Nat) s1 = some (n, s'))
    (D : MI ((CGoalL.next l0 th0, [], γ0) :: (CGoalL.next l1 th1, [], γ1) :: (G, R, γ) :: Gs) s)
    (O : OS ((CGoalL.next l0 th0, [], γ0) :: (CGoalL.next l1 th1, [], γ1) :: (G, R, γ) :: Gs) s) :
    MI ((CGoalL.pick (jmp0 y) (jmp0 n), mk Sure.bunt [((y, l0), (n, l1))] [] :: R, γ) :: Gs) s' ∧
      OS ((CGoalL.pick (jmp0 y) (jmp0 n), mk Sure.bunt [((y, l0), (n, l1))] [] :: R, γ) :: Gs) s' := by
  obtain ⟨g1, e0', rfl⟩ := liftS_some e0
  obtain ⟨g2, e1', rfl⟩ := liftS_some e1
  obtain ⟨T1, L1, B1⟩ := tieKeep_emit_lab e0' D.lab
  obtain ⟨T2, L2, B2⟩ := tieKeep_emit_lab e1' L1
  have Y := emit_lt e0'
  have N := emit_lt e1'
  obtain ⟨rfl, -⟩ := emit_lab e0'
  obtain ⟨rfl, -⟩ := emit_lab e1'
  exact mo_joinTop D O (T1.trans T2) L2 (Nat.le_trans B1 B2) (Nat.le_refl _) B1 (Nat.lt_of_lt_of_le Y B2) N

/-- **`hsect` at `MI` and `OS`** where `+sect` keeps what `MI` reads, `LabLt` and `bo` up (a fact of the state
step alone): its two hop blocks are at `bo` and `bo + 1`, its rider the fork of the kids' trees there. -/
theorem mo_sect {Γ : Type} (nex0 nex1 : NextL S) (o0 o1 : Nat) (rb : List Nat) (cb cw : Map (Nat × List Nat)) (th : Jmp)
    (γ0 γ1 : Γ) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (s : GenSf Map) (t : Lazy S × Nat × Nat) (s' : GenSf Map)
    (e : liftS (sect nex0 nex1 o0 o1 rb cb cw) s = some (t, s'))
    (D : MI ((nex0.goal, [], γ0) :: (nex1.goal, [], γ1) :: (CGoalL.next (ofSure Sure.bunt) th, R, γ) :: Gs) s)
    (O : OS ((nex0.goal, [], γ0) :: (nex1.goal, [], γ1) :: (CGoalL.next (ofSure Sure.bunt) th, R, γ) :: Gs) s)
    (hK : TieKeep s.g s'.g ∧ LabLt s'.g ∧ s.g.bo ≤ s'.g.bo) (hyn : t.2.1 < s'.g.bo ∧ t.2.2 < s'.g.bo) :
    MI ((CGoalL.pick (jmp0 t.2.1) (jmp0 t.2.2), t.1 :: R, γ) :: Gs) s' ∧
      OS ((CGoalL.pick (jmp0 t.2.1) (jmp0 t.2.2), t.1 :: R, γ) :: Gs) s' := by
  obtain ⟨g', e', rfl⟩ := liftS_some e
  unfold sect at e'
  split at e'
  · exact absurd e' (by simp)
  obtain ⟨o0b, g1, h1, e'⟩ := bind_some e'
  obtain ⟨o1b, g2, h2, e'⟩ := bind_some e'
  obtain ⟨_, g3, -, e'⟩ := bind_some e'
  obtain ⟨_, g4, -, e'⟩ := bind_some e'
  obtain ⟨_, g5, -, e'⟩ := bind_some e'
  have key : ∀ g6 : Comp.Gen Map, (if nex0.th.args ≠ [] then (fun _ => Option.none) else
      if nex1.th.args ≠ [] then (fun _ => Option.none) else
        (pure (mk Sure.bunt [((o0b, nex0.laz), (o1b, nex1.laz))] [], o0b, o1b) : CM Map (Lazy S × Nat × Nat))) g6 =
        some (t, g') → t = (mk Sure.bunt [((o0b, nex0.laz), (o1b, nex1.laz))] [], o0b, o1b) := by
    intro g6 h
    split at h
    · cases h
    split at h
    · cases h
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    exact h.1.symm
  have ht : t = (mk Sure.bunt [((o0b, nex0.laz), (o1b, nex1.laz))] [], o0b, o1b) := by
    dsimp only at e'
    split at e'
    · exact key _ e'
    · obtain ⟨_, g6, -, e'⟩ := bind_some e'
      exact key _ e'
  subst ht
  obtain ⟨-, -, B1⟩ := tieKeep_emit_lab h1 D.lab
  obtain ⟨rfl, -⟩ := emit_lab h1
  obtain ⟨rfl, -⟩ := emit_lab h2
  exact mo_joinTop (l0 := nex0.laz) (th0 := nex0.th) (l1 := nex1.laz) (th1 := nex1.th) D O hK.1 hK.2.1 hK.2.2
    (Nat.le_refl _) B1 hyn.1 hyn.2

/-! ## `+split` and `+leap` at `OS` (track W28q) -/

/-- **`hsplit` at `OS`, from a state with no drop** (track W28q): `copyOneSide_cut` at the walk's trace
(`trace_walkLoop` at `walkKeeps_split`); per node at a live key one half is quiet (`splitSure_root`; or `con`
defines the root, and the key is no longer live) and a quiet node makes quiet halves (`splitSure_quiet`).
Two nodes are two entries of the goal's tree, apart by the within-tree clause `hW`. -/
theorem os_split {Γ : Type} (nex : NextL S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (hn : NoA nex.th)
    (s : GenSf Map) (x : Lazy S × Lazy S × Nat) (s' : GenSf Map) (hd : s.g.drop = false)
    (e : liftS (splitL nex) s = some (x, s')) (D : MI ((nex.goal, R, γ) :: Gs) s)
    (O : OS ((nex.goal, R, γ) :: Gs) s) : OS ((CGoalL.next x.1 (jmp0 x.2.2), x.2.1 :: R, γ) :: Gs) s' := by
  obtain ⟨g', e', rfl⟩ := liftS_some e
  have T := (nc_splitL nex hn).tg s.g x g' D.lab e'
  obtain ⟨g1, hbo, e2, hin⟩ := mi_splitIn hn hd e' D
  rcases x with ⟨hh, tt, o⟩
  dsimp only at hbo e2 ⊢
  subst hbo
  obtain ⟨-, W⟩ := trace_walkLoop walk2_split (walkKeeps_split s.soft) nex.laz s.g.bo g1 g' (hh, tt) e2 hin
  dsimp only at W
  have hO : AllOneSide s (nex.laz :: (R ++ Gs.flatMap elTrees)) := by
    rw [os_cons] at O; simpa [elTrees, gLaz, show nex.goal = CGoalL.next nex.laz nex.th from rfl] using O
  rw [os_cons]
  show AllOneSide ⟨g', s.soft⟩ (hh :: tt :: (R ++ Gs.flatMap elTrees))
  have KS := walkKeeps_split (S := S) (Map := Map) s.soft
  have hdom : ∀ u : WNode S, u.Ran splitSure SplitK (SplitQ s.soft) g1 g' → Quiet u.src → Quiet u.sh ∧ Quiet u.st :=
    fun u ⟨_, _, _, q, en, _⟩ => splitSure_quiet q.1 en
  have hnode : ∀ k c, HoonMap.get s.soft k = some c → c.kin = 2 → c.head ≠ k → ∀ r, NRoot c.ned r →
      ¬ OpDefd g'.blocks r → r ∉ reqRegsC c → ∀ u : WNode S, u.Ran splitSure SplitK (SplitQ s.soft) g1 g' →
      u.lab = k → Quiet u.sh ∨ Quiet u.st := by
    intro k c hc hkin hhk r hr hnd hnq u ⟨u1, u2, _, q, en, k2⟩ hl
    have Kn := (KS.node _ _ _ _ _ _ en q).1
    have L2 := (Kn.1 q.2.1).2
    rcases q.2.2 c (by rw [hl]; exact hc) hkin (by rw [hl]; exact hhk) r hr with hs | hs | hs
    · rcases splitSure_root q.1 en hs with h2 | h2
      · exact h2.2.2
      · exact absurd ((k2.1 L2).1.ops r h2) hnd
    · exact absurd hs hnq
    · exact absurd ((k2.1 L2).1.ops r ((Kn.1 q.2.1).1.ops r hs)) hnd
  have K := copyOneSide_cut (s := s) (s' := ⟨g', s.soft⟩) rfl T.ops W hO.1 (hO.2 _ (List.mem_cons_self ..))
    fun k c hc hkin hhk r hr hnd hnq =>
    ⟨fun h => absurd (D.klt k c hc hhk) (by rw [h]; exact Nat.lt_irrefl _),
     fun u hu _ hl => ⟨hdom u hu, hnode k c hc hkin hhk r hr hnd hnq u hu hl⟩⟩
  exact ⟨K.1, fun t ht => by
    rcases List.mem_cons.mp ht with rfl | ht
    · exact K.2.1
    rcases List.mem_cons.mp ht with rfl | ht
    · exact K.2.2
    · exact oneSideIn_grow (hO.2 t (List.mem_cons_of_mem _ ht)) (.refl _) T.ops⟩

/-- **`+leap`'s loop at `OS`** (track W28q): each cut of `+lazy-leap` (`copyOneSide_cut` at `trace_lazyLeap`;
per node at a live key one part is quiet, `sureRoot_lzS`, and a quiet node makes quiet parts, `lzS_quiet`)
keeps the within-tree clause of the label tree it cuts next and makes the part a tree apart from the others;
the rest is the last label tree with the root's sure need. -/
theorem os_leapLoop {s : GenSf Map} (hk : ∀ k c, HoonMap.get s.soft k = some c → c.head ≠ k → k < s.g.bo)
    (sur : Sure S) (Rest : List (Lazy S)) :
    ∀ (pas : List (Nat × Nat)) (lab : Lazy S) (bys : List (Lazy S)) (rest : Lazy S) (bys' : List (Lazy S)),
      leapLoop sur pas lab bys = some (some (rest, bys')) → OneSideIn s (entries lab) →
      AllE (MeanSureAt s.g s.soft) (entries lab) → CopyOneSide s (lab :: (bys ++ Rest)) →
      (∀ t ∈ bys, OneSideIn s (entries t)) →
      CopyOneSide s (rest :: (bys' ++ Rest)) ∧ OneSideIn s (entries rest) ∧ ∀ t ∈ bys', OneSideIn s (entries t)
  | [], lab, bys, rest, bys', h, hW, hM, hC, hB => by
    simp only [leapLoop] at h
    split at h
    · cases h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨copyOneSide_replace (A := []) hC fun l hl =>
        Or.inl ⟨l, by rw [entries_parts] at hl ⊢; exact hl, rfl, id⟩, by rw [entries_parts] at hW ⊢; exact hW, hB⟩
  | (pa, sa) :: ps, lab, bys, rest, bys', h, hW, hM, hC, hB => by
    simp only [leapLoop] at h
    obtain ⟨⟨b, r⟩, hbr, h⟩ := Option.bind_eq_some_iff.mp h
    try dsimp only at h
    split at h
    · exact os_leapLoop hk sur Rest ps lab bys rest bys' h hW hM hC hB
    · have fresh : ∀ sur' : Sure S, MeanSureAt s.g s.soft s.g.bo sur' := fun _ c hc _ hh =>
        absurd (hk _ c hc hh) (Nat.lt_irrefl _)
      have E := AllE.append.mp (allE_lazyLeap leapKeeps_mean lab b r s.g.bo hbr (AllE.cons.mpr ⟨fresh _, hM⟩))
      have K := copyOneSide_cut (s := s) (s' := s) rfl (fun _ d => d) (trace_lazyLeap pa sa lab b r s.g.bo hbr) hC hW
        fun k c hc hkin hhk r0 hr hnd hnq => ⟨fun e => absurd (hk k c hc hhk) (by rw [e]; exact Nat.lt_irrefl _),
          fun u ⟨cut, hcu, hsu⟩ hm hl => ⟨lzS_quiet hcu hsu, by
            rcases allE_labSure hM hm c (by rw [hl]; exact hc) hkin (by rw [hl]; exact hhk) r0 hr with hs | hs | hs
            · exact (sureRoot_lzS hcu hsu hs).2.2
            · exact absurd hs hnq
            · exact absurd hs hnd⟩⟩
      exact os_leapLoop hk sur Rest ps r (b :: bys) rest bys' h K.2.2
        (fun e he => E.2 e (List.mem_cons_of_mem _ he)) (copyOneSide_perm K.1 (List.Perm.swap r b _))
        fun t ht => (List.mem_cons.mp ht).elim (fun h => h ▸ K.2.1) (hB t)

/-- **`hleap` at `OS`** (track W28q; was the premise `hleapO`): the rest and the parts, from the goal's tree by
`+leap`'s loop (`os_leapLoop`), where its entries are apart within the tree (`hW`). -/
theorem os_leap {Γ : Type} (laz rest : Lazy S) (q r : Nomm) (bys : List (Lazy S)) (th : Jmp) (R : List (Lazy S))
    (γ : Γ) (Gs : List (GEl S Γ)) (s : GenSf Map) (h : leap laz q r = some (some (rest, bys)))
    (D : MI ((CGoalL.next laz th, R, γ) :: Gs) s) (O : OS ((CGoalL.next laz th, R, γ) :: Gs) s) :
    OS ((CGoalL.next rest th, bys ++ R, γ) :: Gs) s := by
  unfold leap at h
  split at h
  · cases h
  obtain ⟨pas, -, h⟩ := Option.bind_eq_some_iff.mp h
  rw [os_cons, elTrees_next] at O ⊢
  have hM : AllE (MeanSureAt s.g s.soft) (entries laz) := fun p hp => D.tree _ (List.mem_cons_self ..) p (by
    rw [elEs_nextF, fEs, List.flatMap_cons]; exact List.mem_append_left _ (List.mem_cons_of_mem _ hp))
  have ent : entries (mk Sure.bunt laz.fork laz.bond) = entries laz := by rw [entries_parts laz]; rfl
  have hW := O.2 laz (List.mem_append_left _ (List.mem_cons_self ..))
  have hC : CopyOneSide s (mk Sure.bunt laz.fork laz.bond :: ([] ++ (R ++ Gs.flatMap elTrees))) :=
    copyOneSide_replace (A := []) O.1 fun l hl => Or.inl ⟨l, ent ▸ hl, rfl, id⟩
  have L := os_leapLoop D.klt laz.sure (R ++ Gs.flatMap elTrees) pas _ [] rest bys h (ent ▸ hW) (ent ▸ hM) hC
    fun _ h => absurd h List.not_mem_nil
  have A : AllOneSide s (rest :: (bys ++ (R ++ Gs.flatMap elTrees))) := ⟨L.1, fun t ht => by
    rcases List.mem_cons.mp ht with rfl | ht
    · exact L.2.1
    rcases List.mem_append.mp ht with ht | ht
    · exact L.2.2 t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact O.2 t (List.mem_append_left _ (List.mem_cons_of_mem _ ht))
    · exact O.2 t (List.mem_append_right _ ht)⟩
  simpa [List.append_assoc] using A

#check @LiveOnly
#check @fromEnt_fst
#check @oneSideIn_fromL
#check @os_split
#check @os_leapLoop
#check @os_leap
#check @mi_freshTop
#check @os_freshTop
#check @mo_tail
#check @mo_bomb
#check @mo_pickOne
#check @toList_setRun_nil
#check @fromSure_mean
#check @mo_fromL
#check @mo_leaf
#check @mo_into
#check @mo_forkTop
#check @mo_fork
#check @mo_forkSure
#check @copyOneSide_merge
#check @mo_joinTop
#check @mo_hopJoin
#check @mo_sect

end Raw
end SkaModel
end Formalization
